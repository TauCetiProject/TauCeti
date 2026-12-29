/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Filtration.TensorTraceFiltration
public import TauCeti.RingTheory.Isocrystal.DecentBasis.NewtonHodge
public import TauCeti.RingTheory.Isocrystal.WeaklyAdmissible.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.Algebra.BigOperators.Finset.Periodic
import TauCeti.Algebra.Module.Filtration.Basis
import TauCeti.Algebra.Module.LinearMap.Iterate
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.LinearAlgebra.LinearIndependent.Iterate
import TauCeti.LinearAlgebra.LinearMap.Semiconj
import TauCeti.RingTheory.Valuation.Basic
import TauCeti.RingTheory.Valuation.ZPow

/-!
# Degree sums in weakly admissible filtered isocrystals

Let `L` be a field with an endomorphism `σ` and a `σ`-invariant discrete valuation, let `Φ` be a
`σ`-semilinear map on a finite-dimensional space `N`, and let `Fil` be a decreasing, exhaustive and
separated filtration of `K ⊗ N`, for a field extension `K / L`. Write `deg x` for the jump of
`1 ⊗ x`.

Suppose that `Fil` is weakly admissible and that a nonzero vector `x` satisfies `Φ ^ s x = c • x`
for a nonzero scalar `c` of additive valuation `k`. The main result is that the degree sum over a
period is at most `k`, `∑_{i < s} deg (Φ ^ i x) ≤ k`. More generally, `∑_{i < s} w i ≤ k` for all
integers `w i` such that `1 ⊗ Φ ^ i x` lies in the step `w i` of `Fil`; this does not need `Fil` to
be exhaustive. For `s = 0` the equation forces `c = 1`, and both sides are `0`. For `s > 0` extend
`w` to a function on `ℕ` of period `s`. The proof applies weak admissibility to the span `W` of the
orbit of `x`: if `x, Φ x, …, Φⁿ x` is a basis of `W`, so is each shift `Φʲ x, …, Φʲ⁺ⁿ x`, and
averaging the inequalities `∑_{t ≤ n} w (j + t) ≤ t_H(W) ≤ t_N(W)` over one period gives the claim,
since `s * t_N(W) = (n + 1) * k`. For an element `π` of additive valuation `1` and `c = π ^ k`, the
integer `k` is the exponent in the Newton equation `Φ ^ s x = π ^ k • x`.

Consequently the vectors satisfying the Newton and Hodge equations
(`LinearMap.newtonHodgeVectors`) behave well under morphisms: a morphism of filtered isocrystals
with weakly admissible target carries such a vector `x`, if its image is nonzero, to such a vector,
and it preserves the jumps of the vectors `Φ ^ i x` with `i < s`. This fails without weak
admissibility, since a morphism can increase the jump of a vector; there is an example at the end of
`TauCeti.RingTheory.Isocrystal.WeaklyAdmissible.StandardBlock`.

## Main results

* `LinearMap.IsWeaklyAdmissible.sum_range_le_of_iterate_eq_smul`: the sum of the weights of the
  orbit over a period is at most the additive valuation of the eigenvalue.
* `LinearMap.IsWeaklyAdmissible.birkhoffSum_filtrationJump_le`: the degree sum over a period is at
  most the additive valuation of the eigenvalue.
* `LinearMap.IsWeaklyAdmissible.apply_mem_newtonHodgeVectors`: morphisms to a weakly admissible
  object preserve the Newton and Hodge equations.
* `LinearMap.IsWeaklyAdmissible.filtrationJump_iterate_apply_eq`: they preserve the jumps of the
  orbit of such a vector.

## References

* M. Chen, *Composantes connexes géométriques de la tour des espaces de modules de groupes
  p-divisibles*, Ann. Sci. Éc. Norm. Supér. 47 (2014), §3.3, Proposition 3.3.6.
* I. Gleason, D. G. Lim and Y. Xu, *The connected components of affine Deligne–Lusztig
  varieties*, arXiv:2208.07195v3, §5.1.
-/

public section

open Finset Function Module TauCeti
open scoped TensorProduct WithZero

namespace LinearMap

variable {L N N' : Type*} [Field L] [AddCommGroup N] [Module L N] [AddCommGroup N'] [Module L N']
  {σ : L →+* L} {v : Valuation L ℤᵐ⁰} {π : L} {K : Type*} [Field K] [Algebra L K]
  {Φ : N →ₛₗ[σ] N} {Ψ : N' →ₛₗ[σ] N'} {Fil : ℤ → Submodule K (K ⊗[L] N)}
  {Fil' : ℤ → Submodule K (K ⊗[L] N')} {s : ℕ} {k : ℤ} {x : N}

/-- Weak admissibility bounds the weights of a linearly independent family of eigenvectors `b t` of
`Φ ^ s` with nonzero eigenvalues `c t` and `Φ`-stable span: if `1 ⊗ b t` lies in the step `w t` of
the filtration, then `s` times the sum of the `w t` is at most the sum of the additive valuations of
the `c t`. -/
private theorem IsWeaklyAdmissible.mul_sum_le [FiniteDimensional L N]
    (hv : ∀ x, v (σ x) = v x) (h : Φ.IsWeaklyAdmissible v Fil) (hFil : Antitone Fil)
    (hbot : ⨅ i, Fil i = ⊥) {κ : Type*} [Fintype κ] {b : κ → N} {c : κ → L} {w : κ → ℤ}
    (hb : LinearIndependent L b) (hW : ∀ y ∈ Submodule.span L (Set.range b),
      Φ y ∈ Submodule.span L (Set.range b)) (hc : ∀ t, c t ≠ 0)
    (hbs : ∀ t, Φ^[s] (b t) = c t • b t) (hw : ∀ t, 1 ⊗ₜ b t ∈ Fil (w t)) :
    s * ∑ t, w t ≤ ∑ t, -WithZero.log (v (c t)) := by
  let B := Basis.span hb
  have hB (t : κ) : (B t : N) = b t := Basis.coe_span_apply hb t
  -- `s` times the Newton number of the span is the sum of the additive valuations of the `c t`.
  have hN := mul_newtonNumber_eq_sum (Φ := Φ.restrict hW) (e := B) (r := s) hv hc
    fun t ↦ Subtype.ext <| by
      rw [Submodule.coe_smul, hB, ← hbs, ← hB]
      exact (semiconj_subtype_restrict hW).iterate_right s (B t)
  -- Its Hodge number is at least the sum of the weights.
  have hinj : Injective ((Submodule.span L (Set.range b)).subtype.baseChange K) :=
    (baseChange_injective_iff L _).2 (Submodule.injective_subtype _)
  have hH := (B.baseChange K).sum_le_hodgeNumber (w := w)
    (Fil := fun i ↦ (Fil i).comap ((Submodule.span L (Set.range b)).subtype.baseChange K))
    (fun _ _ hij ↦ Submodule.comap_mono (hFil hij))
    (by rw [← Submodule.comap_iInf, hbot, Submodule.comap_bot, LinearMap.ker_eq_bot.2 hinj])
    fun t ↦ by simpa [hB] using hw t
  rw [← hN]
  exact mul_le_mul_of_nonneg_left (hH.trans (h.hodgeNumber_comap_le _ hW)) (by positivity)

/-- **Weights along an orbit are bounded by the valuation of the eigenvalue.** Let `σ` preserve the
valuation `v`, let `Fil` be a weakly admissible filtration which is decreasing and separated, and
let `x` be a nonzero vector with `Φ ^ s x = c • x`, where `c ≠ 0`. If `1 ⊗ Φ ^ i x` lies in the step
`w i` of `Fil` for every `i < s`, then the sum of the `w i` for `i < s` is at most the additive
valuation of `c`. The vectors `Φ ^ i x` with `i < s` may be linearly dependent. -/
theorem IsWeaklyAdmissible.sum_range_le_of_iterate_eq_smul [FiniteDimensional L N]
    (hv : ∀ x, v (σ x) = v x) (h : Φ.IsWeaklyAdmissible v Fil) (hFil : Antitone Fil)
    (hbot : ⨅ i, Fil i = ⊥) (hx : x ≠ 0) {c : L} (hc : c ≠ 0) (hΦ : Φ^[s] x = c • x)
    {w : ℕ → ℤ} (hw : ∀ i < s, 1 ⊗ₜ Φ^[i] x ∈ Fil (w i)) :
    ∑ i ∈ Finset.range s, w i ≤ -WithZero.log (v c) := by
  have hvc (i : ℕ) : v (σ^[i] c) = v c := v.map_iterate_eq_of_forall_map_eq hv i c
  have hσc (i : ℕ) : σ^[i] c ≠ 0 := v.ne_zero_iff.1 (hvc i ▸ v.ne_zero_iff.2 hc)
  have hΦs (i : ℕ) : Φ^[i + s] x = σ^[i] c • Φ^[i] x := by
    rw [iterate_add_apply, hΦ, iterate_map_smulₛₗ]
  rcases s.eq_zero_or_pos with rfl | hs
  · -- For the period zero, `c = 1`.
    have h1 : c = 1 := smul_left_injective L hx (by simpa using hΦ.symm)
    simp [h1]
  obtain ⟨n, hn⟩ := Φ.exists_linearIndependent_iterate_add hs hc hx hΦ
  -- Extend the weights periodically to the whole orbit.
  let f (i : ℕ) : ℤ := w (i % s)
  have hf : Function.Periodic f s := fun i ↦ by simp [f]
  have hfw (i : ℕ) : 1 ⊗ₜ Φ^[i] x ∈ Fil (f i) := by
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      obtain hi | hi := lt_or_ge i s
      · simpa only [f, Nat.mod_eq_of_lt hi] using hw i hi
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
        rw [hf, hΦs, TensorProduct.tmul_smul]
        exact (Fil (f j)).smul_of_tower_mem _ (ih j (by omega))
  -- Average the inequalities for the shifted bases over one period.
  have hj (j : ℕ) : (s : ℤ) * ∑ t : Fin (n + 1), f (t + j) ≤
      (n + 1 : ℕ) * -WithZero.log (v c) := by
    have := h.mul_sum_le hv hFil hbot (hn j).1 (hn j).2 (fun t ↦ hσc (t + j))
      (fun t ↦ by rw [← iterate_add_apply, add_comm, hΦs]) fun t ↦ hfw (t + j)
    simpa [hvc] using this
  have hsum : ∑ j ∈ Finset.range s, ∑ t : Fin (n + 1), f (t + j) =
      (n + 1 : ℕ) * ∑ i ∈ Finset.range s, f i := by
    rw [sum_comm]
    have (t : Fin (n + 1)) : ∑ j ∈ Finset.range s, f (t + j) = ∑ i ∈ Finset.range s, f i := by
      simpa using sum_range_mul_eq_nsmul_of_periodic hf t 1
    simp [this]
  have hle := sum_le_sum fun j (_ : j ∈ Finset.range s) ↦ hj j
  rw [← mul_sum, hsum, sum_const, Finset.card_range, nsmul_eq_mul, mul_left_comm] at hle
  have hpos : (0 : ℤ) < (s : ℤ) * (n + 1 : ℕ) := by positivity
  have hfs : ∑ i ∈ Finset.range s, w i = ∑ i ∈ Finset.range s, f i :=
    sum_congr rfl fun i hi ↦ by simp only [f, Nat.mod_eq_of_lt (Finset.mem_range.1 hi)]
  refine le_of_mul_le_mul_left ?_ hpos
  rw [hfs]
  linarith

/-- **The degree sum is at most the valuation of the eigenvalue.** Let `σ` preserve the valuation
`v`, let `Fil` be a weakly admissible filtration which is decreasing, exhaustive and separated, and
let `x` be a nonzero vector with `Φ ^ s x = c • x`, where `c ≠ 0`. Then the sum of the jumps of
`1 ⊗ Φ ^ i x` for `i < s` is at most the additive valuation of `c`. -/
theorem IsWeaklyAdmissible.birkhoffSum_filtrationJump_le [FiniteDimensional L N]
    (hv : ∀ x, v (σ x) = v x) (h : Φ.IsWeaklyAdmissible v Fil) (hFil : Antitone Fil)
    (htop : ⨆ i, Fil i = ⊤) (hbot : ⨅ i, Fil i = ⊥) (hx : x ≠ 0) {c : L} (hc : c ≠ 0)
    (hΦ : Φ^[s] x = c • x) :
    birkhoffSum Φ (filtrationJump (tensorTraceFiltration L Fil)) s x ≤ -WithZero.log (v c) := by
  refine h.sum_range_le_of_iterate_eq_smul hv hFil hbot hx hc hΦ fun i hi ↦ ?_
  have hne : Φ^[i] x ≠ 0 := fun h0 ↦
    smul_ne_zero hc hx (hΦ ▸ iterate_map_eq_zero_of_le Φ h0 hi.le)
  rw [filtrationJump_tensorTraceFiltration]
  exact (hasFiltrationJump_filtrationJump hFil htop hbot (by simpa using hne)).mem

section Morphisms

variable [FiniteDimensional L N'] (hv : ∀ x, v (σ x) = v x) (hvπ : v π = WithZero.exp (-1))
  (h : Ψ.IsWeaklyAdmissible v Fil') (hFil' : Antitone Fil')
  (htop' : ⨆ i, Fil' i = ⊤) (hbot' : ⨅ i, Fil' i = ⊥) (hFil : Antitone Fil)
  (htop : ⨆ i, Fil i = ⊤) {f : N →ₗ[L] N'} (hf : Semiconj f Φ Ψ)
  (hfil : ∀ i, Fil i ≤ (Fil' i).comap (f.baseChange K))
  (hx : x ∈ Φ.newtonHodgeVectors (tensorTraceFiltration L Fil) π s k) (hfx : f x ≠ 0)
include hv hvπ h hFil' htop' hbot' hFil htop hf hfil hx hfx

/-- **Morphisms to a weakly admissible object preserve jumps.** Let `f` be a
morphism of filtered isocrystals whose target is weakly admissible, and let `x` satisfy the Newton
and Hodge equations for the period `s`. If `f x ≠ 0`, then `Φ ^ i x` and its image
`Ψ ^ i (f x)` have the same jump for every `i < s`. -/
theorem IsWeaklyAdmissible.filtrationJump_iterate_apply_eq {i : ℕ} (hi : i < s) :
    filtrationJump (tensorTraceFiltration L Fil') (Ψ^[i] (f x)) =
      filtrationJump (tensorTraceFiltration L Fil) (Φ^[i] x) := by
  obtain ⟨-, hN, hH⟩ := mem_newtonHodgeVectors.1 hx
  have hπ : π ≠ 0 := v.ne_zero_iff.1 (hvπ ▸ WithZero.exp_ne_zero)
  have hN' : Ψ^[s] (f x) = π ^ k • f x := by rw [← hf.iterate_right s, hN, map_smul]
  have hne (j : ℕ) (hj : j < s) : Ψ^[j] (f x) ≠ 0 := fun h0 ↦
    smul_ne_zero (zpow_ne_zero k hπ) hfx (hN' ▸ iterate_map_eq_zero_of_le Ψ h0 hj.le)
  -- A filtered map does not decrease jumps.
  have hle (j : ℕ) (hj : j ∈ Finset.range s) :
      filtrationJump (tensorTraceFiltration L Fil) (Φ^[j] x) ≤
        filtrationJump (tensorTraceFiltration L Fil') (Ψ^[j] (f x)) := by
    have hj' := hne j (Finset.mem_range.1 hj)
    rw [filtrationJump_tensorTraceFiltration, filtrationJump_tensorTraceFiltration]
    refine HasFiltrationJump.filtrationJump_le_of_le_comap hFil htop hFil' hfil ?_
    rw [baseChange_tmul, hf.iterate_right j]
    exact hasFiltrationJump_filtrationJump hFil' htop' hbot' (by simpa using hj')
  have hsum : ∑ j ∈ Finset.range s, filtrationJump (tensorTraceFiltration L Fil) (Φ^[j] x) =
      ∑ j ∈ Finset.range s, filtrationJump (tensorTraceFiltration L Fil') (Ψ^[j] (f x)) :=
    le_antisymm (sum_le_sum hle) <| by
      have hle' := h.birkhoffSum_filtrationJump_le hv hFil' htop' hbot' hfx
        (zpow_ne_zero k hπ) hN'
      rw [v.map_zpow_of_eq_exp_neg_one hvπ, WithZero.log_exp, neg_neg] at hle'
      exact hle'.trans hH.ge
  exact ((sum_eq_sum_iff_of_le hle).1 hsum i (Finset.mem_range.2 hi)).symm

/-- **Morphisms to a weakly admissible object preserve the Newton and Hodge equations.** Let `f` be
a morphism of filtered isocrystals whose target is weakly admissible. If `x` satisfies the Newton
and Hodge equations for `s` and `k`, and `f x ≠ 0`, then so does `f x`. -/
theorem IsWeaklyAdmissible.apply_mem_newtonHodgeVectors :
    f x ∈ Ψ.newtonHodgeVectors (tensorTraceFiltration L Fil') π s k := by
  obtain ⟨-, hN, hH⟩ := mem_newtonHodgeVectors.1 hx
  refine mem_newtonHodgeVectors.2 ⟨hfx, by rw [← hf.iterate_right s, hN, map_smul], ?_⟩
  rw [← hH]
  exact sum_congr rfl fun i hi ↦ h.filtrationJump_iterate_apply_eq hv hvπ hFil' htop' hbot'
    hFil htop hf hfil hx hfx (Finset.mem_range.1 hi)

end Morphisms

end LinearMap
