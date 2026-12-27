/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Filtration.TensorTrace
public import TauCeti.RingTheory.Isocrystal.DecentBasis.NewtonHodge
public import TauCeti.RingTheory.Isocrystal.WeaklyAdmissible.Basic
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.Algebra.BigOperators.Finset.Periodic
import TauCeti.Algebra.Module.LinearMap.Iterate
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.LinearAlgebra.LinearIndependent.Iterate
import TauCeti.LinearAlgebra.LinearMap.Semiconj

/-!
# Degree sums in weakly admissible filtered isocrystals

Let `L` be a field with an endomorphism `σ`, a `σ`-invariant discrete valuation and a `σ`-invariant
element `π` of additive valuation `1`, let `Φ` be a `σ`-semilinear map on a finite-dimensional space
`N`, and let `Fil` be a decreasing, exhaustive and separated filtration of `K ⊗ N`, for a field
extension `K / L`. Write `deg x` for the jump of `1 ⊗ x`.

Suppose that `Fil` is weakly admissible and that a nonzero vector `x` satisfies
`Φ ^ s x = π ^ k • x`. The main result is that the degree sum over a period is at most the Newton
exponent, `∑_{i < s} deg (Φ ^ i x) ≤ k`. The proof applies weak admissibility to the span `W` of
the orbit of `x`: if `x, Φ x, …, Φⁿ x` is a basis of `W`, so is each shift
`Φʲ x, …, Φʲ⁺ⁿ x`, and averaging the inequalities `∑_{t ≤ n} deg (Φʲ⁺ᵗ x) ≤ t_H(W) ≤ t_N(W)`
over one period gives the claim, since `t_N(W) = (n + 1) k / s`.

Consequently the vectors satisfying the Newton and Hodge equations
(`LinearMap.newtonHodgeVectors`) behave well under morphisms: a morphism of filtered isocrystals
with weakly admissible target carries such a vector `x`, if its image is nonzero, to such a vector,
and it preserves the jumps of the vectors `Φ ^ i x` with `i < s`. This fails without weak
admissibility, since a morphism can increase the jump of a vector; there is an example at the end of
`TauCeti.RingTheory.Isocrystal.WeaklyAdmissible.StandardBlock`.

## Main results

* `LinearMap.IsWeaklyAdmissible.birkhoffSum_filtrationJump_le`: the degree sum over a period is at
  most the Newton exponent.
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

/-- Weak admissibility bounds the degrees of a linearly independent family of eigenvectors of
`Φ ^ s` with eigenvalue `π ^ k` and `Φ`-stable span: their average is at most `k / s`. -/
private theorem IsWeaklyAdmissible.mul_sum_filtrationJump_le [FiniteDimensional L N]
    (hv : ∀ x, v (σ x) = v x) (hvπ : v π = WithZero.exp (-1))
    (h : Φ.IsWeaklyAdmissible v Fil) (hFil : Antitone Fil) (htop : ⨆ i, Fil i = ⊤)
    (hbot : ⨅ i, Fil i = ⊥) (hs : 0 < s) {κ : Type*} [Fintype κ] {b : κ → N}
    (hb : LinearIndependent L b) (hW : ∀ y ∈ Submodule.span L (Set.range b),
      Φ y ∈ Submodule.span L (Set.range b)) (hbs : ∀ t, Φ^[s] (b t) = π ^ k • b t) :
    s * ∑ t, filtrationJump Fil ((1 : K) ⊗ₜ[L] b t) ≤ Fintype.card κ * k := by
  let B := Basis.span hb
  have hB (t : κ) : (B t : N) = b t := congrArg Subtype.val (Basis.span_apply hb t)
  -- The Newton number of the span is `card κ * k / s`.
  have hslopes : (Φ.restrict hW).HasNewtonSlopes π fun _ : κ ↦ (k / s : ℚ) := by
    refine hasNewtonSlopes_iff.2 ⟨B, s, fun _ ↦ k, hs, fun _ ↦ by field_simp, fun t ↦ ?_⟩
    refine Subtype.ext ?_
    rw [Submodule.coe_smul, hB, ← hbs, ← hB]
    exact (semiconj_subtype_restrict hW).iterate_right s (B t)
  have hN := hslopes.mul_newtonNumber_eq hv hvπ hs.ne'
  rw [finrank_eq_card_basis B] at hN
  -- Its Hodge number is at least the sum of the degrees.
  have hinj : Injective ((Submodule.span L (Set.range b)).subtype.baseChange K) :=
    (baseChange_injective_iff L _).2 (Submodule.injective_subtype _)
  have hH := (B.baseChange K).sum_le_hodgeNumber
    (w := fun t ↦ filtrationJump Fil ((1 : K) ⊗ₜ[L] b t))
    (Fil := fun i ↦ (Fil i).comap ((Submodule.span L (Set.range b)).subtype.baseChange K))
    (fun _ _ hij ↦ Submodule.comap_mono (hFil hij))
    (by rw [← Submodule.comap_iInf, hbot, Submodule.comap_bot, LinearMap.ker_eq_bot.2 hinj])
    fun t ↦ by
      simp only [Basis.baseChange_apply, Submodule.mem_comap, baseChange_tmul,
        Submodule.subtype_apply, hB]
      exact (hasFiltrationJump_filtrationJump hFil htop hbot
        (by simpa using hb.ne_zero t)).mem
  rw [← hN]
  exact mul_le_mul_of_nonneg_left (hH.trans (h.hodgeNumber_comap_le _ hW)) (by positivity)

/-- **Shifts of a cyclic basis.** If `Φ ^ s x = π ^ k • x` for a nonzero `x`, then for some `n`
all the families `Φʲ x, …, Φʲ⁺ⁿ x` are linearly independent and have `Φ`-stable span. -/
private theorem exists_linearIndependent_shift [FiniteDimensional L N] (hπ : π ≠ 0)
    (hσπ : σ π = π) (hs : 0 < s) (hx : x ≠ 0) (hΦ : Φ^[s] x = π ^ k • x) :
    ∃ n : ℕ, ∀ j : ℕ, LinearIndependent L (fun t : Fin (n + 1) ↦ Φ^[t + j] x) ∧
      ∀ y ∈ Submodule.span L (Set.range fun t : Fin (n + 1) ↦ Φ^[t + j] x),
        Φ y ∈ Submodule.span L (Set.range fun t : Fin (n + 1) ↦ Φ^[t + j] x) := by
  obtain ⟨n, hli, hmem⟩ := exists_linearIndependent_iterate_mem_span (K := L) Φ hx
  refine ⟨n, fun j ↦ ?_⟩
  let W := Submodule.span L (Set.range fun t : Fin (n + 1) ↦ Φ^[t + j] x)
  have hW : W ≤ W.comap Φ := Submodule.span_le.2 <| by
    rintro _ ⟨t, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, ← iterate_succ_apply' Φ]
    rcases (Nat.lt_succ_iff.1 t.isLt).lt_or_eq with ht | ht
    · exact Submodule.subset_span ⟨⟨t + 1, by omega⟩, by simp only [add_right_comm]⟩
    · -- `Φⁿ⁺¹⁺ʲ x` is the image under `Φʲ` of a combination of `x, …, Φⁿ x`.
      let Φj := Φ.semilinearIterate (τ := σ ^ j) (RingHom.coe_pow σ j).symm
      have hspan : Submodule.span L (Set.range fun i : Fin (n + 1) ↦ Φ^[i] x) ≤ W.comap Φj :=
        Submodule.span_le.2 <| by
          rintro _ ⟨t, rfl⟩
          exact Submodule.subset_span ⟨t, by simp [Φj, ← iterate_add_apply, add_comm]⟩
      have := hspan hmem
      rwa [Submodule.mem_comap, semilinearIterate_apply, ← iterate_add_apply, add_comm,
        add_right_comm, ← ht] at this
  refine ⟨?_, hW⟩
  -- Going round `j` more periods, the span contains `x, …, Φⁿ x`.
  have hle : Submodule.span L (Set.range fun t : Fin (n + 1) ↦ Φ^[t] x) ≤ W := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨t, rfl⟩
    have hj : Φ^[j] x ∈ W := Submodule.subset_span ⟨0, by simp⟩
    have hmaps : Set.MapsTo Φ W W := fun _ hy ↦ hW hy
    have := hmaps.iterate (t + (s * j - j)) hj
    rw [← iterate_add_apply, add_assoc, Nat.sub_add_cancel (Nat.le_mul_of_pos_left j hs),
      iterate_add_apply, iterate_mul_apply_eq_zpow_smul hσπ hΦ, iterate_map_smulₛₗ] at this
    refine (W.smul_mem_iff ?_).1 this
    rw [iterate_fixed (by rw [map_zpow₀, hσπ])]
    exact zpow_ne_zero _ hπ
  rw [linearIndependent_iff_card_le_finrank_span]
  exact (linearIndependent_iff_card_le_finrank_span.1 hli).trans (Submodule.finrank_mono hle)

/-- **The degree sum is at most the Newton exponent.** Let `Fil` be a weakly admissible filtration
which is decreasing, exhaustive and separated, and let `x` be a nonzero vector with
`Φ ^ s x = π ^ k • x`. Then the sum of the jumps of `1 ⊗ Φ ^ i x` for `i < s` is at most `k`. -/
theorem IsWeaklyAdmissible.birkhoffSum_filtrationJump_le [FiniteDimensional L N]
    (hv : ∀ x, v (σ x) = v x) (hvπ : v π = WithZero.exp (-1)) (hσπ : σ π = π)
    (h : Φ.IsWeaklyAdmissible v Fil) (hFil : Antitone Fil) (htop : ⨆ i, Fil i = ⊤)
    (hbot : ⨅ i, Fil i = ⊥) (hx : x ≠ 0) (hΦ : Φ^[s] x = π ^ k • x) :
    birkhoffSum Φ (filtrationJump (tensorTrace L Fil)) s x ≤ k := by
  have hπ : π ≠ 0 := v.ne_zero_iff.1 (hvπ ▸ WithZero.exp_ne_zero)
  have hσk (i : ℕ) : σ^[i] (π ^ k) = π ^ k := iterate_fixed (by rw [map_zpow₀, hσπ]) i
  rcases s.eq_zero_or_pos with rfl | hs
  · -- For the period zero, `π ^ k = 1` and hence `k = 0`.
    have h1 : π ^ k = 1 := smul_left_injective L hx (by simpa using hΦ.symm)
    have hk := congrArg (fun y ↦ WithZero.log (v y)) h1
    simp only [map_zpow₀, hvπ, WithZero.log_zpow, WithZero.log_exp, map_one,
      WithZero.log_one, smul_eq_mul] at hk
    simp only [birkhoffSum_zero_apply]
    omega
  obtain ⟨n, hn⟩ := exists_linearIndependent_shift hπ hσπ hs hx hΦ
  let f (i : ℕ) : ℤ := filtrationJump (tensorTrace L Fil) (Φ^[i] x)
  have hf : Function.Periodic f s := fun i ↦ by
    simp only [f]
    rw [iterate_add_apply, hΦ, iterate_map_smulₛₗ, hσk, filtrationJump_smul (zpow_ne_zero k hπ)]
  -- Average the inequalities for the shifted bases over one period.
  have hj (j : ℕ) : (s : ℤ) * ∑ t : Fin (n + 1), f (t + j) ≤ (n + 1 : ℕ) * k := by
    have := h.mul_sum_filtrationJump_le hv hvπ hFil htop hbot hs (hn j).1 (hn j).2 fun t ↦ by
      rw [← iterate_add_apply, add_comm, iterate_add_apply, hΦ, iterate_map_smulₛₗ, hσk]
    simpa [f] using this
  have hsum : ∑ j ∈ Finset.range s, ∑ t : Fin (n + 1), f (t + j) =
      (n + 1 : ℕ) * ∑ i ∈ Finset.range s, f i := by
    rw [sum_comm]
    have (t : Fin (n + 1)) : ∑ j ∈ Finset.range s, f (t + j) = ∑ i ∈ Finset.range s, f i := by
      simpa using sum_range_mul_eq_nsmul_of_periodic hf t 1
    simp [this]
  have hle := sum_le_sum fun j (_ : j ∈ Finset.range s) ↦ hj j
  rw [← mul_sum, hsum, sum_const, Finset.card_range, nsmul_eq_mul, mul_left_comm] at hle
  have hpos : (0 : ℤ) < (s : ℤ) * (n + 1 : ℕ) := by positivity
  refine le_of_mul_le_mul_left ?_ hpos
  rw [birkhoffSum]
  linarith

section Morphisms

variable [FiniteDimensional L N'] (hv : ∀ x, v (σ x) = v x) (hvπ : v π = WithZero.exp (-1))
  (hσπ : σ π = π) (h : Ψ.IsWeaklyAdmissible v Fil') (hFil' : Antitone Fil')
  (htop' : ⨆ i, Fil' i = ⊤) (hbot' : ⨅ i, Fil' i = ⊥) (hFil : Antitone Fil)
  (htop : ⨆ i, Fil i = ⊤) {f : N →ₗ[L] N'} (hf : Semiconj f Φ Ψ)
  (hfil : ∀ i, Fil i ≤ (Fil' i).comap (f.baseChange K))
  (hx : x ∈ Φ.newtonHodgeVectors (tensorTrace L Fil) π s k) (hfx : f x ≠ 0)
include hv hvπ hσπ h hFil' htop' hbot' hFil htop hf hfil hx hfx

/-- **Morphisms to a weakly admissible object preserve jumps.** Let `f` be a
morphism of filtered isocrystals whose target is weakly admissible, and let `x` satisfy the Newton
and Hodge equations for the period `s`. If `f x ≠ 0`, then `Φ ^ i x` and its image
`Ψ ^ i (f x)` have the same jump for every `i < s`. -/
theorem IsWeaklyAdmissible.filtrationJump_iterate_apply_eq {i : ℕ} (hi : i < s) :
    filtrationJump (tensorTrace L Fil') (Ψ^[i] (f x)) =
      filtrationJump (tensorTrace L Fil) (Φ^[i] x) := by
  obtain ⟨-, hN, hH⟩ := mem_newtonHodgeVectors.1 hx
  have hπ : π ≠ 0 := v.ne_zero_iff.1 (hvπ ▸ WithZero.exp_ne_zero)
  have hN' : Ψ^[s] (f x) = π ^ k • f x := by rw [← hf.iterate_right s, hN, map_smul]
  have hne (j : ℕ) (hj : j < s) : Ψ^[j] (f x) ≠ 0 := fun h0 ↦
    smul_ne_zero (zpow_ne_zero k hπ) hfx (hN' ▸ iterate_map_eq_zero_of_le Ψ h0 hj.le)
  -- A filtered map does not decrease jumps.
  have hle (j : ℕ) (hj : j ∈ Finset.range s) : filtrationJump (tensorTrace L Fil) (Φ^[j] x) ≤
      filtrationJump (tensorTrace L Fil') (Ψ^[j] (f x)) := by
    have hj' := hne j (Finset.mem_range.1 hj)
    rw [filtrationJump_tensorTrace, filtrationJump_tensorTrace]
    refine HasFiltrationJump.filtrationJump_le_of_le_comap hFil htop hFil' hfil ?_
    rw [baseChange_tmul, hf.iterate_right j]
    exact hasFiltrationJump_filtrationJump hFil' htop' hbot' (by simpa using hj')
  have hsum : ∑ j ∈ Finset.range s, filtrationJump (tensorTrace L Fil) (Φ^[j] x) =
      ∑ j ∈ Finset.range s, filtrationJump (tensorTrace L Fil') (Ψ^[j] (f x)) :=
    le_antisymm (sum_le_sum hle) <|
      (h.birkhoffSum_filtrationJump_le hv hvπ hσπ hFil' htop' hbot' hfx hN').trans hH.ge
  exact ((sum_eq_sum_iff_of_le hle).1 hsum i (Finset.mem_range.2 hi)).symm

/-- **Morphisms to a weakly admissible object preserve the Newton and Hodge equations.** Let `f` be
a morphism of filtered isocrystals whose target is weakly admissible. If `x` satisfies the Newton
and Hodge equations for `s` and `k`, and `f x ≠ 0`, then so does `f x`. -/
theorem IsWeaklyAdmissible.apply_mem_newtonHodgeVectors :
    f x ∈ Ψ.newtonHodgeVectors (tensorTrace L Fil') π s k := by
  obtain ⟨-, hN, hH⟩ := mem_newtonHodgeVectors.1 hx
  refine mem_newtonHodgeVectors.2 ⟨hfx, by rw [← hf.iterate_right s, hN, map_smul], ?_⟩
  rw [← hH]
  exact sum_congr rfl fun i hi ↦ h.filtrationJump_iterate_apply_eq hv hvπ hσπ hFil' htop' hbot'
    hFil htop hf hfil hx hfx (Finset.mem_range.1 hi)

end Morphisms

end LinearMap
