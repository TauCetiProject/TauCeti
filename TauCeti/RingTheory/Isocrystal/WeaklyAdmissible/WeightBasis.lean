/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Isocrystal.WeaklyAdmissible.Basic
import Mathlib.RingTheory.Flat.Basic
import TauCeti.LinearAlgebra.Basis.LinearMap
import TauCeti.LinearAlgebra.LinearMap.Semiconj
import TauCeti.LinearAlgebra.Matrix.Valuation.TwistedDet
import TauCeti.RingTheory.Isocrystal.DecentBasis.Subquotient

/-!
# Weakly admissible filtrations from weights on an eigenbasis of an iterate

Let `L` be a field with an endomorphism `σ` and a `σ`-invariant valuation in `ℤᵐ⁰`, and let `Φ` be a
`σ`-semilinear map on a finite-dimensional `L`-vector space `N`. Let `e` be a basis on which some
iterate `Φ ^ r` with `r > 0` acts diagonally, by nonzero scalars `d j`. The additive valuation of
`d j`, divided by `r`, is the slope of `e j`. For every `m` the vectors `Φ ^ m (e j)` form a basis
of `N` too. Suppose that a filtration of `K ⊗ N`, for a field extension `K / L`, is defined by
integral weights in each of the first `M > 0` of these bases: its step `i` is spanned by the vectors
`Φ ^ m (e j)` of weight `w m j ≥ i`. This file shows that the filtration is weakly admissible if,
for every `j`, the average of the weights `w m j` over `m < M` is the slope of `e j`
(`LinearMap.isWeaklyAdmissible_of_forall_eq_span`).

This is the situation of a representation of a torus. There the weight spaces are permuted by `Φ`,
and the average of a cocharacter over its Frobenius orbit is compared with the Newton point.

For the proof let `W` be a `Φ`-stable subspace. It has a basis whose coordinate functionals are the
`e`-coordinates at a set `s` of indices. As `Φ W ⊆ W`, the same holds with the same set `s` for all
the bases `Φ ^ m e`. So the Hodge number of `W` is at most `∑_{j ∈ s} w m j` for each `m`. The
average over `m` of these bounds is the sum of the slopes of the `e j` for `j ∈ s`, which is the
Newton number of `W`. No Harder–Narasimhan theory is needed.

Conversely, a weakly admissible filtration satisfies an inequality on the span of the vectors
`Φ ^ i x` with `i < p`, if `Φ ^ p x = d • x`: weights `w i` of these vectors have sum at most the
additive valuation of `d` (`LinearMap.IsWeaklyAdmissible.sum_range_le_of_iterate_eq_smul`).

## References

* M. Rapoport and Th. Zink, *Period spaces for p-divisible groups*, Annals of Mathematics Studies
  141, Princeton University Press (1996), Chapter 1.
-/

public section

open Finset Function Module TauCeti
open scoped TensorProduct WithZero

namespace LinearMap

variable {L N ι : Type*} [Field L] [AddCommGroup N] [Module L N] {σ : L →+* L} {Φ : N →ₛₗ[σ] N}

/-- Let `Φ ^ r`, with `r ≠ 0`, act on a basis `e` by nonzero scalars, and by the same scalars on a
basis `b` of a `Φ`-stable subspace `W` whose coordinate functionals are the `e`-coordinates at `s`.
For every `m` the vectors `Φ ^ m (e i)` form a basis, and `W` has a basis whose coordinate
functionals are the coordinates at `s` in that basis. -/
private theorem exists_basis_iterate_apply_eq {W : Submodule L N} (hW : ∀ x ∈ W, Φ x ∈ W)
    {s : Set ι} {r : ℕ} (hr : r ≠ 0) (m : ℕ) (e : Basis ι L N) (b : Basis s L W)
    (hb : ∀ (x : W) (j : s), b.repr x j = e.repr x j) (c : ι → L) (hc : ∀ i, c i ≠ 0)
    (he : ∀ i, Φ^[r] (e i) = c i • e i) (hbr : ∀ j : s, (Φ.restrict hW)^[r] (b j) = c j • b j) :
    ∃ (e' : Basis ι L N) (b' : Basis s L W), (∀ i, e' i = Φ^[m] (e i)) ∧
      ∀ (x : W) (j : s), b'.repr x j = e'.repr x j := by
  induction m generalizing e b c with
  | zero => exact ⟨e, b, fun _ ↦ rfl, hb⟩
  | succ m ih =>
    obtain ⟨e₁, he₁⟩ := exists_basis_apply_eq_of_iterate_eq_smul e hr hc he
    obtain ⟨b₁, hb₁⟩ := exists_basis_apply_eq_of_iterate_eq_smul b hr (fun j ↦ hc j) hbr
    have hcoord (j : s) : b₁.coord j = e₁.coord j ∘ₗ W.subtype := b₁.ext fun k ↦ by
      have h₁ := repr_apply_of_forall_eq he₁ (b k : N) j
      have h₂ := repr_apply_of_forall_eq hb₁ (b k) j
      rw [hb, ← h₁, ← hb₁] at h₂
      simpa [hb₁] using h₂
    obtain ⟨e', b', he', hb'⟩ := ih e₁ b₁ (fun x j ↦ LinearMap.congr_fun (hcoord j) x)
      (fun i ↦ σ (c i)) (fun i ↦ (map_ne_zero σ).2 (hc i))
      (fun i ↦ by rw [he₁, ← iterate_succ_apply, iterate_succ_apply', he, map_smulₛₗ])
      fun j ↦ by rw [hb₁, ← iterate_succ_apply, iterate_succ_apply', hbr, map_smulₛₗ]
    exact ⟨e', b', fun i ↦ by rw [he', he₁, iterate_succ_apply], hb'⟩

variable {v : Valuation L ℤᵐ⁰} {K : Type*} [Field K] [Algebra L K]

/-- **Weights on a cyclic subspace.** Let `σ` preserve the valuation `v`, let the decreasing
filtration `Fil` vanish in some degree and be weakly admissible for `Φ`, and let `x` be a vector
with `Φ ^ p x = d • x`, for some `p ≠ 0`, such that the `Φ ^ i x` with `i < p` are linearly
independent. If `1 ⊗ Φ ^ i x` lies in step `w i` of `Fil`, then the sum of the `w i` is at most the
additive valuation of `d`. -/
theorem IsWeaklyAdmissible.sum_range_le_of_iterate_eq_smul [FiniteDimensional L N]
    {Fil : ℤ → Submodule K (K ⊗[L] N)} (h : Φ.IsWeaklyAdmissible v Fil) (hv : ∀ x, v (σ x) = v x)
    (hanti : Antitone Fil) (hbot : ∃ c, Fil c = ⊥) {x : N} {p : ℕ} (hp : p ≠ 0)
    (hli : LinearIndependent L fun i : Fin p ↦ Φ^[i] x) {d : L} (hx : Φ^[p] x = d • x) {w : ℕ → ℤ}
    (hw : ∀ i < p, 1 ⊗ₜ Φ^[i] x ∈ Fil (w i)) :
    ∑ i ∈ Finset.range p, w i ≤ -WithZero.log (v d) := by
  let W := Submodule.span L (Set.range fun i : Fin p ↦ Φ^[i] x)
  let b : Basis (Fin p) L W := Basis.span hli
  have hb (i) : (b i : N) = Φ^[i] x := congrArg Subtype.val (Basis.span_apply hli i)
  have hxW : ∀ i < p, Φ^[i] x ∈ W := fun i hi ↦ Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  have hW : ∀ y ∈ W, Φ y ∈ W := by
    refine Submodule.span_le (p := W.comap Φ).2 ?_
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, ← iterate_succ_apply' Φ]
    obtain hi | hi := (Nat.succ_le_of_lt i.isLt).lt_or_eq
    · exact hxW _ hi
    · rw [hi, hx]
      exact W.smul_mem _ (hxW 0 (Nat.pos_of_ne_zero hp))
  -- `Φ ^ p` acts on `Φ ^ i x` by `σ ^ i d`, so the Newton number of `W` is the valuation of `d`.
  have hiter (i : ℕ) : Φ^[i] (d • x) = σ^[i] d • Φ^[i] x := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [iterate_succ_apply', ih, map_smulₛₗ]
  have hvσ (i : ℕ) : v (σ^[i] d) = v d := by
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply', hv, ih]
  have hdet := v.map_det_toMatrix_pow_eq_prod hv (Φ := Φ.restrict hW) (e := b) (r := p)
    (d := fun i ↦ σ^[i] d) fun i ↦ Subtype.ext <| by
      refine ((semiconj_subtype_restrict hW).iterate_right p (b i)).trans ?_
      rw [Submodule.subtype_apply, Submodule.coe_smul, hb, ← iterate_add_apply, add_comm,
        iterate_add_apply, hx, hiter]
  simp only [hvσ, prod_const, card_univ, Fintype.card_fin] at hdet
  have hN : (Φ.restrict hW).newtonNumber v = -WithZero.log (v d) := by
    rw [newtonNumber_eq_neg_log hv _ b, (pow_left_inj₀ zero_le zero_le hp).1 hdet]
  have := Module.Finite.of_basis (b.baseChange K)
  have hT := (b.baseChange K).hasFiltrationType_span fun i ↦ w i
  rw [← hN, ← Fin.sum_univ_eq_sum_range, ← hT.hodgeNumber_eq]
  refine (hodgeNumber_mono hT.antitone (fun _ _ h ↦ Submodule.comap_mono (hanti h))
    (fun i ↦ Submodule.span_le.2 ?_) ?_ ?_).trans (h.hodgeNumber_comap_le W hW)
  · rintro _ ⟨j, hj, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, Basis.baseChange_apply, baseChange_tmul,
      Submodule.subtype_apply, hb]
    exact hanti hj (hw j j.isLt)
  · obtain ⟨a, ha⟩ := (Set.finite_range fun i : Fin p ↦ w i).bddBelow
    exact ⟨a, hT.eq_top fun j ↦ ha ⟨j, rfl⟩⟩
  · obtain ⟨c, hc⟩ := hbot
    refine ⟨c, ?_⟩
    rw [hc, Submodule.comap_bot, LinearMap.ker_eq_bot]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ W.injective_subtype

/-- The Hodge number of a subspace `W`, for a filtration by the weights `w` of a basis `e`, is at
most the sum of the weights `w j` for `j ∈ s`, if the coordinate functionals of some basis of `W`
are the `e`-coordinates at `s`. -/
private theorem hodgeNumber_comap_subtype_le [Finite ι] {W : Submodule L N} {s : Set ι} [Fintype s]
    {e : Basis ι L N} {b : Basis s L W} (hb : ∀ (x : W) (j : s), b.repr x j = e.repr x j)
    (w : ι → ℤ) {Fil : ℤ → Submodule K (K ⊗[L] N)}
    (hFil : ∀ i, Fil i = Submodule.span K (e.baseChange K '' {j | i ≤ w j})) :
    hodgeNumber (fun i ↦ (Fil i).comap (W.subtype.baseChange K)) ≤ ∑ j : s, w j := by
  have := Fintype.ofFinite ι
  have hT : HasFiltrationType Fil w := funext hFil ▸ (e.baseChange K).hasFiltrationType_span w
  have hT' := (b.baseChange K).hasFiltrationType_span fun j : s ↦ w j
  have := Module.Finite.of_basis (e.baseChange K)
  have := Module.Finite.of_basis (b.baseChange K)
  have hcoord (j : s) :
      (b.baseChange K).coord j = (e.baseChange K).coord j ∘ₗ W.subtype.baseChange K := by
    ext x
    simp [hb]
  rw [← hT'.hodgeNumber_eq]
  refine hodgeNumber_mono (fun i i' h ↦ Submodule.comap_mono (hT.antitone h)) hT'.antitone
    (fun i x hx ↦ ?_) ?_ ?_
  · rw [Submodule.mem_comap, hFil, Basis.mem_span_image] at hx
    refine (Basis.mem_span_image _).2 fun j hj ↦ hx ?_
    rw [SetLike.mem_coe, Finsupp.mem_support_iff] at hj ⊢
    rwa [← Basis.coord_apply, ← LinearMap.comp_apply, ← hcoord]
  · obtain ⟨a, ha⟩ := (Set.finite_range w).bddBelow
    exact ⟨a, by rw [hT.eq_top fun j ↦ ha ⟨j, rfl⟩, Submodule.comap_top]⟩
  · obtain ⟨c, hc⟩ := (Set.finite_range w).bddAbove
    exact ⟨c + 1, hT'.eq_bot fun j ↦ Int.lt_add_one_of_le (hc ⟨j, rfl⟩)⟩

/-- **Weak admissibility from weights on an eigenbasis of an iterate.** Let `σ` preserve the
valuation `v`, and let `Φ ^ r (e j) = d j • e j` for a finite basis `e` and nonzero scalars `d j`,
with `r > 0`. Suppose that for each `m < M`, where `M > 0`, the step `i` of the filtration `Fil` is
spanned by the vectors `1 ⊗ Φ ^ m (e j)` with `i ≤ w m j`. If for every `j` the average of the
`w m j` over `m < M` is the additive valuation of `d j` divided by `r`, then `Fil` is weakly
admissible. -/
theorem isWeaklyAdmissible_of_forall_eq_span [FiniteDimensional L N] (hv : ∀ x, v (σ x) = v x)
    {e : Basis ι L N} {r : ℕ} (hr : 0 < r) {d : ι → L} (hd : ∀ j, d j ≠ 0)
    (he : ∀ j, Φ^[r] (e j) = d j • e j) {M : ℕ} (hM : 0 < M) {w : ℕ → ι → ℤ}
    (hw : ∀ j, (∑ m ∈ Finset.range M, w m j : ℚ) / M = (-WithZero.log (v (d j)) : ℤ) / r)
    {Fil : ℤ → Submodule K (K ⊗[L] N)}
    (hFil : ∀ m < M, ∀ i,
      Fil i = Submodule.span K ((fun j ↦ 1 ⊗ₜ[L] Φ^[m] (e j)) '' {j | i ≤ w m j})) :
    Φ.IsWeaklyAdmissible v Fil := by
  classical
  have := Module.Finite.finite_basis e
  have := Fintype.ofFinite ι
  have hM' : (0 : ℚ) < M := by positivity
  have hr' : (0 : ℚ) < r := by positivity
  have hbasis (m) (hm : m < M) (e' : Basis ι L N) (he' : ∀ j, e' j = Φ^[m] (e j)) (i : ℤ) :
      Fil i = Submodule.span K (e'.baseChange K '' {j | i ≤ w m j}) := by
    simp only [hFil m hm, Basis.baseChange_apply, he']
  -- Up to the factors `r` and `M`, the sum of the weights over `m < M` is that of the valuations.
  have hsum {κ : Type _} [Fintype κ] (f : κ → ι) :
      r * ∑ m ∈ Finset.range M, ∑ k, w m (f k) = M * ∑ k, -WithZero.log (v (d (f k))) := by
    rw [sum_comm, mul_sum, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    have := hw (f k)
    rw [div_eq_div_iff hM'.ne' hr'.ne'] at this
    exact_mod_cast (mul_comm _ _).trans (this.trans (mul_comm _ _))
  refine ⟨?_, fun W hW ↦ ?_⟩
  · -- For the whole space, the Hodge number is the sum of the weights in each basis `Φ ^ m e`.
    have hH : ∑ _ ∈ Finset.range M, hodgeNumber Fil = ∑ m ∈ Finset.range M, ∑ j, w m j :=
      sum_congr rfl fun m hm ↦ by
        obtain ⟨e', he'⟩ := exists_basis_iterate_apply_eq_of_iterate_eq_smul e hr.ne' hd he m
        have hT : HasFiltrationType Fil (w m) :=
          funext (hbasis m (Finset.mem_range.1 hm) e' he') ▸
            (e'.baseChange K).hasFiltrationType_span _
        have := Module.Finite.of_basis (e.baseChange K)
        exact hT.hodgeNumber_eq
    rw [sum_const, Finset.card_range, nsmul_eq_mul] at hH
    have h := hsum fun j ↦ j
    rw [← hH, ← mul_newtonNumber_eq_sum hv hd he, mul_left_comm] at h
    exact mul_left_cancel₀ (by positivity) (mul_left_cancel₀ (by positivity) h)
  · obtain ⟨s, b, hb, hbr⟩ := exists_basis_restrict_iterate_eq hW he
    have hle := sum_le_sum fun m (hm : m ∈ Finset.range M) ↦ by
      obtain ⟨e', b', he', hb'⟩ := exists_basis_iterate_apply_eq hW hr.ne' m e b hb d hd he hbr
      exact hodgeNumber_comap_subtype_le hb' (w m) (hbasis m (Finset.mem_range.1 hm) e' he')
    rw [sum_const, Finset.card_range, nsmul_eq_mul] at hle
    have h := mul_le_mul_of_nonneg_left hle (Int.natCast_nonneg r)
    rw [hsum fun j : s ↦ j, ← mul_newtonNumber_eq_sum hv (fun j : s ↦ hd j) hbr,
      mul_left_comm] at h
    exact le_of_mul_le_mul_left (le_of_mul_le_mul_left h (by positivity)) (by positivity)

end LinearMap
