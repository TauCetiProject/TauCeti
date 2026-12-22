/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Units
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Tactic.NormNum.Prime
import TauCeti.LinearAlgebra.Eigenspace.ConjugatePow
import TauCeti.LinearAlgebra.Eigenspace.Finite
import TauCeti.LinearAlgebra.End.FiniteOrder
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection.FinTwo
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ZMod.Translation
import TauCeti.RepresentationTheory.OfGL

/-!
# A uniform bound for the level of a low-rank congruence representation

Let `ρ` be a representation of `SL₂(ℤ/n)` on a finite-dimensional vector space over a field in
which `n` is invertible, and suppose that the translation `t = ρ !![1, 1; 0, 1]` has exact order
`n`. For a unit `u` modulo `n`, the translation is conjugate to its `u²`-th power
(`Matrix.SpecialLinearGroup.isConj_transvection_one_pow_val_sq`), so `λ ↦ λ^(u²)` sends eigenvalues
of `t` to eigenvalues of `t`. After extending scalars to an algebraic closure, if `p^e ∣ n` with `p`
prime and `e > 0`, some eigenvalue has order divisible by `p^e`
(`Module.End.exists_hasEigenvalue_pow_dvd_orderOf`), and distinct squares of units modulo `p^e` give
distinct eigenvalues. So the number of square units modulo `p^e` is at most the dimension. This part
holds for `SL_N(ℤ/n)` and a transvection with parameter `1` in place of the translation. For
dimension at most `12` it bounds the prime powers dividing `n`, and `n` divides
`2^6 · 3^3 · 5^2 · 7 · 11 · 13 · 17 · 19 · 23` (`TauCeti.ModularData.level_dvd`).

## Main results

* `TauCeti.ModularData.hasEigenvalue_pow_val_sq`: `μ ↦ μ ^ (u²)` sends eigenvalues of a transvection
  with parameter `1`, such as the translation, to eigenvalues of the same transvection.
* `TauCeti.ModularData.length_le_finrank_of_nodup_map_sq`: the square-unit bound.
* `TauCeti.ModularData.level_dvd`: the uniform level bound in dimension at most `12`.

## References

* S.-H. Ng, E. C. Rowell and X.-G. Wen, *Classification of modular data up to rank 12*,
  arXiv:2308.09670v2, II.4.
-/

public section

namespace TauCeti.ModularData

open Matrix Matrix.SpecialLinearGroup Module

variable {n : ℕ} {N : Type*} [Fintype N] [DecidableEq N] {i j : N}

/-- For every unit `u` modulo `n`, `μ ↦ μ ^ (u²)` sends eigenvalues of a transvection with parameter
`1` to eigenvalues of the same transvection in every representation of `SL_N(ℤ/n)`. This follows
because the transvection is conjugate to its `u²`-th power. For `SL₂(ℤ/n)` this
applies to the translation `!![1, 1; 0, 1]`. -/
theorem hasEigenvalue_pow_val_sq {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (F : SpecialLinearGroup N (ZMod n) →* End K V) (hij : i ≠ j) {μ : K}
    (hμ : (F (transvection hij 1)).HasEigenvalue μ) (u : (ZMod n)ˣ) :
    (F (transvection hij 1)).HasEigenvalue (μ ^ ((u ^ 2 : (ZMod n)ˣ) : ZMod n).val) := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  obtain ⟨D, hD⟩ := isConj_iff.1 (isConj_transvection_one_pow_val_sq hij u)
  have h : F (transvection hij 1) * F D⁻¹ =
      F D⁻¹ * F (transvection hij 1) ^ ((u ^ 2 : (ZMod n)ˣ) : ZMod n).val := by
    rw [← map_pow, ← map_mul, ← map_mul, ← hD]
    group
  have hinj : Function.Injective (F D⁻¹) := (Representation.apply_bijective F D⁻¹).injective
  simpa using End.hasEigenvalue_of_hasEigenvector
    (hv.hasEigenvector_pow_apply_of_mul_eq_mul_pow h hinj 1)

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The square-unit bound `length_le_finrank_of_nodup_map_sq` over an algebraically closed field. -/
private theorem length_le_finrank_of_nodup_map_sq_of_isAlgClosed
    [FiniteDimensional K V] [IsAlgClosed K]
    (F : SpecialLinearGroup N (ZMod n) →* End K V) (hij : i ≠ j)
    (hF : orderOf (F (transvection hij 1)) = n) (hnK : (n : K) ≠ 0) {p e : ℕ} (hp : p.Prime)
    (he : 0 < e) (hpe : p ^ e ∣ n) {xs : List ℕ} (hxs : ∀ x ∈ xs, x.Coprime p)
    (hsq : (xs.map fun x : ℕ ↦ (x : ZMod (p ^ e)) ^ 2).Nodup) :
    xs.length ≤ finrank K V := by
  classical
  have : NeZero n := ⟨fun h ↦ hnK (by rw [h, Nat.cast_zero])⟩
  obtain ⟨μ, hμ, hdvd⟩ :=
    End.exists_hasEigenvalue_pow_dvd_orderOf (by rwa [hF]) hp he (by rwa [hF])
  have hFn := pow_orderOf_eq_one (F (transvection hij 1))
  rw [hF] at hFn
  have hμn : μ ^ n = 1 := End.pow_eq_one_of_hasEigenvalue hFn hμ
  -- Lift each `x` to a unit `u x` modulo `n`.
  have hlift (x : ℕ) (hx : x.Coprime p) : ∃ u : (ZMod n)ˣ,
      ZMod.castHom hpe (ZMod (p ^ e)) u = x :=
    (ZMod.unitsMap_surjective hpe (ZMod.unitOfCoprime x (hx.pow_right e))).imp fun u hu ↦ by
      simpa [ZMod.unitsMap] using congrArg Units.val hu
  choose! u hu using hlift
  -- Modulo `p ^ e`, the exponent `(u x)²` reduces to `x²`.
  have hred (x : ℕ) (hx : x.Coprime p) :
      ((((u x ^ 2 : (ZMod n)ˣ) : ZMod n).val : ℕ) : ZMod (p ^ e)) = (x : ZMod (p ^ e)) ^ 2 := by
    rw [ZMod.natCast_val, ← ZMod.castHom_apply (h := hpe), Units.val_pow_eq_pow_val, map_pow,
      hu x hx]
  have hinj := (List.nodup_map_iff_inj_on hsq.of_map).1 hsq
  -- The eigenvalues `μ ^ (u x)²` are distinct, since `p ^ e` divides the order of `μ`.
  set S := (xs.map fun x ↦ μ ^ ((u x ^ 2 : (ZMod n)ˣ) : ZMod n).val).toFinset
  have hnodup : (xs.map fun x ↦ μ ^ ((u x ^ 2 : (ZMod n)ˣ) : ZMod n).val).Nodup := by
    refine (List.nodup_map_iff_inj_on hsq.of_map).2 fun x hx y hy hxy ↦ hinj x hx y hy ?_
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).2 (((isOfFinOrder_iff_pow_eq_one.2
      ⟨n, Nat.pos_of_ne_zero (NeZero.ne n), hμn⟩).pow_eq_pow_iff_modEq.1 hxy).of_dvd hdvd)
    rwa [hred x (hxs x hx), hred y (hxs y hy)] at h
  -- They lie in the spectrum of the transvection, which has at most `finrank K V` elements.
  have hS : (S : Set K) ⊆ spectrum K (F (transvection hij 1)) := fun ν hν ↦ by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (Finset.mem_coe.1 hν))
    exact End.hasEigenvalue_iff_mem_spectrum.1 (hasEigenvalue_pow_val_sq F hij hμ (u x))
  calc xs.length = (S : Set K).ncard := by
        rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup, List.length_map]
    _ ≤ (spectrum K (F (transvection hij 1))).ncard :=
        Set.ncard_le_ncard hS (End.finite_spectrum _)
    _ ≤ finrank K V := End.ncard_spectrum_le_finrank _

open scoped TensorProduct in
/-- **The square-unit bound.** Let `F` be a representation of `SL_N(ℤ/n)` on a
finite-dimensional vector space over a field in which `n` is invertible, such that a transvection
with parameter `1` (for `SL₂(ℤ/n)`, the translation `!![1, 1; 0, 1]`) has exact order `n`. If
`p ^ e ∣ n` for a prime `p` and `e > 0`, then a list of natural numbers prime to `p` whose squares
are distinct modulo `p ^ e` has length at most the dimension. -/
theorem length_le_finrank_of_nodup_map_sq [FiniteDimensional K V]
    (F : SpecialLinearGroup N (ZMod n) →* End K V) (hij : i ≠ j)
    (hF : orderOf (F (transvection hij 1)) = n) (hnK : (n : K) ≠ 0) {p e : ℕ} (hp : p.Prime)
    (he : 0 < e) (hpe : p ^ e ∣ n) {xs : List ℕ} (hxs : ∀ x ∈ xs, x.Coprime p)
    (hsq : (xs.map fun x : ℕ ↦ (x : ZMod (p ^ e)) ^ 2).Nodup) :
    xs.length ≤ finrank K V := by
  -- Extend scalars to an algebraic closure, which changes neither the order nor the dimension.
  let φ : End K V →* End (AlgebraicClosure K) (AlgebraicClosure K ⊗[K] V) :=
    (End.baseChangeHom K (AlgebraicClosure K) V).toRingHom.toMonoidHom
  have hφ : Function.Injective φ := LinearMap.baseChangeHom_injective ..
  have h := length_le_finrank_of_nodup_map_sq_of_isAlgClosed (φ.comp F) hij
    (by rw [MonoidHom.comp_apply, orderOf_injective φ hφ, hF])
    (by simpa using (map_ne_zero (algebraMap K (AlgebraicClosure K))).2 hnK) hp he hpe hxs hsq
  rwa [finrank_baseChange] at h

/-- The prime powers excluded by the square-unit bound in dimension at most `12`: if `p ^ k` does
not divide `2^6 · 3^3 · 5^2 · 7 · 11 · 13 · 17 · 19 · 23`, then for some `0 < j ≤ k` there are
thirteen numbers prime to `p` with distinct squares modulo `p ^ j`. -/
private theorem exists_nodup_sq_of_not_dvd {p k : ℕ} (hp : p.Prime)
    (hk : ¬p ^ k ∣ 2 ^ 6 * 3 ^ 3 * 5 ^ 2 * 7 * 11 * 13 * 17 * 19 * 23) :
    ∃ j, 0 < j ∧ j ≤ k ∧ ∃ xs : List ℕ, 12 < xs.length ∧ (∀ x ∈ xs, x.Coprime p) ∧
      (xs.map fun x : ℕ ↦ (x : ZMod (p ^ j)) ^ 2).Nodup := by
  have hk' (e : ℕ) (he : p ^ e ∣ 2 ^ 6 * 3 ^ 3 * 5 ^ 2 * 7 * 11 * 13 * 17 * 19 * 23) : e < k :=
    lt_of_not_ge fun hle ↦ hk ((pow_dvd_pow p hle).trans he)
  by_cases hp23 : p ≤ 23
  · interval_cases p <;> norm_num at hp
    · exact ⟨7, by norm_num, hk' 6 (by norm_num), [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25],
        by decide, by decide, by decide⟩
    · exact ⟨4, by norm_num, hk' 3 (by norm_num), [1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19],
        by decide, by decide, by decide⟩
    · exact ⟨3, by norm_num, hk' 2 (by norm_num), [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16],
        by decide, by decide, by decide⟩
    · exact ⟨2, by norm_num, hk' 1 (by norm_num), [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15],
        by decide, by decide, by decide⟩
    · exact ⟨2, by norm_num, hk' 1 (by norm_num), [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14],
        by decide, by decide, by decide⟩
    · exact ⟨2, by norm_num, hk' 1 (by norm_num), [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14],
        by decide, by decide, by decide⟩
    all_goals exact ⟨2, by norm_num, hk' 1 (by norm_num), List.range' 1 13, by decide, by decide,
      by decide⟩
  -- For a prime `p > 26`, the squares of `1, …, 13` are distinct modulo `p`.
  have hp26 : 26 < p := by
    by_contra h
    interval_cases p <;> norm_num at hp
  have := Fact.mk hp
  refine ⟨1, one_pos, hk' 0 (by norm_num), List.range' 1 13, by simp, fun x hx ↦ ?_, ?_⟩
  · rw [List.mem_range'_1] at hx
    exact (Nat.coprime_of_lt_prime (by omega) (by omega) hp).symm
  refine (List.nodup_map_iff_inj_on List.nodup_range').2 fun x hx y hy hxy ↦ ?_
  rw [List.mem_range'_1] at hx hy
  rw [pow_one] at hxy
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hxy with h | h
  · -- Both `x` and `y` are smaller than `p`.
    have hx' : x < p := by omega
    have hy' : y < p := by omega
    simpa [Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy'] using congrArg ZMod.val h
  · -- Otherwise `p ∣ x + y`, but `0 < x + y < p`.
    have hxy' : p ∣ x + y :=
      (ZMod.natCast_eq_zero_iff _ _).1 (by rw [Nat.cast_add, h, neg_add_cancel])
    exact absurd (Nat.le_of_dvd (by omega) hxy') (by omega)

/-- **A uniform bound for the level** (Ng–Rowell–Wen, Section II.4). Let `ρ` be a representation
of `SL₂(ℤ/n)` of dimension at most `12` over a field in which `n` is invertible (for instance any
field of characteristic zero, with `n ≠ 0`), in which the translation `!![1, 1; 0, 1]` has exact
order `n`. Then `n` divides `2^6 · 3^3 · 5^2 · 7 · 11 · 13 · 17 · 19 · 23`. -/
theorem level_dvd {K ι : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] (n : ℕ) (hnK : (n : K) ≠ 0) (hr : Fintype.card ι ≤ 12)
    (ρ : SpecialLinearGroup (Fin 2) (ZMod n) →* GL ι K)
    (hn : orderOf (ρ ⟨!![1, 1; 0, 1], by simp [det_fin_two]⟩) = n) :
    n ∣ 2 ^ 6 * 3 ^ 3 * 5 ^ 2 * 7 * 11 * 13 * 17 * 19 * 23 := by
  -- The associated representation on `ι → K` sends the translation to an element of order `n`.
  have hT : transvection (zero_ne_one' (Fin 2)) (1 : ZMod n) =
      ⟨!![1, 1; 0, 1], by simp [det_fin_two]⟩ := Subtype.ext (coe_transvection_zero_one _ 1)
  have hF : orderOf (Representation.ofGL ρ (transvection (zero_ne_one' (Fin 2)) 1)) = n := by
    rw [← Representation.coeHom_comp_toLin_eq_ofGL, hT]
    exact (orderOf_units (y := GeneralLinearGroup.toLin (ρ _))).trans
      ((MulEquiv.orderOf_eq _ _).trans hn)
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hpk
  by_contra hC
  obtain ⟨j, hj, hjk, xs, hlen, hxs, hsq⟩ := exists_nodup_sq_of_not_dvd hp hC
  have := length_le_finrank_of_nodup_map_sq (Representation.ofGL ρ) _ hF hnK hp hj
    ((pow_dvd_pow p hjk).trans hpk) hxs hsq
  rw [Module.finrank_fintype_fun_eq_card] at this
  omega

end TauCeti.ModularData
