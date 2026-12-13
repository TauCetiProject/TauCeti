/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Units
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.Tactic.NormNum.Prime
import TauCeti.LinearAlgebra.End.FiniteOrder

/-!
# A uniform bound for the level of a low-rank congruence representation

Let `ρ` be a representation of `SL₂(ℤ/n)` on a finite-dimensional vector space over an
algebraically closed field of characteristic zero, and suppose that the translation
`t = ρ !![1, 1; 0, 1]` has exact order `n`. For a unit `u` modulo `n`, the diagonal matrix
`diag(u⁻¹, u)` conjugates `t` to `t^(u²)`, so the eigenvalues of `t` are permuted by
`λ ↦ λ^(u²)`. If `p^j ∣ n`, some eigenvalue has order divisible by `p^j`, and distinct squares
of units modulo `p^j` give distinct eigenvalues. So the number of square units modulo `p^j` is
at most the dimension. For dimension at most `12` this bounds the prime powers dividing `n`, and
`n` divides `2^6 · 3^3 · 5^2 · 7 · 11 · 13 · 17 · 19 · 23` (`TauCeti.ModularData.level_dvd`).

## Main results

* `Module.End.pow_eq_one_of_forall_hasEigenvalue`,
  `Module.End.exists_hasEigenvalue_pow_dvd_orderOf`: the eigenvalues of an endomorphism of finite
  order over an algebraically closed field of characteristic zero determine its order.
* `TauCeti.ModularData.length_le_finrank`: the square-unit bound.
* `TauCeti.ModularData.level_dvd`: the uniform level bound in dimension at most `12`.

## References

* S.-H. Ng, E. C. Rowell and X.-G. Wen, *Classification of modular data up to rank 12*,
  arXiv:2308.09670v2, II.4.
-/

public section

open Polynomial

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [IsAlgClosed K]

/-- **The order is read off from the eigenvalues.** If `f ^ n = 1` with `n` invertible in an
algebraically closed field `K`, and every eigenvalue of `f` is an `m`-th root of unity, then
`f ^ m = 1`. -/
theorem pow_eq_one_of_forall_hasEigenvalue {f : End K V} {n m : ℕ} (hn : (n : K) ≠ 0)
    (hf : f ^ n = 1) (h : ∀ μ, f.HasEigenvalue μ → μ ^ m = 1) : f ^ m = 1 := by
  rcases eq_or_ne m 0 with rfl | hm
  · exact pow_zero f
  have hdvd : minpoly K f ∣ X ^ n - 1 := minpoly.dvd K f (by simp [hf])
  have hm' : (X ^ m - 1 : K[X]) ≠ 0 := X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hm) 1
  -- The minimal polynomial is separable, hence the product of `X - μ` over its distinct roots.
  have hmin : minpoly K f ∣ X ^ m - 1 := by
    rw [IsAlgClosed.dvd_iff_roots_le_roots (minpoly.ne_zero (Algebra.IsIntegral.isIntegral f))
      hm', Multiset.le_iff_subset (nodup_roots ((X_pow_sub_one_separable_iff.2 hn).of_dvd hdvd))]
    intro μ hμ
    rw [mem_roots hm', IsRoot, eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero]
    exact h μ (hasEigenvalue_iff_isRoot.2 (isRoot_of_mem_roots hμ))
  obtain ⟨q, hq⟩ := hmin
  have h0 : aeval f (X ^ m - 1 : K[X]) = 0 := by rw [hq, map_mul, minpoly.aeval, zero_mul]
  simpa [sub_eq_zero] using h0

/-- If an endomorphism `f` has finite order invertible in an algebraically closed field `K` and
`p ^ j` divides that order, for a prime `p` and `j > 0`, then the order of some eigenvalue of `f`
is divisible by `p ^ j`. -/
theorem exists_hasEigenvalue_pow_dvd_orderOf {f : End K V} (hn : (orderOf f : K) ≠ 0) {p j : ℕ}
    (hp : p.Prime) (hj : 0 < j) (hpj : p ^ j ∣ orderOf f) :
    ∃ μ, f.HasEigenvalue μ ∧ p ^ j ∣ orderOf μ := by
  by_contra! H
  set n := orderOf f
  have hn0 : n ≠ 0 := fun h ↦ hn (by rw [h, Nat.cast_zero])
  have hnp : 0 < n / p :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) ((dvd_pow_self p hj.ne').trans hpj))
      hp.pos
  -- Every eigenvalue is an `n / p`-th root of unity, so `f ^ (n / p) = 1`.
  have h := pow_eq_one_of_forall_hasEigenvalue (m := n / p) hn (pow_orderOf_eq_one f) fun μ hμ ↦ by
    obtain ⟨c, hc⟩ :=
      orderOf_dvd_of_pow_eq_one (pow_eq_one_of_hasEigenvalue (pow_orderOf_eq_one f) hμ)
    have hc' : n = orderOf μ * c := hc
    obtain ⟨d, rfl⟩ : p ∣ c := by
      by_contra hpc
      exact H μ hμ ((Nat.Coprime.pow_left j ((Nat.Prime.coprime_iff_not_dvd hp).2
        hpc)).dvd_of_dvd_mul_right (hc' ▸ hpj))
    rw [hc', ← mul_assoc, mul_comm _ p, mul_assoc, Nat.mul_div_cancel_left _ hp.pos, pow_mul,
      pow_orderOf_eq_one, one_pow]
  exact (Nat.div_lt_self (Nat.pos_of_ne_zero hn0) hp.one_lt).not_ge
    (Nat.le_of_dvd hnp (orderOf_dvd_of_pow_eq_one h))

end Module.End

namespace TauCeti.ModularData

open Matrix Module

variable {n : ℕ}

/-- The standard translation `!![1, 1; 0, 1]` of `SL₂(ℤ/n)`. -/
def translation (n : ℕ) : SpecialLinearGroup (Fin 2) (ZMod n) :=
  ⟨!![1, 1; 0, 1], by simp [det_fin_two]⟩

/-- Unfolding `translation`. -/
theorem translation_def (n : ℕ) :
    translation n = ⟨!![1, 1; 0, 1], by simp [det_fin_two]⟩ := (rfl)

/-- The powers of the translation: `!![1, 1; 0, 1] ^ m = !![1, m; 0, 1]`. -/
theorem coe_translation_pow (m : ℕ) :
    ((translation n ^ m : SpecialLinearGroup (Fin 2) (ZMod n)) : Matrix (Fin 2) (Fin 2) (ZMod n)) =
      !![1, (m : ZMod n); 0, 1] := by
  rw [SpecialLinearGroup.coe_pow]
  induction m with
  | zero => simp [Matrix.one_fin_two]
  | succ m ih =>
    rw [pow_succ, ih, translation_def]
    simp [add_comm]

/-- The diagonal matrix `diag(u⁻¹, u)` intertwines the translation and its `u²`-th power. -/
private theorem mul_translation_pow [NeZero n] (u : (ZMod n)ˣ)
    {D : SpecialLinearGroup (Fin 2) (ZMod n)} (hD : (D : Matrix (Fin 2) (Fin 2) (ZMod n)) =
      !![((u⁻¹ : (ZMod n)ˣ) : ZMod n), 0; 0, u]) :
    D * translation n ^ ((u ^ 2 : (ZMod n)ˣ) : ZMod n).val = translation n * D := by
  ext i j
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, coe_translation_pow,
    ZMod.natCast_zmod_val, hD, translation_def]
  fin_cases i <;> fin_cases j <;> simp [sq, ← mul_assoc]

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The eigenvalues of the translation are permuted by `μ ↦ μ ^ (u²)` for every unit `u`. -/
theorem hasEigenvalue_pow_val_sq [NeZero n]
    (F : SpecialLinearGroup (Fin 2) (ZMod n) →* End K V) {μ : K}
    (hμ : (F (translation n)).HasEigenvalue μ) (u : (ZMod n)ˣ) :
    (F (translation n)).HasEigenvalue (μ ^ ((u ^ 2 : (ZMod n)ˣ) : ZMod n).val) := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  set D : SpecialLinearGroup (Fin 2) (ZMod n) :=
    ⟨!![((u⁻¹ : (ZMod n)ˣ) : ZMod n), 0; 0, u], by simp [det_fin_two]⟩
  refine End.hasEigenvalue_of_hasEigenvector (x := F D v) ⟨End.mem_eigenspace_iff.2 ?_, ?_⟩
  · rw [← mul_apply_eq_comp, ← map_mul, ← mul_translation_pow u (D := D) rfl, map_mul, map_pow,
      mul_apply_eq_comp, hv.pow_apply, map_smul]
  · intro h
    have : F D⁻¹ (F D v) = v := by
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
    exact hv.2 (by rw [← this, h, map_zero])

/-- **The square-unit bound.** Let `F` be a representation of `SL₂(ℤ/n)` on a
finite-dimensional vector space over an algebraically closed field of characteristic zero in
which the translation has exact order `n`. If `p ^ j ∣ n` for a prime `p` and `j > 0`, then a list
of natural numbers prime to `p` whose squares are distinct modulo `p ^ j` has length at most the
dimension. -/
theorem length_le_finrank [NeZero n] [FiniteDimensional K V] [IsAlgClosed K] [CharZero K]
    (F : SpecialLinearGroup (Fin 2) (ZMod n) →* End K V) (hF : orderOf (F (translation n)) = n)
    {p j : ℕ} (hp : p.Prime) (hj : 0 < j) (hpj : p ^ j ∣ n) {xs : List ℕ}
    (hxs : ∀ x ∈ xs, x.Coprime p) (hsq : (xs.map fun x : ℕ ↦ (x : ZMod (p ^ j)) ^ 2).Nodup) :
    xs.length ≤ finrank K V := by
  classical
  obtain ⟨μ, hμ, hdvd⟩ := End.exists_hasEigenvalue_pow_dvd_orderOf
    (by rw [hF]; exact Nat.cast_ne_zero.2 (NeZero.ne n)) hp hj (by rw [hF]; exact hpj)
  have hFn := pow_orderOf_eq_one (F (translation n))
  rw [hF] at hFn
  have hμn : μ ^ n = 1 := End.pow_eq_one_of_hasEigenvalue hFn hμ
  -- Lift each `x` to a unit `u x` modulo `n`.
  have hlift (x : ℕ) (hx : x.Coprime p) : ∃ u : (ZMod n)ˣ,
      ZMod.castHom hpj (ZMod (p ^ j)) u = x :=
    (ZMod.unitsMap_surjective hpj (ZMod.unitOfCoprime x (hx.pow_right j))).imp fun u hu ↦ by
      simpa [ZMod.unitsMap] using congrArg Units.val hu
  choose! u hu using hlift
  have hinj := (List.nodup_map_iff_inj_on hsq.of_map).1 hsq
  -- The eigenvalues `μ ^ (u x)²` are distinct, since `p ^ j` divides the order of `μ`.
  have hnodup : (xs.map fun x ↦ μ ^ ((u x ^ 2 : (ZMod n)ˣ) : ZMod n).val).Nodup := by
    refine (List.nodup_map_iff_inj_on hsq.of_map).2 fun x hx y hy hxy ↦ hinj x hx y hy ?_
    have h := ((isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero (NeZero.ne n), hμn⟩
      ).pow_eq_pow_iff_modEq.1 hxy).of_dvd hdvd
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_val, ZMod.natCast_val,
      ← ZMod.castHom_apply (h := hpj), ← ZMod.castHom_apply (h := hpj), Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val, map_pow, map_pow, hu x (hxs x hx), hu y (hxs y hy)] at h
    exact h
  calc xs.length = (xs.map fun x ↦ μ ^ ((u x ^ 2 : (ZMod n)ˣ) : ZMod n).val).toFinset.card := by
        rw [List.toFinset_card_of_nodup hnodup, List.length_map]
    _ ≤ (minpoly K (F (translation n))).roots.toFinset.card := by
        refine Finset.card_le_card fun ν hν ↦ ?_
        obtain ⟨x, -, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hν)
        rw [Multiset.mem_toFinset, mem_roots (minpoly.ne_zero (Algebra.IsIntegral.isIntegral _))]
        exact End.hasEigenvalue_iff_isRoot.1 (hasEigenvalue_pow_val_sq F hμ (u x))
    _ ≤ finrank K V := (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
        ((natDegree_le_of_dvd (LinearMap.minpoly_dvd_charpoly _)
          (LinearMap.charpoly_monic _).ne_zero).trans (LinearMap.charpoly_natDegree _).le))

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
  rw [pow_one, sq_eq_sq_iff_eq_or_eq_neg, eq_neg_iff_add_eq_zero, ← Nat.cast_add,
    ZMod.natCast_eq_natCast_iff', ZMod.natCast_eq_zero_iff, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at hxy
  exact hxy.resolve_right fun h ↦ by have := Nat.le_of_dvd (by omega) h; omega

/-- **A uniform bound for the level** (Ng–Rowell–Wen, Section II.4). Let `ρ` be a representation
of `SL₂(ℤ/n)` of dimension at most `12` over an algebraically closed field of characteristic
zero, in which the translation `!![1, 1; 0, 1]` has exact order `n`. Then `n` divides
`2^6 · 3^3 · 5^2 · 7 · 11 · 13 · 17 · 19 · 23`. -/
theorem level_dvd {K ι : Type*} [Field K] [IsAlgClosed K] [CharZero K] [Fintype ι]
    [DecidableEq ι] (n : ℕ) [NeZero n] (hr : Fintype.card ι ≤ 12)
    (ρ : SpecialLinearGroup (Fin 2) (ZMod n) →* GL ι K)
    (hn : orderOf (ρ ⟨!![1, 1; 0, 1], by simp [det_fin_two]⟩) = n) :
    n ∣ 2 ^ 6 * 3 ^ 3 * 5 ^ 2 * 7 * 11 * 13 * 17 * 19 * 23 := by
  -- Pass to endomorphisms of `ι → K`, along an injective homomorphism.
  set φ : GL ι K →* End K (ι → K) :=
    (Matrix.toLinAlgEquiv' : Matrix ι ι K ≃ₐ[K] End K (ι → K)).toMulEquiv.toMonoidHom.comp
      (Units.coeHom (Matrix ι ι K))
  have hφ : Function.Injective φ := Matrix.toLinAlgEquiv'.injective.comp Units.val_injective
  have hF : orderOf ((φ.comp ρ) (translation n)) = n := by
    rw [MonoidHom.comp_apply, orderOf_injective φ hφ]
    exact hn
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hpk
  by_contra hC
  obtain ⟨j, hj, hjk, xs, hlen, hxs, hsq⟩ := exists_nodup_sq_of_not_dvd hp hC
  have := length_le_finrank (φ.comp ρ) hF hp hj ((pow_dvd_pow p hjk).trans hpk) hxs hsq
  rw [Module.finrank_fintype_fun_eq_card] at this
  omega

end TauCeti.ModularData
