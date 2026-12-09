/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Content factorization and valuation avoidance for univariate polynomials over a DVR

Let `O` be a discrete valuation ring with uniformizer `ϖ` and residue field
`IsLocalRing.ResidueField O`. Every nonzero `P ∈ O[X]` factors as `C (ϖ ^ c) * Q` where `Q` has
unit content, that is, some coefficient of `Q` is a unit
(`Polynomial.exists_eq_C_pow_mul_isUnit_coeff`), mirroring the multivariate factorization
`IsDiscreteValuationRing.exists_eq_C_pow_mul_isUnit_coeff` in
`TauCeti.RingTheory.DiscreteValuationRing.MvPolynomial`.

Reducing `Q` modulo the maximal ideal gives a nonzero polynomial over the residue field of degree
at most `P.natDegree`, so at most `P.natDegree` residue classes fail
`addVal O (P.eval a) ≤ addVal O (P.coeff k)` (`Polynomial.exists_finset_addVal_eval_le`).
-/

public section

open IsDiscreteValuationRing IsLocalRing
open scoped Polynomial

namespace Polynomial

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

/-- **Content of a univariate polynomial over a discrete valuation ring.** A nonzero `P ∈ O[X]`
factors as `C (ϖ ^ c) * Q` with some coefficient of `Q` a unit, where `c` is the least valuation of
a coefficient of `P`. -/
theorem exists_eq_C_pow_mul_isUnit_coeff {ϖ : O} (hϖ : Irreducible ϖ) {P : O[X]} (hP : P ≠ 0) :
    ∃ (c : ℕ) (Q : O[X]), P = C (ϖ ^ c) * Q ∧ ∃ i, IsUnit (Q.coeff i) := by
  have hsupp : P.support.Nonempty := support_nonempty.2 hP
  obtain ⟨i₀, hi₀, hmin⟩ := P.support.exists_min_image (fun i ↦ addVal O (P.coeff i)) hsupp
  have hne : P.coeff i₀ ≠ 0 := mem_support_iff.1 hi₀
  obtain ⟨c, u, hc⟩ := eq_unit_mul_pow_irreducible hne hϖ
  have hdvd : ∀ i, ϖ ^ c ∣ P.coeff i := fun i ↦ by
    by_cases hi : i ∈ P.support
    · refine addVal_le_iff_dvd.1 (le_of_eq_of_le ?_ (hmin i hi))
      rw [hc, AddValuation.map_mul, (addVal_eq_zero_iff).2 u.isUnit, zero_add]
    · rw [notMem_support_iff.1 hi]
      exact dvd_zero _
  obtain ⟨Q, rfl⟩ := (C_dvd_iff_dvd_coeff _ _).2 hdvd
  refine ⟨c, Q, rfl, i₀, ?_⟩
  rw [coeff_C_mul, mul_comm (u : O)] at hc
  rw [mul_left_cancel₀ (pow_ne_zero c hϖ.ne_zero) hc]
  exact u.isUnit

/-- **Polynomial valuation avoidance over a discrete valuation ring.** For any polynomial
`P ∈ O[X]` and any coefficient index `k`, at most `P.natDegree` residue classes `residue O a` in
`IsLocalRing.ResidueField O` fail `addVal O (P.eval a) ≤ addVal O (P.coeff k)`. -/
theorem exists_finset_addVal_eval_le (P : O[X]) (k : ℕ) :
    ∃ B : Finset (ResidueField O), B.card ≤ P.natDegree ∧
      ∀ a : O, residue O a ∉ B → addVal O (P.eval a) ≤ addVal O (P.coeff k) := by
  classical
  by_cases hP : P = 0
  · exact ⟨∅, by simp [hP]⟩
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨m, Q, hPQ, j, hj_unit⟩ := Polynomial.exists_eq_C_pow_mul_isUnit_coeff hϖ hP
  have hdeg : Q.natDegree ≤ P.natDegree := by
    rw [hPQ]
    exact (Polynomial.natDegree_C_mul (pow_ne_zero m hϖ.ne_zero)).ge
  let Qbar : Polynomial (ResidueField O) := Q.map (residue O)
  have hQbar_ne : Qbar ≠ 0 := by
    intro h0
    have hcoeff : Qbar.coeff j = 0 := by simp [h0]
    rw [Polynomial.coeff_map] at hcoeff
    exact ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hj_unit) hcoeff
  refine ⟨Qbar.roots.toFinset, ?_, fun a ha ↦ ?_⟩
  · calc Qbar.roots.toFinset.card
        ≤ Qbar.roots.card := Multiset.toFinset_card_le _
      _ ≤ Qbar.natDegree := Polynomial.card_roots' Qbar
      _ ≤ Q.natDegree := Polynomial.natDegree_map_le
      _ ≤ P.natDegree := hdeg
  · have hne : Qbar.eval (residue O a) ≠ 0 := by
      intro hev
      exact ha (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQbar_ne).mpr hev))
    have hres : residue O (Q.eval a) ≠ 0 := by rwa [← Polynomial.eval_map_apply]
    have hunit : IsUnit (Q.eval a) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hres
    calc addVal O (P.eval a)
        = addVal O (ϖ ^ m * Q.eval a) := by rw [hPQ, Polynomial.eval_mul, Polynomial.eval_C]
      _ = m := by simp [addVal_uniformizer hϖ, addVal_eq_zero_iff.mpr hunit]
      _ ≤ addVal O (P.coeff k) := by
        rw [hPQ, Polynomial.coeff_C_mul, AddValuation.map_mul, AddValuation.map_pow,
          addVal_uniformizer hϖ]
        simp

end Polynomial
