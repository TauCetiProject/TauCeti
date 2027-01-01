/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FixedPoints

/-!
# Boundary fixed points of nonparabolic Möbius transformations

A nonidentity, nonparabolic element of `PSL(2, ℂ)` has exactly two fixed points on the Riemann
sphere `OnePoint ℂ`: the fixed-point polynomial has nonzero discriminant `trace² - 4`, so it has
two distinct roots (or, when the fixed point `∞` occurs, a nonzero linear term gives a second
finite fixed point). This is the nonparabolic half of the boundary fixed-point count, complementing
the parabolic case.

## Main results

* `Matrix.ProjectiveSpecialLinearGroup.exists_ne_smul_eq_self_of_not_isParabolic`: a nonidentity,
  nonparabolic matrix of `SL(2, ℂ)` has two distinct boundary fixed points.
* `OnePoint.ncard_fixedBy_psl_le_two`: a nonidentity element of `PSL(2, ℂ)` has at most two fixed
  points on `OnePoint ℂ`.
* `OnePoint.ncard_fixedBy_eq_two_of_ne_one_of_not_isParabolic`: a nonidentity, nonparabolic
  element of `PSL(2, ℂ)` has exactly two fixed points.
-/

public section

noncomputable section

open Matrix OnePoint Polynomial
open scoped MatrixGroups

namespace Matrix.ProjectiveSpecialLinearGroup

/-- Every complex number has a square root. -/
private lemma exists_sq_eq_complex (d : ℂ) : ∃ s : ℂ, s * s = d := by
  have hdeg : ((Polynomial.X : ℂ[X]) ^ 2 - Polynomial.C d).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C (by norm_num : (0 : ℕ) < 2)]
    norm_num
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_root
    ((Polynomial.X : ℂ[X]) ^ 2 - Polynomial.C d) hdeg
  refine ⟨s, ?_⟩
  have h := hs.eq_zero
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
    sq] at h
  exact sub_eq_zero.mp h

/-- A nonidentity, nonparabolic matrix of `SL(2, ℂ)` has two distinct fixed points on the
Riemann sphere. -/
theorem exists_ne_smul_eq_self_of_not_isParabolic {A : SL(2, ℂ)}
    (hne : (A : PSL(2, ℂ)) ≠ 1) (hpar : ¬ IsParabolic (A : PSL(2, ℂ))) :
    ∃ ξ η : OnePoint ℂ, ξ ≠ η ∧ (A : PSL(2, ℂ)) • ξ = ξ ∧ (A : PSL(2, ℂ)) • η = η := by
  have htrace_ne : (A : Matrix (Fin 2) (Fin 2) ℂ).trace ^ 2 ≠ 4 := by
    intro hsq
    rcases eq_one_or_isParabolic_of_trace_sq_eq_four hsq with h1 | hp
    · exact hne h1
    · exact hpar hp
  have hdet := A.det_coe
  rw [Matrix.det_fin_two] at hdet
  have hdisc_eq : discrim (A 1 0) (A 1 1 - A 0 0) (-A 0 1) =
      (A : Matrix (Fin 2) (Fin 2) ℂ).trace ^ 2 - 4 := by
    rw [discrim, Matrix.trace_fin_two]
    linear_combination -4 * hdet
  have hdisc : discrim (A 1 0) (A 1 1 - A 0 0) (-A 0 1) ≠ 0 := by
    rw [hdisc_eq]
    intro h
    exact htrace_ne (by linear_combination h)
  have hfix (x : ℂ) (hx : A 1 0 * (x * x) + (A 1 1 - A 0 0) * x + -A 0 1 = 0) :
      (A : PSL(2, ℂ)) • (x : OnePoint ℂ) = (x : OnePoint ℂ) := by
    rw [OnePoint.pslMk_smul, ← Matrix.GeneralLinearGroup.fixpointPolynomial_aeval_eq_zero_iff]
    simpa [Matrix.GeneralLinearGroup.fixpointPolynomial, sq, sub_eq_add_neg] using hx
  by_cases hc : A 1 0 = 0
  · have hda : A 1 1 - A 0 0 ≠ 0 := by
      intro hda
      apply hdisc
      rw [discrim, hc, hda]
      ring
    refine ⟨((A 0 1 / (A 1 1 - A 0 0) : ℂ) : OnePoint ℂ), ∞, OnePoint.coe_ne_infty _, ?_,
      (mk_smul_infty_eq_infty_iff A).2 hc⟩
    refine hfix _ ?_
    rw [hc]
    field_simp
    ring
  · obtain ⟨s, hs⟩ := exists_sq_eq_complex (discrim (A 1 0) (A 1 1 - A 0 0) (-A 0 1))
    have hs0 : s ≠ 0 := by
      intro h0
      apply hdisc
      rw [← hs, h0]
      ring
    have hroot := quadratic_eq_zero_iff hc hs.symm
    refine ⟨((-(A 1 1 - A 0 0) + s) / (2 * A 1 0) : ℂ), ((-(A 1 1 - A 0 0) - s) /
      (2 * A 1 0) : ℂ), ?_, hfix _ ((hroot _).2 (Or.inl rfl)),
      hfix _ ((hroot _).2 (Or.inr rfl))⟩
    rw [Ne, OnePoint.coe_eq_coe, div_left_inj₀ (mul_ne_zero two_ne_zero hc)]
    intro h'
    have h2 : (2 : ℂ) * s = 0 := by linear_combination h'
    exact hs0 ((mul_eq_zero.mp h2).resolve_left (by norm_num))

end Matrix.ProjectiveSpecialLinearGroup

namespace OnePoint

open Matrix
open scoped MatrixGroups

/-- An element of `SL(2, ℂ)` that is central as an invertible matrix maps to the identity of
`PSL(2, ℂ)`. -/
private lemma pslMk_eq_one_of_mem_center_GL {A : SL(2, ℂ)}
    (h : (A : GL (Fin 2) ℂ) ∈ Subgroup.center (GL (Fin 2) ℂ)) : (A : PSL(2, ℂ)) = 1 := by
  rw [Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar] at h
  obtain ⟨r, hr⟩ := h
  have hval : A.val = Matrix.diagonal (fun _ : Fin 2 => r) := by simpa using hr.symm
  have hdet : r ^ 2 = 1 := by
    have hdetA := A.det_coe
    rw [hval, Matrix.det_diagonal, Fin.prod_univ_two] at hdetA
    simpa [sq] using hdetA
  have hcenter : A ∈ Subgroup.center SL(2, ℂ) := by
    rw [Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one]
    rcases mul_self_eq_one_iff.mp (by simpa [sq] using hdet) with rfl | rfl
    · left
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hval]
    · right
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hval, Matrix.neg_apply]
  exact (QuotientGroup.eq_one_iff A).mpr hcenter

/-- The fixed-point set of a class in `PSL(2, ℂ)` agrees with that of its matrix representative
in `GL(2, ℂ)`. -/
private lemma fixedBy_psl_eq_fixedBy_gl (A : SL(2, ℂ)) :
    MulAction.fixedBy (OnePoint ℂ) (A : PSL(2, ℂ)) =
      MulAction.fixedBy (OnePoint ℂ) (A : GL (Fin 2) ℂ) := by
  ext x
  simp [MulAction.mem_fixedBy, OnePoint.pslMk_smul]

/-- A nonidentity element of `PSL(2, ℂ)` has at most two fixed points on the Riemann sphere. -/
theorem ncard_fixedBy_psl_le_two {g : PSL(2, ℂ)} (hg : g ≠ 1) :
    (MulAction.fixedBy (OnePoint ℂ) g).ncard ≤ 2 := by
  induction g using QuotientGroup.induction_on with | H A =>
    have hAcenter : (A : GL (Fin 2) ℂ) ∉ Subgroup.center (GL (Fin 2) ℂ) := by
      intro hc
      exact hg (pslMk_eq_one_of_mem_center_GL hc)
    rw [fixedBy_psl_eq_fixedBy_gl A]
    exact Matrix.GeneralLinearGroup.ncard_fixedBy_le_two hAcenter

/-- The `encard` form of `ncard_fixedBy_psl_le_two`. -/
private lemma encard_fixedBy_psl_le_two {g : PSL(2, ℂ)} (hg : g ≠ 1) :
    (MulAction.fixedBy (OnePoint ℂ) g).encard ≤ 2 := by
  induction g using QuotientGroup.induction_on with | H A =>
    have hAcenter : (A : GL (Fin 2) ℂ) ∉ Subgroup.center (GL (Fin 2) ℂ) := by
      intro hc
      exact hg (pslMk_eq_one_of_mem_center_GL hc)
    rw [fixedBy_psl_eq_fixedBy_gl A]
    exact Matrix.GeneralLinearGroup.encard_fixedBy_le_two hAcenter

/-- A nonidentity, nonparabolic element of `PSL(2, ℂ)` has exactly two fixed points on the
Riemann sphere. -/
theorem ncard_fixedBy_eq_two_of_ne_one_of_not_isParabolic {g : PSL(2, ℂ)} (hg : g ≠ 1)
    (hpar : ¬ Matrix.ProjectiveSpecialLinearGroup.IsParabolic g) :
    (MulAction.fixedBy (OnePoint ℂ) g).ncard = 2 := by
  induction g using QuotientGroup.induction_on with | H A =>
    obtain ⟨ξ, η, hξη, hξ, hη⟩ :=
      Matrix.ProjectiveSpecialLinearGroup.exists_ne_smul_eq_self_of_not_isParabolic
        (A := A) (by simpa using hg) (by simpa using hpar)
    have hsub : ({ξ, η} : Set (OnePoint ℂ)) ⊆
        MulAction.fixedBy (OnePoint ℂ) (A : PSL(2, ℂ)) := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · simpa [MulAction.mem_fixedBy] using hξ
      · simpa [MulAction.mem_fixedBy] using hη
    have hge : 2 ≤ (MulAction.fixedBy (OnePoint ℂ) (A : PSL(2, ℂ))).encard := by
      rw [← Set.encard_pair hξη]
      exact Set.encard_le_encard hsub
    have hle := encard_fixedBy_psl_le_two (g := (A : PSL(2, ℂ))) (by simpa using hg)
    have henc : (MulAction.fixedBy (OnePoint ℂ) (A : PSL(2, ℂ))).encard = 2 :=
      le_antisymm hle hge
    rw [Set.ncard_eq_two]
    exact Set.encard_eq_two.mp henc

end OnePoint

end

end
