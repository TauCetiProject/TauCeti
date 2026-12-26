/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.QCalculus.Framing.Basic
public import TauCeti.RingTheory.KoszulComplex.Decalage

/-!
# Logarithmic q-differentials and principal décalage

For a q-framing, the logarithmic operator in direction `s` is the coordinate times
the q-derivative. The Koszul complex of these operators is the principal décalage
of the Koszul complex of the differences of the framing automorphisms from the identity.
This is the algebraic calculation in Bhatt–Morrow–Scholze, Example 7.7 and Remark 7.8.
-/

public section

open CategoryTheory

namespace TauCeti.QFraming

variable {ι D E : Type*} [CommRing D] [CommRing E] [Algebra D E] {q : D} (F : QFraming ι E q)

/-- The coefficient of the logarithmic one-form in the framed q-differential. -/
noncomputable def logQDeriv (s : ι) : Module.End D E :=
  LinearMap.mulLeft D (F.coord s) ∘ₗ F.qDeriv s

lemma logQDeriv_apply (s : ι) (x : E) : F.logQDeriv s x = F.coord s * F.qDeriv s x := (rfl)

/-- The twisted product rule in the logarithmic basis. -/
lemma logQDeriv_mul (s : ι) (x y : E) :
    F.logQDeriv s (x * y) = F.logQDeriv s x * y + F.gamma s x * F.logQDeriv s y := by
  rw [logQDeriv_apply, logQDeriv_apply, logQDeriv_apply, qDeriv_mul, mul_add,
    ← mul_assoc, mul_left_comm (F.coord s) (F.gamma s x)]

@[simp]
lemma logQDeriv_coord_self (s : ι) : F.logQDeriv s (F.coord s) = F.coord s := by
  rw [logQDeriv_apply, qDeriv_coord_self, mul_one]

@[simp]
lemma logQDeriv_coord_of_ne {s t : ι} (h : t ≠ s) : F.logQDeriv s (F.coord t) = 0 := by
  rw [logQDeriv_apply, F.qDeriv_coord_of_ne h, mul_zero]

include F in
lemma isSMulRegular_sub_one (s : ι) : IsSMulRegular E (q - 1) := by
  intro x y h
  apply F.smul_coord_mul_left_cancel (s := s)
  rw [smul_mul_assoc, smul_mul_assoc, ← mul_smul_comm, ← mul_smul_comm]
  exact congrArg (F.coord s * ·) h

lemma sub_one_smul_logQDeriv (s : ι) (x : E) :
    (q - 1) • F.logQDeriv s x = F.gamma s x - x := by
  rw [logQDeriv_apply, ← smul_mul_assoc, smul_coord_mul_qDeriv]

lemma pairwise_commute_logQDeriv :
    Pairwise fun s t ↦ Commute (F.logQDeriv s) (F.logQDeriv t) := by
  intro s t h
  refine LinearMap.ext fun x ↦ ?_
  change F.logQDeriv s (F.logQDeriv t x) = F.logQDeriv t (F.logQDeriv s x)
  simp only [logQDeriv_apply, qDeriv_mul, F.qDeriv_coord_of_ne h, F.qDeriv_coord_of_ne h.symm,
    zero_mul, zero_add, F.gamma_coord_of_ne h, F.gamma_coord_of_ne h.symm]
  rw [F.qDeriv_comm s t, mul_left_comm]

/-- The commuting difference operators of the framing. -/
noncomputable def gammaSubOne (s : ι) : Module.End D E :=
  (F.gamma s).toLinearMap - 1

lemma gammaSubOne_eq_smul (s : ι) :
    F.gammaSubOne s = (q - 1) • F.logQDeriv s :=
  LinearMap.ext fun x ↦ (F.sub_one_smul_logQDeriv s x).symm

lemma pairwise_commute_gammaSubOne :
    Pairwise fun s t ↦ Commute (F.gammaSubOne s) (F.gammaSubOne t) := by
  intro s t h
  rw [gammaSubOne_eq_smul, gammaSubOne_eq_smul]
  exact ((F.pairwise_commute_logQDeriv h).smul_left _).smul_right _

variable [LinearOrder ι]

/-- The normalized framed q-de Rham comparison. The scalar regularity is needed even
when the indexing type is empty. In positive dimension it follows from any coordinate. -/
noncomputable def principalDecalageGammaIso (hq : IsSMulRegular E (q - 1)) :
    (koszulCochainComplex F.gammaSubOne F.pairwise_commute_gammaSubOne).principalDecalage
      (q - 1) (isSMulRegular_koszulCochainComplex_X _ _ hq) ≅
    koszulCochainComplex F.logQDeriv F.pairwise_commute_logQDeriv :=
  principalDecalageKoszulCochainComplexIso hq F.pairwise_commute_gammaSubOne F.logQDeriv
    F.gammaSubOne_eq_smul F.pairwise_commute_logQDeriv

end TauCeti.QFraming
