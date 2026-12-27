/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.Closed.Summand
import TauCeti.LinearAlgebra.LinearMap.Ker

/-!
# Closed generators in a split equation complex

A change of coordinates `e : M × N ≃ₗ[R] P` puts the differential on the generators
in the form `(φ,0)`. The class of `e (0,n)` has kernel exactly the equation ideal
times `N`. These classes span the whole first homology if and only if the Koszul
complex on the retained generators is exact in degree one.
-/

public section

noncomputable section

universe v

open CategoryTheory HomologicalComplex

namespace TauCeti.koszulComplex

variable {R : Type*} [CommRing R] {M N P : Type v}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] (φ : Module.Dual R M) (ψ : Module.Dual R P)
  (e : (M × N) ≃ₗ[R] P) (he : ψ ∘ₗ e.toLinearMap = φ.coprod 0)

/-- Split the first homology using the change of generators. -/
def homologyOneEquivOfSplit :
    (koszulComplex ψ).homology 1 ≃ₗ[R]
      (koszulComplex φ).homology 1 × (N ⧸ (LinearMap.range φ • (⊤ : Submodule R N))) :=
  (homologyMapIso (mapIso e he) 1).toLinearEquiv.symm ≪≫ₗ homologyOneCoprodZeroEquiv φ N

@[simp high]
theorem homologyOneEquivOfSplit_classOne_splitCycle (x : LinearMap.ker φ) (n : N) :
    homologyOneEquivOfSplit φ ψ e he (classOne ψ (φ.splitCycle ψ e he x n)) =
      (classOne φ x, Submodule.Quotient.mk n) := by
  let z : LinearMap.ker (φ.coprod (0 : Module.Dual R N)) :=
    ⟨(x.val, n), by simp [LinearMap.mem_ker, LinearMap.mem_ker.mp x.property]⟩
  have hz : (homologyMapIso (mapIso e he) 1).toLinearEquiv (classOne _ z) =
      classOne ψ (φ.splitCycle ψ e he x n) := by
    rw [Iso.toLinearEquiv_apply, homologyMapIso_hom, mapIso_hom]
    rw [homologyMap_classOne]
    apply congrArg (classOne ψ)
    exact Subtype.ext (LinearMap.splitCycle_val φ ψ e he x n).symm
  rw [homologyOneEquivOfSplit, LinearEquiv.trans_apply, ← hz, LinearEquiv.symm_apply_apply,
    homologyOneCoprodZeroEquiv_classOne]

/-- Evaluate the splitting on an arbitrary cycle before imposing any exactness condition. -/
@[simp]
theorem homologyOneEquivOfSplit_classOne (x : LinearMap.ker ψ) :
    homologyOneEquivOfSplit φ ψ e he (classOne ψ x) =
      (classOne φ ⟨_, φ.fst_symm_mem_ker ψ e he x⟩, Submodule.Quotient.mk (e.symm x.val).2) := by
  rw [← homologyOneEquivOfSplit_classOne_splitCycle φ ψ e he, LinearMap.splitCycle_symm]

/-- Send closed generators to their first homology classes in the original coordinates. -/
def closedClass : N →ₗ[R] (koszulComplex ψ).homology 1 :=
  classOne ψ ∘ₗ (e.toLinearMap ∘ₗ LinearMap.inr R M N).codRestrict (LinearMap.ker ψ)
    (fun n ↦ by
      have hn := (φ.splitCycle ψ e he 0 n).property
      rw [LinearMap.splitCycle_val] at hn
      exact hn)

theorem closedClass_apply (n : N) :
    closedClass φ ψ e he n = classOne ψ (φ.splitCycle ψ e he 0 n) := by
  rw [closedClass, LinearMap.comp_apply]
  apply congrArg (classOne ψ)
  exact Subtype.ext (LinearMap.splitCycle_val φ ψ e he 0 n).symm

@[simp] theorem homologyOneEquivOfSplit_closedClass (n : N) :
    homologyOneEquivOfSplit φ ψ e he (closedClass φ ψ e he n) = (0, Submodule.Quotient.mk n) := by
  rw [closedClass_apply, homologyOneEquivOfSplit_classOne_splitCycle, map_zero]

/-- All relations among the new classes over the original ring. -/
theorem ker_closedClass :
    LinearMap.ker (closedClass φ ψ e he) = LinearMap.range φ • (⊤ : Submodule R N) := by
  ext n
  rw [LinearMap.mem_ker, ← (homologyOneEquivOfSplit φ ψ e he).map_eq_zero_iff,
    homologyOneEquivOfSplit_closedClass]
  rw [Prod.mk_eq_zero, and_iff_right rfl, Submodule.Quotient.mk_eq_zero]

/-- Closed generators suffice precisely when the retained complex has no first homology. -/
theorem closedClass_surjective_iff :
    Function.Surjective (closedClass φ ψ e he) ↔ (koszulComplex φ).ExactAt 1 := by
  rw [exactAt_iff_isZero_homology, ModuleCat.isZero_iff_subsingleton]
  let f := homologyOneEquivOfSplit φ ψ e he
  constructor
  · intro hs
    have hz (z : (koszulComplex φ).homology 1) : z = 0 := by
      obtain ⟨n, hn⟩ := hs (f.symm (z, 0))
      have hp := (f.eq_symm_apply.mp hn).symm
      exact congrArg Prod.fst (hp.trans (homologyOneEquivOfSplit_closedClass φ ψ e he n))
    exact ⟨fun x y ↦ (hz x).trans (hz y).symm⟩
  · intro h z
    obtain ⟨n, hn⟩ := Submodule.Quotient.mk_surjective _ (f z).2
    exact ⟨n, f.injective ((homologyOneEquivOfSplit_closedClass φ ψ e he n).trans
      (Prod.ext (h.elim _ _) hn))⟩

variable (hex : (koszulComplex φ).ExactAt 1)

include hex in
/-- Once the retained complex is exact, the second coordinate of any cycle
in the split frame represents its entire homology class. -/
theorem classOne_eq_closedClass (x : LinearMap.ker ψ) :
    classOne ψ x = closedClass φ ψ e he (e.symm x.val).2 := by
  apply (homologyOneEquivOfSplit φ ψ e he).injective
  rw [homologyOneEquivOfSplit_closedClass, homologyOneEquivOfSplit_classOne]
  rw [exactAt_iff_isZero_homology, ModuleCat.isZero_iff_subsingleton] at hex
  exact Prod.ext (hex.elim _ _) rfl

/-- Under degree-one exactness, first homology is the quotient of the closed summand
by its multiples by the equation ideal. -/
def homologyOneEquivQuotient :
    (koszulComplex ψ).homology 1 ≃ₗ[R] N ⧸ (LinearMap.range φ • (⊤ : Submodule R N)) :=
  (closedClass φ ψ e he).equivOfSurjectiveOfKerEq
    (LinearMap.range φ • (⊤ : Submodule R N)).mkQ
    ((closedClass_surjective_iff φ ψ e he).mpr hex) (Submodule.mkQ_surjective _)
    (by rw [ker_closedClass, Submodule.ker_mkQ])

@[simp] theorem homologyOneEquivQuotient_closedClass (n : N) :
    homologyOneEquivQuotient φ ψ e he hex (closedClass φ ψ e he n) =
      Submodule.Quotient.mk n := by
  rw [homologyOneEquivQuotient, LinearMap.equivOfSurjectiveOfKerEq_apply, Submodule.mkQ_apply]

/-- The quotient coordinate of a cycle is its projection to the closed summand,
reduced modulo the equation ideal. -/
@[simp] theorem homologyOneEquivQuotient_classOne (x : LinearMap.ker ψ) :
    homologyOneEquivQuotient φ ψ e he hex (classOne ψ x) =
      Submodule.Quotient.mk (e.symm x.val).2 := by
  rw [classOne_eq_closedClass φ ψ e he hex, homologyOneEquivQuotient_closedClass]

end TauCeti.koszulComplex
