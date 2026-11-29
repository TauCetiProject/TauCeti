/-
Copyright (c) 2026 Mei contributors and The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code, The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FilteredAlgebra.ExtendedIdeal
public import Mathlib.RingTheory.AdicCompletion.Algebra

import TauCeti.RingTheory.AdicCompletion.AlgHom
import Mathlib.RingTheory.AdicCompletion.Completeness
import TauCeti.Algebra.Category.ModuleCat.Tower.Reduction

/-!
# Ideal-adic and filtered completions

For an ideal `I` of a commutative ring `A`, Mathlib's adic completion `AdicCompletion I A` and the
completion of the ideal-power filtration `I.algFiltration` agree. The filtered completion records
only the quotients by `I ^ (k + 1)`, while the adic completion also records the trivial quotient by
`I ^ 0`; the comparison forgets this redundant coordinate. It commutes with the projections and
with the canonical maps from `A`.

For a possibly noncommutative `R`-algebra `A`, completion of the powers of the ideal extended
from `I : Ideal R` has the same underlying `R`-module as `AdicCompletion I A`. When `I` is
finitely generated, its finite reductions are the corresponding reductions of `A`.
The motivating example is the integral completion of a universal enveloping algebra.

## Main results

* `AdicCompletion.algFiltrationCompletionEquiv` identifies the adic and filtered ring completions.
* `TauCeti.extendedIdealCompletionProjection` and its canonical-image, transition, extensionality,
  kernel, and surjectivity theorems describe the finite-order projections.
* `AdicCompletion.extendedIdealCompletionEquiv` compares the completion with the module-adic
  completion and computes in both directions on canonical images and projections.
* `TauCeti.extendedIdealToCompletionₐ_injective_of_isHausdorff` embeds every separated algebra.
* `TauCeti.extendedIdealCompletionQuotientEquiv` identifies finite reductions when `I` is finitely
  generated, with representative equations for the equivalence and its inverse.

The commutative comparison is adapted from `yuma-mizuno-lean/Mei`, commit
`3d2e9c869ee44c41ae9c7b5c6e2042898430d0ca`,
`Mei/RingTheory/AdicCompletion/Filtered.lean` (Apache 2.0).
-/

public section

/-! ## Ideal-adic ring completions -/

namespace AdicCompletion

variable {A : Type*} [CommRing A] (I : Ideal A)

-- The order-`k` quotient of the filtered completion, identified with `A ⧸ I ^ (k + 1)`.
local notation "Q" k => Ideal.quotEquivOfEq (Ideal.algFiltration_ideal I (k + 1))

/-- The order-`k` component of the comparison map: evaluation at `I ^ (k + 1)`. -/
private noncomputable def toAlgFiltrationQuotient (k : ℕ) :
    AdicCompletion I A →+* A ⧸ I.algFiltration.ideal (k + 1) :=
  (Q k).symm.toRingHom.comp (evalₐ I (k + 1)).toRingHom

private theorem toAlgFiltrationQuotient_apply (k : ℕ) (x : AdicCompletion I A) :
    toAlgFiltrationQuotient I k x = (Q k).symm (evalₐ I (k + 1) x) := (rfl)

/-- The ring map from the adic completion to the filtered completion of the ideal-power
filtration. -/
private noncomputable def toAlgFiltrationCompletion :
    AdicCompletion I A →+* I.algFiltration.completion :=
  I.algFiltration.lift (toAlgFiltrationQuotient I)
    (by
      intro k l h
      refine RingHom.ext fun x => ?_
      rw [RingHom.comp_apply, toAlgFiltrationQuotient_apply, toAlgFiltrationQuotient_apply]
      rw [← factor_evalₐ (Nat.add_le_add_right h 1) x]
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (evalₐ I (l + 1) x)
      rw [← ha]
      simp)

private theorem projection_toAlgFiltrationCompletion (k : ℕ) (x : AdicCompletion I A) :
    I.algFiltration.projection k (toAlgFiltrationCompletion I x) =
      (Q k).symm (evalₐ I (k + 1) x) := by
  simp [toAlgFiltrationCompletion, toAlgFiltrationQuotient_apply]

/-- The order-`n` component of the inverse comparison: the order-`n - 1` projection, followed by
the identification with `A ⧸ I ^ n`. -/
private noncomputable def ofAlgFiltrationQuotient (n : ℕ) :
    I.algFiltration.completion →+* A ⧸ I ^ n :=
  (Ideal.Quotient.factorPow I (Nat.le_succ n)).comp
    ((Q n).toRingHom.comp (I.algFiltration.projection n))

private theorem factorPow_comp_ofAlgFiltrationQuotient {m n : ℕ} (h : m ≤ n) :
    (Ideal.Quotient.factorPow I h).comp (ofAlgFiltrationQuotient I n) =
      ofAlgFiltrationQuotient I m := by
  refine RingHom.ext fun x => ?_
  simp only [ofAlgFiltrationQuotient, RingHom.comp_apply]
  rw [← I.algFiltration.factor_projection h x]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I.algFiltration.projection n x)
  rw [← ha]
  simp

/-- The ring map from the filtered completion of the ideal-power filtration to the adic
completion. -/
private noncomputable def ofAlgFiltrationCompletion :
    I.algFiltration.completion →+* AdicCompletion I A :=
  liftRingHom I (ofAlgFiltrationQuotient I) (factorPow_comp_ofAlgFiltrationQuotient I)

private theorem evalₐ_ofAlgFiltrationCompletion (n : ℕ) (x : I.algFiltration.completion) :
    evalₐ I (n + 1) (ofAlgFiltrationCompletion I x) = (Q n) (I.algFiltration.projection n x) := by
  rw [ofAlgFiltrationCompletion, evalₐ_liftRingHom]
  simp only [ofAlgFiltrationQuotient, RingHom.comp_apply]
  rw [← I.algFiltration.factor_projection (Nat.le_succ n) x]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I.algFiltration.projection (n + 1) x)
  rw [← ha]
  simp

/-- The adic completion is the completion of the ideal-power filtration, with its redundant
order-zero quotient omitted. -/
noncomputable def algFiltrationCompletionEquiv :
    AdicCompletion I A ≃+* I.algFiltration.completion where
  toFun := toAlgFiltrationCompletion I
  invFun := ofAlgFiltrationCompletion I
  left_inv x := by
    refine ext_evalₐ fun n => ?_
    rw [← factor_evalₐ (Nat.le_succ n) x,
      ← factor_evalₐ (Nat.le_succ n) (ofAlgFiltrationCompletion I _),
      evalₐ_ofAlgFiltrationCompletion, projection_toAlgFiltrationCompletion,
      RingEquiv.apply_symm_apply]
  right_inv x := by
    refine I.algFiltration.completion_ext fun k => ?_
    rw [projection_toAlgFiltrationCompletion, evalₐ_ofAlgFiltrationCompletion,
      RingEquiv.symm_apply_apply]
  map_mul' := (toAlgFiltrationCompletion I).map_mul
  map_add' := (toAlgFiltrationCompletion I).map_add

/-- The comparison sends the adic projection to `I ^ (k + 1)` to the order-`k` projection. -/
@[simp]
theorem projection_algFiltrationCompletionEquiv (k : ℕ) (x : AdicCompletion I A) :
    I.algFiltration.projection k (algFiltrationCompletionEquiv I x) =
      (Q k).symm (evalₐ I (k + 1) x) :=
  projection_toAlgFiltrationCompletion I k x

/-- The inverse comparison recovers every positive-order adic projection. -/
@[simp]
theorem evalₐ_algFiltrationCompletionEquiv_symm (k : ℕ) (x : I.algFiltration.completion) :
    evalₐ I (k + 1) ((algFiltrationCompletionEquiv I).symm x) =
      (Q k) (I.algFiltration.projection k x) :=
  evalₐ_ofAlgFiltrationCompletion I k x

/-- The comparison preserves the canonical image of the original ring. -/
@[simp]
theorem algFiltrationCompletionEquiv_of (a : A) :
    algFiltrationCompletionEquiv I (of I A a) = I.algFiltration.toCompletion a := by
  refine I.algFiltration.completion_ext fun k => ?_
  simp

end AdicCompletion

/-! ## Completion along an extended scalar ideal -/

noncomputable section

namespace TauCeti

open TauCeti.ModuleTower
open CategoryTheory Limits

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (I : Ideal R)

/-- Quotient comparison commutes with reduction to a smaller ideal power. -/
@[simp]
theorem extendedIdealQuotientEquiv_transitionMap {m n : ℕ} (h : m ≤ n)
    (x : A ⧸ (I ^ n • (⊤ : Submodule R A))) :
    extendedIdealQuotientEquiv I m (AdicCompletion.transitionMap I A h x) =
      Ideal.Quotient.factor (Ideal.pow_le_pow_right h) (extendedIdealQuotientEquiv I n x) := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp only [AdicCompletion.transitionMap, Submodule.factorPow, Submodule.factor,
    Submodule.mapQ_apply, LinearMap.id_apply, extendedIdealQuotientEquiv_mk,
    Ideal.Quotient.factor_mk]

private def reductionQuotientEquiv (n : ℕ) :
    (reduction I A).obj (Opposite.op n) ≃ₗ[R]
      A ⧸ (I.map (algebraMap R A)).algFiltration.ideal (n + 1) :=
  (quotientsObjEquiv _ (I.pow_succ_smul_top_antitone A) n).trans
    ((extendedIdealQuotientEquiv I (n + 1)).trans
      (Ideal.quotientEquivAlgOfEq R (Ideal.algFiltration_ideal _ (n + 1))).symm.toLinearEquiv)

private theorem reductionQuotientEquiv_π (n : ℕ) (a : A) :
    reductionQuotientEquiv I n (reductionπ I A n a) = Ideal.Quotient.mk _ a := by
  simp only [reductionQuotientEquiv, LinearEquiv.trans_apply, quotientsObjEquiv_quotientsπ,
    extendedIdealQuotientEquiv_mk, AlgEquiv.toLinearEquiv_apply,
    Ideal.quotientEquivAlgOfEq_symm, Ideal.quotientEquivAlgOfEq_mk]

private theorem factor_reductionQuotientEquiv {m n : ℕ} (h : m ≤ n)
    (x : (reduction I A).obj (Opposite.op n)) :
    Ideal.Quotient.factor ((I.map (algebraMap R A)).algFiltration.antitone
        (Nat.add_le_add_right h 1)) (reductionQuotientEquiv I n x) =
      reductionQuotientEquiv I m ((reduction I A).transitionOfLE h x) := by
  obtain ⟨a, rfl⟩ := quotientsπ_surjective _ _ n x
  rw [transitionOfLE_quotientsπ, reductionQuotientEquiv_π, reductionQuotientEquiv_π,
    Ideal.Quotient.factor_mk]

private def reductionQuotientIso :
    reduction I A ≅ (I.map (algebraMap R A)).algFiltration.quotientAlgebraDiagram (R := R) ⋙
      CategoryTheory.forget₂ (AlgCat R) (ModuleCat R) :=
  CategoryTheory.NatIso.ofComponents (fun n =>
    (reductionQuotientEquiv I n.unop).toModuleIso) (by
      intro m n f
      apply ModuleCat.hom_ext
      ext x
      change reductionQuotientEquiv I n.unop (((reduction I A).map f).hom x) =
        Ideal.Quotient.factor
          ((I.map (algebraMap R A)).algFiltration.antitone
            (Nat.add_le_add_right (leOfHom f.unop) 1))
          (reductionQuotientEquiv I m.unop x)
      rw [map_hom_eq_transitionOfLE]
      exact (factor_reductionQuotientEquiv I (leOfHom f.unop) x).symm)

-- Extend the forgotten cone to the concrete completion carrier across its point equation.
private def completionModuleCone :
    Cone ((I.map (algebraMap R A)).algFiltration.quotientAlgebraDiagram (R := R) ⋙
      forget₂ (AlgCat R) (ModuleCat R)) :=
  ((forget₂ (AlgCat R) (ModuleCat R)).mapCone
    ((I.map (algebraMap R A)).algFiltration.completionAlgebraCone (R := R))).extend
      (eqToHom (congrArg ((forget₂ (AlgCat R) (ModuleCat R)).obj)
        ((I.map (algebraMap R A)).algFiltration.completionAlgebraCone_pt (R := R))).symm)

private theorem completionModuleCone_π_app (k : ℕᵒᵖ) :
    (completionModuleCone (A := A) I).π.app k =
      ModuleCat.ofHom
        (((I.map (algebraMap R A)).algFiltration.projectionₐ (R := R) k.unop).toLinearMap) := by
  change eqToHom (congrArg ((forget₂ (AlgCat R) (ModuleCat R)).obj)
    ((I.map (algebraMap R A)).algFiltration.completionAlgebraCone_pt (R := R))).symm ≫
      (forget₂ (AlgCat R) (ModuleCat R)).map
    (((I.map (algebraMap R A)).algFiltration.completionAlgebraCone (R := R)).π.app k) = _
  rw [AlgFiltration.completionAlgebraCone_π_app, Functor.map_comp, Functor.map_comp,
    eqToHom_map, eqToHom_map]
  simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  rfl

private def completionModuleConeIsLimit : IsLimit (completionModuleCone (A := A) I) :=
  (isLimitOfPreserves (forget₂ (AlgCat R) (ModuleCat R))
    ((I.map (algebraMap R A)).algFiltration.completionAlgebraConeIsLimit (R := R))).ofIsoLimit
      (Cone.extendIso _ (eqToIso (congrArg ((forget₂ (AlgCat R) (ModuleCat R)).obj)
        ((I.map (algebraMap R A)).algFiltration.completionAlgebraCone_pt (R := R)))))

private def reductionCompletionEquiv :
    (reduction I A).lim ≃ₗ[R] (I.map (algebraMap R A)).algFiltration.completion :=
  (((IsLimit.postcomposeHomEquiv (reductionQuotientIso I)
    (reduction I A).limCone).symm (reduction I A).isLimitLimCone).conePointUniqueUpToIso
      (completionModuleConeIsLimit I)).toLinearEquiv

private theorem projection_reductionCompletionEquiv (k : ℕ) (x : (reduction I A).lim) :
    (I.map (algebraMap R A)).algFiltration.projection k (reductionCompletionEquiv I x) =
      reductionQuotientEquiv I k ((reduction I A).limπ k x) := by
  have h := IsLimit.conePointUniqueUpToIso_hom_comp
    ((IsLimit.postcomposeHomEquiv (reductionQuotientIso I)
      (reduction I A).limCone).symm (reduction I A).isLimitLimCone)
    (completionModuleConeIsLimit (A := A) I) (Opposite.op k)
  rw [completionModuleCone_π_app] at h
  have hx : (I.map (algebraMap R A)).algFiltration.projectionₐ (R := R) k
      (reductionCompletionEquiv I x) =
        reductionQuotientEquiv I k ((reduction I A).limπ k x) :=
    congrArg (fun f => f.hom x) h
  exact (AlgFiltration.projectionₐ_apply _ _ _).symm.trans hx

private theorem quotientsObjEquiv_limπ_limReductionEquiv_symm (k : ℕ)
    (x : AdicCompletion I A) :
    quotientsObjEquiv _ (I.pow_succ_smul_top_antitone A) k
      ((reduction I A).limπ k ((limReductionEquiv I A).symm x)) =
        AdicCompletion.eval I A (k + 1) x := by
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval I A (k + 1) x)
  have hval : x.val (k + 1) = Submodule.Quotient.mk a := by
    simpa only [AdicCompletion.eval_apply] using ha.symm
  rw [limπ_limReductionEquiv_symm_apply I A hval, quotientsObjEquiv_quotientsπ, ha]

end TauCeti

namespace AdicCompletion

open TauCeti TauCeti.ModuleTower

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (I : Ideal R)

/-- The completion of the extended ideal filtration agrees, as an `R`-module, with the
module-adic completion. No commutativity of `A` is needed. -/
def extendedIdealCompletionEquiv :
    AdicCompletion I A ≃ₗ[R] (I.map (algebraMap R A)).algFiltration.completion :=
  (limReductionEquiv I A).symm.trans (reductionCompletionEquiv I)

/-- After the canonical identification of quotient ideals, the completion comparison preserves
all positive-order projections. -/
@[simp]
theorem extendedIdealCompletionProjection_extendedIdealCompletionEquiv (k : ℕ)
    (x : AdicCompletion I A) :
    extendedIdealCompletionProjection I k (extendedIdealCompletionEquiv I x) =
      extendedIdealQuotientEquiv I (k + 1) (eval I A (k + 1) x) := by
  rw [extendedIdealCompletionProjection_apply, extendedIdealCompletionEquiv,
    LinearEquiv.trans_apply, projection_reductionCompletionEquiv,
    reductionQuotientEquiv, LinearEquiv.trans_apply,
    quotientsObjEquiv_limπ_limReductionEquiv_symm, LinearEquiv.trans_apply,
    AlgEquiv.toLinearEquiv_apply, AlgEquiv.apply_symm_apply]

/-- The comparison preserves the canonical image of the uncompleted algebra. -/
@[simp]
theorem extendedIdealCompletionEquiv_of (a : A) :
    extendedIdealCompletionEquiv I (of I A a) =
      (I.map (algebraMap R A)).algFiltration.toCompletion a := by
  apply extendedIdealCompletion_ext I
  intro k
  rw [extendedIdealCompletionProjection_extendedIdealCompletionEquiv, eval_of, Submodule.mkQ_apply,
    extendedIdealQuotientEquiv_mk, extendedIdealCompletionProjection_toCompletion]

/-- The inverse comparison has the prescribed positive-order module projections. -/
@[simp]
theorem eval_extendedIdealCompletionEquiv_symm (k : ℕ)
    (x : (I.map (algebraMap R A)).algFiltration.completion) :
    eval I A (k + 1) ((extendedIdealCompletionEquiv I).symm x) =
      (extendedIdealQuotientEquiv I (k + 1)).symm
        (extendedIdealCompletionProjection I k x) := by
  apply (extendedIdealQuotientEquiv I (k + 1)).injective
  simpa only [LinearEquiv.apply_symm_apply] using
    (extendedIdealCompletionProjection_extendedIdealCompletionEquiv I k
      ((extendedIdealCompletionEquiv I).symm x)).symm

/-- The inverse comparison preserves the canonical image of the uncompleted algebra. -/
@[simp]
theorem extendedIdealCompletionEquiv_symm_toCompletion (a : A) :
    (extendedIdealCompletionEquiv I).symm
      ((I.map (algebraMap R A)).algFiltration.toCompletion a) = of I A a := by
  apply (extendedIdealCompletionEquiv I).injective
  rw [LinearEquiv.apply_symm_apply, extendedIdealCompletionEquiv_of]

end AdicCompletion

namespace TauCeti

open AdicCompletion

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (I : Ideal R)

/-- A separated algebra embeds into its extended-ideal completion. -/
theorem extendedIdealToCompletionₐ_injective_of_isHausdorff [IsHausdorff I A] :
    Function.Injective ((I.map (algebraMap R A)).algFiltration.toCompletionₐ (R := R)) := by
  intro x y h
  apply AdicCompletion.of_injective I A
  apply (extendedIdealCompletionEquiv (A := A) I).injective
  simpa only [extendedIdealCompletionEquiv_of, AlgFiltration.toCompletionₐ_apply] using h

/-- The finite-order projection kills exactly the extended ideal power in the completion. -/
theorem ker_extendedIdealCompletionProjection (hI : I.FG) (k : ℕ) :
    RingHom.ker (extendedIdealCompletionProjection (A := A) I k) =
      (I.map (algebraMap R (I.map (algebraMap R A)).algFiltration.completion)) ^ (k + 1) := by
  let e := extendedIdealCompletionEquiv (A := A) I
  have h := congrArg (fun N : Submodule R (AdicCompletion I A) => N.map e.toLinearMap)
    (pow_smul_top_eq_ker_eval (M := A) (n := k + 1) hI)
  rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range,
    Ideal.pow_smul_top_eq_restrictScalars_map_pow] at h
  rw [Submodule.map_equiv_eq_comap_symm, ← LinearMap.ker_comp] at h
  have hc : (eval I A (k + 1)).comp e.symm.toLinearMap =
      (extendedIdealQuotientEquiv I (k + 1)).symm.toLinearMap.comp
        (extendedIdealCompletionProjection I k).toLinearMap := by
    ext x
    exact eval_extendedIdealCompletionEquiv_symm I k x
  rw [hc, LinearEquiv.ker_comp] at h
  ext x
  exact (congrArg (fun N : Submodule R _ => x ∈ N) h.symm).to_iff

/-- Reduction of the completed algebra by an extended ideal power is the same as reduction of
the original algebra by that power. -/
def extendedIdealCompletionQuotientEquiv (hI : I.FG) (k : ℕ) :
    ((I.map (algebraMap R A)).algFiltration.completion ⧸
      (I.map (algebraMap R (I.map (algebraMap R A)).algFiltration.completion)) ^ (k + 1)) ≃ₐ[R]
        A ⧸ (I.map (algebraMap R A)) ^ (k + 1) :=
  (Ideal.quotientEquivAlgOfEq R (ker_extendedIdealCompletionProjection (A := A) I hI k).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective
      (extendedIdealCompletionProjection_surjective (A := A) I k))

/-- Reduction of a completed element is its corresponding finite projection. -/
@[simp]
theorem extendedIdealCompletionQuotientEquiv_mk (hI : I.FG) (k : ℕ)
    (x : (I.map (algebraMap R A)).algFiltration.completion) :
    extendedIdealCompletionQuotientEquiv (A := A) I hI k (Ideal.Quotient.mk _ x) =
      extendedIdealCompletionProjection I k x := by
  rw [extendedIdealCompletionQuotientEquiv, AlgEquiv.trans_apply,
    Ideal.quotientEquivAlgOfEq_mk, Ideal.quotientKerAlgEquivOfSurjective_mk]

/-- The inverse finite quotient comparison sends an ordinary class to the class of its
canonical image in the completion. -/
@[simp]
theorem extendedIdealCompletionQuotientEquiv_symm_mk (hI : I.FG) (k : ℕ) (a : A) :
    (extendedIdealCompletionQuotientEquiv (A := A) I hI k).symm (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ ((I.map (algebraMap R A)).algFiltration.toCompletion a) := by
  apply (extendedIdealCompletionQuotientEquiv (A := A) I hI k).injective
  rw [AlgEquiv.apply_symm_apply, extendedIdealCompletionQuotientEquiv_mk,
    extendedIdealCompletionProjection_toCompletion]

/-- Finite quotient comparison commutes with reduction on the completed and original algebras. -/
theorem extendedIdealCompletionQuotientEquiv_factor (hI : I.FG) {k l : ℕ} (h : k ≤ l)
    (x : (I.map (algebraMap R A)).algFiltration.completion ⧸
      (I.map (algebraMap R (I.map (algebraMap R A)).algFiltration.completion)) ^ (l + 1)) :
    extendedIdealCompletionQuotientEquiv I hI k
      (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.add_le_add_right h 1)) x) =
      Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.add_le_add_right h 1))
        (extendedIdealCompletionQuotientEquiv I hI l x) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.factor_mk, extendedIdealCompletionQuotientEquiv_mk,
    extendedIdealCompletionQuotientEquiv_mk]
  exact (factor_extendedIdealCompletionProjection I h x).symm

end TauCeti
