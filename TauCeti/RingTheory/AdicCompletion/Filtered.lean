/-
Copyright (c) 2026 Mei contributors and The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code, The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FilteredAlgebra.ExtendedIdeal
public import Mathlib.RingTheory.AdicCompletion.Algebra

import TauCeti.RingTheory.AdicCompletion.AlgHom
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.Ideal.Quotient.Operations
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
The finite-order projection API is in `TauCeti.RingTheory.FilteredAlgebra.ExtendedIdeal`.
The motivating example is the integral completion of a universal enveloping algebra.

## Main results

* `AdicCompletion.algFiltrationCompletionEquiv` identifies the adic and filtered ring completions.
* `Ideal.ker_extendedIdealCompletionProjection` identifies the finite-order projection kernel
  with the corresponding power of the extended scalar ideal when `I` is finitely generated.
* `Ideal.extendedIdealCompletionEquiv` compares the completion with the module-adic
  completion and computes in both directions on canonical images and projections.
* `Ideal.isAdicComplete_extendedIdealCompletion` gives adic completeness for a finitely
  generated scalar ideal.
* `Ideal.extendedIdealCompletionQuotientEquiv` identifies finite reductions when `I` is finitely
  generated, with representative equations for the equivalence and its inverse.
* `Ideal.extendedIdealCompletionReductionEquiv` is the reduction modulo the extended ideal itself,
  with no first powers in its statement.
* `Ideal.extendedIdealToCompletionAlgEquiv`: an `I`-adically complete algebra is its own
  completion.
* `Ideal.isNoetherianRing_extendedIdealCompletion` and
  `Ideal.isNoetherianRing_mulOpposite_extendedIdealCompletion`: for `I` finitely generated, the
  completion of `A` is left (right) Noetherian as soon as `A ⧸ I A` is.
* `Ideal.extendedIdealCompletionExtension`: an algebra map into an `I`-adically complete algebra
  extends to the completion, with no finiteness hypothesis on `I`;
  `Ideal.extendedIdealCompletion_algHom_ext` and `Ideal.extendedIdealCompletionExtension_unique`
  show the extension is unique when `I` is finitely generated, the first for every `I`-adically
  separated target. For complete targets and finitely generated `I`, existence and uniqueness
  together also follow from `AdicCompletion.bijective_algHom_comp_of_map_bijective`.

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

namespace Ideal

open AdicCompletion TauCeti TauCeti.ModuleTower
open CategoryTheory Limits

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (I : Ideal R)

local notation "F" => Ideal.algFiltration (I.map (algebraMap R A))
local notation "G" => forget₂ (AlgCat R) (ModuleCat R)
local notation "D" => AlgFiltration.quotientAlgebraDiagram (R := R) F
local notation "Q" n => Ideal.quotientEquivAlgOfEq R (Ideal.algFiltration_ideal _ (n + 1))

private def reductionQuotientEquiv (n : ℕ) :
    (reduction I A).obj (Opposite.op n) ≃ₗ[R] A ⧸ (F).ideal (n + 1) :=
  (quotientsObjEquiv _ (I.pow_succ_smul_top_antitone A) n).trans
    ((I.extendedIdealQuotientEquiv (n + 1)).trans (Q n).symm.toLinearEquiv)

private theorem reductionQuotientEquiv_apply (n : ℕ)
    (x : (reduction I A).obj (Opposite.op n)) :
    (Q n) (reductionQuotientEquiv I n x) =
      I.extendedIdealQuotientEquiv (n + 1)
        (quotientsObjEquiv _ (I.pow_succ_smul_top_antitone A) n x) := by
  simp only [reductionQuotientEquiv, LinearEquiv.trans_apply, AlgEquiv.toLinearEquiv_apply,
    AlgEquiv.apply_symm_apply]

private theorem factor_reductionQuotientEquiv {m n : ℕ} (h : m ≤ n)
    (x : (reduction I A).obj (Opposite.op n)) :
    Ideal.Quotient.factor ((F).antitone (Nat.add_le_add_right h 1)) (reductionQuotientEquiv I n x) =
      reductionQuotientEquiv I m ((reduction I A).transitionOfLE h x) := by
  have h' := Nat.add_le_add_right h 1
  apply (Q m).injective
  rw [Ideal.quotientEquivAlgOfEq_factor R
    (Ideal.algFiltration_ideal _ (n + 1)) (Ideal.algFiltration_ideal _ (m + 1))
    ((F).antitone h') (Ideal.pow_le_pow_right h'),
    reductionQuotientEquiv_apply, reductionQuotientEquiv_apply,
    quotientsObjEquiv_transitionOfLE]
  exact (I.extendedIdealQuotientEquiv_factorPow h' _).symm

private def reductionQuotientIso : reduction I A ≅ D ⋙ G :=
  NatIso.ofComponents (fun n => (reductionQuotientEquiv I n.unop).toModuleIso) (by
    intro m n f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, Functor.comp_map,
      AlgCat.forget₂_module_map, AlgFiltration.quotientAlgebraDiagram_map_hom,
      map_hom_eq_transitionOfLE]
    -- The objects of the composite diagram have the corresponding quotient carriers.
    exact (factor_reductionQuotientEquiv I (leOfHom f.unop) x).symm)

private def reductionCompletionIso :
    (reduction I A).limCone.pt ≅ (G).obj (AlgCat.of R (F).completion) :=
  (limit.isoLimitCone ⟨(reduction I A).limCone, (reduction I A).isLimitLimCone⟩).symm ≪≫
    HasLimit.isoOfNatIso (reductionQuotientIso I) ≪≫
    (preservesLimitIso G D).symm ≪≫ (G).mapIso ((F).completionAlgebraIsoLimit (R := R)).symm

-- Keep the projection at the diagram object so limit-preservation equations match directly.
private theorem reductionCompletionIso_hom_projection (k : ℕᵒᵖ) :
    (reductionCompletionIso I).hom ≫
        (G).map ((F).completionAlgebraIsoLimit.hom ≫ limit.π D k) =
      (reduction I A).limCone.π.app k ≫ (reductionQuotientIso I).hom.app k := by
  simp only [reductionCompletionIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_symm,
    Functor.map_comp, Category.assoc, ← Functor.mapIso_hom,
    Iso.inv_hom_id_assoc, preservesLimitIso_inv_π, HasLimit.isoOfNatIso_hom_π,
    limit.isoLimitCone_inv_π_assoc]

/-- The completion of the extended ideal filtration agrees, as an `R`-module, with the
module-adic completion. No commutativity of `A` is needed. -/
def extendedIdealCompletionEquiv :
    AdicCompletion I A ≃ₗ[R] I.extendedIdealCompletion A :=
  (limReductionEquiv I A).symm.trans (reductionCompletionIso I).toLinearEquiv

private theorem projection_extendedIdealCompletionEquiv (k : ℕ) (x : AdicCompletion I A) :
    (F).projection k (extendedIdealCompletionEquiv I x) =
      reductionQuotientEquiv I k
        ((reduction I A).limπ k ((limReductionEquiv I A).symm x)) := by
  -- Specify the quotient carrier once when passing from categorical arrows to linear maps.
  have h :
      ((F).projectionₐ k).toLinearMap.comp (reductionCompletionIso I).hom.hom =
        (reductionQuotientEquiv I k).toLinearMap.comp ((reduction I A).limπ k) := by
    have h := congrArg ModuleCat.Hom.hom
      (reductionCompletionIso_hom_projection (A := A) I (Opposite.op k))
    simp only [ModuleCat.hom_comp, AlgFiltration.completionAlgebraIsoLimit_hom_π,
      reductionQuotientIso, NatIso.ofComponents_hom_app,
      ModuleTower.limCone_π_app] at h
    exact h
  have he : extendedIdealCompletionEquiv I x =
      (reductionCompletionIso I).hom ((limReductionEquiv I A).symm x) :=
    (LinearEquiv.trans_apply (e₁₂ := (limReductionEquiv I A).symm)
      (e₂₃ := (reductionCompletionIso I).toLinearEquiv) x).trans
        (CategoryTheory.Iso.toLinearEquiv_apply (reductionCompletionIso I) _)
  rw [he]
  have hy : ((F).projectionₐ k).toLinearMap
        ((reductionCompletionIso I).hom ((limReductionEquiv I A).symm x)) =
      reductionQuotientEquiv I k
        ((reduction I A).limπ k ((limReductionEquiv I A).symm x)) :=
    LinearMap.congr_fun h ((limReductionEquiv I A).symm x)
  simp only [AlgHom.toLinearMap_apply, AlgFiltration.projectionₐ_apply] at hy
  exact hy

/-- After the canonical identification of quotient ideals, the completion comparison preserves
all positive-order projections. -/
@[simp]
theorem extendedIdealCompletionProjection_extendedIdealCompletionEquiv (k : ℕ)
    (x : AdicCompletion I A) :
    extendedIdealCompletionProjection I k (extendedIdealCompletionEquiv I x) =
      extendedIdealQuotientEquiv I (k + 1) (eval I A (k + 1) x) := by
  rw [extendedIdealCompletionProjection_apply, projection_extendedIdealCompletionEquiv,
    reductionQuotientEquiv_apply,
    quotientsObjEquiv_limπ_limReductionEquiv_symm]

/-- The comparison preserves the canonical image of the uncompleted algebra. -/
@[simp]
theorem extendedIdealCompletionEquiv_of (a : A) :
    extendedIdealCompletionEquiv I (of I A a) =
      I.extendedIdealToCompletionₐ A a := by
  apply extendedIdealCompletion_ext I
  intro k
  rw [extendedIdealCompletionProjection_extendedIdealCompletionEquiv, eval_of, Submodule.mkQ_apply,
    extendedIdealQuotientEquiv_mk, extendedIdealToCompletionₐ, AlgFiltration.toCompletionₐ_apply,
    extendedIdealCompletionProjection_toCompletion]

/-- The inverse comparison has the prescribed positive-order module projections. -/
@[simp]
theorem eval_extendedIdealCompletionEquiv_symm (k : ℕ)
    (x : I.extendedIdealCompletion A) :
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
  rw [LinearEquiv.apply_symm_apply, extendedIdealCompletionEquiv_of,
    extendedIdealToCompletionₐ, AlgFiltration.toCompletionₐ_apply]

/-- The extended-ideal completion is adically complete over a finitely generated scalar ideal. -/
theorem isAdicComplete_extendedIdealCompletion (hI : I.FG) :
    IsAdicComplete I (I.extendedIdealCompletion A) := by
  let : IsAdicComplete I (AdicCompletion I A) := AdicCompletion.isAdicComplete hI
  let e := I.extendedIdealCompletionEquiv (A := A)
  exact {
    toIsHausdorff := IsHausdorff.of_injective I e.symm.toLinearMap e.symm.injective
    toIsPrecomplete := IsPrecomplete.of_surjective I e.toLinearMap e.surjective }

/-- The finite-order projection kills exactly the extended ideal power in the completion. -/
theorem ker_extendedIdealCompletionProjection (hI : I.FG) (k : ℕ) :
    RingHom.ker (extendedIdealCompletionProjection (A := A) I k :
        I.extendedIdealCompletion A →+* A ⧸ (I.map (algebraMap R A)) ^ (k + 1)) =
      (I.map (algebraMap R (I.extendedIdealCompletion A))) ^ (k + 1) := by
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
  simpa only [RingHom.mem_ker, RingHom.coe_coe, LinearMap.mem_ker, Submodule.restrictScalars_mem,
    AlgHom.toLinearMap_apply] using
    (congrArg (fun N : Submodule R _ => x ∈ N) h.symm).to_iff

/-- Reduction of the completed algebra by an extended ideal power is the same as reduction of
the original algebra by that power. -/
def extendedIdealCompletionQuotientEquiv (hI : I.FG) (k : ℕ) :
    (I.extendedIdealCompletion A ⧸
      (I.map (algebraMap R (I.extendedIdealCompletion A))) ^ (k + 1)) ≃ₐ[R]
        A ⧸ (I.map (algebraMap R A)) ^ (k + 1) :=
  (Ideal.quotientEquivAlgOfEq R (ker_extendedIdealCompletionProjection (A := A) I hI k).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective
      (extendedIdealCompletionProjection_surjective (A := A) I k))

/-- Reduction of a completed element is its corresponding finite projection. -/
@[simp]
theorem extendedIdealCompletionQuotientEquiv_mk (hI : I.FG) (k : ℕ)
    (x : I.extendedIdealCompletion A) :
    extendedIdealCompletionQuotientEquiv (A := A) I hI k (Ideal.Quotient.mk _ x) =
      extendedIdealCompletionProjection I k x := by
  rw [extendedIdealCompletionQuotientEquiv, AlgEquiv.trans_apply,
    Ideal.quotientEquivAlgOfEq_mk, Ideal.quotientKerAlgEquivOfSurjective_mk]

/-- The inverse finite quotient comparison sends an ordinary class to the class of its
canonical image in the completion. -/
@[simp]
theorem extendedIdealCompletionQuotientEquiv_symm_mk (hI : I.FG) (k : ℕ) (a : A) :
    (extendedIdealCompletionQuotientEquiv (A := A) I hI k).symm (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (I.extendedIdealToCompletionₐ A a) := by
  apply (extendedIdealCompletionQuotientEquiv (A := A) I hI k).injective
  rw [AlgEquiv.apply_symm_apply, extendedIdealCompletionQuotientEquiv_mk,
    extendedIdealToCompletionₐ, AlgFiltration.toCompletionₐ_apply,
    extendedIdealCompletionProjection_toCompletion]

/-- Finite quotient comparison commutes with reduction on the completed and original algebras. -/
@[simp]
theorem extendedIdealCompletionQuotientEquiv_factor (hI : I.FG) {k l : ℕ} (h : k ≤ l)
    (x : I.extendedIdealCompletion A ⧸
      (I.map (algebraMap R (I.extendedIdealCompletion A))) ^ (l + 1)) :
    extendedIdealCompletionQuotientEquiv I hI k
      (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.add_le_add_right h 1)) x) =
      Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.add_le_add_right h 1))
        (extendedIdealCompletionQuotientEquiv I hI l x) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.factor_mk, extendedIdealCompletionQuotientEquiv_mk,
    extendedIdealCompletionQuotientEquiv_mk]
  exact (factor_extendedIdealCompletionProjection I h x).symm

/-- Reducing the completion modulo the extended ideal itself recovers the reduction of `A`: the
case of order zero of `Ideal.extendedIdealCompletionQuotientEquiv`, with the first powers
omitted. -/
def extendedIdealCompletionReductionEquiv (hI : I.FG) :
    (I.extendedIdealCompletion A ⧸ I.map (algebraMap R (I.extendedIdealCompletion A))) ≃ₐ[R]
      A ⧸ I.map (algebraMap R A) :=
  (Ideal.quotientEquivAlgOfEq R (by rw [zero_add, Submodule.pow_one])).trans <|
    (extendedIdealCompletionQuotientEquiv (A := A) I hI 0).trans <|
      Ideal.quotientEquivAlgOfEq R (by rw [zero_add, Submodule.pow_one])

/-- The reduction of the completion sends the class of the canonical image of `a` to the class
of `a`. -/
@[simp]
theorem extendedIdealCompletionReductionEquiv_mk_toCompletion (hI : I.FG) (a : A) :
    extendedIdealCompletionReductionEquiv (A := A) I hI
        (Ideal.Quotient.mk _ ((I.map (algebraMap R A)).algFiltration.toCompletion a)) =
      Ideal.Quotient.mk _ a := by
  rw [extendedIdealCompletionReductionEquiv, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    Ideal.quotientEquivAlgOfEq_mk, extendedIdealCompletionQuotientEquiv_mk,
    extendedIdealCompletionProjection_toCompletion, Ideal.quotientEquivAlgOfEq_mk]

/-- The inverse of the reduction of the completion sends the class of `a` to the class of its
canonical image. -/
@[simp]
theorem extendedIdealCompletionReductionEquiv_symm_mk (hI : I.FG) (a : A) :
    (extendedIdealCompletionReductionEquiv (A := A) I hI).symm (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ ((I.map (algebraMap R A)).algFiltration.toCompletion a) := by
  rw [AlgEquiv.symm_apply_eq, extendedIdealCompletionReductionEquiv_mk_toCompletion]

/-! ### Extension of algebra maps into complete algebras -/

section Extension

variable {B : Type*} [Ring B] [Algebra R B]

/-- The canonical map of an `I`-adically complete algebra into its extended-ideal completion is
bijective. -/
theorem extendedIdealToCompletionₐ_bijective [IsAdicComplete I B] :
    Function.Bijective (I.extendedIdealToCompletionₐ B) := by
  have h : ⇑(I.extendedIdealToCompletionₐ B) = extendedIdealCompletionEquiv I ∘ of I B :=
    funext fun b => (extendedIdealCompletionEquiv_of I b).symm
  rw [h]
  exact (extendedIdealCompletionEquiv I).bijective.comp (of_bijective I B)

/-- An `I`-adically complete algebra is its own extended-ideal completion. -/
def extendedIdealToCompletionAlgEquiv [IsAdicComplete I B] :
    B ≃ₐ[R] I.extendedIdealCompletion B :=
  AlgEquiv.ofBijective (I.extendedIdealToCompletionₐ B) (extendedIdealToCompletionₐ_bijective I)

/-- The identification of a complete algebra with its completion is the canonical map. -/
@[simp]
theorem extendedIdealToCompletionAlgEquiv_apply [IsAdicComplete I B] (b : B) :
    I.extendedIdealToCompletionAlgEquiv b = I.extendedIdealToCompletionₐ B b := (rfl)

/-- The extension of an algebra map `f : A → B` into an `I`-adically complete algebra to the
extended-ideal completion of `A`: the induced map of completions, followed by the inverse of the
identification of `B` with its own completion. -/
def extendedIdealCompletionExtension [IsAdicComplete I B] (f : A →ₐ[R] B) :
    I.extendedIdealCompletion A →ₐ[R] B :=
  (I.extendedIdealToCompletionAlgEquiv (B := B)).symm.toAlgHom.comp
    (I.extendedIdealCompletionMap f)

/-- The canonical image of the extension of `f` in the completion of `B` is the induced map of
completions. -/
@[simp]
theorem toCompletion_extendedIdealCompletionExtension [IsAdicComplete I B]
    (f : A →ₐ[R] B) (x : I.extendedIdealCompletion A) :
    (I.map (algebraMap R B)).algFiltration.toCompletion (I.extendedIdealCompletionExtension f x) =
      I.extendedIdealCompletionMap f x := by
  rw [← AlgFiltration.toCompletionₐ_apply (R := R)]
  exact I.extendedIdealToCompletionAlgEquiv.apply_symm_apply (I.extendedIdealCompletionMap f x)

/-- The extension of `f` agrees with `f` on the image of `A`. -/
@[simp]
theorem extendedIdealCompletionExtension_toCompletion [IsAdicComplete I B] (f : A →ₐ[R] B)
    (a : A) :
    I.extendedIdealCompletionExtension f ((I.map (algebraMap R A)).algFiltration.toCompletion a) =
      f a := by
  rw [extendedIdealCompletionExtension, AlgHom.comp_apply,
    extendedIdealCompletionMap_toCompletion, ← AlgFiltration.toCompletionₐ_apply (R := R)]
  exact I.extendedIdealToCompletionAlgEquiv.symm_apply_apply (f a)

/-- The extension of `f` restricts to `f` along the canonical map. -/
@[simp]
theorem extendedIdealCompletionExtension_comp_toCompletionₐ [IsAdicComplete I B]
    (f : A →ₐ[R] B) :
    (I.extendedIdealCompletionExtension f).comp (I.extendedIdealToCompletionₐ A) = f :=
  AlgHom.ext fun a => by
    rw [AlgHom.comp_apply, extendedIdealToCompletionₐ, AlgFiltration.toCompletionₐ_apply,
      extendedIdealCompletionExtension_toCompletion]

/-- Modulo each power of the extended ideal of `B`, the extension of `f` is `f` applied to the
corresponding finite-order projection: the extension is continuous. -/
@[simp]
theorem mk_extendedIdealCompletionExtension [IsAdicComplete I B] (f : A →ₐ[R] B) (k : ℕ)
    (x : I.extendedIdealCompletion A) :
    Ideal.Quotient.mk _ (I.extendedIdealCompletionExtension f x) =
      Ideal.quotientMapₐ _ f (map_algebraMap_pow_le_comap I f (k + 1))
        (extendedIdealCompletionProjection I k x) := by
  rw [← extendedIdealCompletionProjection_extendedIdealCompletionMap,
    ← toCompletion_extendedIdealCompletionExtension, extendedIdealCompletionProjection_toCompletion]

/-- Over a finitely generated ideal, algebra maps from the extended-ideal completion into an
`I`-adically separated algebra are determined by their restrictions along the canonical map.
Finite generation makes every such algebra map continuous: the kernels of the finite-order
projections are the powers of the extended ideal of the completion. -/
theorem extendedIdealCompletion_algHom_ext (hI : I.FG) [IsHausdorff I B]
    {g₁ g₂ : I.extendedIdealCompletion A →ₐ[R] B}
    (h : g₁.comp (I.extendedIdealToCompletionₐ A) = g₂.comp (I.extendedIdealToCompletionₐ A)) :
    g₁ = g₂ := by
  ext x
  rw [← sub_eq_zero]
  refine IsHausdorff.haus' (I := I) _ fun n => SModEq.zero.mpr ?_
  rw [pow_smul_top_eq_restrictScalars_map_pow, Submodule.restrictScalars_mem]
  cases n with
  | zero => rw [Submodule.pow_zero, one_eq_top]; exact Submodule.mem_top
  | succ k =>
    -- `x` agrees with the image of some `a : A` modulo the `(k + 1)`-st extended ideal power.
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (extendedIdealCompletionProjection I k x)
    have hx : x - I.extendedIdealToCompletionₐ A a ∈
        (I.map (algebraMap R (I.extendedIdealCompletion A))) ^ (k + 1) := by
      rw [← ker_extendedIdealCompletionProjection I hI k, RingHom.mem_ker, RingHom.coe_coe, map_sub,
        extendedIdealToCompletionₐ, AlgFiltration.toCompletionₐ_apply,
        extendedIdealCompletionProjection_toCompletion, ha, sub_self]
    have ha' : g₁ (I.extendedIdealToCompletionₐ A a) = g₂ (I.extendedIdealToCompletionₐ A a) :=
      AlgHom.congr_fun h a
    rw [← sub_sub_sub_cancel_right (g₁ x) (g₂ x) (g₁ (I.extendedIdealToCompletionₐ A a)),
      ← map_sub, ha', ← map_sub]
    exact sub_mem (map_algebraMap_pow_le_comap I g₁ (k + 1) hx)
      (map_algebraMap_pow_le_comap I g₂ (k + 1) hx)

/-- **Uniqueness of the extension.** Over a finitely generated ideal, an algebra map from the
extended-ideal completion into an `I`-adically complete algebra restricts to `f` along the
canonical map exactly when it is the extension of `f`. -/
theorem extendedIdealCompletionExtension_unique (hI : I.FG) [IsAdicComplete I B]
    (f : A →ₐ[R] B) (g : I.extendedIdealCompletion A →ₐ[R] B) :
    g.comp (I.extendedIdealToCompletionₐ A) = f ↔ g = I.extendedIdealCompletionExtension f := by
  refine ⟨fun hg => extendedIdealCompletion_algHom_ext I hI ?_, fun hg => ?_⟩ <;>
    rw [hg, extendedIdealCompletionExtension_comp_toCompletionₐ]

/-- Extending `g` after the induced map of completions of `f` is the extension of `g ∘ f`. -/
@[simp]
theorem extendedIdealCompletionExtension_comp_extendedIdealCompletionMap [IsAdicComplete I B]
    {C : Type*} [Ring C] [Algebra R C] (g : C →ₐ[R] B) (f : A →ₐ[R] C) :
    (I.extendedIdealCompletionExtension g).comp (I.extendedIdealCompletionMap f) =
      I.extendedIdealCompletionExtension (g.comp f) := by
  rw [extendedIdealCompletionExtension, extendedIdealCompletionExtension,
    extendedIdealCompletionMap_comp, AlgHom.comp_assoc]

end Extension

/-! ### Noetherianity -/

/-- **Noetherianity of the completion of a noncommutative algebra.** For a finitely generated ideal
`I` of `R`, the completion of an `R`-algebra `A` along the powers of the extended ideal is left
Noetherian as soon as `A ⧸ I A` is left Noetherian, in particular when `A` is. -/
theorem isNoetherianRing_extendedIdealCompletion (hI : I.FG)
    [IsNoetherianRing (A ⧸ I.map (algebraMap R A))] :
    IsNoetherianRing (I.extendedIdealCompletion A) :=
  have := I.isAdicComplete_extendedIdealCompletion (A := A) hI
  have := isNoetherianRing_of_ringEquiv _
    (extendedIdealCompletionReductionEquiv (A := A) I hI).symm.toRingEquiv
  isNoetherianRing_of_isAdicComplete_algebra I _ hI

/-- For a finitely generated ideal `I` of `R`, the completion of an `R`-algebra `A` along the
powers of the extended ideal is right Noetherian as soon as `A ⧸ I A` is right Noetherian. -/
theorem isNoetherianRing_mulOpposite_extendedIdealCompletion (hI : I.FG)
    [IsNoetherianRing (A ⧸ I.map (algebraMap R A))ᵐᵒᵖ] :
    IsNoetherianRing (I.extendedIdealCompletion A)ᵐᵒᵖ :=
  have := I.isAdicComplete_extendedIdealCompletion (A := A) hI
  have := isNoetherianRing_of_ringEquiv _
    (RingEquiv.op (extendedIdealCompletionReductionEquiv (A := A) I hI).symm.toRingEquiv)
  isNoetherianRing_mulOpposite_of_isAdicComplete_algebra I _ hI

end Ideal
