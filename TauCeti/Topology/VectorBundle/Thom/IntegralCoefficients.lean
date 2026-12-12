/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.EulerClass
public import TauCeti.AlgebraicTopology.Singular.Coefficients.ULift
public import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import TauCeti.AlgebraicTopology.Cohomology.Relative
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# Integral Thom classes from `ULift ℤ` coefficients

Thom classes of oriented real vector bundles
(`TauCeti.VectorBundleOrientation.thomClass`) and their Euler classes are built with chain and
value coefficients `ULift ℤ`, while the integral Poincaré duality and intersection pairing of
closed manifolds, through which tubes compute self-intersections
(`TauCeti.intersectionForm_self_eq_singularKronecker_eulerClass_tubeShriek`), use the coefficients
`ℤ`. This file carries Thom classes across the isomorphism `ULift ℤ ≅ ℤ`
(`TauCeti.uliftIntIso`).

* For a topological pair `P`, `TopPair.uliftIntCoeffMap` changes the chain coefficients and the
  values of `Hⁿ(P; ULift ℤ)` to `ℤ`. It is an isomorphism and commutes with the maps induced by
  maps of pairs (`TopPair.singularCohomologyMap_comp_uliftIntCoeffMap`).
* It sends Thom classes to Thom classes (`TauCeti.IsThomClass.uliftIntCoeffMap`), and the Euler
  class of the image, read back on chains with coefficients `ULift ℤ`, is the Euler class of the
  original class with values read in `ℤ`
  (`TauCeti.singularCohomologyChainCoefficientMap_eulerClass_uliftIntCoeffMap`). Together with
  `TauCeti.HomologicalOrientation.evalFundamentalClass_singularCohomologyChainCoefficientMap` this
  computes the integral Euler number of the image on the integral fundamental class of a closed
  oriented base as the Euler number of the original class
  (`TauCeti.singularKronecker_eulerClass_uliftIntCoeffMap_intFundamentalClass`).
* The cohomology of `ModuleCat ℤ` can be read with two `ℤ`-linear structures, that of a category of
  modules and that of a preadditive category. For integral classes the Thom class condition and the
  Kronecker pairing of the Euler class do not depend on this choice
  (`TauCeti.isThomClass_eqToHom`, `TauCeti.singularKronecker_eulerClass_eqToHom`).
-/

public section

noncomputable section

open Bundle CategoryTheory MonoidalCategory Module AlgebraicTopology

namespace TopPair

open TauCeti

section Coefficients

variable (P : TopPair.{0}) (n : ℕ)

/-- **Integral coefficients for a relative class.** The map `Hⁿ(P; ULift ℤ) ⟶ Hⁿ(P; ℤ)` changing
both the chain coefficients and the values of relative singular cohomology along the isomorphism
`ULift ℤ ≅ ℤ` (`TauCeti.uliftIntIso`). It is an isomorphism. -/
def uliftIntCoeffMap :
    P.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) n ⟶
      P.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) n :=
  P.singularCohomologyChainCoefficientMap ℤ _ uliftIntIso.inv n ≫
    HomologicalComplex.homologyMap
      ((P.singularChainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObjMap ℤ uliftIntIso.hom) n

/-- `TopPair.uliftIntCoeffMap` changes the chain coefficients along `ℤ ≅ ULift ℤ`, then the values
along `ULift ℤ ≅ ℤ`. -/
theorem uliftIntCoeffMap_def :
    P.uliftIntCoeffMap n = P.singularCohomologyChainCoefficientMap ℤ _ uliftIntIso.inv n ≫
      HomologicalComplex.homologyMap
        ((P.singularChainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObjMap ℤ uliftIntIso.hom) n :=
  (rfl)

variable {P n} in
/-- The change to integral coefficients commutes with the maps induced by maps of pairs. -/
@[reassoc]
theorem singularCohomologyMap_comp_uliftIntCoeffMap {P' : TopPair.{0}} (g : P ⟶ P') :
    TopPair.singularCohomologyMap g n ≫ P.uliftIntCoeffMap n =
      P'.uliftIntCoeffMap n ≫ TopPair.singularCohomologyMap g n := by
  simp only [TopPair.uliftIntCoeffMap]
  rw [TopPair.singularCohomologyChainCoefficientMap_naturality_assoc,
    TopPair.singularCohomologyMap_comp_homologyMap_linearYonedaObjMap, Category.assoc]
  -- The two sides differ only in writing the coefficients `ℤ` of the last map as
  -- `𝟙_ (ModuleCat ℤ)` or as `ModuleCat.of ℤ ℤ`, which are equal by definition.
  rfl

/-- The change to integral coefficients is an isomorphism, with inverse the change back along
`ℤ ≅ ULift ℤ`. -/
instance : IsIso (P.uliftIntCoeffMap n) := by
  refine ⟨⟨HomologicalComplex.homologyMap
      ((P.singularChainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObjMap ℤ uliftIntIso.inv) n ≫
      P.singularCohomologyChainCoefficientMap ℤ _ uliftIntIso.hom n, ?_, ?_⟩⟩
  · simp only [TopPair.uliftIntCoeffMap, Category.assoc]
    rw [← HomologicalComplex.homologyMap_comp_assoc, ← ChainComplex.linearYonedaObjMap_comp,
      Iso.hom_inv_id, ChainComplex.linearYonedaObjMap_id, HomologicalComplex.homologyMap_id,
      Category.id_comp, ← TopPair.singularCohomologyChainCoefficientMap_comp, Iso.hom_inv_id,
      TopPair.singularCohomologyChainCoefficientMap_id]
  · simp only [TopPair.uliftIntCoeffMap, Category.assoc]
    rw [← TopPair.singularCohomologyChainCoefficientMap_comp_assoc, Iso.inv_hom_id,
      TopPair.singularCohomologyChainCoefficientMap_id, Category.id_comp,
      ← HomologicalComplex.homologyMap_comp, ← ChainComplex.linearYonedaObjMap_comp,
      Iso.inv_hom_id, ChainComplex.linearYonedaObjMap_id, HomologicalComplex.homologyMap_id]
    -- Both sides are the identity of `Hⁿ(P; ℤ)`, with `ℤ` written as `ModuleCat.of ℤ ℤ` on the
    -- left and as `𝟙_ (ModuleCat ℤ)` on the right; the two are equal by definition.
    rfl

end Coefficients

end TopPair

namespace TauCeti

section ThomCoefficients

variable {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]

omit [∀ b, Module ℝ (E b)] [VectorBundle ℝ F E] in
/-- **Integral Thom classes.** Changing the coefficients of a Thom class along `ULift ℤ ≅ ℤ` gives
a Thom class. -/
theorem IsThomClass.uliftIntCoeffMap {m : ℕ} (hF : finrank ℝ F = m)
    {u : (thomPair F E).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) m}
    (hu : IsThomClass F E (hF ▸ u)) :
    IsThomClass F E (hF ▸ (thomPair F E).uliftIntCoeffMap m u) := by
  subst hF
  refine isThomClass_iff.2 ⟨(isThomClass_iff.1 hu).1, fun b ↦ ?_⟩
  have h := ConcreteCategory.congr_hom (TopPair.singularCohomologyMap_comp_uliftIntCoeffMap
    (n := finrank ℝ F) (fiberThomPairMap F E b)) u
  simp only [ConcreteCategory.comp_apply] at h
  rw [← h]
  set φ := (TopPair.ofSubset (X := TopCat.of (E b)) ({0}ᶜ : Set (E b))).uliftIntCoeffMap
    (finrank ℝ F)
  have hm := congrArg (Submodule.map φ.hom) ((isThomClass_iff.1 hu).2 b)
  rw [Submodule.map_span, Set.image_singleton, Submodule.map_top] at hm
  exact hm.trans (LinearMap.range_eq_top.2 (asIso φ).toLinearEquiv.surjective)

/-- **The Euler class under the change to integral coefficients.** For a relative class `u` with
coefficients `ULift ℤ`, the Euler class of its integral image `TopPair.uliftIntCoeffMap u`, read
back on chains with coefficients `ULift ℤ`, is the Euler class of `u` with its values read in `ℤ`
along `ULift ℤ ≅ ℤ`. -/
theorem singularCohomologyChainCoefficientMap_eulerClass_uliftIntCoeffMap (n : ℕ)
    (u : (thomPair F E).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n) :
    (TopCat.of B).singularCohomologyChainCoefficientMap ℤ (ModuleCat.of ℤ ℤ) uliftIntIso.hom n
        (eulerClass (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E n
          ((thomPair F E).uliftIntCoeffMap n u)) =
      (TopCat.of B).singularCohomologyValueMap ℤ uliftIntIso.hom n
        (eulerClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E n u) := by
  -- The Euler class is restriction to the total space followed by pull-back along the zero
  -- section; both commute with the changes of chain coefficients and of values, and the two
  -- changes of chain coefficients cancel.
  have key : (thomPair F E).uliftIntCoeffMap n ≫
      eulerClass (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E n ≫
        (TopCat.of B).singularCohomologyChainCoefficientMap ℤ (ModuleCat.of ℤ ℤ) uliftIntIso.hom n =
      eulerClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E n ≫
        (TopCat.of B).singularCohomologyValueMap ℤ uliftIntIso.hom n := by
    simp only [eulerClass_def, Category.assoc, TopPair.uliftIntCoeffMap]
    -- The integral coefficients appear both as `𝟙_ (ModuleCat ℤ)` (in `eulerClass` and the target
    -- of `TopPair.uliftIntCoeffMap`) and as `ModuleCat.of ℤ ℤ` (in the unfolded coefficient maps).
    -- The two are equal by definition but not syntactically, so the next two rewrites are `erw`s,
    -- matching lemmas stated with `ModuleCat.of ℤ ℤ` against composites whose intermediate objects
    -- are written `𝟙_ (ModuleCat ℤ)`.
    erw [TopCat.singularCohomologyChainCoefficientMap_naturality (zeroSectionHom F E) ℤ
      (ModuleCat.of ℤ ℤ) uliftIntIso.hom n]
    erw [TopPair.singularCohomologyπ_comp_singularCohomologyChainCoefficientMap_assoc (thomPair F E)
      ℤ (ModuleCat.of ℤ ℤ) uliftIntIso.hom n]
    rw [TopPair.homologyMap_linearYonedaObjMap_comp_singularCohomologyChainCoefficientMap_assoc
      (thomPair F E) ℤ uliftIntIso.hom uliftIntIso.hom n,
      ← TopPair.singularCohomologyChainCoefficientMap_comp_assoc, Iso.hom_inv_id,
      TopPair.singularCohomologyChainCoefficientMap_id, Category.id_comp,
      ← TopPair.singularCohomologyπ_comp_homologyMap_linearYonedaObjMap_assoc (thomPair F E) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) uliftIntIso.hom n]
    -- The rest commutes the change of values with the pull-back along the zero section.
    have h := TopCat.singularCohomologyValueMap_naturality (R := ModuleCat.of ℤ (ULift.{0} ℤ))
      (zeroSectionHom F E) ℤ uliftIntIso.hom n
    exact congrArg (fun φ ↦ (thomPair F E).singularCohomologyπ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n ≫ φ) h.symm
  exact ConcreteCategory.congr_hom key u

/-- **The integral Euler number of a class with coefficients `ULift ℤ`.** On a closed oriented base
of dimension `m`, the Euler class of the integral image `TopPair.uliftIntCoeffMap u` of a relative
class `u` of degree `m`, paired with the integral fundamental class, is the evaluation of the Euler
class of `u` on the fundamental class, read in `ℤ`. -/
theorem singularKronecker_eulerClass_uliftIntCoeffMap_intFundamentalClass [T2Space B]
    [CompactSpace B] {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [ChartedSpace G B] {m : ℕ} (o : HomologicalOrientation B G m) (hm : finrank ℝ G = m)
    (u : (thomPair F E).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) m) :
    ((TopCat.of B).singularKronecker ℤ m
        (eulerClass (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E m
          ((thomPair F E).uliftIntCoeffMap m u))).hom (o.intFundamentalClass hm) =
      (o.evalFundamentalClass hm (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id B)
        (eulerClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E m
          u)).down := by
  rw [← uliftIntIso_hom_apply,
    ← HomologicalOrientation.evalFundamentalClass_singularCohomologyValueMap,
    ← singularCohomologyChainCoefficientMap_eulerClass_uliftIntCoeffMap,
    HomologicalOrientation.evalFundamentalClass_singularCohomologyChainCoefficientMap,
    TopCat.ofHom_id, TopCat.singularCohomologyMap_id, ConcreteCategory.id_apply,
    HomologicalOrientation.intFundamentalClass_def, ← uliftIntHomologyIso_hom]
  -- Both sides pair the same class with `(uliftIntHomologyIso B m).hom [B]`; they differ only in
  -- writing the chain coefficients `ℤ` of the Kronecker pairing as `𝟙_ (ModuleCat ℤ)` (left) or
  -- as `ModuleCat.of ℤ ℤ` (right, from
  -- `HomologicalOrientation.evalFundamentalClass_singularCohomologyChainCoefficientMap`), which
  -- are equal by definition.
  rfl

section LinearTransport

variable (L₁ L₂ : Linear ℤ (ModuleCat.{0} ℤ)) (h : L₁ = L₂) {m : ℕ} (hF : finrank ℝ F = m)

omit [∀ b, Module ℝ (E b)] [VectorBundle ℝ F E] in
/-- The Thom class condition for integral classes does not depend on how the `ℤ`-linear structure
of `ModuleCat ℤ` is presented. -/
theorem isThomClass_eqToHom
    (x : letI := L₁; (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) m)
    (hx : letI := L₁; IsThomClass F E (hF ▸ x)) :
    letI := L₂; IsThomClass F E (hF ▸ eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
      letI := L; (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
        (𝟙_ (ModuleCat.{0} ℤ)) m) h) x) := by
  subst h
  simpa using hx

/-- The Kronecker pairing of the Euler class of an integral class does not depend on how the
`ℤ`-linear structure of `ModuleCat ℤ` is presented. -/
theorem singularKronecker_eulerClass_eqToHom
    (x : letI := L₁; (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) m)
    (y : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj
      (𝟙_ (ModuleCat.{0} ℤ))).obj (TopCat.of B)) :
    (letI := L₂; ((TopCat.of B).singularKronecker ℤ m
      (eulerClass (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E m
        (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
          letI := L; (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
            (𝟙_ (ModuleCat.{0} ℤ)) m) h) x))).hom y) =
      letI := L₁; ((TopCat.of B).singularKronecker ℤ m
        (eulerClass (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E m x)).hom y := by
  subst h
  simp

end LinearTransport

end ThomCoefficients

end TauCeti
