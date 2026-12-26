/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.EulerClass
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup
public import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup.ULift
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import TauCeti.AlgebraicTopology.Cohomology.Relative.ULift
public import TauCeti.Topology.VectorBundle.Orientation.ThomClass
public import TauCeti.Topology.VectorBundle.Thom.Tube.Basic

/-!
# Integral Thom classes from `ULift ℤ` coefficients

Thom classes of oriented real vector bundles
(`TauCeti.VectorBundleOrientation.thomClass`) and their Euler classes are built with chain and
value coefficients `ULift ℤ`, while the integral Poincaré duality and intersection pairing of
closed manifolds, through which tubes compute self-intersections
(`TauCeti.intersectionForm_self_eq_singularKronecker_eulerClass_tubeShriek`), use the coefficients
`ℤ`. This file carries Thom classes across the isomorphism `ULift ℤ ≅ ℤ`
(`TauCeti.uliftIntIso`).

* For a topological pair `P`, the isomorphism `TopPair.uliftIntCoeffMap` changes the chain
  coefficients and the values of `Hⁿ(P; ULift ℤ)` to `ℤ`. It sends Thom classes to Thom classes
  (`TauCeti.IsThomClass.uliftIntCoeffMap`), and the Euler class of the image, read back on chains
  with coefficients `ULift ℤ`, is the Euler class of the original class with values read in `ℤ`
  (`TauCeti.singularCohomologyChainCoefficientMap_eulerClass_uliftIntCoeffMap`). Together with
  `TauCeti.HomologicalOrientation.evalFundamentalClass_singularCohomologyChainCoefficientMap` this
  computes the integral Euler number of the image on the integral fundamental class of a closed
  oriented base as the Euler number of the original class
  (`TauCeti.singularKronecker_eulerClass_uliftIntCoeffMap_intFundamentalClass`). For the Thom class
  of an orientation, the Euler class of the image is the Euler class of the orientation read in
  `ℤ` (`TauCeti.VectorBundleOrientation.singularCohomologyValueMap_eulerClass`).
* For a tube `Φ : E → X` around `f : B → X`, the tubular extension of the integral image commutes
  with the change of coefficients in the same way
  (`TauCeti.singularCohomologyChainCoefficientMap_tubeExtension_uliftIntCoeffMap`). So its
  Kronecker pairing with the image `g_*[N]_ℤ` of the integral fundamental class of a closed oriented
  manifold under a map `g : N → X` is the evaluation of the tubular extension of the original class
  on `g_*[N]`, read in `ℤ` (`TauCeti.singularKronecker_tubeExtension_uliftIntCoeffMap`). When `g`
  meets the core in finitely many points, that evaluation is the sum of the local terms of `g` there
  (`TauCeti.HomologicalOrientation.evalFundamentalClass_tubeExtension_eq_sum_localEval`).
* The cohomology of `ModuleCat ℤ` can be read with two `ℤ`-linear structures, that of a category of
  modules and that of a preadditive category. For integral classes the Thom class condition and the
  Kronecker pairings of the Euler class and of a tubular extension do not depend on this choice
  (`TauCeti.isThomClass_eqToHom`, `TauCeti.singularKronecker_eulerClass_eqToHom`,
  `TauCeti.singularKronecker_tubeExtension_eqToHom`), and the Euler class and the tubular extension
  are transported along with the class (`TauCeti.eulerClass_eqToHom`,
  `TauCeti.tubeExtension_eqToHom`).
* **Absolute classes.** A class of `Hⁿ(X; ULift ℤ)` is read in unit coefficients, the coefficients
  of integral Poincaré duality, by `TopCat.uliftIntegralCohomologyEquiv`. For the tubular extension
  of a class `u` this is the tubular extension of the integral image of `u`
  (`TauCeti.uliftIntegralCohomologyEquiv_tubeExtension`). For the Thom class of an orientation `o`
  the integral image is the integral Thom class `TauCeti.VectorBundleOrientation.intThomClass`, a
  Thom class (`TauCeti.VectorBundleOrientation.isThomClass_intThomClass`), so the tubular extension
  of the Thom class of `o`, read in unit coefficients, is the tubular extension of the integral
  Thom class
  (`TauCeti.VectorBundleOrientation.uliftIntegralCohomologyEquiv_tubeExtension_thomClass`).
  This is how classes built from Thom classes of oriented bundles, such as first Chern classes of
  complex lines computed through tubes, enter integral Poincaré duality.

## Main definitions

* `TauCeti.VectorBundleOrientation.intThomClass`: the Thom class of an orientation with chain
  coefficients and values `ℤ`.
-/

public section

noncomputable section

open Bundle CategoryTheory MonoidalCategory Module AlgebraicTopology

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

open TopPair in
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
  -- section; both commute with the changes of chain coefficients and of values.
  have key : (thomPair F E).uliftIntCoeffMap n ≫
      eulerClass (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E n ≫
        (TopCat.of B).singularCohomologyChainCoefficientMap ℤ (ModuleCat.of ℤ ℤ) uliftIntIso.hom n =
      eulerClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E n ≫
        (TopCat.of B).singularCohomologyValueMap ℤ uliftIntIso.hom n := by
    simp only [eulerClass_def, Category.assoc]
    -- The integral coefficients appear both as `𝟙_ (ModuleCat ℤ)` (in `eulerClass`) and as
    -- `ModuleCat.of ℤ ℤ` (in the coefficient map). The two are equal by definition but not
    -- syntactically, so this rewrite is an `erw`.
    erw [TopCat.singularCohomologyChainCoefficientMap_naturality (zeroSectionHom F E) ℤ
      (ModuleCat.of ℤ ℤ) uliftIntIso.hom n]
    rw [uliftIntCoeffMap_comp_singularCohomologyπ_comp_singularCohomologyChainCoefficientMap_assoc,
      TopCat.singularCohomologyValueMap_naturality]
  exact ConcreteCategory.congr_hom key u

/-- **The integral Euler class of an oriented bundle.** For an orientation `o` of a bundle of rank
`n + 1`, the Euler class `e(E, o)`, formed with coefficients `ULift ℤ` and read in the unit
coefficients `ℤ`, is the Euler class of the integral image `TopPair.uliftIntCoeffMap` of the Thom
class of `o`, read back on chains with coefficients `ULift ℤ`. -/
theorem VectorBundleOrientation.singularCohomologyValueMap_eulerClass {n : ℕ}
    (o : VectorBundleOrientation F E (Fin (n + 1))) (hF : finrank ℝ F = n + 1) :
    (TopCat.of B).singularCohomologyValueMap ℤ integralCoeffIso.hom (n + 1) (o.eulerClass hF) =
      (TopCat.of B).singularCohomologyChainCoefficientMap ℤ (ModuleCat.of ℤ ℤ) uliftIntIso.hom
        (n + 1) (TauCeti.eulerClass (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E (n + 1)
          ((thomPair F E).uliftIntCoeffMap (n + 1) (o.thomClass hF))) := by
  rw [VectorBundleOrientation.eulerClass_def, ← uliftIntIso_hom_eq_integralCoeffIso_hom]
  exact (singularCohomologyChainCoefficientMap_eulerClass_uliftIntCoeffMap (n + 1)
    (o.thomClass hF)).symm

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
  rw [← o.uliftIntHomologyIso_hom_fundamentalClass hm, ← o.mapFundamentalClass_id hm]
  exact o.singularKronecker_uliftIntHomologyIso_hom_mapFundamentalClass hm _ _ _
    (singularCohomologyChainCoefficientMap_eulerClass_uliftIntCoeffMap m u)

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

/-- The Euler class of an integral class does not depend on how the `ℤ`-linear structure of
`ModuleCat ℤ` is presented: transporting the class along the change of presentation transports its
Euler class back. -/
theorem eulerClass_eqToHom
    (x : letI := L₁; (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) m) :
    (letI := L₁; eulerClass (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E m x) =
      eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦ letI := L;
        (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) m) h.symm)
        (letI := L₂; eulerClass (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E m
          (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦ letI := L;
            (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) m) h)
            x)) := by
  subst h
  simp

end LinearTransport

end ThomCoefficients

section TubeCoefficients

variable {B : Type} [TopologicalSpace B] {F : Type*} {E : B → Type} [∀ b, Zero (E b)]
  [TopologicalSpace (TotalSpace F E)] {X : Type} [TopologicalSpace X] {f : C(B, X)}
  {Φ : C(TotalSpace F E, X)} (hΦ : Topology.IsOpenEmbedding Φ)
  (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hf : IsClosed (Set.range f))

/-- **The tubular extension under the change to integral coefficients.** For a tube `Φ` around
`f : B → X` and a class `u ∈ Hⁿ(E, E₀; ULift ℤ)`, the tubular extension of its integral image
`TopPair.uliftIntCoeffMap u`, read back on chains with coefficients `ULift ℤ`, is the tubular
extension of `u` with its values read in `ℤ` along `ULift ℤ ≅ ℤ`. -/
theorem singularCohomologyChainCoefficientMap_tubeExtension_uliftIntCoeffMap (n : ℕ)
    (u : (thomPair F E).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n) :
    (TopCat.of X).singularCohomologyChainCoefficientMap ℤ (ModuleCat.of ℤ ℤ) uliftIntIso.hom n
        (tubeExtension (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E hΦ hΦf hf n
          ((thomPair F E).uliftIntCoeffMap n u)) =
      (TopCat.of X).singularCohomologyValueMap ℤ uliftIntIso.hom n
        (tubeExtension (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E hΦ hΦf
          hf n u) := by
  -- The change of coefficients commutes with the excision isomorphism of the tube, hence with its
  -- inverse, and then with the map to absolute cohomology.
  have hinv : (thomPair F E).uliftIntCoeffMap n ≫
      (tubeCohomologyIso (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E hΦ hΦf hf n).inv =
      (tubeCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E hΦ
        hΦf hf n).inv ≫
        (TopPair.ofSubset (X := TopCat.of X) (Set.range f)ᶜ).uliftIntCoeffMap n := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, tubeCohomologyIso_hom,
      tubeCohomologyIso_hom, TopPair.singularCohomologyMap_comp_uliftIntCoeffMap]
  have key : (thomPair F E).uliftIntCoeffMap n ≫
      tubeExtension (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E hΦ hΦf hf n ≫
        (TopCat.of X).singularCohomologyChainCoefficientMap ℤ (ModuleCat.of ℤ ℤ)
          uliftIntIso.hom n =
      tubeExtension (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E hΦ hΦf
          hf n ≫ (TopCat.of X).singularCohomologyValueMap ℤ uliftIntIso.hom n := by
    rw [tubeExtension_def, tubeExtension_def, Category.assoc, ← Category.assoc _ _ (_ ≫ _), hinv,
      Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) (TopPair.ofSubset (X := TopCat.of X) (Set.range f)ᶜ
      |>.uliftIntCoeffMap_comp_singularCohomologyπ_comp_singularCohomologyChainCoefficientMap n)
  exact ConcreteCategory.congr_hom key u

/-- **The integral pairing of a tubular extension with the image of a fundamental class.** Let
`N` be a closed oriented `n`-manifold and `g : N → X` continuous. For a tube `Φ` around `f` and a
class `u ∈ Hⁿ(E, E₀; ULift ℤ)`, the tubular extension of the integral image
`TopPair.uliftIntCoeffMap u` pairs with `g_*[N]`, read with chain coefficients `ℤ`, to the
evaluation of the tubular extension of `u` on `g_*[N]`, read in `ℤ`. -/
theorem singularKronecker_tubeExtension_uliftIntCoeffMap {N G : Type} [TopologicalSpace N]
    [T2Space N] [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [ChartedSpace G N] [CompactSpace N] {n : ℕ} (o : HomologicalOrientation N G n)
    (hn : finrank ℝ G = n) (g : C(N, X))
    (u : (thomPair F E).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n) :
    ((TopCat.of X).singularKronecker ℤ n
        (tubeExtension (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E hΦ hΦf hf n
          ((thomPair F E).uliftIntCoeffMap n u))).hom
        ((uliftIntHomologyIso (TopCat.of X) n).hom.hom (o.mapFundamentalClass hn g)) =
      (o.evalFundamentalClass hn (ModuleCat.of ℤ (ULift.{0} ℤ)) g
        (tubeExtension (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E hΦ hΦf
          hf n u)).down :=
  o.singularKronecker_uliftIntHomologyIso_hom_mapFundamentalClass hn g _ _
    (singularCohomologyChainCoefficientMap_tubeExtension_uliftIntCoeffMap hΦ hΦf hf n u)

/-- The Kronecker pairing of the tubular extension of an integral class does not depend on how the
`ℤ`-linear structure of `ModuleCat ℤ` is presented. -/
theorem singularKronecker_tubeExtension_eqToHom (L₁ L₂ : Linear ℤ (ModuleCat.{0} ℤ))
    (h : L₁ = L₂) {n : ℕ}
    (x : letI := L₁; (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) n)
    (y : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (𝟙_ (ModuleCat.{0} ℤ))).obj (TopCat.of X)) :
    (letI := L₂; ((TopCat.of X).singularKronecker ℤ n
      (tubeExtension (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E hΦ hΦf hf n
        (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
          letI := L; (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
            (𝟙_ (ModuleCat.{0} ℤ)) n) h) x))).hom y) =
      letI := L₁; ((TopCat.of X).singularKronecker ℤ n
        (tubeExtension (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E hΦ hΦf hf n x)).hom
          y := by
  subst h
  simp

/-- The tubular extension of an integral class does not depend on how the `ℤ`-linear structure of
`ModuleCat ℤ` is presented: transporting the class along the change of presentation transports its
tubular extension. -/
theorem tubeExtension_eqToHom (L₁ L₂ : Linear ℤ (ModuleCat.{0} ℤ)) (h : L₁ = L₂) {n : ℕ}
    (x : letI := L₁; (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) n) :
    (letI := L₂; tubeExtension (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E hΦ hΦf hf n
      (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
        letI := L; (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
          (𝟙_ (ModuleCat.{0} ℤ)) n) h) x)) =
      eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦ letI := L;
        (TopCat.of X).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) n) h)
        (letI := L₁; tubeExtension (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E hΦ hΦf hf n
          x) := by
  subst h
  simp

/-- **The tubular extension read in unit coefficients.** For a tube `Φ` around `f : B → X` and a
class `u ∈ Hⁿ(E, E₀; ULift ℤ)`, reading the tubular extension of `u` in unit coefficients
(`TopCat.uliftIntegralCohomologyEquiv`) gives the tubular extension of the integral image
`TopPair.uliftIntCoeffMap u`, taken with the `ℤ`-linear structure `ModuleCat.instLinear` of a
category of modules, in which integral Poincaré duality is stated. -/
theorem uliftIntegralCohomologyEquiv_tubeExtension (n : ℕ)
    (u : (thomPair F E).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n) :
    TopCat.uliftIntegralCohomologyEquiv (TopCat.of X) n
        (tubeExtension (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E hΦ hΦf
          hf n u) =
      letI : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear
      tubeExtension (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E hΦ hΦf hf n
        (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
          letI := L; (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
            (𝟙_ (ModuleCat.{0} ℤ)) n) (Subsingleton.elim (α := Linear ℤ (ModuleCat.{0} ℤ))
              Linear.preadditiveIntLinear ModuleCat.instLinear))
          ((thomPair F E).uliftIntCoeffMap n u)) := by
  -- Read the values of the tubular extension in `ℤ`, as the tubular extension of the integral image
  -- with its chains read back with coefficients `ULift ℤ`.
  rw [tubeExtension_eqToHom hΦ hΦf hf _ _ (Subsingleton.elim _ _),
    TopCat.uliftIntegralCohomologyEquiv_apply, TopCat.integralCohomologyEquiv_apply,
    ← uliftIntIso_hom_eq_integralCoeffIso_hom,
    ← singularCohomologyChainCoefficientMap_tubeExtension_uliftIntCoeffMap,
    uliftIntIso_hom_eq_integralCoeffIso_hom]
  -- Move the change of `ℤ`-linear structure past the change of chain coefficients; the two
  -- changes of chain coefficients, along `integralCoeffIso` and back, then cancel.
  have hcoeff := ConcreteCategory.congr_hom
    (TopCat.singularCohomologyChainCoefficientMap_comp_eqToHom (TopCat.of X) ℤ
      Linear.preadditiveIntLinear ModuleCat.instLinear (Subsingleton.elim _ _) (ModuleCat.of ℤ ℤ)
      integralCoeffIso.hom n)
  simp only [ConcreteCategory.comp_apply] at hcoeff
  rw [hcoeff]
  -- The cancellation is taken with the structure `ModuleCat.instLinear` of the goal.
  let _ : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear
  have hx := Iso.hom_inv_id_apply ((TopCat.of X).singularCohomologyChainCoefficientIso ℤ
    (𝟙_ (ModuleCat.{0} ℤ)) integralCoeffIso n)
  simp only [TopCat.singularCohomologyChainCoefficientIso_hom,
    TopCat.singularCohomologyChainCoefficientIso_inv] at hx
  exact hx _

end TubeCoefficients

section IntThomClass

variable {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {n : ℕ} (o : VectorBundleOrientation F E (Fin (n + 1))) (hF : finrank ℝ F = n + 1)

/-- **The integral Thom class of an oriented vector bundle**, with chain coefficients and values
`ℤ`: the image of the Thom class `TauCeti.VectorBundleOrientation.thomClass`, formed with
coefficients `ULift ℤ`, under the change of coefficients `TopPair.uliftIntCoeffMap`, taken with the
`ℤ`-linear structure `ModuleCat.instLinear` of a category of modules, as in integral Poincaré
duality and the shriek map of a tube. It is a Thom class
(`TauCeti.VectorBundleOrientation.isThomClass_intThomClass`). -/
def VectorBundleOrientation.intThomClass :
    letI : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear
    (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) (n + 1) :=
  eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
    letI := L; (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) (n + 1)) (Subsingleton.elim (α := Linear ℤ (ModuleCat.{0} ℤ))
        Linear.preadditiveIntLinear ModuleCat.instLinear))
    ((thomPair F E).uliftIntCoeffMap (n + 1) (o.thomClass hF))

/-- The integral Thom class of `o` is the integral image of its Thom class with coefficients
`ULift ℤ`, read with the `ℤ`-linear structure `ModuleCat.instLinear`. -/
theorem VectorBundleOrientation.intThomClass_def :
    o.intThomClass hF =
      eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
        letI := L; (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
          (𝟙_ (ModuleCat.{0} ℤ)) (n + 1)) (Subsingleton.elim (α := Linear ℤ (ModuleCat.{0} ℤ))
            Linear.preadditiveIntLinear ModuleCat.instLinear))
        ((thomPair F E).uliftIntCoeffMap (n + 1) (o.thomClass hF)) :=
  (rfl)

/-- The integral Thom class of an orientation is a Thom class. -/
theorem VectorBundleOrientation.isThomClass_intThomClass :
    letI : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear
    IsThomClass F E (hF ▸ o.intThomClass hF) :=
  isThomClass_eqToHom _ _ (Subsingleton.elim _ _) hF _
    (IsThomClass.uliftIntCoeffMap hF (o.isThomClass_thomClass hF))

variable {X : Type} [TopologicalSpace X] {f : C(B, X)} {Φ : C(TotalSpace F E, X)}
  (hΦ : Topology.IsOpenEmbedding Φ) (hΦf : ∀ b, Φ (zeroSection F E b) = f b)
  (hf : IsClosed (Set.range f))

/-- **The tubular extension of a Thom class read in unit coefficients.** For a tube `Φ` around
`f : B → X` on an oriented bundle, the tubular extension of the Thom class of the orientation,
formed with coefficients `ULift ℤ` and read in unit coefficients
(`TopCat.uliftIntegralCohomologyEquiv`), is the tubular extension of the integral Thom class. -/
theorem VectorBundleOrientation.uliftIntegralCohomologyEquiv_tubeExtension_thomClass :
    TopCat.uliftIntegralCohomologyEquiv (TopCat.of X) (n + 1)
        (tubeExtension (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) F E hΦ hΦf
          hf (n + 1) (o.thomClass hF)) =
      letI : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear
      tubeExtension (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E hΦ hΦf hf (n + 1)
        (o.intThomClass hF) :=
  uliftIntegralCohomologyEquiv_tubeExtension hΦ hΦf hf (n + 1) (o.thomClass hF)

end IntThomClass

end TauCeti
