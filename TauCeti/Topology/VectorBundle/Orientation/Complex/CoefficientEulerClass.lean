/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.BaseChange
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup.ULift
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FiberwiseEquiv
public import TauCeti.Topology.VectorBundle.Thom.SelfCompleting

/-!
# The Euler class of a complex vector bundle with coefficients in a ring

Let `E → B` be a complex vector bundle of rank `r + 1`, and let `k` be a commutative ring. This
file reads the integral Euler class `e(E) ∈ H²ʳ⁺²(B; ℤ)` (`TauCeti.complexEulerClass`) in
cohomology with coefficients in `k`, as a class `TauCeti.complexEulerClassCoeff` of the cohomology
ring `H*(B; k)`. It is natural under fibrewise isomorphisms
(`TauCeti.complexEulerClassCoeff_eq_singularCohomologyMap_of_fiberwise`) and vanishes on the
complement `E₀` of the zero section
(`TauCeti.singularCohomologyMap_zeroSectionComplProjHom_complexEulerClassCoeff`).

Over a field `K`, the bundle also has Thom classes with coefficients in `K`, and each has an Euler
class. If `e(E)` is a regular element of `H*(B; K)`, then so is the Euler class of every Thom class
of `E` over `K` (`TauCeti.IsThomClass.isRegular_eulerClass_of_isRegular_complexEulerClassCoeff`),
since `e(E)` is a multiple of it by the exactness of the Gysin sequence.

## Main definitions

* `TauCeti.complexEulerClassCoeff`: the Euler class of a complex vector bundle with coefficients
  in `k`.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §12 (the Gysin sequence) and §14 (the Euler class of a complex bundle).
-/

public section

noncomputable section

open Bundle CategoryTheory Module MonoidalCategory

namespace TauCeti

variable {B : Type} [TopologicalSpace B]
  (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℂ F]
  (E : B → Type) [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, Module ℂ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℂ F E]
  {r : ℕ} (hF : finrank ℂ F = r + 1) (k : Type) [CommRing k]

/-- **The Euler class of a complex vector bundle with coefficients in `k`**: the image in
`H²ʳ⁺²(B; k)` of the integral Euler class `TauCeti.complexEulerClass` of a complex vector bundle of
rank `r + 1`. -/
def complexEulerClassCoeff :
    (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} k)) k (𝟙_ (ModuleCat.{0} k))
      (2 * (r + 1)) :=
  (TopCat.of B).singularCohomologyRingCoefficientMap (Int.castRingHom k) (2 * (r + 1))
    ((TopCat.of B).uliftIntegralCohomologyEquiv (2 * (r + 1)) (complexEulerClass F E hF))

/-- The Euler class with coefficients in `k` is the integral Euler class, read in unit coefficients
and mapped along `ℤ → k`. -/
theorem complexEulerClassCoeff_def :
    complexEulerClassCoeff F E hF k =
      (TopCat.of B).singularCohomologyRingCoefficientMap (Int.castRingHom k) (2 * (r + 1))
        ((TopCat.of B).uliftIntegralCohomologyEquiv (2 * (r + 1)) (complexEulerClass F E hF)) :=
  (rfl)

local instance instVectorBundleRealComplexEulerClassCoeff : VectorBundle ℝ F E :=
  VectorBundle.restrictScalars ℝ ℂ F E

/-- **The Euler class vanishes on the complement of the zero section**: its pullback along
`E₀ → B` is zero. -/
theorem singularCohomologyMap_zeroSectionComplProjHom_complexEulerClassCoeff :
    TopCat.singularCohomologyMap (zeroSectionComplProjHom F E) (2 * (r + 1))
      (complexEulerClassCoeff F E hF k) = 0 := by
  have h : TopCat.singularCohomologyMap (zeroSectionComplProjHom F E) (2 * (r + 1))
      (complexEulerClass F E hF) = 0 := by
    rw [complexEulerClass_def, VectorBundleOrientation.eulerClass_def]
    exact (exact_eulerClass_singularCohomologyMap_zeroSectionComplProjHom _ ℤ _ F E
      (2 * r + 1 + 1)).apply_apply_eq_zero _
  rw [complexEulerClassCoeff_def, ← TopCat.singularCohomologyRingCoefficientMap_naturality,
    ← TopCat.uliftIntegralCohomologyEquiv_naturality, h, map_zero, map_zero]

variable {F E k}

/-- **Regularity does not depend on the Thom class.** Let `K` be a field, and suppose that the
Euler class of a complex vector bundle `E` is a regular element of `H*(B; K)`. Then the Euler class
of every Thom class of `E` with coefficients in `K` is regular. -/
theorem IsThomClass.isRegular_eulerClass_of_isRegular_complexEulerClassCoeff
    {K : Type} [Field K]
    {u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ F)}
    (hu : IsThomClass F E u)
    (hreg : IsRegular (DirectSum.of (fun n ↦ ((TopCat.of B).singularCohomology
      (𝟙_ (ModuleCat.{0} K)) K (𝟙_ (ModuleCat.{0} K)) n : Type)) (2 * (r + 1))
        (complexEulerClassCoeff F E hF K))) :
    IsRegular (DirectSum.of (fun n ↦ ((TopCat.of B).singularCohomology
      (𝟙_ (ModuleCat.{0} K)) K (𝟙_ (ModuleCat.{0} K)) n : Type)) (finrank ℝ F)
        (eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) F E (finrank ℝ F) u)) :=
  hu.isRegular_eulerClass_of_isRegular (p := 0)
    (by rw [finrank_real_eq_two_mul_finrank_complex, hF, zero_add])
    (singularCohomologyMap_zeroSectionComplProjHom_complexEulerClassCoeff F E hF K) hreg

variable (k)

/-- **Naturality of the Euler class with coefficients in `k`.** For a fibrewise complex-linear
isomorphism `φ b' : E'_{b'} ≃ E_{g b'}` over a continuous map `g : B' → B`, continuous on total
spaces, the Euler class of `E'` is the pullback along `g` of the Euler class of `E`. -/
theorem complexEulerClassCoeff_eq_singularCohomologyMap_of_fiberwise
    {B' : Type} [TopologicalSpace B']
    {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace ℂ F']
    [IsScalarTower ℝ ℂ F'] [FiniteDimensional ℂ F']
    {E' : B' → Type} [TopologicalSpace (TotalSpace F' E')] [∀ b, AddCommGroup (E' b)]
    [∀ b, Module ℝ (E' b)] [∀ b, Module ℂ (E' b)] [∀ b, IsScalarTower ℝ ℂ (E' b)]
    [∀ b, TopologicalSpace (E' b)] [FiberBundle F' E'] [VectorBundle ℂ F' E']
    (hF' : finrank ℂ F' = r + 1) {g : C(B', B)} {φ : ∀ b', E' b' ≃L[ℂ] E (g b')}
    (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F (g v.proj) (φ v.proj v.snd)) :
    complexEulerClassCoeff F' E' hF' k =
      TopCat.singularCohomologyMap (TopCat.ofHom g) (2 * (r + 1))
        (complexEulerClassCoeff F E hF k) := by
  rw [complexEulerClassCoeff_def, complexEulerClassCoeff_def,
    complexEulerClass_eq_singularCohomologyMap_of_fiberwise hF hF' hφ,
    ← TopCat.singularCohomologyRingCoefficientMap_naturality]
  exact congrArg _ (TopCat.uliftIntegralCohomologyEquiv_naturality _ _ _ _)

end TauCeti
