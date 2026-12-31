/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Orientation.Complex.CoefficientEulerClass
public import TauCeti.Topology.VectorBundle.Thom.SelfCompleting

/-!
# Regular Euler classes of complex vector bundles and of their Thom classes

Let `E → B` be a complex vector bundle of rank `r + 1` and let `K` be a field. Then `E` has Thom
classes with coefficients in `K`, and each has an Euler class. If the Euler class
`TauCeti.complexEulerClassCoeff` of `E` is a regular element of `H*(B; K)`, then so is the Euler
class of every Thom class of `E` over `K`
(`TauCeti.IsThomClass.isRegular_eulerClass_of_isRegular_complexEulerClassCoeff`), since the
former vanishes on the complement of the zero section and is therefore a multiple of the latter by
the exactness of the Gysin sequence. The self-completing principle of
`TauCeti.Topology.VectorBundle.Thom.SelfCompleting` thus applies as soon as the Euler class of the
complex bundle is regular.

This lies in its own file so that the Euler class with coefficients
(`TauCeti.Topology.VectorBundle.Orientation.Complex.CoefficientEulerClass`) does not depend on the
self-completing principle, and the self-completing principle does not depend on complex bundles.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philosophical
  Transactions of the Royal Society A 308 (1983), 523–615, Proposition 13.4.
-/

public section

noncomputable section

open Bundle CategoryTheory Module MonoidalCategory

namespace TauCeti

variable {B : Type} [TopologicalSpace B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℂ F]
  {E : B → Type} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, Module ℂ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℂ F E]
  {r : ℕ} (hF : finrank ℂ F = r + 1)

local instance instVectorBundleRealRegularEulerClass : VectorBundle ℝ F E :=
  VectorBundle.restrictScalars ℝ ℂ F E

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

end TauCeti
