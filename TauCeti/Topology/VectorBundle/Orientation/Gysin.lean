/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Orientation.EulerClass
public import TauCeti.Topology.VectorBundle.Thom.Gysin
import TauCeti.AlgebraicTopology.Cohomology.IntegralCup
import TauCeti.Topology.VectorBundle.Thom.IntegralCoefficients

/-!
# Oriented bundles with vanishing Euler class

Let `E → B` be an oriented real vector bundle of rank `n + 1` over a compact base, with Euler
class `e(E, o) ∈ Hⁿ⁺¹(B; ℤ)` (`TauCeti.VectorBundleOrientation.eulerClass`). The Gysin sequence
of its Thom class (`TauCeti.exact_singularCup_eulerClass_singularCohomologyMap`) shows that the
kernel of the pullback `Hⁿ⁺¹(B; ℤ) ⟶ Hⁿ⁺¹(E₀; ℤ)` along the projection `π₀ : E₀ → B` of the
nonzero vectors is the set of cup products `a ⌣ e(E, o)`, `a ∈ H⁰(B; ℤ)`. So when the Euler class
vanishes, this pullback is injective
(`TauCeti.VectorBundleOrientation.injective_singularCohomologyMap_zeroSectionComplProjHom`):
a class of the base of degree the rank is zero as soon as it dies on `E₀`.

The Euler class is formed with coefficients `ULift ℤ`, and the Gysin sequence is stated for a
commutative ring of coefficients with the `ℤ`-linear structure of a category of modules. The
statement here reads the classes of the base with ordinary integral coefficients `ℤ`, in the form
in which integral classes are written elsewhere, for instance the transition classes of principal
circle bundles (`TauCeti.circleBundleTransitionClass`). The integral image of the Thom class of
`o` is a Thom class (`TauCeti.IsThomClass.uliftIntCoeffMap`), and its Euler class is the integral
image of `e(E, o)` (`TauCeti.singularCohomologyChainCoefficientMap_eulerClass_uliftIntCoeffMap`).

## Main results

* `TauCeti.VectorBundleOrientation.injective_singularCohomologyMap_zeroSectionComplProjHom`: over
  a compact base, if `e(E, o) = 0`, the pullback `Hⁿ⁺¹(B; ℤ) ⟶ Hⁿ⁺¹(E₀; ℤ)` is injective.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §12, Theorem 12.2 (the Gysin sequence).
-/

public section

open Bundle CategoryTheory MonoidalCategory Module

namespace TauCeti.VectorBundleOrientation

variable {B : Type} [TopologicalSpace B] [CompactSpace B] {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {E : B → Type} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {n : ℕ} (o : VectorBundleOrientation F E (Fin (n + 1))) (hF : finrank ℝ F = n + 1)

/-- **An oriented bundle with vanishing Euler class.** Over a compact base, if the Euler class
`e(E, o) ∈ Hⁿ⁺¹(B; ℤ)` of an oriented bundle of rank `n + 1` vanishes, then the pullback
`Hⁿ⁺¹(B; ℤ) ⟶ Hⁿ⁺¹(E₀; ℤ)` along the projection `π₀ : E₀ → B` of the nonzero vectors is injective,
with ordinary integral coefficients. -/
theorem injective_singularCohomologyMap_zeroSectionComplProjHom (he : o.eulerClass hF = 0) :
    Function.Injective (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
      (M := ModuleCat.of ℤ ℤ) (zeroSectionComplProjHom F E) (n + 1)) := by
  -- The Euler class of the integral image `x` of the Thom class of `o` vanishes, because the
  -- change of chain coefficients along `ℤ ≅ ULift ℤ` is an isomorphism.
  set x := (thomPair F E).uliftIntCoeffMap (n + 1) (o.thomClass hF)
  have hcoeff : (TopCat.of B).singularCohomologyValueMap ℤ integralCoeffIso.hom (n + 1)
      (o.eulerClass hF) =
      (TopCat.of B).singularCohomologyChainCoefficientMap ℤ (ModuleCat.of ℤ ℤ) uliftIntIso.hom
        (n + 1)
        (TauCeti.eulerClass (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E (n + 1) x) := by
    rw [VectorBundleOrientation.eulerClass_def, ← uliftIntIso_hom_eq_integralCoeffIso_hom]
    exact (singularCohomologyChainCoefficientMap_eulerClass_uliftIntCoeffMap (n + 1)
      (o.thomClass hF)).symm
  rw [he, map_zero, ← TopCat.singularCohomologyChainCoefficientIso_hom] at hcoeff
  have hx := (ConcreteCategory.bijective_of_isIso _).injective (hcoeff.symm.trans (map_zero _).symm)
  -- Read everything with the `ℤ`-linear structure of a category of modules, in which the Gysin
  -- sequence is stated; `x` is then still a Thom class with Euler class zero.
  suffices key : ∀ L : Linear ℤ (ModuleCat.{0} ℤ), L = ModuleCat.instLinear → letI := L;
      Function.Injective (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
        (M := ModuleCat.of ℤ ℤ) (zeroSectionComplProjHom F E) (n + 1)) from
    key _ (Subsingleton.elim _ _)
  rintro L rfl
  have hu := isThomClass_eqToHom Linear.preadditiveIntLinear ModuleCat.instLinear
    (Subsingleton.elim _ _) hF _ (IsThomClass.uliftIntCoeffMap hF (o.isThomClass_thomClass hF))
  have h0 := eulerClass_eqToHom Linear.preadditiveIntLinear ModuleCat.instLinear
    (Subsingleton.elim _ _) x
  rw [hx] at h0
  have h1 := (ConcreteCategory.bijective_of_isIso (eqToHom _)).injective
    (h0.symm.trans (map_zero _).symm)
  let : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear
  -- Move the class from the degree `n + 1` to the degree `finrank ℝ F` of the Thom class.
  have key : ∀ {d : ℕ} (hd : finrank ℝ F = d)
      (y : (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) d),
      TauCeti.eulerClass (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E d y = 0 →
      TauCeti.eulerClass (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F E (finrank ℝ F)
        (hd ▸ y) = 0 := by
    intro d hd y hy
    subst hd
    exact hy
  exact TauCeti.injective_singularCohomologyMap_zeroSectionComplProjHom_of_eulerClass_eq_zero F E
    (ModuleCat.of ℤ ℤ) hF hu (key hF _ h1)

end TauCeti.VectorBundleOrientation
