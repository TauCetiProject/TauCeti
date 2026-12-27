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
kernel of the pullback `Hᵐ(B; ℤ) ⟶ Hᵐ(E₀; ℤ)` along the projection `π₀ : E₀ → B` of the nonzero
vectors is the set of cup products `a ⌣ e(E, o)`, `a ∈ Hᵖ(B; ℤ)`, for `p + (n + 1) = m`. So when the
Euler class vanishes, this pullback is injective in every degree
(`TauCeti.VectorBundleOrientation.`
  `injective_singularCohomologyMap_zeroSectionComplProjHom_of_eulerClass_eq_zero`):
a class of the base is zero as soon as it dies on `E₀`.

The Euler class is formed with coefficients `ULift ℤ`, and the Gysin sequence is stated for a
commutative ring of coefficients with the `ℤ`-linear structure of a category of modules. The
statement here reads the classes of the base with ordinary integral coefficients `ℤ`, in the form
in which integral classes are written elsewhere, for instance the transition classes of principal
circle bundles (`TauCeti.circleBundleTransitionClass`). The integral image of the Thom class of
`o` is a Thom class (`TauCeti.IsThomClass.uliftIntCoeffMap`), and its Euler class is the integral
image of `e(E, o)` (`TauCeti.VectorBundleOrientation.singularCohomologyValueMap_eulerClass`).

## Main results

*
  `TauCeti.VectorBundleOrientation.`
  `injective_singularCohomologyMap_zeroSectionComplProjHom_of_eulerClass_eq_zero`:
  over a compact base, if `e(E, o) = 0`, the pullback `Hᵐ(B; ℤ) ⟶ Hᵐ(E₀; ℤ)` is injective for
  `m ≥ n + 1`.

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
`Hᵐ(B; ℤ) ⟶ Hᵐ(E₀; ℤ)` along the projection `π₀ : E₀ → B` of the nonzero vectors is injective,
with ordinary integral coefficients, for `p + (n + 1) = m`. -/
theorem injective_singularCohomologyMap_zeroSectionComplProjHom_of_eulerClass_eq_zero {p m : ℕ}
    (h : p + (n + 1) = m) (he : o.eulerClass hF = 0) :
    Function.Injective (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
      (M := ModuleCat.of ℤ ℤ) (zeroSectionComplProjHom F E) m) := by
  -- The Euler class of the integral image `x` of the Thom class of `o` vanishes, because the
  -- change of chain coefficients along `ℤ ≅ ULift ℤ` is an isomorphism.
  set x := (thomPair F E).uliftIntCoeffMap (n + 1) (o.thomClass hF)
  have hcoeff := o.singularCohomologyValueMap_eulerClass hF
  rw [he, map_zero, ← TopCat.singularCohomologyChainCoefficientIso_hom] at hcoeff
  have hx := (ConcreteCategory.bijective_of_isIso _).injective (hcoeff.symm.trans (map_zero _).symm)
  -- Read everything with the `ℤ`-linear structure of a category of modules, in which the Gysin
  -- sequence is stated; `x` is then still a Thom class with Euler class zero.
  suffices key : ∀ L : Linear ℤ (ModuleCat.{0} ℤ), L = ModuleCat.instLinear → letI := L;
      Function.Injective (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
        (M := ModuleCat.of ℤ ℤ) (zeroSectionComplProjHom F E) m) from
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
  -- Over a compact base, the Thom map of a Thom class is bijective in every degree; the class is
  -- moved from the degree `finrank ℝ F` of the Thom class to the degree `n + 1`.
  have hsurj : ∀ {d : ℕ} (hd : finrank ℝ F = d)
      (y : (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) d),
      IsThomClass F E (hd ▸ y) → ∀ hpd : p + d = m,
      Function.Surjective (thomMap F E (ModuleCat.of ℤ ℤ) d p m hpd y) := by
    intro d hd y hy hpd
    subst hd
    exact (bijective_thomMap_of_compactSpace _ p m hpd hy).2
  exact TauCeti.injective_singularCohomologyMap_zeroSectionComplProjHom_of_eulerClass_eq_zero F E
    (ModuleCat.of ℤ ℤ) h _ (hsurj hF _ hu h) h1

end TauCeti.VectorBundleOrientation
