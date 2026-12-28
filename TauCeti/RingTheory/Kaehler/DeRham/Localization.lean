/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.RingTheory.Localization.Defs
public import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative.Basic
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.LinearAlgebra.CliffordAlgebra.Dimension
import TauCeti.LinearAlgebra.ExteriorAlgebra.BaseChange

/-!
# The de Rham algebra of a localization

Let `A` be an `R`-algebra and `B` the localization of `A` at a submonoid `S`. The pullback of
differential forms `⋀_A Ω[A⁄R] → ⋀_B Ω[B⁄R]` exhibits the de Rham algebra of `B` as the localization
of that of `A` at `S`: two forms on `A` agree on `B` exactly when some `s ∈ S` identifies them, and
every form on `B` is `s⁻¹` times a form on `A`. For the module of differentials itself this is
Mathlib's `KaehlerDifferential.isLocalizedModule_map`.

If `Ω[A⁄R]` is projective, for instance if `A` is a formally smooth `R`-algebra, it follows that a
form on `A` is determined by its restriction to a localization at non-zero-divisors, such as the
fraction field of a domain.

## Main results

* `TauCeti.KaehlerDeRham.isLocalizedModule_linearMap`: `⋀_A Ω[A⁄R] → ⋀_B Ω[B⁄R]` is the localization
  at `S`.
* `TauCeti.KaehlerDeRham.map_eq_map_iff_exists_smul_eq`: when two forms on `A` agree on `S⁻¹A`.
* `TauCeti.KaehlerDeRham.exists_smul_eq_map`: every form on `S⁻¹A` is a fraction of a form on `A`.
* `TauCeti.KaehlerDeRham.map_injective_of_le_nonZeroDivisors`: injectivity of the pullback to a
  localization at non-zero-divisors.

`AlgHom.sq_smul_deRhamLieDeriv_eq_map` differentiates a denominator relation.
The localization formula
`Submonoid.exists_smul_eq_map_deRhamLieDeriv` clears
denominators simultaneously for a form and its Lie derivative.

## References

* The Stacks Project, Tag 00RT, for the localization of the module of differentials.
-/

public section

open KaehlerDifferential TensorProduct

namespace TauCeti.KaehlerDeRham
variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  [Algebra A B] [IsScalarTower R A B]

variable (S : Submonoid A) [IsLocalization S B]

/-- **The de Rham algebra of a localization**: if `B` is the localization of `A` at `S`, the
pullback of forms exhibits `⋀_B Ω[B⁄R]` as the localization of `⋀_A Ω[A⁄R]` at `S`. -/
instance isLocalizedModule_linearMap : IsLocalizedModule S (linearMap R A B) := by
  -- The exterior algebra of the localization `Ω[A⁄R] → Ω[B⁄R]`.
  let g : ExteriorAlgebra A Ω[A⁄R] →ₐ[A] ExteriorAlgebra B Ω[B⁄R] :=
    .ofLinearMap (linearMap R A B) (by simp) (by simp)
  have hg : g.toLinearMap = linearMap R A B := AlgHom.toLinearMap_ofLinearMap ..
  rw [← hg, isLocalizedModule_iff_isBaseChange S B]
  refine (IsLocalizedModule.isBaseChange S B (KaehlerDifferential.map R R A B)).exteriorAlgebra
    fun ω ↦ ?_
  rw [← AlgHom.toLinearMap_apply, hg, linearMap_apply, map_ι, mapSemilinear_toAlgHom_apply]

/-- Two forms on `A` have the same pullback to the localization `B = S⁻¹A` exactly when they agree
after multiplication by some element of `S`. -/
theorem map_eq_map_iff_exists_smul_eq {x y : ExteriorAlgebra A Ω[A⁄R]} :
    map (IsScalarTower.toAlgHom R A B) x = map (IsScalarTower.toAlgHom R A B) y ↔
      ∃ s : S, s • x = s • y := by
  simpa only [linearMap_apply] using IsLocalizedModule.eq_iff_exists S (linearMap R A B)

/-- Every form on the localization `B = S⁻¹A` becomes the pullback of a form on `A` after
multiplication by some element of `S`. -/
theorem exists_smul_eq_map (ω : ExteriorAlgebra B Ω[B⁄R]) :
    ∃ (s : S) (x : ExteriorAlgebra A Ω[A⁄R]),
      algebraMap A B s • ω = map (IsScalarTower.toAlgHom R A B) x := by
  obtain ⟨⟨x, s⟩, h⟩ := IsLocalizedModule.surj S (linearMap R A B) ω
  exact ⟨s, x, by rw [algebraMap_smul, ← linearMap_apply, ← h, Submonoid.smul_def]⟩

/-- **Forms embed in the forms on a localization at non-zero-divisors** when the module of
differentials is projective; for instance the forms on a domain embed in the forms on its fraction
field. -/
theorem map_injective_of_le_nonZeroDivisors [Module.Projective A Ω[A⁄R]]
    (hS : S ≤ nonZeroDivisors A) : Function.Injective (map (IsScalarTower.toAlgHom R A B)) := by
  intro x y h
  obtain ⟨s, hs⟩ := (map_eq_map_iff_exists_smul_eq S).1 h
  exact Module.Flat.isSMulRegular_of_nonZeroDivisors (hS s.property) hs

end TauCeti.KaehlerDeRham

open TauCeti

variable {R A B k l : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing k] [CommRing l]
  [Algebra R A] [Algebra R B] [Algebra k A] [Algebra l B]
  {P : Derivation k A A} {Q : Derivation l B B}

/-- Compatibility along an algebra map transports the condition on base scalars
needed to define the de Rham Lie derivative. -/
theorem AlgHom.D_algebraMap_eq_zero_of_commute (f : A →ₐ[R] B)
    (hP : ∀ r : R, D R A (P (algebraMap R A r)) = 0)
    (h : ∀ a, f (P a) = Q (f a)) (r : R) : D R B (Q (algebraMap R B r)) = 0 := by
  rw [← f.commutes, ← h, ← mapSemilinear_D, hP, map_zero]

/-- Differentiate a denominator relation along any algebra map intertwining the
derivations. Multiplying once more by the denominator clears the correction term. -/
theorem AlgHom.sq_smul_deRhamLieDeriv_eq_map (f : A →ₐ[R] B)
    (hP : ∀ r : R, D R A (P (algebraMap R A r)) = 0)
    (h : ∀ a, f (P a) = Q (f a)) {s : A} {ω : ExteriorAlgebra B Ω[B⁄R]}
    {x : ExteriorAlgebra A Ω[A⁄R]} (hx : f s • ω = KaehlerDeRham.map f x) :
    f s ^ 2 • Q.deRhamLieDeriv (f.D_algebraMap_eq_zero_of_commute hP h) ω =
      KaehlerDeRham.map f (s • P.deRhamLieDeriv hP x - P s • x) := by
  rw [map_sub, KaehlerDeRham.map_smul, KaehlerDeRham.map_smul,
    Derivation.map_deRhamLieDeriv _ hP (f.D_algebraMap_eq_zero_of_commute hP h) h, ← hx,
    Derivation.deRhamLieDeriv_smul, smul_add]
  simp only [h, pow_two, mul_smul]
  rw [smul_comm (f s) (Q _), add_sub_cancel_left]

/-- For compatible derivations, a denominator for a form gives a squared
denominator for its Lie derivative, with explicit numerator. -/
theorem Submonoid.exists_smul_eq_map_deRhamLieDeriv
    [Algebra A B] [IsScalarTower R A B] (S : Submonoid A) [IsLocalization S B]
    (hP : ∀ r : R, KaehlerDifferential.D R A (P (algebraMap R A r)) = 0)
    (h : ∀ a, algebraMap A B (P a) = Q (algebraMap A B a)) (ω : ExteriorAlgebra B Ω[B⁄R]) :
    let hQ := (IsScalarTower.toAlgHom R A B).D_algebraMap_eq_zero_of_commute hP h
    ∃ (s : S) (x : ExteriorAlgebra A Ω[A⁄R]),
      algebraMap A B s • ω = KaehlerDeRham.map (IsScalarTower.toAlgHom R A B) x ∧
      (algebraMap A B s)^2 • Q.deRhamLieDeriv hQ ω =
        KaehlerDeRham.map (IsScalarTower.toAlgHom R A B)
          (s.val • P.deRhamLieDeriv hP x - P s • x) := by
  intro hQ
  obtain ⟨s, x, hx⟩ := KaehlerDeRham.exists_smul_eq_map S ω
  exact ⟨s, x, hx, (IsScalarTower.toAlgHom R A B).sq_smul_deRhamLieDeriv_eq_map hP h hx⟩
