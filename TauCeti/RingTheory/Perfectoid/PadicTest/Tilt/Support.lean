/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PadicTest.Tilt.Coefficients
public import TauCeti.RingTheory.Perfectoid.PadicTest.Tilt.KillingMaps
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.QuotientSieve
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Support of tensor coefficients in tilts of tests

Let `c` be a `p`-adic test over an integral perfectoid ring and `I` an ideal of its generic ring.
The maps of tests killing `I` are the points of the perfect quotient `c♭ ⧸ c.tiltNearZeros I` in
tilts of tests (`TauCeti.PadicTest.killingMapsIsoTiltQuotient`). If the comparison for the points
of this quotient is bijective for tensor coefficients `S ↦ S♭ ⊗ M`, restriction to the sieve of
maps killing `I` is surjective in every degree, and a section vanishing on the sieve is killed by
the quotient map. This is the support part of the tilted theory.

* `TauCeti.PadicTest.tensorCoeffOnTilt`: tensor coefficients on algebras over the tilt of the base.
* `TauCeti.PadicTest.tiltTensorCoeff_support`: surjectivity of restriction and the support
  statement.

## Provenance

Adapted from `New.Variety.tiltTheory_supp` and the support argument of `New.Variety.tiltTheory` in
`src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean` of
`leanprover-community/riemann-hypothesis` at `bc0e48a9c6` (Apache 2.0, descended from
`lsernau/grh-lean`).
-/

public section

universe u t t'

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Functor
open scoped TensorProduct

namespace TauCeti.PadicTest

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
  [Fact ¬IsUnit (p : R)] [Perfectoid.IsIntegralPerfectoid p R]

local notation "B" => PreTilt R p

/-- Tensor coefficients on algebras over the tilt of the base. -/
noncomputable abbrev tensorCoeffOnTilt (M : ModuleCat.{u} B) :
    CommAlgCat.{u} B ⥤ AddCommGrpCat.{u} :=
  forget₂ (CommAlgCat.{u} B) (AlgCat.{u} B) ⋙
    forget₂ (AlgCat.{u} B) (ModuleCat.{u} B) ⋙ MonoidalCategory.tensorRight M ⋙
      forget₂ (ModuleCat.{u} B) AddCommGrpCat.{u}

variable (c : PadicTest p R) (I : Ideal c.GenericRing)

local notation "J" => c.tiltNearZeros I
local notation "S" => killingMaps (genericRingFunctor (p := p) (R := R)) (c := c) I

variable [HasExt.{t} (CommAlgCat.{u} (PreTilt R p) ⥤ AddCommGrpCat.{u})]
  [HasExt.{t'} (PadicTest p R ⥤ AddCommGrpCat.{u})]

/-- If the comparison for the quotient of the tilt is bijective, restriction to the maps killing
`I` is surjective in every degree. A section vanishing along those maps is killed by the quotient
map with tensor coefficients. -/
theorem tiltTensorCoeff_support (M : ModuleCat.{u} B)
    (h : IsExtComparisonBijective.{t, t'} tilt (𝟙 (tilt ⋙ tensorCoeffOnTilt M))
      (𝟙 (tilt ⋙ (coyoneda.obj (Opposite.op (CommAlgCat.of B (c.TiltRing ⧸ J))) ⋙
        AddCommGrpCat.free)))) :
    (∀ n : ℕ, Function.Surjective ((Ext.mk₀ (Functor.whiskerRight (S).ι AddCommGrpCat.free)).precomp
      (tilt ⋙ tensorCoeffOnTilt M) (zero_add n))) ∧
    ∀ x : (tilt ⋙ tensorCoeffOnTilt M).obj c,
      (∀ (d : PadicTest p R) (f : c ⟶ d), f ∈ (S).obj d →
        (tilt ⋙ tensorCoeffOnTilt M).map f x = 0) →
          (tensorCoeffOnTilt M).map (c.tiltQuotientMap I) x = 0 := by
  let e := CorepresentableBy.coyoneda (Opposite.op c)
  let e' := CorepresentableBy.coyoneda (Opposite.op (CommAlgCat.of B (c.TiltRing ⧸ J)))
  refine ⟨?_, ?_⟩
  · exact (S).precomp_whiskerRight_ι_surjective_of_extComparison_surjective tilt e e'
      (c.tiltQuotientMap I) (c.existsUnique_tiltQuotientMap_comp_eq I)
      (c.mem_killingMaps_of_tiltQuotientMap_comp_eq I)
      (fun n ↦ (h.bijective n).surjective)
      (LinearMap.rTensor_surjective M (Ideal.Quotient.mk_surjective (I := J)))
  · exact (S).map_eq_zero_of_extComparison_injective tilt e e' (c.tiltQuotientMap I)
      (c.mem_killingMaps_of_tiltQuotientMap_comp_eq I) (h.bijective 0).injective

end TauCeti.PadicTest
