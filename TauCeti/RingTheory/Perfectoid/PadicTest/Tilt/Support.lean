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

* `TauCeti.PadicTest.precomp_whiskerRight_ι_surjective_tiltTensorCoeff`: surjectivity of
  restriction to the sieve.
* `TauCeti.PadicTest.map_tiltQuotientMap_eq_zero_of_forall_mem_killingMaps`: a section vanishing
  on the sieve is killed by the quotient map.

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

variable (c : PadicTest p R) (I : Ideal c.GenericRing)

local notation "J" => c.tiltNearZeros I
local notation "S" => killingMaps (genericRingFunctor (p := p) (R := R)) (c := c) I

variable [HasExt.{t} (CommAlgCat.{u} (PreTilt R p) ⥤ AddCommGrpCat.{u})]
  [HasExt.{t'} (PadicTest p R ⥤ AddCommGrpCat.{u})]

local notation "comparisonBijective[" M "]" => IsExtComparisonBijective tilt
  (𝟙 (tilt ⋙ CommAlgCat.tensorModule B M ⋙ forget₂ _ AddCommGrpCat))
  (𝟙 (tilt ⋙ (coyoneda.obj (Opposite.op (CommAlgCat.of B (c.TiltRing ⧸ J))) ⋙
    AddCommGrpCat.free)))

/-- If the comparison for the points of the quotient `c♭ ⧸ c.tiltNearZeros I` is bijective, then
restriction to the sieve of maps killing `I` is surjective in every degree, for tensor
coefficients in tilts. -/
theorem precomp_whiskerRight_ι_surjective_tiltTensorCoeff (M : ModuleCat.{u} B)
    (h : comparisonBijective[M]) (n : ℕ) :
    Function.Surjective ((Ext.mk₀ (Functor.whiskerRight (S).ι AddCommGrpCat.free)).precomp
      (tiltTensorCoeff M ⋙ forget₂ _ AddCommGrpCat) (zero_add n)) :=
  (S).precomp_whiskerRight_ι_surjective_of_extComparison_surjective tilt
    (CorepresentableBy.coyoneda (Opposite.op c))
    (CorepresentableBy.coyoneda (Opposite.op (CommAlgCat.of B (c.TiltRing ⧸ J))))
    (c.tiltQuotientMap I) (c.existsUnique_tiltQuotientMap_comp_eq I)
    (c.mem_killingMaps_of_tiltQuotientMap_comp_eq I)
    (fun n ↦ (h.bijective n).surjective)
    -- the map of `tiltTensorCoeff M` along the quotient map is `rTensor M` of the quotient map
    -- by definition, unfolding `tensorModule`, `forget₂` and `AlgebraTensorModule.rTensor`
    (LinearMap.rTensor_surjective M (Ideal.Quotient.mk_surjective (I := J))) n

/-- If the comparison for the points of the quotient `c♭ ⧸ c.tiltNearZeros I` is bijective, then a
section of tensor coefficients in tilts that vanishes along every map killing `I` is killed by the
quotient map `c.tiltQuotientMap I`. -/
theorem map_tiltQuotientMap_eq_zero_of_forall_mem_killingMaps (M : ModuleCat.{u} B)
    (h : comparisonBijective[M])
    (x : (tiltTensorCoeff M ⋙ forget₂ _ AddCommGrpCat).obj c)
    (hx : ∀ (d : PadicTest p R) (f : c ⟶ d), f ∈ (S).obj d →
      (tiltTensorCoeff M ⋙ forget₂ _ AddCommGrpCat).map f x = 0) :
    (CommAlgCat.tensorModule B M ⋙ forget₂ _ AddCommGrpCat).map (c.tiltQuotientMap I) x = 0 :=
  (S).map_eq_zero_of_extComparison_injective tilt (CorepresentableBy.coyoneda (Opposite.op c))
    (CorepresentableBy.coyoneda (Opposite.op (CommAlgCat.of B (c.TiltRing ⧸ J))))
    (c.tiltQuotientMap I) (c.mem_killingMaps_of_tiltQuotientMap_comp_eq I)
    (h.bijective 0).injective x hx

end TauCeti.PadicTest
