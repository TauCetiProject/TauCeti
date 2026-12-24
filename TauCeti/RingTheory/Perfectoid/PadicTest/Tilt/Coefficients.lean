/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PadicTest.Partitions
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts
import TauCeti.Algebra.CharP.LinearMaps

/-!
# Tensor coefficients on tilted tests

Let `S` be the ring of a `p`-adic test over `R`, with tilt `S♭`, an algebra over `PreTilt R p`. This
file provides the coefficients on tests used in almost descent and in the primitive period
comparison.

* `TauCeti.PadicTest.tensorCoeffOnTilt M` is the coefficient functor `A ↦ A ⊗ M` on algebras
  over `PreTilt R p`.
* `TauCeti.PadicTest.tiltTensorCoeff M` is its restriction `S ↦ S♭ ⊗ M` to tests, and
  `TauCeti.PadicTest.tiltAlmostCoeff N` is `S ↦ S♭ ⊗ (N ⊗ 𝔪)`, for `𝔪` the maximal ideal of
  `PreTilt R p`. Both carry partitions of a test to products
  (`TauCeti.PadicTest.hasPartitions_tiltTensorCoeff`).

## Provenance

Adapted from `New.Variety.almostCoeff` in
`src/Lib/PadicComparison/Descent/AlmostDescent.lean` of
`leanprover-community/riemann-hypothesis` at `bc0e48a9c6` (Apache 2.0, descended from
`lsernau/grh-lean`).
-/

public section

universe u

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.PadicTest

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]

/-- The underlying module of the tilt of a test. -/
noncomputable abbrev tiltModule [Fact ¬IsUnit (p : R)] :
    PadicTest p R ⥤ ModuleCat.{u} (PreTilt R p) :=
  tilt ⋙ forget₂ (CommAlgCat.{u} (PreTilt R p)) (AlgCat.{u} (PreTilt R p)) ⋙
    forget₂ (AlgCat.{u} (PreTilt R p)) (ModuleCat.{u} (PreTilt R p))

/-- Tensoring an algebra over the base tilt with a fixed module gives a module-valued coefficient
functor `A ↦ A ⊗ M`. -/
noncomputable abbrev tensorCoeffOnTilt [Fact ¬IsUnit (p : R)]
    (M : ModuleCat.{u} (PreTilt R p)) :
    CommAlgCat.{u} (PreTilt R p) ⥤ ModuleCat.{u} (PreTilt R p) :=
  forget₂ (CommAlgCat.{u} (PreTilt R p)) (AlgCat.{u} (PreTilt R p)) ⋙
    forget₂ (AlgCat.{u} (PreTilt R p)) (ModuleCat.{u} (PreTilt R p)) ⋙
      MonoidalCategory.tensorRight M

/-- Tensoring the tilt of a test with a fixed module gives a module-valued coefficient functor. -/
noncomputable abbrev tiltTensorCoeff [Fact ¬IsUnit (p : R)]
    (M : ModuleCat.{u} (PreTilt R p)) : PadicTest p R ⥤ ModuleCat.{u} (PreTilt R p) :=
  tilt ⋙ tensorCoeffOnTilt M

/-- Almost coefficients on the tilts of tests are obtained by tensoring with `N ⊗ 𝔪`, where
`𝔪` is the maximal ideal of the base tilt. -/
noncomputable abbrev tiltAlmostCoeff [Fact ¬IsUnit (p : R)] [IsLocalRing (PreTilt R p)]
    (N : ModuleCat.{u} (PreTilt R p)) : PadicTest p R ⥤ ModuleCat.{u} (PreTilt R p) :=
  tiltTensorCoeff (ModuleCat.of (PreTilt R p)
    (N ⊗[PreTilt R p] IsLocalRing.maximalIdeal (PreTilt R p)))

/-- Tensor coefficients on tilted tests carry partitions to binary products. -/
theorem hasPartitions_tiltTensorCoeff [Fact ¬IsUnit (p : R)]
    (M : ModuleCat.{u} (PreTilt R p)) :
    HasPartitions (ringFunctor (p := p) (R := R))
      (tiltTensorCoeff M ⋙ forget₂ (ModuleCat.{u} (PreTilt R p)) AddCommGrpCat.{u}) := by
  have h : HasPartitions (ringFunctor (p := p) (R := R))
      (tiltModule ⋙ forget₂ (ModuleCat.{u} (PreTilt R p)) AddCommGrpCat.{u}) :=
    hasPartitions_tilt p R
  exact h.of_moduleCat_comp (MonoidalCategory.tensorRight M)

/-- The prime kills tilted tensor coefficients. -/
theorem nsmul_tiltTensorCoeff_eq_zero [Fact ¬IsUnit (p : R)] (M : ModuleCat.{u} (PreTilt R p))
    (c : PadicTest p R) (x : (tiltTensorCoeff M ⋙ forget₂ _ AddCommGrpCat).obj c) : p • x = 0 := by
  let y : c.TiltRing ⊗[PreTilt R p] M := x
  -- the underlying group of the coefficient module is `c.TiltRing ⊗ M` by definition
  change p • y = 0
  exact Module.nsmul_eq_zero_of_natCast_eq_zero (CharP.cast_eq_zero (PreTilt R p) p) y

end TauCeti.PadicTest
