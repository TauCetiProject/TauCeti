/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.PeriodAlgebra
public import TauCeti.RingTheory.Perfectoid.PadicTest.Partitions
import TauCeti.Algebra.Category.CommAlgCat.AdicCompletion.Module
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Period algebras of tilts and their partitions

Let `R` be a commutative ring with `p` not a unit, `A_inf = W(R♭)`, `Λ` an `A_inf`-algebra and `K` a
`Λ`-algebra. On `p`-adic tests `S` over `R`, the period algebra `P_Λ(S♭) = (Λ ⊗_{A_inf} W(S♭))^` and
the period coefficients `K ⊗_Λ P_Λ(S♭)` of the tilt are
`TauCeti.PadicTest.periodAlg Λ = tilt ⋙ CommAlgCat.periodAlg p R♭ Λ` and
`TauCeti.PadicTest.periodCoeff Λ K = tilt ⋙ CommAlgCat.periodCoeff p R♭ Λ K`.

Tilting, Witt vectors, base change and `p`-adic completion commute with finite products, so every
functor isomorphic to `periodCoeff Λ K` turns a decomposition of a test as a product of two tests
into a product decomposition (`TauCeti.PadicTest.hasPartitions_of_periodCoeff_iso`). The proof
writes the underlying `Λ`-module of `P_Λ(S♭)` as the module-level `p`-adic completion of
`Λ ⊗_{A_inf} W(S♭)` (`CommAlgCat.completedExtendScalarsModuleIso`), so that `periodCoeff Λ K` is the
Witt vectors of the tilt followed by additive functors of modules, which preserve binary
products.

No hypothesis on `Λ` or `K` is needed. In the `p`-adic comparison, `(Λ, K)` is a period ring pair
(`TauCeti.Perfectoid.IsPeriodRingPair`).

## Main definitions and results

* `TauCeti.PadicTest.wittVectorTilt`: the functor `S ↦ W(S♭)` to `A_inf`-algebras.
* `TauCeti.PadicTest.periodAlg`, `TauCeti.PadicTest.periodCoeff`: the period algebra and the period
  coefficients of the tilt of a `p`-adic test.
* `TauCeti.PadicTest.hasPartitions_of_periodCoeff_iso`: functors isomorphic to
  `periodCoeff Λ K` have partitions along the ring functor of `p`-adic tests.

## References

* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), files
  `src/Lib/PadicComparison/Descent/TestCategory.lean` (`New.Variety.periodAlg`) and
  `src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean`
  (`New.Variety.hasPartitions_periodAlg`).
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti.PadicTest

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)]

variable (p R) in
/-- The functor `S ↦ W(S♭)` from `p`-adic tests to algebras over `A_inf = W(R♭)`. -/
noncomputable abbrev wittVectorTilt : PadicTest p R ⥤ CommAlgCat.{u} (WittVector p (PreTilt R p)) :=
  tilt ⋙ CommAlgCat.wittVector p (PreTilt R p)

variable (p R) in
/-- The underlying `A_inf`-module of `W(S♭)`. -/
private noncomputable abbrev wittVectorTiltModule :
    PadicTest p R ⥤ ModuleCat.{u} (WittVector p (PreTilt R p)) :=
  wittVectorTilt p R ⋙ forget₂ (CommAlgCat.{u} (WittVector p (PreTilt R p)))
    (AlgCat.{u} (WittVector p (PreTilt R p))) ⋙
    forget₂ (AlgCat.{u} (WittVector p (PreTilt R p))) (ModuleCat.{u} (WittVector p (PreTilt R p)))

variable (p R) in
/-- The functor `S ↦ W(S♭)` on `p`-adic tests has partitions along `PadicTest.ringFunctor`. -/
private theorem hasPartitions_wittVectorTilt :
    HasPartitions (ringFunctor (p := p) (R := R))
      (wittVectorTiltModule p R ⋙
        forget₂ (ModuleCat.{u} (WittVector p (PreTilt R p))) AddCommGrpCat) where
  exists_quotient := (hasPartitions_ringFunctor p R).exists_quotient
  bijective_prod {A _ _} π₁ π₂ hπ := by
    -- `W(π)` acts by `WittVector.map (tiltAlgHom π)`, and the forgetful functors keep it.
    have hmap (x : WittVector p A.TiltRing) :
        (((CommAlgCat.wittVector p (PreTilt R p)).map (tilt.map π₁)).hom x,
          ((CommAlgCat.wittVector p (PreTilt R p)).map (tilt.map π₂)).hom x) =
        (WittVector.map (tiltAlgHom (c := A) π₁).toRingHom x,
          WittVector.map (tiltAlgHom (c := A) π₂).toRingHom x) :=
      Prod.ext (CommAlgCat.wittVector_map_hom_apply p (tilt.map π₁) x)
        (CommAlgCat.wittVector_map_hom_apply p (tilt.map π₂) x)
    have h := bijective_prod_wittVector_tilt π₁ π₂ hπ
    rw [← funext hmap] at h
    exact h

variable (Λ : Type u) [CommRing Λ] [Algebra (WittVector p (PreTilt R p)) Λ]

/-- The period algebra `P_Λ(S♭) = (Λ ⊗_{A_inf} W(S♭))^` of the tilt of a `p`-adic test, as a
functor from `p`-adic tests to `Λ`-algebras: `CommAlgCat.periodAlg` after tilting. -/
noncomputable abbrev periodAlg : PadicTest p R ⥤ CommAlgCat.{u} Λ :=
  tilt ⋙ CommAlgCat.periodAlg p (PreTilt R p) Λ

variable (K : Type u) [CommRing K] [Algebra Λ K]

/-- The period coefficients `S ↦ K ⊗_Λ P_Λ(S♭)` of a `Λ`-algebra `K`, as a functor from `p`-adic
tests to `K`-modules: `CommAlgCat.periodCoeff` after tilting. -/
noncomputable abbrev periodCoeff : PadicTest p R ⥤ ModuleCat.{u} K :=
  tilt ⋙ CommAlgCat.periodCoeff p (PreTilt R p) Λ K

/-- **Partitions of period coefficients.** Every functor `Ψ` from `p`-adic tests to `K`-modules
that is isomorphic to `S ↦ K ⊗_Λ P_Λ(S♭)` turns two maps of tests exhibiting a test as a product
into a product decomposition of the values of `Ψ`. -/
theorem hasPartitions_of_periodCoeff_iso {Ψ : PadicTest p R ⥤ ModuleCat.{u} K}
    (e : periodCoeff Λ K ≅ Ψ) :
    HasPartitions (ringFunctor (p := p) (R := R))
      (Ψ ⋙ forget₂ (ModuleCat.{u} K) AddCommGrpCat) := by
  let U := ModuleCat.extendScalars (algebraMap (WittVector p (PreTilt R p)) Λ) ⋙
    ModuleCat.adicCompletion ((Ideal.span {(p : WittVector p (PreTilt R p))}).map
      (algebraMap (WittVector p (PreTilt R p)) Λ)) ⋙
    ModuleCat.extendScalars (algebraMap Λ K)
  -- `U` is additive, so it preserves finite products, in particular binary ones.
  exact (hasPartitions_wittVectorTilt p R).of_moduleCat_comp_iso U <|
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Functor.isoWhiskerLeft (wittVectorTilt p R)
        (CommAlgCat.completedExtendScalarsModuleIso.{u, u, u} _ Λ _
          (Submodule.fg_span_singleton _)))
        (ModuleCat.extendScalars (algebraMap Λ K)) ≪≫
      e

end TauCeti.PadicTest
