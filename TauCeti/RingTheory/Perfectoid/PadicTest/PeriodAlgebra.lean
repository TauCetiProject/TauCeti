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
products, and `W(S♭)` has partitions by `TauCeti.PadicTest.hasPartitions_wittVectorTilt`.

No hypothesis on `Λ` or `K` is needed. In the `p`-adic comparison, `(Λ, K)` is a period ring pair
(`TauCeti.Perfectoid.IsPeriodRingPair`).

## Main definitions and results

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
open scoped TensorProduct

universe u

namespace TauCeti.PadicTest

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)]

variable (Λ : Type u) [CommRing Λ] [Algebra (WittVector p (PreTilt R p)) Λ]

/-- The period algebra `P_Λ(S♭) = (Λ ⊗_{A_inf} W(S♭))^` of the tilt of a `p`-adic test, as a
functor from `p`-adic tests to `Λ`-algebras: `CommAlgCat.periodAlg` after tilting. -/
noncomputable abbrev periodAlg : PadicTest p R ⥤ CommAlgCat.{u} Λ :=
  tilt ⋙ CommAlgCat.periodAlg p (PreTilt R p) Λ

/-- The completion of `1 ⊗ W(R♭ → S♭)(x)` is the image of the scalar `x` in `P_Λ(S♭)`. -/
theorem periodAlg_of_one_tmul_map_structureMap (c : PadicTest p R)
    (x : WittVector p (PreTilt R p)) :
    (AdicCompletion.of _ _
        (1 ⊗ₜ[WittVector p (PreTilt R p)]
          ((WittVector.map (PreTilt.map p c.structureMap) x) : (wittVectorTilt p R).obj c)) :
          (periodAlg Λ).obj c) = algebraMap Λ _ (algebraMap (WittVector p (PreTilt R p)) Λ x) := by
  have he := (CommAlgCat.algebraMap_wittVector_obj p (tilt.obj c) x).trans
    (congrArg (fun f : PreTilt R p →+* c.TiltRing ↦ WittVector.map f x) c.algebraMap_tiltRing)
  rw [← he]
  let adj := CommAlgCat.completedExtendRestrictScalarsAdj.{u, u, u} (WittVector p (PreTilt R p)) Λ
    (Ideal.span {(p : WittVector p (PreTilt R p))}) (Submodule.fg_span_singleton _)
  exact (CommAlgCat.completedExtendRestrictScalarsAdj_unit_app_hom
    (WittVector p (PreTilt R p)) Λ _ _ ((wittVectorTilt p R).obj c) _).symm.trans
      (((adj.unit.app ((wittVectorTilt p R).obj c)).hom.commutes x).trans
        (CommAlgCat.algebraMap_restrictScalarsObj _ _ x))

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
  -- `W` is the underlying `A_inf`-module of `W(S♭)`.
  let W := wittVectorTilt p R ⋙ forget₂ (CommAlgCat.{u} (WittVector p (PreTilt R p)))
    (AlgCat.{u} (WittVector p (PreTilt R p))) ⋙
    forget₂ (AlgCat.{u} (WittVector p (PreTilt R p))) (ModuleCat.{u} (WittVector p (PreTilt R p)))
  have hW : HasPartitions (ringFunctor (p := p) (R := R)) (W ⋙ forget₂ _ AddCommGrpCat) :=
    hasPartitions_wittVectorTilt p R
  let U := ModuleCat.extendScalars (algebraMap (WittVector p (PreTilt R p)) Λ) ⋙
    ModuleCat.adicCompletion ((Ideal.span {(p : WittVector p (PreTilt R p))}).map
      (algebraMap (WittVector p (PreTilt R p)) Λ)) ⋙
    ModuleCat.extendScalars (algebraMap Λ K)
  -- `U` is additive, so it preserves finite products, in particular binary ones.
  exact hW.of_moduleCat_comp_iso U <|
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Functor.isoWhiskerLeft (wittVectorTilt p R)
        (CommAlgCat.completedExtendScalarsModuleIso.{u, u, u} _ Λ _
          (Submodule.fg_span_singleton _)))
        (ModuleCat.extendScalars (algebraMap Λ K)) ≪≫
      e

end TauCeti.PadicTest
