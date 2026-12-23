/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Category.CommAlgCat.AdicCompletion
public import TauCeti.Algebra.Category.CommAlgCat.WittVector
public import TauCeti.Algebra.Category.ModuleCat.AdicCompletion
public import TauCeti.RingTheory.Perfectoid.PadicTest.Partitions
import Mathlib.CategoryTheory.Preadditive.Biproducts
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.Algebra.Category.CommAlgCat.AdicCompletionModule

/-!
# Period algebras and their partitions

Let `k` be a commutative ring, `W(k)` its `p`-typical Witt vectors and `Λ` a `W(k)`-algebra. For a
`k`-algebra `b`, the period algebra is `P_Λ(b) = (Λ ⊗_{W(k)} W(b))^`, the `p`-adic completion of the
base change to `Λ` of the Witt vectors of `b`. It is a functor `CommAlgCat.periodAlg p k Λ` from
`k`-algebras to `Λ`-algebras. For a `Λ`-algebra `K`, the period coefficients `b ↦ K ⊗_Λ P_Λ(b)` form
a functor `CommAlgCat.periodCoeff p k Λ K` to `K`-modules.

Let `R` be a commutative ring with `p` not a unit and `A_inf = W(R♭)`. On `p`-adic tests `S` over
`R`, the period algebra and the period coefficients of the tilt are
`TauCeti.PadicTest.periodAlg Λ = tilt ⋙ CommAlgCat.periodAlg p R♭ Λ` and
`TauCeti.PadicTest.periodCoeff Λ K = tilt ⋙ CommAlgCat.periodCoeff p R♭ Λ K`.

Tilting, Witt vectors, base change and `p`-adic completion commute with finite products, so every
functor isomorphic to `periodCoeff Λ K` turns a decomposition of a test as a product of two tests
into a product decomposition (`TauCeti.PadicTest.hasPartitions_of_periodCoeff_iso`). The proof
writes the underlying `Λ`-module of `P_Λ(b)` as the module-level `p`-adic completion of
`Λ ⊗_{W(k)} W(b)` (`CommAlgCat.completedExtendScalarsModuleIso`), so that `periodCoeff Λ K` is the
Witt vectors of the tilt followed by additive functors of modules, which preserve binary
products.

No hypothesis on `Λ` or `K` is needed. In the `p`-adic comparison, `(Λ, K)` is a period ring
pair: `Λ` is `p`-complete without `p`-torsion, `p` divides the image of `ξ`, and the image of `τ`
is a unit in `K`.

## Main definitions and results

* `CommAlgCat.periodAlg`: the functor `b ↦ P_Λ(b) = (Λ ⊗_{W(k)} W(b))^` on `k`-algebras.
* `CommAlgCat.periodCoeff`: the functor `b ↦ K ⊗_Λ P_Λ(b)` from `k`-algebras to `K`-modules.
* `TauCeti.PadicTest.wittTilt`: the functor `S ↦ W(S♭)` to `A_inf`-algebras.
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

universe u v

namespace CommAlgCat

variable (p : ℕ) [Fact p.Prime] (k : Type u) [CommRing k]
variable (Λ : Type v) [CommRing Λ] [Algebra (WittVector p k) Λ]

/-- The period algebra `P_Λ(b) = (Λ ⊗_{W(k)} W(b))^` of a `k`-algebra `b`, the `p`-adic completion
of the base change to `Λ` of the Witt vectors of `b`, as a functor from `k`-algebras to
`Λ`-algebras. -/
noncomputable abbrev periodAlg : CommAlgCat.{v} k ⥤ CommAlgCat.{v} Λ :=
  wittVector p k ⋙
    completedExtendScalars.{u, v, v} (WittVector p k) Λ (Ideal.span {(p : WittVector p k)})
      (Submodule.fg_span_singleton _) ⋙
    ObjectProperty.ι _

variable (K : Type v) [CommRing K] [Algebra Λ K]

/-- The period coefficients `b ↦ K ⊗_Λ P_Λ(b)` of a `Λ`-algebra `K`, as a functor from `k`-algebras
to `K`-modules. -/
noncomputable abbrev periodCoeff : CommAlgCat.{v} k ⥤ ModuleCat.{v} K :=
  periodAlg p k Λ ⋙ forget₂ (CommAlgCat.{v} Λ) (AlgCat.{v} Λ) ⋙
    forget₂ (AlgCat.{v} Λ) (ModuleCat.{v} Λ) ⋙ ModuleCat.extendScalars (algebraMap Λ K)

/-- The underlying `Λ`-module of `P_Λ(b)` is the module-level `p`-adic completion of
`Λ ⊗_{W(k)} W(b)`, naturally in `b`: `CommAlgCat.completedExtendScalarsModuleIso` at `W(b)`. -/
private noncomputable def periodAlgModuleIso :
    wittVector p k ⋙ forget₂ (CommAlgCat.{v} (WittVector p k)) (AlgCat.{v} (WittVector p k)) ⋙
        forget₂ (AlgCat.{v} (WittVector p k)) (ModuleCat.{v} (WittVector p k)) ⋙
        ModuleCat.extendScalars (algebraMap (WittVector p k) Λ) ⋙
        ModuleCat.adicCompletion
          ((Ideal.span {(p : WittVector p k)}).map (algebraMap (WittVector p k) Λ)) ≅
      periodAlg p k Λ ⋙ forget₂ (CommAlgCat.{v} Λ) (AlgCat.{v} Λ) ⋙
        forget₂ (AlgCat.{v} Λ) (ModuleCat.{v} Λ) :=
  Functor.isoWhiskerLeft (wittVector p k)
    (completedExtendScalarsModuleIso.{u, v, v} _ Λ _ (Submodule.fg_span_singleton _))

end CommAlgCat

namespace TauCeti.PadicTest

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)]

variable (p R) in
/-- The functor `S ↦ W(S♭)` from `p`-adic tests to algebras over `A_inf = W(R♭)`. -/
noncomputable abbrev wittTilt : PadicTest p R ⥤ CommAlgCat.{u} (WittVector p (PreTilt R p)) :=
  tilt ⋙ CommAlgCat.wittVector p (PreTilt R p)

variable (p R) in
/-- The underlying `A_inf`-module of `W(S♭)`. -/
private noncomputable abbrev wittTiltModule :
    PadicTest p R ⥤ ModuleCat.{u} (WittVector p (PreTilt R p)) :=
  wittTilt p R ⋙ forget₂ (CommAlgCat.{u} (WittVector p (PreTilt R p)))
    (AlgCat.{u} (WittVector p (PreTilt R p))) ⋙
    forget₂ (AlgCat.{u} (WittVector p (PreTilt R p))) (ModuleCat.{u} (WittVector p (PreTilt R p)))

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
  have hW : HasPartitions (ringFunctor (p := p) (R := R))
      (wittTiltModule p R ⋙
        forget₂ (ModuleCat.{u} (WittVector p (PreTilt R p))) AddCommGrpCat) :=
    { exists_quotient := (hasPartitions_ringFunctor p R).exists_quotient
      bijective_prod := fun {A _ _} π₁ π₂ hπ ↦ by
        -- `W(π)` acts by `WittVector.map (tiltAlgHom π)`, and the forgetful functors keep it.
        have e (x : WittVector p A.TiltRing) :
            (((CommAlgCat.wittVector p (PreTilt R p)).map (tilt.map π₁)).hom x,
              ((CommAlgCat.wittVector p (PreTilt R p)).map (tilt.map π₂)).hom x) =
            (WittVector.map (tiltAlgHom (c := A) π₁).toRingHom x,
              WittVector.map (tiltAlgHom (c := A) π₂).toRingHom x) :=
          Prod.ext (CommAlgCat.wittVector_map_hom_apply p (tilt.map π₁) x)
            (CommAlgCat.wittVector_map_hom_apply p (tilt.map π₂) x)
        have h := bijective_prod_wittVector_tilt π₁ π₂ hπ
        rw [← funext e] at h
        exact h }
  let U := ModuleCat.extendScalars (algebraMap (WittVector p (PreTilt R p)) Λ) ⋙
    ModuleCat.adicCompletion ((Ideal.span {(p : WittVector p (PreTilt R p))}).map
      (algebraMap (WittVector p (PreTilt R p)) Λ)) ⋙
    ModuleCat.extendScalars (algebraMap Λ K)
  -- `U` is additive, so it preserves binary biproducts, which are binary products of modules.
  have := preservesBinaryBiproducts_of_preservesBiproducts U
  have : PreservesLimitsOfShape (Discrete WalkingPair) U :=
    preservesBinaryProducts_of_preservesBinaryBiproducts U
  exact hW.of_moduleCat_comp_iso U <|
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Functor.isoWhiskerLeft tilt
        (CommAlgCat.periodAlgModuleIso p (PreTilt R p) Λ))
        (ModuleCat.extendScalars (algebraMap Λ K)) ≪≫
      e

end TauCeti.PadicTest
