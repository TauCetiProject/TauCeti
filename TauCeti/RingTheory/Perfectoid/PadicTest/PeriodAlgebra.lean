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
import TauCeti.RingTheory.AdicCompletion.Extended

/-!
# Period algebras of tilts of `p`-adic tests and their partitions

Let `R` be a commutative ring with `p` not a unit, `A_inf = W(R♭)` the Witt vectors of its tilt,
and `Λ` an `A_inf`-algebra. For a `p`-adic test `S` over `R`, the period algebra of its tilt is
`P_Λ(S♭) = (Λ ⊗_{A_inf} W(S♭))^`, the `p`-adic completion of the base change to `Λ` of the Witt
vectors of the tilt. It is a functor `TauCeti.PadicTest.periodAlg Λ` from `p`-adic tests to
`Λ`-algebras. For a `Λ`-algebra `K`, the period coefficients `S ↦ K ⊗_Λ P_Λ(S♭)` form a functor
`TauCeti.PadicTest.periodCoeff Λ K` to `K`-modules.

Tilting, Witt vectors, base change and `p`-adic completion commute with finite products, so every
functor isomorphic to `periodCoeff Λ K` turns a decomposition of a test as a product of two tests
into a product decomposition (`TauCeti.PadicTest.hasPartitions_of_periodCoeff_iso`). The proof
writes the underlying `Λ`-module of `P_Λ(S♭)` as the module-level `p`-adic completion of
`Λ ⊗_{A_inf} W(S♭)` (`AdicCompletion.mapAlgebraMapLinearEquiv`), so that `periodCoeff Λ K` is the
Witt vectors of the tilt followed by additive functors of modules, which preserve binary
products.

No hypothesis on `Λ` or `K` is needed. In the `p`-adic comparison, `(Λ, K)` is a period ring
pair: `Λ` is `p`-complete without `p`-torsion, `p` divides the image of `ξ`, and the image of `τ`
is a unit in `K`.

## Main definitions and results

* `TauCeti.PadicTest.wittTilt`: the functor `S ↦ W(S♭)` to `A_inf`-algebras.
* `TauCeti.PadicTest.periodAlg`: the functor `S ↦ P_Λ(S♭) = (Λ ⊗_{A_inf} W(S♭))^`.
* `TauCeti.PadicTest.periodCoeff`: the functor `S ↦ K ⊗_Λ P_Λ(S♭)` to `K`-modules.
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

/-- The period algebra `P_Λ(S♭) = (Λ ⊗_{A_inf} W(S♭))^` of the tilt of a `p`-adic test, the
`p`-adic completion of the base change to `Λ` of the Witt vectors of the tilt, as a functor from
`p`-adic tests to `Λ`-algebras. -/
noncomputable abbrev periodAlg : PadicTest p R ⥤ CommAlgCat.{u} Λ :=
  wittTilt p R ⋙
    CommAlgCat.completedExtendScalars.{u, u, u} (WittVector p (PreTilt R p)) Λ
      (Ideal.span {(p : WittVector p (PreTilt R p))}) (Submodule.fg_span_singleton _) ⋙
    ObjectProperty.ι _

variable (K : Type u) [CommRing K] [Algebra Λ K]

/-- The period coefficients `S ↦ K ⊗_Λ P_Λ(S♭)` of a `Λ`-algebra `K`, as a functor from `p`-adic
tests to `K`-modules. -/
noncomputable abbrev periodCoeff : PadicTest p R ⥤ ModuleCat.{u} K :=
  periodAlg Λ ⋙ forget₂ (CommAlgCat.{u} Λ) (AlgCat.{u} Λ) ⋙
    forget₂ (AlgCat.{u} Λ) (ModuleCat.{u} Λ) ⋙ ModuleCat.extendScalars (algebraMap Λ K)

/-- The underlying `Λ`-module of `P_Λ(S♭)` is the module-level `p`-adic completion of
`Λ ⊗_{A_inf} W(S♭)`, naturally in the test. -/
private noncomputable def periodAlgModuleIso :
    wittTiltModule p R ⋙
        ModuleCat.extendScalars (algebraMap (WittVector p (PreTilt R p)) Λ) ⋙
        ModuleCat.adicCompletion
          ((Ideal.span {(p : WittVector p (PreTilt R p))}).map
            (algebraMap (WittVector p (PreTilt R p)) Λ)) ≅
      periodAlg Λ ⋙ forget₂ (CommAlgCat.{u} Λ) (AlgCat.{u} Λ) ⋙
        forget₂ (AlgCat.{u} Λ) (ModuleCat.{u} Λ) :=
  NatIso.ofComponents
    (fun c ↦ (ModuleCat.adicCompletion _).mapIso (ModuleCat.extendScalarsAlgebraMapIso _) ≪≫
      (AdicCompletion.mapAlgebraMapLinearEquiv _
        ((CommAlgCat.extendScalars (WittVector p (PreTilt R p)) Λ).obj ((wittTilt p R).obj c))
        ((CommAlgCat.extendScalars (WittVector p (PreTilt R p)) Λ).obj
          ((wittTilt p R).obj c))).toModuleIso)
    fun {c d} f ↦ by
      -- Move the base change of `W(f)` across `extendScalarsAlgebraMapIso` inside the completion,
      -- then compare the module and algebra completions of `Λ ⊗ W(f)`.
      have hφ := congrArg ModuleCat.Hom.hom
        (ModuleCat.extendScalarsAlgebraMapIso_hom_naturality (S := Λ) ((wittTiltModule p R).map f))
      refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
      simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.comp_map, ModuleCat.hom_comp,
        LinearMap.comp_apply, ModuleCat.hom_ofHom, LinearMap.restrictScalars_apply,
        LinearEquiv.toModuleIso_hom]
      simp only [Functor.comp_map, ModuleCat.hom_comp, ModuleCat.hom_ofHom] at hφ
      rw [AdicCompletion.map_comp_apply, hφ, ← AdicCompletion.map_comp_apply]
      have hb : LinearMap.baseChange Λ (ModuleCat.Hom.hom ((wittTiltModule p R).map f)) =
          (Algebra.TensorProduct.map (AlgHom.id Λ Λ)
            ((CommAlgCat.wittVector p (PreTilt R p)).map (tilt.map f)).hom).toLinearMap :=
        LinearMap.ext fun t ↦ by
          induction t using TensorProduct.inductionOn with
          | tmul => rfl
          | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
      simp only [Functor.comp_map] at hb
      rw [hb]
      -- The remaining right side is `mapₐ` of the same algebra map, up to unfolding the functors.
      exact (AdicCompletion.mapAlgebraMapLinearEquiv_map_algHom _
        (Algebra.TensorProduct.map (AlgHom.id Λ Λ)
          ((CommAlgCat.wittVector p (PreTilt R p)).map (tilt.map f)).hom) (x := _)).trans rfl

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
    -- The forgetful functors keep the underlying map `WittVector.map (tiltAlgHom π)`.
    { exists_quotient := (hasPartitions_ringFunctor p R).exists_quotient
      bijective_prod := fun π₁ π₂ hπ ↦ bijective_prod_wittVector_tilt π₁ π₂ hπ }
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
      Functor.isoWhiskerRight (periodAlgModuleIso Λ) (ModuleCat.extendScalars (algebraMap Λ K)) ≪≫
      e

end TauCeti.PadicTest
