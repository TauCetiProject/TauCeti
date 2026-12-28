/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import TauCeti.Topology.Sheaves.Godement.Basic
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
import TauCeti.CategoryTheory.Abelian.GrothendieckAxioms.Products
import TauCeti.CategoryTheory.Limits.Pi

/-!
# Exactness of the Godement functor

The Godement functor sends a sheaf `F` on `X` to `∏ₓ (iₓ)_* Fₓ`. Sections of this product over an
open subset `U` are the product of the stalks at the points of `U`. So the Godement functor is left
exact if taking stalks is, and it is exact if moreover products indexed by the points of `X` are
exact in the coefficient category. It even sends epimorphisms of sheaves to morphisms that are
epimorphisms on sections over every open subset. Taking stalks is left exact for sheaves valued in
an abelian concrete category whose forgetful functor preserves limits and filtered colimits, for
instance for sheaves of abelian groups or of modules over a ring.

## Main results

* `TauCeti.Topology.epi_skyscraperProductFunctor_map_hom_app`: products of skyscraper sheaves
  send pointwise epimorphisms to epimorphisms on sections if products preserve epimorphisms.
* `TauCeti.Topology.epi_godement_map_hom_app`: if products preserve epimorphisms, the Godement
  functor sends epimorphisms of sheaves to epimorphisms on sections.
* `TauCeti.Topology.preservesFiniteLimits_godement`: if taking stalks is left exact, the Godement
  functor is left exact.
* `TauCeti.Topology.preservesHomology_godement`: if moreover products are exact in the coefficient
  category, the Godement functor is exact.

## References

* The Stacks Project, Cohomology of Sheaves, Section 20.30 (Godement resolution), tag 0FKR.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

noncomputable section

namespace TauCeti.Topology

variable (C : Type*) [Category.{u} C] (X : TopCat.{u})

/-- If products indexed by the points of `X` preserve epimorphisms, a pointwise epimorphism
induces an epimorphism on sections of the products of skyscraper sheaves over every open. -/
theorem epi_skyscraperProductFunctor_map_hom_app [HasProducts.{u} C]
    [(lim (J := Discrete X) (C := C)).PreservesEpimorphisms]
    {M N : X → C} (α : M ⟶ N) [∀ x, Epi (α x)]
    (U : (Opens X)ᵒᵖ) : Epi (((skyscraperProductFunctor C X).map α).hom.app U) := by
  classical
  induction U with | op U => ?_
  let ev : X.Sheaf C ⥤ C := TopCat.Sheaf.forget C X ⋙ (evaluation (Opens X)ᵒᵖ C).obj (op U)
  have h (x : X) : Epi (ev.map ((skyscraperSheafFunctor x).map (α x))) := by
    by_cases hx : x ∈ U
    · have := skyscraperSheafFunctor_map_hom_app_of_mem x (α x) hx
      -- `ev` sends a morphism of sheaves to its component at `U` by definition.
      change Epi (((skyscraperSheafFunctor x).map (α x)).hom.app (op U))
      rw [this]
      infer_instance
    · exact (isIso_of_isTerminal (isTerminalSkyscraperSheafObjObjOfNotMem (A := M x) hx)
        (isTerminalSkyscraperSheafObjObjOfNotMem (A := N x) hx)
        (ev.map ((skyscraperSheafFunctor x).map (α x)))).epi_of_iso _
  have h'' : ev.map (Limits.Pi.map fun x ↦ (skyscraperSheafFunctor x).map (α x)) =
      (PreservesProduct.iso ev _).hom ≫
        Limits.Pi.map (fun x ↦ ev.map ((skyscraperSheafFunctor x).map (α x))) ≫
          (PreservesProduct.iso ev _).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    refine Pi.hom_ext _ _ fun x ↦ ?_
    simp [← Functor.map_comp]
  rw [skyscraperProductFunctor_map]
  -- Again `ev` sends a morphism of sheaves to its component at `U` by definition.
  change Epi (ev.map (Limits.Pi.map fun x ↦ (skyscraperSheafFunctor x).map (α x)))
  rw [h'']
  infer_instance

/-- If products indexed by the points of `X` preserve epimorphisms, the Godement functor sends
epimorphisms of sheaves to epimorphisms on sections over every open subset. -/
theorem epi_godement_map_hom_app [HasColimits C] [HasProducts.{u} C]
    [(lim (J := Discrete X) (C := C)).PreservesEpimorphisms]
    {F G : X.Sheaf C} (α : F ⟶ G) [Epi α]
    (U : (Opens X)ᵒᵖ) : Epi (((godement C X).map α).hom.app U) := by
  have hmap : (godement C X).map α =
      (skyscraperProductFunctor C X).map ((stalksFunctor C X).map α) :=
    Functor.comp_map _ _ _
  have (x : X) : Epi ((stalksFunctor C X).map α x) := by
    rw [stalksFunctor_map]
    -- `α.hom` is by definition the image of `α` under `TopCat.Sheaf.forget C X`.
    exact inferInstanceAs
      (Epi ((TopCat.Sheaf.forget C X ⋙ TopCat.Presheaf.stalkFunctor C x).map α))
  rw [hmap]
  exact epi_skyscraperProductFunctor_map_hom_app C X _ U

section LeftExact

variable (C : Type*) [Category.{u} C] (X : TopCat.{u}) [HasColimits C]
  [∀ x : X, PreservesFiniteLimits (TopCat.Sheaf.forget C X ⋙ TopCat.Presheaf.stalkFunctor C x)]

/-- If taking the stalk of a sheaf at each point is left exact, the functor of all stalks is left
exact. -/
instance preservesFiniteLimits_stalksFunctor : PreservesFiniteLimits (stalksFunctor C X) :=
  -- The component of `stalksFunctor C X` at `x` is by definition the stalk functor at `x`.
  ⟨fun _ _ _ ↦ ⟨fun {_} ↦ ⟨fun {c} hc ↦
    ⟨((stalksFunctor C X).mapCone c).isLimitOfPiEval fun x ↦ isLimitOfPreserves
      (TopCat.Sheaf.forget C X ⋙ TopCat.Presheaf.stalkFunctor C x) hc⟩⟩⟩⟩

/-- If taking the stalk of a sheaf at each point is left exact, the Godement functor is left
exact. -/
instance preservesFiniteLimits_godement [HasProducts.{u} C] :
    PreservesFiniteLimits (godement C X) :=
  have : PreservesLimits (skyscraperProductFunctor C X) :=
    (stalksSkyscraperProductAdjunction C X).rightAdjoint_preservesLimits
  -- `godement C X` is by definition this composite.
  comp_preservesFiniteLimits (stalksFunctor C X) (skyscraperProductFunctor C X)

end LeftExact

/-- **The Godement functor is exact** for sheaves valued in an abelian category in which products
indexed by the points of `X` are exact, if taking stalks is left exact. This applies to modules over
a ring and to abelian groups. -/
instance preservesHomology_godement [Abelian C] [HasColimits C] [HasProducts.{u} C]
    [HasSheafify (Opens.grothendieckTopology X) C]
    [∀ x : X, PreservesFiniteLimits (TopCat.Sheaf.forget C X ⋙ TopCat.Presheaf.stalkFunctor C x)]
    [HasExactLimitsOfShape (Discrete X) C] : (godement C X).PreservesHomology := by
  have : (godement C X).PreservesEpimorphisms := ⟨fun α _ ↦
    have := epi_godement_map_hom_app C X α
    -- `TopCat.Sheaf.forget C X` sends a morphism to its underlying morphism of presheaves.
    (TopCat.Sheaf.forget C X).epi_of_epi_map
      (NatTrans.epi_of_epi_app ((godement C X).map α).hom)⟩
  exact Functor.preservesHomology_of_preservesEpis_and_kernels _

end TauCeti.Topology
