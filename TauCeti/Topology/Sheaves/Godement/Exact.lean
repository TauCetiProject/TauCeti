/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import TauCeti.Topology.Sheaves.Godement.Basic

/-!
# Exactness of the Godement functor

The Godement functor sends a sheaf `F` on `X` to `∏ₓ (iₓ)_* Fₓ`. Taking stalks is exact, and
sections of the product over an open subset `U` are the product of the stalks at the points of `U`.
So the Godement functor is exact when products are exact in the coefficient category, for instance
for sheaves of abelian groups or of modules over a ring. It even sends epimorphisms of sheaves to
morphisms that are epimorphisms on sections over every open subset.

## Main results

* `TauCeti.Topology.epi_skyscraperProductFunctor_map_hom_app`: products of skyscraper sheaves turn
  families of epimorphisms into epimorphisms on sections.
* `TauCeti.Topology.preservesFiniteLimits_godement`: the Godement functor is left exact.
* `TauCeti.Topology.preservesHomology_godement`: the Godement functor is exact when products are
  exact in the coefficient category.

## References

* The Stacks Project, Cohomology of Sheaves, Section 20.30 (Godement resolution), tag 0FKR.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

noncomputable section

namespace TauCeti.Topology

variable (C : Type*) [Category.{u} C] [Abelian C] (X : TopCat.{u})

/- Products of epimorphisms are epimorphisms when products are exact. -/
private theorem epi_piMap [HasProducts.{u} C] [AB4StarOfSize.{u} C] {ι : Type u} {M N : ι → C}
    (f : ∀ i, M i ⟶ N i) [∀ i, Epi (f i)] : Epi (Limits.Pi.map f) := by
  have : Epi (Discrete.natTrans (F := Discrete.functor M) (G := Discrete.functor N)
      fun i ↦ f i.as) :=
    have (i : Discrete ι) : Epi ((Discrete.natTrans (F := Discrete.functor M)
      (G := Discrete.functor N) fun i ↦ f i.as).app i) := inferInstanceAs (Epi (f i.as))
    NatTrans.epi_of_epi_app _
  exact inferInstanceAs (Epi (lim.map _))

/-- If products are exact in `C`, the products of skyscraper sheaves of a family of epimorphisms
form an epimorphism, even on sections over every open subset. -/
theorem epi_skyscraperProductFunctor_map_hom_app [HasProducts.{u} C] [AB4StarOfSize.{u} C]
    {M N : X → C} (α : M ⟶ N) [∀ x, Epi (α x)] (U : (Opens X)ᵒᵖ) :
    Epi (((skyscraperProductFunctor C X).map α).hom.app U) := by
  classical
  let ev : X.Sheaf C ⥤ C := TopCat.Sheaf.forget C X ⋙ (evaluation (Opens X)ᵒᵖ C).obj U
  have h (x : X) : Epi (ev.map ((skyscraperSheafFunctor x).map (α x))) := by
    induction U with | op U => ?_
    by_cases hx : x ∈ U
    · have := skyscraperSheafFunctor_map_hom_app_of_mem x (α x) hx
      change Epi (((skyscraperSheafFunctor x).map (α x)).hom.app (op U))
      rw [this]
      infer_instance
    · exact (isIso_of_isTerminal (isTerminalSkyscraperSheafObjObjOfNotMem (A := M x) hx)
        (isTerminalSkyscraperSheafObjObjOfNotMem (A := N x) hx)
        (ev.map ((skyscraperSheafFunctor x).map (α x)))).epi_of_iso _
  have h' := epi_piMap C fun x ↦ ev.map ((skyscraperSheafFunctor x).map (α x))
  have h'' : ev.map (Limits.Pi.map fun x ↦ (skyscraperSheafFunctor x).map (α x)) =
      (PreservesProduct.iso ev _).hom ≫
        Limits.Pi.map (fun x ↦ ev.map ((skyscraperSheafFunctor x).map (α x))) ≫
          (PreservesProduct.iso ev _).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    refine Pi.hom_ext _ _ fun x ↦ ?_
    simp [← Functor.map_comp]
  change Epi (ev.map (Limits.Pi.map fun x ↦ (skyscraperSheafFunctor x).map (α x)))
  rw [h'']
  infer_instance

variable [HasColimits C] [HasLimits C]
  {FC : C → C → Type*} {CC : C → Type u} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
  [instCC : ConcreteCategory.{u} C FC] [PreservesFilteredColimits (CategoryTheory.forget C)]
  [PreservesLimits (CategoryTheory.forget C)]

include instCC in
/-- The functor of all stalks is left exact: limits of families are computed at each point. -/
theorem preservesFiniteLimits_stalksFunctor : PreservesFiniteLimits (stalksFunctor C X) :=
  ⟨fun _ _ _ ↦ ⟨fun {K} ↦ ⟨fun hc ↦
    have h (x : X) := isLimitOfPreserves
      (TopCat.Sheaf.forget C X ⋙ TopCat.Presheaf.stalkFunctor C x) hc
    let p (s : Cone (K ⋙ stalksFunctor C X)) (x : X) :
        Cone (K ⋙ TopCat.Sheaf.forget C X ⋙ TopCat.Presheaf.stalkFunctor C x) :=
      { pt := s.pt x
        π := { app j := s.π.app j x, naturality _ _ f := congrFun (s.π.naturality f) x } }
    ⟨{ lift s x := (h x).lift (p s x)
       fac s j := funext fun x ↦ (h x).fac (p s x) j
       uniq s m w := funext fun x ↦ (h x).uniq (p s x) (m x) fun j ↦ congrFun (w j) x }⟩⟩⟩⟩

include instCC in
/-- The Godement functor is left exact: it is the functor of all stalks followed by
a right adjoint. -/
theorem preservesFiniteLimits_godement : PreservesFiniteLimits (godement C X) :=
  have := preservesFiniteLimits_stalksFunctor C X
  have : PreservesLimits (skyscraperProductFunctor C X) :=
    (stalksSkyscraperProductAdjunction C X).rightAdjoint_preservesLimits
  comp_preservesFiniteLimits (stalksFunctor C X) (skyscraperProductFunctor C X)

include instCC in
/-- **The Godement functor is exact** when products are exact in `C`. -/
theorem preservesHomology_godement [(CategoryTheory.forget C).ReflectsIsomorphisms]
    [AB4StarOfSize.{u} C] : (godement C X).PreservesHomology := by
  have := preservesFiniteLimits_godement C X
  refine ((Functor.exact_tfae (godement C X)).out 1 3).1 fun S hS ↦ ?_
  have := hS.mono_f
  have := hS.epi_g
  have (x : X) : Epi ((stalksFunctor C X).map S.g x) :=
    inferInstanceAs (Epi ((TopCat.Sheaf.forget C X ⋙ TopCat.Presheaf.stalkFunctor C x).map S.g))
  have h (U : (Opens X)ᵒᵖ) : Epi (((godement C X).map S.g).hom.app U) :=
    epi_skyscraperProductFunctor_map_hom_app C X ((stalksFunctor C X).map S.g) U
  have h' : Epi ((TopCat.Sheaf.forget C X).map ((godement C X).map S.g)) :=
    @NatTrans.epi_of_epi_app _ _ _ _ _ _ _ h
  exact { exact := (hS.exact.map_of_mono_of_preservesKernel (godement C X) ‹_› inferInstance)
          mono_f := inferInstanceAs (Mono ((godement C X).map S.f))
          epi_g := (TopCat.Sheaf.forget C X).epi_of_epi_map h' }

end TauCeti.Topology
