/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.LocalSite
public import TauCeti.Topology.Sheaves.Stalks.ConstantSheaf

/-!
# Sheaves on a one-point space

On a space with one point `x`, the only open neighbourhood of `x` is the whole space. So the germ
map from the global sections of a presheaf to its stalk at `x` is an isomorphism
(`TopCat.Presheaf.isIso_germ_top`), and every sheaf is the constant sheaf associated with its stalk,
naturally in the sheaf (`TopCat.Sheaf.stalkFunctorCompConstantSheafIso`).

## References

* [Stacks Project, Tag 007N](https://stacks.math.columbia.edu/tag/007N), for stalks of sheaves.
-/

public section

open CategoryTheory Limits TopologicalSpace Opposite

universe u

noncomputable section

variable {X : TopCat.{u}} [Subsingleton X]

namespace TopCat

/-- On a one-point space, an open set that contains the point is the whole space. -/
private theorem opens_eq_top_of_mem {x : X} {U : Opens X} (hx : x ∈ U) : U = ⊤ :=
  top_unique fun y _ ↦ Subsingleton.elim x y ▸ hx

namespace Presheaf

variable {C : Type*} [Category.{u} C] [HasColimits C]

/-- On a one-point space, the germ map from global sections to the stalk is an isomorphism. -/
instance isIso_germ_top (F : X.Presheaf C) (x : X) : IsIso (F.germ ⊤ x (Opens.mem_top x)) :=
  -- a germ map is by definition the inclusion of a term into the colimit over the neighbourhoods
  have h : IsIso (colimit.ι ((OpenNhds.inclusion x).op ⋙ F)
      (op (⟨⊤, Opens.mem_top x⟩ : OpenNhds x))) :=
    isIso_ι_of_isTerminal (IsTerminal.ofUniqueHom
      (fun V ↦ (homOfLE (opens_eq_top_of_mem V.unop.property).ge :
        (⟨⊤, Opens.mem_top x⟩ : OpenNhds x) ⟶ V.unop).op)
      fun _ _ ↦ Subsingleton.elim _ _) _
  h

end Presheaf

/-- The site of open subsets of a one-point space is local: a covering of the whole space contains
the whole space. -/
instance isLocalSite_of_subsingleton [Nonempty X] :
    (Opens.grothendieckTopology X).IsLocalSite where
  eq_top_of_mem S hS := by
    obtain ⟨x⟩ := ‹Nonempty X›
    have htop : (⊤_ (Opens X)) = ⊤ := terminalIsTerminal.uniqueUpToIso isTerminalTop |>.to_eq
    obtain ⟨U, f, hf, hx⟩ := hS x (htop ▸ Opens.mem_top x)
    obtain rfl : U = (⊤_ (Opens X)) := (opens_eq_top_of_mem hx).trans htop.symm
    exact (Sieve.id_mem_iff_eq_top).1 (Subsingleton.elim f (𝟙 _) ▸ hf)

namespace Sheaf

open Presheaf

variable {A : Type*} [Category.{u} A] {FA : A → A → Type*} {CA : A → Type u}
variable [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [instCA : ConcreteCategory.{u} A FA]
variable [HasColimits A]
variable [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
variable [PreservesFilteredColimits (CategoryTheory.forget A)]
variable [(CategoryTheory.forget A).ReflectsIsomorphisms]

include instCA in
/-- On a one-point space, a morphism of sheaves is an isomorphism when it is one on global
sections. -/
theorem isIso_of_isIso_app_top {F G : X.Sheaf A} (f : F ⟶ G)
    [IsIso (f.hom.app (op ⊤))] : IsIso f := by
  have (x : X) : IsIso ((stalkFunctor A x).map f.hom) := by
    have h := stalkFunctor_map_germ ⊤ x (Opens.mem_top x) f.hom
    have : IsIso (F.presheaf.germ ⊤ x (Opens.mem_top x) ≫ (stalkFunctor A x).map f.hom) := by
      rw [h]; infer_instance
    exact IsIso.of_isIso_comp_left (F.presheaf.germ ⊤ x (Opens.mem_top x)) _
  exact isIso_of_stalkFunctor_map_iso (FC := FA) f

variable (A) in
/-- On a space with only the point `x`, every sheaf is the constant sheaf associated with its stalk
at `x`, naturally in the sheaf. -/
def stalkFunctorCompConstantSheafIso (x : X) :
    (forget A X ⋙ stalkFunctor A x) ⋙ constantSheaf (Opens.grothendieckTopology X) A ≅
      𝟭 (X.Sheaf A) :=
  haveI : Nonempty X := ⟨x⟩
  let adj := constantSheafAdj (Opens.grothendieckTopology X) A isTerminalTop
  let γ : (sheafSections (Opens.grothendieckTopology X) A).obj (op ⊤) ≅
      forget A X ⋙ stalkFunctor A x :=
    NatIso.ofComponents
      -- elaborated without the expected type, whose objects are the sections only after unfolding
      (fun F : X.Sheaf A ↦ (asIso (F.presheaf.germ ⊤ x (Opens.mem_top x)) :))
      fun f ↦ (stalkFunctor_map_germ ⊤ x (Opens.mem_top x) f.hom).symm
  haveI := GrothendieckTopology.IsLocalSite.full_constantSheaf.{u} (Opens.grothendieckTopology X) A
  haveI := GrothendieckTopology.IsLocalSite.faithful_constantSheaf.{u}
    (Opens.grothendieckTopology X) A
  haveI (F : X.Sheaf A) : IsIso (adj.counit.app F) :=
    -- the unit is an isomorphism, so the counit is one on global sections by a triangle identity
    haveI : IsIso ((adj.counit.app F).hom.app (op ⊤)) :=
      IsIso.of_isIso_fac_left (adj.right_triangle_components F)
    isIso_of_isIso_app_top (FA := FA) _
  haveI : IsIso adj.counit := NatIso.isIso_of_isIso_app _
  Functor.isoWhiskerRight γ.symm _ ≪≫ asIso adj.counit

end Sheaf

end TopCat
