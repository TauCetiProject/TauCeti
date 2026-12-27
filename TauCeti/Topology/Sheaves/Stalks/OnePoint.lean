/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.LocalSite
public import TauCeti.Topology.Sheaves.Stalks.ConstantSheaf

/-!
# Sheaves on an indiscrete space

On an indiscrete space, for instance on a space with one point, the only open neighbourhood of a
point `x` is the whole space. So the germ map from the global sections of a presheaf to its stalk at
`x` is an isomorphism (`TopCat.Presheaf.isIso_germ_top`), and if the space is nonempty its site of
open subsets is local (`TopCat.isLocalSite_of_indiscreteTopology`). These two statements need only a
point whose sole open neighbourhood is the whole space
(`TopCat.Presheaf.isIso_germ_top_of_forall_eq_top`, `TopCat.isLocalSite_of_forall_eq_top`). On an
indiscrete space, moreover, every sheaf is the constant sheaf associated with its stalk, naturally
in the sheaf (`TopCat.Sheaf.stalkFunctorCompConstantSheafIso`).

## References

* [Stacks Project, Tag 007N](https://stacks.math.columbia.edu/tag/007N), for stalks of sheaves.
-/

public section

open CategoryTheory Limits TopologicalSpace Opposite

universe u

noncomputable section

variable {X : TopCat.{u}}

namespace TopCat

namespace Presheaf

variable {C : Type*} [Category.{u} C] [HasColimits C]

/-- If the whole space is the only open neighbourhood of `x`, for instance if `x` is the closed
point of the spectrum of a local ring, the germ map from global sections to the stalk at `x` is an
isomorphism. -/
theorem isIso_germ_top_of_forall_eq_top (F : X.Presheaf C) {x : X}
    (hx : ∀ U : Opens X, x ∈ U → U = ⊤) : IsIso (F.germ ⊤ x (Opens.mem_top x)) :=
  -- a germ map is by definition the inclusion of a term into the colimit over the neighbourhoods
  have h : IsIso (colimit.ι ((OpenNhds.inclusion x).op ⋙ F)
      (op (⟨⊤, Opens.mem_top x⟩ : OpenNhds x))) :=
    isIso_ι_of_isTerminal (IsTerminal.ofUniqueHom
      (fun V ↦ (homOfLE (hx _ V.unop.property).ge :
        (⟨⊤, Opens.mem_top x⟩ : OpenNhds x) ⟶ V.unop).op)
      fun _ _ ↦ Subsingleton.elim _ _) _
  h

/-- On an indiscrete space, the germ map from global sections to the stalk is an isomorphism. -/
instance isIso_germ_top [IndiscreteTopology X] (F : X.Presheaf C) (x : X) :
    IsIso (F.germ ⊤ x (Opens.mem_top x)) :=
  F.isIso_germ_top_of_forall_eq_top fun U hU ↦
    U.eq_bot_or_top.resolve_left fun h ↦ by simp [h] at hU

end Presheaf

/-- If some point `x` has the whole space as its only open neighbourhood, the site of open subsets
is local: a covering of the whole space contains the whole space. -/
theorem isLocalSite_of_forall_eq_top {x : X} (hx : ∀ U : Opens X, x ∈ U → U = ⊤) :
    (Opens.grothendieckTopology X).IsLocalSite where
  eq_top_of_mem S hS := by
    have htop : (⊤_ (Opens X)) = ⊤ := terminalIsTerminal.uniqueUpToIso isTerminalTop |>.to_eq
    obtain ⟨U, f, hf, hxU⟩ := hS x (htop ▸ Opens.mem_top x)
    obtain rfl : U = (⊤_ (Opens X)) := (hx U hxU).trans htop.symm
    exact (Sieve.id_mem_iff_eq_top).1 (Subsingleton.elim f (𝟙 _) ▸ hf)

/-- The site of open subsets of a nonempty indiscrete space is local. -/
instance isLocalSite_of_indiscreteTopology [IndiscreteTopology X] [Nonempty X] :
    (Opens.grothendieckTopology X).IsLocalSite :=
  isLocalSite_of_forall_eq_top (x := Classical.arbitrary X) fun U hU ↦
    U.eq_bot_or_top.resolve_left fun h ↦ by simp [h] at hU

namespace Sheaf

open Presheaf

variable {A : Type*} [Category.{u} A] [IndiscreteTopology X]

/-- On an indiscrete space, a morphism of sheaves is an isomorphism when it is one on global
sections: the only other open set is the empty one, whose sections are a terminal object. -/
theorem isIso_of_isIso_app_top {F G : X.Sheaf A} (f : F ⟶ G)
    [IsIso (f.hom.app (op ⊤))] : IsIso f := by
  have (U : (Opens X)ᵒᵖ) : IsIso (f.hom.app U) := by
    induction U using Opposite.rec with | _ U
    obtain rfl | rfl := U.eq_bot_or_top
    · exact isIso_of_isTerminal F.isTerminalOfEmpty G.isTerminalOfEmpty _
    · infer_instance
  have : IsIso ((sheafToPresheaf _ A).map f) := NatIso.isIso_of_isIso_app f.hom
  exact isIso_of_reflects_iso f (sheafToPresheaf _ A)

variable [HasColimits A] [HasProducts.{u} A] [HasWeakSheafify (Opens.grothendieckTopology X) A]

variable (A) in
/-- On an indiscrete space, every sheaf is the constant sheaf associated with its stalk at any point
`x`, naturally in the sheaf. -/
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
    -- the constant sheaf functor is fully faithful, so the counit is invertible on global sections
    haveI : IsIso ((adj.counit.app F).hom.app (op ⊤)) :=
      inferInstanceAs (IsIso (((sheafSections (Opens.grothendieckTopology X) A).obj (op ⊤)).map
        (adj.counit.app F)))
    isIso_of_isIso_app_top _
  haveI : IsIso adj.counit := NatIso.isIso_of_isIso_app _
  Functor.isoWhiskerRight γ.symm _ ≪≫ asIso adj.counit

variable (A) in
/-- On global sections, `stalkFunctorCompConstantSheafIso` is inverse to the germ map followed by
the map from the stalk to the global sections of its constant sheaf. -/
@[reassoc]
theorem germ_comp_toSheafify_app_comp_stalkFunctorCompConstantSheafIso_hom_app (x : X)
    (F : X.Sheaf A) :
    F.presheaf.germ ⊤ x (Opens.mem_top x) ≫
      (toSheafify (Opens.grothendieckTopology X)
        ((Functor.const (Opens X)ᵒᵖ).obj (F.presheaf.stalk x))).app (op ⊤) ≫
        ((stalkFunctorCompConstantSheafIso A x).hom.app F).hom.app (op ⊤) = 𝟙 _ := by
  let adj := constantSheafAdj (Opens.grothendieckTopology X) A isTerminalTop
  let g := F.presheaf.germ ⊤ x (Opens.mem_top x)
  have hF : (stalkFunctorCompConstantSheafIso A x).hom.app F =
      (constantSheaf (Opens.grothendieckTopology X) A).map (inv g) ≫ adj.counit.app F := rfl
  have h : adj.unit.app (F.presheaf.stalk x) ≫
      ((stalkFunctorCompConstantSheafIso A x).hom.app F).hom.app (op ⊤) = inv g :=
    (adj.unit_comp_map_eq_iff _ (inv g)).2 hF
  rw [← constantSheafAdj_unit_app _ isTerminalTop]
  exact (congrArg (g ≫ ·) h).trans (IsIso.hom_inv_id g)

end Sheaf

end TopCat
