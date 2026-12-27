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
(`TopCat.Presheaf.isIso_germ_top`) and the site of open subsets is local
(`TopCat.isLocalSite_of_subsingleton`). These two statements need only a point whose sole open
neighbourhood is the whole space (`TopCat.Presheaf.isIso_germ_top_of_forall_eq_top`,
`TopCat.isLocalSite_of_forall_eq_top`). On a one-point space, moreover, every sheaf is the constant
sheaf associated with its stalk, naturally in the sheaf
(`TopCat.Sheaf.stalkFunctorCompConstantSheafIso`).

## References

* [Stacks Project, Tag 007N](https://stacks.math.columbia.edu/tag/007N), for stalks of sheaves.
-/

public section

open CategoryTheory Limits TopologicalSpace Opposite

universe u

noncomputable section

variable {X : TopCat.{u}}

namespace TopCat

/-- On a one-point space, an open set that contains the point is the whole space. -/
private theorem opens_eq_top_of_mem [Subsingleton X] {x : X} {U : Opens X} (hx : x ∈ U) : U = ⊤ :=
  top_unique fun y _ ↦ Subsingleton.elim x y ▸ hx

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

/-- On a one-point space, the germ map from global sections to the stalk is an isomorphism. -/
instance isIso_germ_top [Subsingleton X] (F : X.Presheaf C) (x : X) :
    IsIso (F.germ ⊤ x (Opens.mem_top x)) :=
  F.isIso_germ_top_of_forall_eq_top fun _ ↦ opens_eq_top_of_mem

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

/-- The site of open subsets of a one-point space is local. -/
instance isLocalSite_of_subsingleton [Subsingleton X] [Nonempty X] :
    (Opens.grothendieckTopology X).IsLocalSite :=
  isLocalSite_of_forall_eq_top (x := Classical.arbitrary X) fun _ ↦ opens_eq_top_of_mem

namespace Sheaf

open Presheaf

variable {A : Type*} [Category.{u} A] {FA : A → A → Type*} {CA : A → Type u}
variable [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [instCA : ConcreteCategory.{u} A FA]
variable [HasColimits A]
variable [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
variable [PreservesFilteredColimits (CategoryTheory.forget A)]
variable [(CategoryTheory.forget A).ReflectsIsomorphisms] [Subsingleton X]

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
  have hu : inv g ≫ adj.unit.app (F.presheaf.obj (op ⊤)) =
      adj.unit.app (F.presheaf.stalk x) ≫
        ((constantSheaf (Opens.grothendieckTopology X) A).map (inv g)).hom.app (op ⊤) :=
    adj.unit.naturality (inv g)
  have ht : adj.unit.app (F.presheaf.obj (op ⊤)) ≫ (adj.counit.app F).hom.app (op ⊤) = 𝟙 _ :=
    adj.right_triangle_components F
  have h : adj.unit.app (F.presheaf.stalk x) ≫
      ((constantSheaf (Opens.grothendieckTopology X) A).map (inv g)).hom.app (op ⊤) ≫
        (adj.counit.app F).hom.app (op ⊤) = inv g := by
    rw [← reassoc_of% hu, ht]
    exact Category.comp_id _
  rw [hF, ← constantSheafAdj_unit_app _ isTerminalTop]
  exact (congrArg (g ≫ ·) h).trans (IsIso.hom_inv_id g)

end Sheaf

end TopCat
