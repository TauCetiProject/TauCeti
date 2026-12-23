/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
public import Mathlib.Topology.Sheaves.Flasque
public import TauCeti.Topology.JacobsonSpace
public import TauCeti.Topology.Sheaves.Functors
public import TauCeti.Topology.Sheaves.Presheaf
import Mathlib.Order.Zorn

/-!
# Flasqueness is a local property

A sheaf of sets is flasque when all of its restriction maps are surjective. This file proves that
this can be checked locally: if every point of `X` has an open neighbourhood `W` such that every
restriction map `F(V) → F(U)` with `U ⊆ V ⊆ W` is surjective, then every restriction map of `F`
is surjective.

The proof is the classical Zorn argument. Fix `U ⊆ V` and a section `s` over `U`, and order the
extensions of `s` to opens between `U` and `V` by extension of domain. A chain of extensions glues
to an upper bound, so there is a maximal extension `t` over some `O`. Given a point `x ∈ V`, choose
a neighbourhood `W` as above; the restriction of `t` to `O ∩ V ∩ W` extends to `V ∩ W` because
restrictions inside `W` are surjective, and the two sections glue to an extension over
`O ∪ (V ∩ W)`. Maximality forces `x ∈ O`, hence `O = V`.

The argument is carried out for presheaves of types satisfying the sheaf condition, and is then
transported to sheaves valued in a concrete category whose forgetful functor preserves limits, such
as sheaves of modules or of abelian groups. For such sheaves Mathlib's `TopCat.Sheaf.IsFlasque`
asks that all restriction maps be epimorphisms; surjective restrictions are epimorphisms, so the
locality statement yields flasqueness. If the forgetful functor moreover preserves epimorphisms,
flasqueness is shown to be equivalent to flasqueness of the restrictions to the members of some
open cover; since flasqueness is invariant under isomorphism, a sheaf which is locally isomorphic
to flasque sheaves is then flasque.

Extending sections by zero gives another criterion. On a Jacobson space, a sheaf of abelian groups
with only finitely many nonzero stalks is flasque: the support of a section `s` over `U` is closed
in `U` and finite, hence closed in `X`, so `s` glues with zero to a global section.

## Main declarations

* `TopCat.Presheaf.IsFlasque.of_iso`: a presheaf isomorphic to a flasque presheaf is flasque;
* `TopCat.Presheaf.IsSheaf.map_surjective_of_locally_flasque`: the locality statement for
  sheaves of types;
* `TopCat.Presheaf.IsSheaf.isFlasque_of_finite_support`: an abelian sheaf with finitely many
  nonzero stalks on a Jacobson space is flasque;
* `TopCat.Sheaf.map_surjective_of_locally_flasque`: the same statement for sheaves valued in a
  concrete category;
* `TopCat.Sheaf.isFlasque_of_locally_flasque`: local surjectivity of restrictions implies
  flasqueness;
* `TopCat.Sheaf.isFlasque_iff_locally_isFlasque`: a sheaf is flasque if and only if every point
  has an open neighbourhood on which its restriction is flasque;
* `TopCat.Sheaf.isFlasque_of_locally_iso`: a sheaf which is locally isomorphic to flasque sheaves
  is flasque.
* `CategoryTheory.Sheaf.isFlasque`: flasque sheaves, as a class of objects closed under
  isomorphisms.

## References

* R. Godement, *Topologie algébrique et théorie des faisceaux*, Chapitre II, §3.
* G. E. Bredon, *Sheaf Theory*, Chapter II, §5.
-/

public section

universe u w

open CategoryTheory Limits Opposite TopologicalSpace Topology

namespace TopCat

variable {X : TopCat.{u}}

namespace Presheaf

/-- A presheaf isomorphic to a flasque presheaf is flasque. -/
theorem IsFlasque.of_iso {C : Type*} [Category* C] {F G : Presheaf C X} (e : F ≅ G)
    [F.IsFlasque] : G.IsFlasque where
  epi {U V} i := by
    have : G.map i = e.inv.app U ≫ F.map i ≫ e.hom.app V := by simp
    rw [this]
    infer_instance

/-- If every restriction map of a sheaf of types inside some neighbourhood of each point is
surjective, then every restriction map is surjective. -/
theorem IsSheaf.map_surjective_of_locally_flasque {F : Presheaf (Type w) X} (hF : F.IsSheaf)
    (h : ∀ x : X, ∃ W : Opens X, x ∈ W ∧ ∀ ⦃U V : Opens X⦄ (hUV : U ≤ V), V ≤ W →
      Function.Surjective (F.map (homOfLE hUV).op))
    {U V : Opens X} (hUV : U ≤ V) : Function.Surjective (F.map (homOfLE hUV).op) := by
  intro s
  -- The extensions of `s` to opens between `U` and `V`, preordered by extension of domain.
  let E := {p : Σ O : Opens X, F.obj (op O) //
    ∃ hUO : U ≤ p.1, p.1 ≤ V ∧ F.map (homOfLE hUO).op p.2 = s}
  let r : E → E → Prop := fun p q ↦ ∃ h : p.val.1 ≤ q.val.1, F.map (homOfLE h).op q.val.2 = p.val.2
  -- Below, `rfl` closes goals that differ only in the choice of a morphism between two opens,
  -- and these morphisms are unique.
  have r_trans {p q q' : E} (hpq : r p q) (hqq' : r q q') : r p q' := by
    obtain ⟨h, hq⟩ := hpq
    obtain ⟨h', hq'⟩ := hqq'
    exact ⟨h.trans h', by rw [← hq, ← hq', ← Functor.map_comp_apply]; rfl⟩
  have : Nonempty E := ⟨⟨⟨U, s⟩, le_rfl, hUV, by simp⟩⟩
  -- A nonempty chain of extensions glues to an extension over the union of its domains.
  have hbound (c : Set E) (hc : IsChain r c) (hne : c.Nonempty) : ∃ ub, ∀ p ∈ c, r p ub := by
    obtain ⟨p₀, hp₀⟩ := hne
    have hcompat : IsCompatible F (fun p : c ↦ p.val.val.1) (fun p ↦ p.val.val.2) := by
      refine isCompatible_of_forall_exists_map_eq fun p q ↦ ?_
      rcases eq_or_ne p q with rfl | hne
      · exact ⟨_, p.val.val.2, le_rfl, le_rfl, by simp, by simp⟩
      rcases hc p.property q.property (Subtype.coe_injective.ne hne) with ⟨hpq, hq⟩ | ⟨hqp, hp⟩
      · exact ⟨_, q.val.val.2, hpq, le_rfl, hq, by simp⟩
      · exact ⟨_, p.val.val.2, le_rfl, hqp, by simp, hp⟩
    obtain ⟨g, hg, -⟩ := hF.isSheafUniqueGluing_types _ hcompat
    have hle (p : c) : p.val.val.1 ≤ iSup fun p : c ↦ p.val.val.1 := le_iSup
        (fun p : c ↦ p.val.val.1) p
    refine ⟨⟨⟨_, g⟩, (p₀.property.1).trans (hle ⟨p₀, hp₀⟩),
      iSup_le fun p ↦ p.val.property.2.1, ?_⟩, fun p hp ↦ ⟨hle ⟨p, hp⟩, hg ⟨p, hp⟩⟩⟩
    have := congrArg (F.map (homOfLE p₀.property.1).op) (hg ⟨p₀, hp₀⟩)
    rw [← Functor.map_comp_apply] at this
    exact this.trans p₀.property.2.2
  obtain ⟨⟨⟨O, t⟩, hUO, hOV, ht⟩, hmax⟩ := exists_maximal_of_nonempty_chains_bounded hbound r_trans
  -- A maximal extension is defined on all of `V`.
  have hVO : V ≤ O := by
    intro x hx
    obtain ⟨W, hxW, hW⟩ := h x
    -- Extend `t` from `O ∩ (V ∩ W)` to `V ∩ W`, then glue to a section over `O ∪ (V ∩ W)`.
    obtain ⟨u, hu⟩ := hW (U := O ⊓ (V ⊓ W)) inf_le_right inf_le_right
      (F.map (homOfLE inf_le_left).op t)
    obtain ⟨g, ⟨hgt, -⟩, -⟩ := hF.existsUnique_gluing_sup t u hu.symm
    have hgs := congrArg (F.map (homOfLE hUO).op) hgt
    rw [← Functor.map_comp_apply] at hgs
    let q : E := ⟨⟨_, g⟩, hUO.trans le_sup_left, sup_le hOV inf_le_left, hgs.trans ht⟩
    obtain ⟨hqO, -⟩ := hmax q ⟨le_sup_left, hgt⟩
    exact hqO (le_sup_right (a := O) ⟨hx, hxW⟩)
  exact ⟨F.map (homOfLE hVO).op t, Eq.trans (by rw [← Functor.map_comp_apply]; rfl) ht⟩

/-- **Sheaves with finite support are flasque.** On a Jacobson space, a sheaf of abelian groups with
only finitely many nonzero stalks is flasque: every section extends by zero. -/
theorem IsSheaf.isFlasque_of_finite_support [JacobsonSpace X] {F : Presheaf AddCommGrpCat.{u} X}
    (hF : F.IsSheaf) (hfin : {x : X | Nontrivial (F.stalk x)}.Finite) : F.IsFlasque where
  epi {V U} i := by
    rw [AddCommGrpCat.epi_iff_surjective]
    intro s
    -- the locus in `U` where `s` vanishes is open
    let O : Set X := {x | ∃ hx : x ∈ U.unop, F.germ U.unop x hx s = 0}
    have hO : IsOpen O := by
      refine isOpen_iff_forall_mem_open.2 fun x ⟨hx, h0⟩ ↦ ?_
      obtain ⟨W, hxW, iWU, _, hW⟩ := F.germ_eq x hx hx s 0 (h0.trans (map_zero _).symm)
      refine ⟨W, fun y hy ↦ ⟨iWU.le hy, ?_⟩, W.isOpen, hxW⟩
      rw [← F.germ_res_apply iWU y hy, hW, map_zero, map_zero]
    -- so the support of `s` is finite and locally closed, hence closed
    have hZ : IsClosed ((U.unop : Set X) \ O) := by
      refine IsLocallyClosed.isClosed_of_finite
        (U.unop.isOpen.isLocallyClosed.inter hO.isClosed_compl.isLocallyClosed)
        (hfin.subset fun x hx ↦ ?_)
      exact ⟨F.germ U.unop x hx.1 s, 0, fun h ↦ hx.2 ⟨hx.1, h⟩⟩
    -- glue `s` with zero on the complement of its support
    let T : Opens X := ⟨_, hZ.isOpen_compl⟩
    have hsT : F.map (homOfLE (inf_le_left : U.unop ⊓ T ≤ U.unop)).op s =
        F.map (homOfLE (inf_le_right : U.unop ⊓ T ≤ T)).op 0 := by
      refine Presheaf.section_ext ⟨F, hF⟩ _ _ _ fun x hx ↦ ?_
      obtain ⟨_, h0⟩ : x ∈ O := by_contra fun h ↦ hx.2 ⟨hx.1, h⟩
      rw [Presheaf.germ_res_apply, h0, map_zero, map_zero]
    obtain ⟨g, ⟨hg, -⟩, -⟩ := hF.existsUnique_gluing_sup s 0 hsT
    have hV : V.unop ≤ U.unop ⊔ T := fun x _ ↦
      (em (x ∈ (U.unop : Set X) \ O)).imp (fun h ↦ h.1) fun h ↦ h
    refine ⟨F.map (homOfLE hV).op g, ?_⟩
    rw [← hg, ← Functor.map_comp_apply]
    rfl

end Presheaf

namespace Sheaf

section Locality

variable {C : Type*} [Category* C] {FC : C → C → Type*} {CC : C → Type*}
  [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC]
  [PreservesLimitsOfSize.{u, u} (CategoryTheory.forget C)]

/-- If every restriction map of a sheaf inside some neighbourhood of each point is surjective, then
every restriction map is surjective. -/
theorem map_surjective_of_locally_flasque (F : Sheaf C X)
    (h : ∀ x : X, ∃ W : Opens X, x ∈ W ∧ ∀ ⦃U V : Opens X⦄ (hUV : U ≤ V), V ≤ W →
      Function.Surjective (F.obj.map (homOfLE hUV).op))
    {U V : Opens X} (hUV : U ≤ V) : Function.Surjective (F.obj.map (homOfLE hUV).op) :=
  have hF : Presheaf.IsSheaf (F.obj ⋙ CategoryTheory.forget C) :=
    CategoryTheory.Presheaf.isSheaf_comp_of_isSheaf _ _ _ F.property
  hF.map_surjective_of_locally_flasque h hUV

/-- A sheaf is flasque as soon as every point has an open neighbourhood inside which all
restriction maps are surjective. -/
theorem isFlasque_of_locally_flasque (F : Sheaf C X)
    (h : ∀ x : X, ∃ W : Opens X, x ∈ W ∧ ∀ ⦃U V : Opens X⦄ (hUV : U ≤ V), V ≤ W →
      Function.Surjective (F.obj.map (homOfLE hUV).op)) :
    F.IsFlasque where
  epi i := ConcreteCategory.epi_of_surjective _ (F.map_surjective_of_locally_flasque h i.unop.le)

end Locality

section Restriction

variable {C : Type*} [Category.{u} C]

/-- The restriction of a flasque sheaf along an open embedding is flasque. -/
instance isFlasque_sheafPullback_obj {Y : TopCat.{u}} {f : Y ⟶ X} (hf : IsOpenEmbedding f)
    (F : Sheaf C X) [F.IsFlasque] : ((hf.sheafPullback C).obj F).IsFlasque where
  epi i := by
    rw [hf.sheafPullback_obj_obj_map]
    exact Presheaf.IsFlasque.epi (F := F.obj) _

/-- Flasqueness of a sheaf is local: a sheaf is flasque if and only if every point has an open
neighbourhood `W` such that the restriction of the sheaf to `W` is flasque. -/
theorem isFlasque_iff_locally_isFlasque {FC : C → C → Type*} {CC : C → Type*}
    [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC]
    [PreservesLimitsOfSize.{u, u} (CategoryTheory.forget C)]
    [(CategoryTheory.forget C).PreservesEpimorphisms] (F : Sheaf C X) :
    F.IsFlasque ↔
      ∀ x : X, ∃ W : Opens X, x ∈ W ∧ ((W.isOpenEmbedding.sheafPullback C).obj F).IsFlasque := by
  refine ⟨fun _ x ↦ ⟨⊤, _root_.trivial, inferInstance⟩, fun h ↦ ?_⟩
  refine F.isFlasque_of_locally_flasque fun x ↦ ?_
  obtain ⟨W, hxW, hW⟩ := h x
  refine ⟨W, hxW, fun U V hUV hVW ↦ ?_⟩
  -- Opens of `X` contained in `W` are images of opens of the subspace `W`.
  have hU : W.isOpenEmbedding.functor.obj ((Opens.map W.inclusion').obj U) = U := by
    rw [Opens.functor_map_eq_inf, inf_eq_left.mpr (hUV.trans hVW)]
  have hV : W.isOpenEmbedding.functor.obj ((Opens.map W.inclusion').obj V) = V := by
    rw [Opens.functor_map_eq_inf, inf_eq_left.mpr hVW]
  generalize (Opens.map W.inclusion').obj U = U' at hU
  generalize (Opens.map W.inclusion').obj V = V' at hV
  subst hU hV
  have hUV' : U' ≤ V' := by
    simpa only [Opens.map_functor_eq' _ W.isOpenEmbedding] using
      (Opens.map W.inclusion').monotone hUV
  have : Epi (F.obj.map (homOfLE hUV).op) := by
    have := hW.epi (homOfLE hUV').op
    rwa [IsOpenEmbedding.sheafPullback_obj_obj_map] at this
  exact (CategoryTheory.epi_iff_surjective ((CategoryTheory.forget C).map _)).mp inferInstance

/-- A sheaf is flasque if every point has an open neighbourhood `W` on which the sheaf is
isomorphic to a flasque sheaf on `W`. -/
theorem isFlasque_of_locally_iso {FC : C → C → Type*} {CC : C → Type*}
    [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC]
    [PreservesLimitsOfSize.{u, u} (CategoryTheory.forget C)]
    [(CategoryTheory.forget C).PreservesEpimorphisms] (G : Sheaf C X)
    (h : ∀ x : X, ∃ W : Opens X, x ∈ W ∧ ∃ H : Sheaf C ((Opens.toTopCat X).obj W), H.IsFlasque ∧
      Nonempty ((W.isOpenEmbedding.sheafPullback C).obj G ≅ H)) :
    G.IsFlasque := by
  refine G.isFlasque_iff_locally_isFlasque.mpr fun x ↦ ?_
  obtain ⟨W, hxW, H, hH, ⟨e⟩⟩ := h x
  exact ⟨W, hxW, .of_iso (F := H.obj) ((Sheaf.forget C _).mapIso e.symm)⟩

end Restriction

end Sheaf

end TopCat

namespace CategoryTheory.Sheaf

/-- Flasque sheaves on `X` with values in `A`, as a class of objects. -/
def isFlasque (X : TopCat.{u}) (A : Type*) [Category* A] :
    ObjectProperty (Sheaf (Opens.grothendieckTopology X) A) :=
  fun G ↦ TopCat.Presheaf.IsFlasque G.obj

/-- A sheaf satisfies `isFlasque` exactly when its underlying presheaf is flasque. -/
@[simp]
lemma isFlasque_iff {X : TopCat.{u}} {A : Type*} [Category* A]
    {G : Sheaf (Opens.grothendieckTopology X) A} :
    isFlasque X A G ↔ TopCat.Presheaf.IsFlasque G.obj :=
  Iff.rfl

/-- A sheaf isomorphic to a flasque sheaf is flasque. -/
instance {X : TopCat.{u}} {A : Type*} [Category* A] :
    (isFlasque X A).IsClosedUnderIsomorphisms where
  of_iso e h := @TopCat.Presheaf.IsFlasque.of_iso _ _ _ _ _ ((sheafToPresheaf _ _).mapIso e) h

end CategoryTheory.Sheaf
