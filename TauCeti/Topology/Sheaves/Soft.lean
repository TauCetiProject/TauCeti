/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactness.Paracompact
public import TauCeti.Topology.Sheaves.Fine
import Mathlib.Topology.ShrinkingLemma
import Mathlib.Topology.Sheaves.AddCommGrpCat
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence
import TauCeti.CategoryTheory.Thin
import TauCeti.Topology.Sheaves.Exact
import TauCeti.Topology.Sheaves.Flasque.Basic
import TauCeti.Topology.Sheaves.Presheaf

/-!
# Soft sheaves are acyclic

A sheaf of abelian groups `F` on a topological space `X` is *soft* (`TopCat.Sheaf.IsSoft`) if every
section of `F` over an open neighbourhood of a closed set `S` agrees, on some smaller open
neighbourhood of `S`, with a global section. On a paracompact Hausdorff space this is Demailly's
condition that global sections map onto the sections over `S` (Demailly, Chapter IV, Definition
(4.9)). Softness passes to retracts and to isomorphic sheaves (`TopCat.Sheaf.IsSoft.of_retract`,
`TopCat.Sheaf.IsSoft.of_iso`).

Flasque sheaves are soft (`TopCat.Sheaf.isSoft_of_isFlasque`; Demailly, Chapter IV,
Example (4.10)), and so are fine sheaves (`TopCat.Sheaf.isSoft_of_isFine`): the member of a
partition of unity subordinate to the cover of `X` by the domain of a section and the complement
of `S` extends the section by zero, and acts as the identity near `S`. Hence the sheaf of smooth
functions on a manifold and every sheaf of modules over it, which are fine
(`TauCeti/Geometry/Manifold/Sheaf/Smooth/Cohomology.lean`), are soft by instance search
(Demailly, Chapter IV, Example (4.12) and Lemma (4.18)).

On a paracompact normal space (for instance a paracompact Hausdorff space):

* in a short exact sequence `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` with `F₁` soft, a section of `F₃` over an open
  neighbourhood of a closed set `T` lifts to `F₂` over a smaller open neighbourhood of `T`
  (`TopCat.Sheaf.IsSoft.exists_lift_of_shortExact`), and global sections of `F₃` lift to global
  sections of `F₂` (`TopCat.Sheaf.IsSoft.g_hom_app_top_surjective`);
* if moreover `F₂` is soft, then so is `F₃` (`TopCat.Sheaf.IsSoft.of_shortExact_of_isSoft₁₂`;
  Demailly, Chapter IV, Proposition (4.14));
* a soft sheaf has vanishing cohomology `CategoryTheory.Sheaf.H` in every positive degree
  (`TopCat.Sheaf.subsingleton_H_succ_of_isSoft`, `TopCat.Sheaf.IsSoft.subsingleton_H_of_pos`;
  Demailly, Chapter IV, Theorem (4.15)).

## Proof of the lifting property

Lift the section `h` of `F₃` near every point of `T`, and refine these local lifts to a locally
finite family of opens `Q i` with smaller opens `P i` (`closure (P i) ⊆ Q i`) and closed sets
`K i ⊆ P i` that still cover `T`. A *partial lift* is a lift of `h` over an open neighbourhood of
the union of the `K j` for `j` in a set of indices `J`. Partial lifts are preordered by requiring
a larger one to agree with a smaller one away from the closures of the `P j` that it adds. By
local finiteness, every chain of partial lifts has an upper bound, glued from the members of the
chain away from the closures of the `P j` they do not cover. A partial lift extends to every
further index `k`: over its overlap with `Q k` it differs from the local lift over `Q k` by a
section of `F₁`, which softness extends to a global section near the intersection of the closed
sets; a separation of closed sets in the normal space then glues the corrected local lift to the
partial lift. A maximal partial lift, which exists by Zorn's lemma, therefore covers `T`. This
is Godement's argument for soft sheaves, carried out with sections over open neighbourhoods
instead of sections over closed sets; its Zorn step has the shape of Mathlib's proof of
`TopCat.Sheaf.IsFlasque.epi_of_shortExact` for flasque sheaves.

The acyclicity follows by dimension shifting along the embedding of `F` into an injective sheaf
`I`, as for flasque sheaves (`TauCeti.Topology.subsingleton_H_succ_of_isFlasque`): `I` is flasque
(`TauCeti.Topology.isFlasque_of_injective`), hence soft, so the global sections of `I` map onto
those of the quotient `I/F`, which is again soft.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter IV, §4, pp. 204–205.
* R. Godement, *Topologie algébrique et théorie des faisceaux*, Hermann, 1958, Chapitre II, §3.
-/
public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Set

universe w v u

namespace TopCat.Sheaf

section Definition

variable {X : TopCat.{w}}

/-- A sheaf of abelian groups `F` on `X` is *soft* if every section of `F` over an open
neighbourhood `V` of a closed set `S` agrees, on some smaller open neighbourhood `W` of `S`, with a
global section. -/
class IsSoft (F : X.Sheaf AddCommGrpCat.{v}) : Prop where
  exists_map_eq : ∀ ⦃S : Set X⦄, IsClosed S → ∀ ⦃V : Opens X⦄, S ⊆ V →
    ∀ s : ToType (F.obj.obj (op V)), ∃ (W : Opens X) (hWV : W ≤ V), S ⊆ W ∧
      ∃ t : ToType (F.obj.obj (op ⊤)),
        F.obj.map (homOfLE le_top).op t = F.obj.map (homOfLE hWV).op s

/-- Unfolding `TopCat.Sheaf.IsSoft`. -/
theorem isSoft_iff (F : X.Sheaf AddCommGrpCat.{v}) :
    F.IsSoft ↔ ∀ ⦃S : Set X⦄, IsClosed S → ∀ ⦃V : Opens X⦄, S ⊆ V →
      ∀ s : ToType (F.obj.obj (op V)), ∃ (W : Opens X) (hWV : W ≤ V), S ⊆ W ∧
        ∃ t : ToType (F.obj.obj (op ⊤)),
          F.obj.map (homOfLE le_top).op t = F.obj.map (homOfLE hWV).op s :=
  ⟨fun h ↦ h.exists_map_eq, fun h ↦ ⟨h⟩⟩

/-- A flasque sheaf of abelian groups is soft. -/
instance (priority := 100) isSoft_of_isFlasque (F : X.Sheaf AddCommGrpCat.{v}) [F.IsFlasque] :
    F.IsSoft where
  exists_map_eq _ _ V hSV s := by
    obtain ⟨t, ht⟩ := (AddCommGrpCat.epi_iff_surjective
      (F.obj.map (homOfLE (le_top : V ≤ ⊤)).op)).1 inferInstance s
    exact ⟨V, le_rfl, hSV, t, by rw [ht, Functor.map_apply_eq_self]⟩

/-- A retract of a soft sheaf of abelian groups is soft. -/
theorem IsSoft.of_retract {F G : X.Sheaf AddCommGrpCat.{v}} (r : Retract F G) [G.IsSoft] :
    F.IsSoft where
  exists_map_eq S hS V hSV s := by
    obtain ⟨W, hWV, hSW, t, ht⟩ := IsSoft.exists_map_eq hS hSV (r.i.hom.app (op V) s)
    refine ⟨W, hWV, hSW, r.r.hom.app (op ⊤) t, ?_⟩
    rw [← NatTrans.naturality_apply r.r.hom, ht, ← NatTrans.naturality_apply r.i.hom,
      ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
      ← ObjectProperty.FullSubcategory.comp_hom, r.retract]
    simp

/-- Softness is invariant under isomorphism of sheaves of abelian groups. -/
theorem IsSoft.of_iso {F G : X.Sheaf AddCommGrpCat.{v}} (e : F ≅ G) [F.IsSoft] : G.IsSoft :=
  IsSoft.of_retract ⟨e.inv, e.hom, e.inv_hom_id⟩

/-- A fine sheaf of abelian groups is soft. -/
instance (priority := 100) isSoft_of_isFine [UnivLE.{w, v}] (F : X.Sheaf AddCommGrpCat.{v})
    [F.IsFine] :
    F.IsSoft where
  exists_map_eq S hS V hSV s := by
    -- the member of a partition of unity subordinate to the cover of `X` by `V` and the
    -- complement of `S` that is supported in `V` multiplies `s` to a section extending by zero
    -- to `X`, and it acts as the identity near `S`
    -- by definition, `U ⟨true⟩` is `V` and `U ⟨false⟩` is the complement of `S`
    let U : ULift.{w} Bool → Opens X := fun b ↦ cond b.down V ⟨Sᶜ, hS.isOpen_compl⟩
    have hU : ⨆ b, U b = ⊤ := eq_top_iff.2 fun x _ ↦ by
      by_cases hx : x ∈ S
      · exact Opens.mem_iSup.2 ⟨⟨true⟩, hSV hx⟩
      · exact Opens.mem_iSup.2 ⟨⟨false⟩, hx⟩
    obtain ⟨η, hη⟩ := IsFine.exists_isPartitionOfUnity (F := F) U hU
    obtain ⟨C, htop, hzero, hloc⟩ := isPartitionOfUnity_iff.1 hη
    -- near every point, `η ⟨true⟩` acts as the identity on opens where `η ⟨false⟩` vanishes
    have hid (x : X) : ∃ N : Opens X, x ∈ N ∧ ∀ ⦃W : Opens X⦄, W ≤ N → W ≤ C ⟨false⟩ →
        (η ⟨true⟩).hom.app (op W) = 𝟙 _ := by
      obtain ⟨N, hxN, s, hsC, hsum⟩ := hloc x
      refine ⟨N, hxN, fun W hWN hWC ↦ ?_⟩
      rw [← hsum hWN, Finset.sum_eq_single ⟨true⟩]
      · rintro ⟨_ | _⟩ - hb
        exacts [hzero _ hWC, absurd rfl hb]
      · exact fun ht ↦ hzero _ (hWN.trans (hsC _ ht))
    choose N hxN hN using hid
    -- extend `η ⟨true⟩ s` by zero across `C ⟨true⟩`
    obtain ⟨t, ⟨ht, -⟩, -⟩ := TopCat.Presheaf.IsSheaf.existsUnique_gluing_sup F.property
      ((η ⟨true⟩).hom.app (op V) s) (0 : ToType (F.obj.obj (op (C ⟨true⟩)))) (by
        rw [map_zero, ← NatTrans.naturality_apply, hzero _ inf_le_right]
        simp)
    have hSC : S ⊆ C ⟨false⟩ := fun x hx ↦
      (Opens.mem_sup.1 ((htop ⟨false⟩).ge (Opens.mem_top x))).resolve_left (not_not_intro hx)
    refine ⟨V ⊓ C ⟨false⟩, inf_le_left, fun x hx ↦ ⟨hSV hx, hSC hx⟩,
      F.obj.map (homOfLE (htop ⟨true⟩).ge).op t, ?_⟩
    rw [Functor.map_map_apply _ _ _ ((homOfLE le_sup_left).op ≫ (homOfLE inf_le_left).op),
      Functor.map_comp, ConcreteCategory.comp_apply, ht]
    refine (NatTrans.naturality_apply (η ⟨true⟩).hom _ s).symm.trans <|
      TopCat.Presheaf.IsSheaf.eq_of_locally_eq_inf F.property (U := N)
        (fun x _ ↦ Opens.mem_iSup.2 ⟨x, hxN x⟩) _ _ fun x ↦ ?_
    rw [← NatTrans.naturality_apply (η ⟨true⟩).hom,
      hN x inf_le_right (inf_le_left.trans inf_le_right), ConcreteCategory.id_apply]

end Definition

end TopCat.Sheaf

end

/-! ### The lifting argument

The declarations of this section are private to the module. -/

namespace TopCat.Sheaf

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Set

section Lift

variable {X : TopCat.{u}} {S : ShortComplex (X.Sheaf AddCommGrpCat.{u})}

/-- If `S.g` sends a section `s` of `S.X₂` over `N ≤ V` to the restriction of a section `h` of
`S.X₃` over `V`, then it sends every restriction of `s` to the corresponding restriction of `h`. -/
theorem g_hom_app_map_eq {V N W : Opens X} {h : ToType (S.X₃.obj.obj (op V))} {hNV : N ≤ V}
    {s : ToType (S.X₂.obj.obj (op N))}
    (hs : S.g.hom.app (op N) s = S.X₃.obj.map (homOfLE hNV).op h) (i : op N ⟶ op W) :
    S.g.hom.app (op W) (S.X₂.obj.map i s) =
      S.X₃.obj.map (homOfLE (i.unop.le.trans hNV)).op h := by
  rw [NatTrans.naturality_apply S.g.hom, hs, Functor.map_map_apply]

/-- The data of the lifting argument for a section `h` of `S.X₃` over `V`: a locally finite family
of opens `closure (P i) ⊆ Q i ≤ V` with closed sets `K i ⊆ P i`, and lifts `ℓ i` of `h` over the
`Q i`. -/
structure LiftCover (S : ShortComplex (X.Sheaf AddCommGrpCat.{u})) {V : Opens X}
    (h : ToType (S.X₃.obj.obj (op V))) where
  /-- The index type of the cover. -/
  ι : Type u
  /-- The closed sets to be covered by a partial lift. -/
  K : ι → Set X
  /-- The open neighbourhoods of the `K i` outside of which a lift is not modified. -/
  P : ι → Opens X
  /-- The domains of the local lifts. -/
  Q : ι → Opens X
  isClosed_K (i : ι) : IsClosed (K i)
  K_subset (i : ι) : K i ⊆ P i
  closure_subset (i : ι) : closure (P i : Set X) ⊆ Q i
  Q_le (i : ι) : Q i ≤ V
  locallyFinite : LocallyFinite fun i ↦ closure (P i : Set X)
  /-- The local lifts. -/
  ℓ (i : ι) : ToType (S.X₂.obj.obj (op (Q i)))
  g_ℓ (i : ι) : S.g.hom.app (op (Q i)) (ℓ i) = S.X₃.obj.map (homOfLE (Q_le i)).op h

namespace LiftCover

variable {V : Opens X} {h : ToType (S.X₃.obj.obj (op V))} (c : LiftCover S h)

theorem isClosed_biUnion_closure (T : Set c.ι) :
    IsClosed (⋃ i ∈ T, closure (c.P i : Set X)) := by
  have hlf := c.locallyFinite
  rw [biUnion_eq_iUnion]
  exact (hlf.comp_injective Subtype.val_injective).isClosed_iUnion fun _ ↦ isClosed_closure

theorem isClosed_biUnion_K (T : Set c.ι) : IsClosed (⋃ i ∈ T, c.K i) := by
  rw [biUnion_eq_iUnion]
  exact ((c.locallyFinite.subset fun i ↦ (c.K_subset i).trans subset_closure).comp_injective
    Subtype.val_injective).isClosed_iUnion fun i ↦ c.isClosed_K i

/-- The open complement of the closures of the `P i` with `i ∈ T`. -/
def away (T : Set c.ι) : Opens X :=
  ⟨(⋃ i ∈ T, closure (c.P i : Set X))ᶜ, (c.isClosed_biUnion_closure T).isOpen_compl⟩

theorem away_anti {T T' : Set c.ι} (hT : T ⊆ T') : c.away T' ≤ c.away T :=
  fun _ hx hxT ↦ hx (biUnion_subset_biUnion_left hT hxT)

/-- A lift of `h` over an open neighbourhood `N` of the `K j` with `j ∈ J`. -/
structure PartialLift where
  /-- The indices whose closed sets are covered. -/
  J : Set c.ι
  /-- The domain of the lift. -/
  N : Opens X
  le : N ≤ V
  subset (j : c.ι) : j ∈ J → c.K j ⊆ N
  /-- The lift. -/
  s : ToType (S.X₂.obj.obj (op N))
  g_s : S.g.hom.app (op N) s = S.X₃.obj.map (homOfLE le).op h

/-- `c.Rel a b` when `b` covers the indices of `a` and agrees with `a` away from the closures of
the `P j` for the indices `j` that `b` adds. -/
def Rel (a b : c.PartialLift) : Prop :=
  a.J ⊆ b.J ∧ ∀ (W : Opens X) (hWa : W ≤ a.N), W ≤ c.away (b.J \ a.J) →
    ∃ hWb : W ≤ b.N, S.X₂.obj.map (homOfLE hWb).op b.s = S.X₂.obj.map (homOfLE hWa).op a.s

theorem rel_refl (a : c.PartialLift) : c.Rel a a :=
  ⟨subset_rfl, fun _ hWa _ ↦ ⟨hWa, rfl⟩⟩

theorem rel_trans {a b d : c.PartialLift} (hab : c.Rel a b) (hbd : c.Rel b d) :
    c.Rel a d := by
  refine ⟨hab.1.trans hbd.1, fun W hWa hW ↦ ?_⟩
  obtain ⟨hWb, hb⟩ := hab.2 W hWa (hW.trans (c.away_anti (sdiff_subset_sdiff_left hbd.1)))
  obtain ⟨hWd, hd⟩ := hbd.2 W hWb (hW.trans (c.away_anti (sdiff_subset_sdiff_right hab.1)))
  exact ⟨hWd, hd.trans hb⟩

/-- In a chain of partial lifts, finitely many indices covered by members of the chain are all
covered by a single member above any given member. -/
theorem exists_rel_of_finset {ch : Set c.PartialLift} (hch : IsChain c.Rel ch)
    {a : c.PartialLift} (ha : a ∈ ch) (F : Finset c.ι) (hF : ∀ i ∈ F, ∃ b ∈ ch, i ∈ b.J) :
    ∃ b ∈ ch, c.Rel a b ∧ ∀ i ∈ F, i ∈ b.J := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨a, ha, c.rel_refl a, by simp⟩
  | insert i F _ ih =>
    obtain ⟨b, hb, hab, hFb⟩ := ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)
    obtain ⟨b', hb', hib'⟩ := hF i (Finset.mem_insert_self i F)
    by_cases hbb : b = b'
    · subst hbb
      exact ⟨b, hb, hab, by simpa [hib'] using hFb⟩
    rcases hch hb hb' hbb with hbb' | hb'b
    · exact ⟨b', hb', c.rel_trans hab hbb', by
        simpa [hib'] using fun j hj ↦ hbb'.1 (hFb j hj)⟩
    · exact ⟨b, hb, hab, by simpa [hb'b.1 hib'] using hFb⟩

/-- A point of a closed set `K j` covered by a member of a chain lies in the domain of the glued
upper bound of the chain. -/
theorem mem_iSup_of_mem_K {ch : Set c.PartialLift} (hch : IsChain c.Rel ch) {j : c.ι}
    (hj : j ∈ ⋃ a ∈ ch, a.J) {x : X} (hx : x ∈ c.K j) :
    x ∈ ⨆ a : ch, a.val.N ⊓ c.away ((⋃ b ∈ ch, b.J) \ a.val.J) := by
  classical
  obtain ⟨a, ha, hja⟩ := mem_iUnion₂.1 hj
  obtain ⟨t, ht, hfin⟩ := c.locallyFinite x
  have hfin' := hfin.inter_of_left (⋃ b ∈ ch, b.J)
  obtain ⟨b, hb, hab, hFb⟩ := c.exists_rel_of_finset hch ha hfin'.toFinset
    fun i hi ↦ by simpa only [exists_prop] using mem_iUnion₂.1 (hfin'.mem_toFinset.1 hi).2
  refine Opens.mem_iSup.2 ⟨⟨b, hb⟩, Opens.mem_inf.2 ⟨b.subset j (hab.1 hja) hx, fun hx' ↦ ?_⟩⟩
  obtain ⟨i, ⟨hiJ, hib⟩, hxi⟩ := mem_iUnion₂.1 hx'
  exact hib (hFb i (hfin'.mem_toFinset.2 ⟨⟨x, hxi, mem_of_mem_nhds ht⟩, hiJ⟩))

/-- Every chain of partial lifts has an upper bound, glued from the members `a` of the chain away
from the closures of the `P j` for the indices `j` that `a` does not cover. -/
theorem exists_upperBound (ch : Set c.PartialLift) (hch : IsChain c.Rel ch) :
    ∃ ub : c.PartialLift, ∀ a ∈ ch, c.Rel a ub := by
  let J : Set c.ι := ⋃ a ∈ ch, a.J
  let O : ch → Opens X := fun a ↦ a.val.N ⊓ c.away (J \ a.val.J)
  have hJ (a : ch) : a.val.J ⊆ J := subset_biUnion_of_mem (u := PartialLift.J) a.property
  have key (a b : ch) (hab : c.Rel a.val b.val) :
      ∃ (W : Opens X) (t : ToType (S.X₂.obj.obj (op W))) (haW : O a ≤ W) (hbW : O b ≤ W),
      S.X₂.obj.map (homOfLE haW).op t = S.X₂.obj.map (homOfLE inf_le_left).op a.val.s ∧
        S.X₂.obj.map (homOfLE hbW).op t = S.X₂.obj.map (homOfLE inf_le_left).op b.val.s := by
    obtain ⟨haN, ha⟩ := hab.2 (O a) inf_le_left
      (inf_le_right.trans (c.away_anti (sdiff_subset_sdiff_left (hJ b))))
    exact ⟨b.val.N, b.val.s, haN, inf_le_left, ha, rfl⟩
  have hcompat : TopCat.Presheaf.IsCompatible S.X₂.obj O
      fun a ↦ S.X₂.obj.map (homOfLE inf_le_left).op a.val.s := by
    refine TopCat.Presheaf.isCompatible_of_forall_exists_map_eq fun a b ↦ ?_
    by_cases hab : a = b
    · subst hab
      exact key a a (c.rel_refl _)
    rcases hch a.property b.property (fun h ↦ hab (Subtype.ext h)) with h | h
    · exact key a b h
    · obtain ⟨W, t, hbW, haW, hb, ha⟩ := key b a h
      exact ⟨W, t, haW, hbW, ha, hb⟩
  obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing S.X₂ O _ hcompat
  refine ⟨⟨J, iSup O, iSup_le fun a ↦ inf_le_left.trans a.val.le,
    fun j hj x hx ↦ c.mem_iSup_of_mem_K hch hj hx, s, ?_⟩, fun a ha ↦ ⟨hJ ⟨a, ha⟩, ?_⟩⟩
  · refine TopCat.Sheaf.eq_of_locally_eq S.X₃ O _ _ fun a ↦ ?_
    rw [← NatTrans.naturality_apply S.g.hom, hs a, g_hom_app_map_eq a.val.g_s,
      Functor.map_map_apply]
  · intro W hWa hW
    have hWO : W ≤ O ⟨a, ha⟩ := le_inf hWa hW
    refine ⟨hWO.trans (le_iSup O ⟨a, ha⟩), ?_⟩
    rw [← Functor.map_map_apply S.X₂.obj (Opens.leISup O ⟨a, ha⟩).op (homOfLE hWO).op, hs,
      Functor.map_map_apply _ _ _ (homOfLE hWa).op]

/-- Over the overlap of a partial lift `a` with `Q k`, the difference with the local lift `ℓ k`
is a section of `S.X₁`, which softness extends to a global section near the closed set where
`K k` meets the `K j` for `j ∈ a.J`. Correcting `ℓ k` by it gives a lift `φ` over `Q k` that
agrees with `a` near that closed set. -/
theorem exists_correction [S.X₁.IsSoft] (hS : S.ShortExact) (a : c.PartialLift) (k : c.ι) :
    ∃ (M : Opens X) (hMN : M ≤ a.N) (hMQ : M ≤ c.Q k), (⋃ j ∈ a.J, c.K j) ∩ c.K k ⊆ M ∧
      ∃ φ : ToType (S.X₂.obj.obj (op (c.Q k))),
        S.g.hom.app (op (c.Q k)) φ = S.X₃.obj.map (homOfLE (c.Q_le k)).op h ∧
        S.X₂.obj.map (homOfLE hMN).op a.s = S.X₂.obj.map (homOfLE hMQ).op φ := by
  obtain ⟨e, he⟩ := Sheaf.sections_exact_of_left_exact hS.exact hS.mono_f
    (S.X₂.obj.map (homOfLE inf_le_left : a.N ⊓ c.Q k ⟶ a.N).op a.s -
      S.X₂.obj.map (homOfLE inf_le_right : a.N ⊓ c.Q k ⟶ c.Q k).op (c.ℓ k)) (by
      rw [map_sub, g_hom_app_map_eq a.g_s, g_hom_app_map_eq (c.g_ℓ k), sub_self])
  obtain ⟨M, hMO, hKM, e', he'⟩ := IsSoft.exists_map_eq (V := a.N ⊓ c.Q k)
    ((c.isClosed_biUnion_K a.J).inter (c.isClosed_K k)) (fun x hx ↦ by
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx.1
      exact ⟨a.subset j hj hxj, c.closure_subset k (subset_closure (c.K_subset k hx.2))⟩) e
  refine ⟨M, hMO.trans inf_le_left, hMO.trans inf_le_right, hKM,
    c.ℓ k + S.X₂.obj.map (homOfLE le_top).op (S.f.hom.app (op ⊤) e'), ?_, ?_⟩
  · have hgf : S.g.hom.app (op ⊤) (S.f.hom.app (op ⊤) e') = 0 := by
      rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
        ← ObjectProperty.FullSubcategory.comp_hom, S.zero]
      simp
    rw [map_add, c.g_ℓ, NatTrans.naturality_apply S.g.hom, hgf, map_zero, add_zero]
  · have hO := congrArg (S.X₂.obj.map (homOfLE hMO).op) (eq_add_of_sub_eq he.symm)
    rw [Functor.map_map_apply _ _ _ (homOfLE (hMO.trans inf_le_left)).op, map_add,
      Functor.map_map_apply _ _ _ (homOfLE (hMO.trans inf_le_right)).op,
      ← NatTrans.naturality_apply S.f.hom, ← he', NatTrans.naturality_apply S.f.hom] at hO
    rw [hO, map_add, Functor.map_map_apply _ _ _ (homOfLE le_top).op, add_comm]

/-- A partial lift extends to every further index `k`: glue it, away from a closed neighbourhood
of `K k` inside `P k`, to the corrected local lift of `exists_correction`. -/
theorem exists_rel_mem [S.X₁.IsSoft] [NormalSpace X] (hS : S.ShortExact) (a : c.PartialLift)
    (k : c.ι) : ∃ b : c.PartialLift, c.Rel a b ∧ k ∈ b.J := by
  by_cases hk : k ∈ a.J
  · exact ⟨a, c.rel_refl a, hk⟩
  obtain ⟨M, hMN, hMQ, hKM, φ, hφ, hagree⟩ := c.exists_correction hS a k
  -- separate the parts of `K k` and of the `K j` outside `M` by a neighbourhood `B` of the former
  obtain ⟨B, hBo, hKB, hBt⟩ := normal_exists_closure_subset ((c.isClosed_K k).sdiff M.isOpen)
    (((c.isClosed_biUnion_K a.J).sdiff M.isOpen).isOpen_compl.inter (c.P k).isOpen)
    (fun x hx ↦ ⟨fun hx' ↦ hx.2 (hKM ⟨hx'.1, hx.1⟩), c.K_subset k hx.1⟩)
  have hBP : closure B ⊆ closure (c.P k : Set X) := fun x hx ↦ subset_closure (hBt hx).2
  let U₁ : Opens X := a.N ⊓ ⟨(closure B)ᶜ, isClosed_closure.isOpen_compl⟩ ⊔ M
  let U₂ : Opens X := M ⊔ ⟨B, hBo⟩
  have hU₁ : U₁ ≤ a.N := sup_le inf_le_left hMN
  have hU₂ : U₂ ≤ c.Q k := sup_le hMQ fun x hx ↦ c.closure_subset k (hBP (subset_closure hx))
  have hU₁₂ : U₁ ⊓ U₂ ≤ M := fun x hx ↦ by
    simp only [U₁, U₂, Opens.mem_inf, Opens.mem_sup, Opens.mem_mk] at hx
    rcases hx with ⟨h₁ | hxM, hxM' | hxB'⟩
    exacts [hxM', absurd (subset_closure hxB') h₁.2, hxM, hxM]
  obtain ⟨s, ⟨hs₁, hs₂⟩, -⟩ := TopCat.Presheaf.IsSheaf.existsUnique_gluing_sup S.X₂.property
    (S.X₂.obj.map (homOfLE hU₁).op a.s) (S.X₂.obj.map (homOfLE hU₂).op φ) (by
      rw [Functor.map_map_apply _ _ _ ((homOfLE hMN).op ≫ (homOfLE hU₁₂).op),
        Functor.map_map_apply _ _ _ ((homOfLE hMQ).op ≫ (homOfLE hU₁₂).op), Functor.map_comp,
        Functor.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hagree])
  refine ⟨⟨insert k a.J, U₁ ⊔ U₂, sup_le (hU₁.trans a.le) (hU₂.trans (c.Q_le k)),
    fun j hj x hx ↦ ?_, s, ?_⟩, ⟨subset_insert k a.J, fun W hWa hW ↦ ?_⟩, mem_insert k a.J⟩
  · simp only [SetLike.mem_coe, U₁, U₂, Opens.mem_sup, Opens.mem_inf, Opens.mem_mk]
    by_cases hxM : x ∈ M
    · exact Or.inr (Or.inl hxM)
    rcases hj with rfl | hj
    · exact Or.inr (Or.inr (hKB ⟨hx, hxM⟩))
    · exact Or.inl (Or.inl ⟨a.subset j hj hx, fun hxB ↦
        (hBt hxB).1 ⟨mem_iUnion₂.2 ⟨j, hj, hx⟩, hxM⟩⟩)
  · refine TopCat.Sheaf.eq_of_locally_eq₂ S.X₃ (homOfLE le_sup_left) (homOfLE le_sup_right)
      le_rfl _ _ ?_ ?_
    · rw [← NatTrans.naturality_apply S.g.hom, hs₁, g_hom_app_map_eq a.g_s, Functor.map_map_apply]
    · rw [← NatTrans.naturality_apply S.g.hom, hs₂, g_hom_app_map_eq hφ, Functor.map_map_apply]
  · -- away from the closure of `P k`, the extension is `a`
    have hWU : W ≤ U₁ := fun x hx ↦ Opens.mem_sup.2 (Or.inl (Opens.mem_inf.2 ⟨hWa hx, fun hxB ↦
      hW hx (mem_iUnion₂.2 ⟨k, ⟨mem_insert k a.J, hk⟩, hBP hxB⟩)⟩))
    refine ⟨hWU.trans le_sup_left, ?_⟩
    rw [← Functor.map_map_apply S.X₂.obj (homOfLE le_sup_left).op (homOfLE hWU).op, hs₁,
      Functor.map_map_apply _ _ _ (homOfLE hWa).op]

end LiftCover

end Lift

end TopCat.Sheaf

public section

namespace TopCat.Sheaf.IsSoft

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Set

variable {X : TopCat.{u}} [ParacompactSpace X] [NormalSpace X]

/-- In a short exact sequence `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` of sheaves of abelian groups on a
paracompact normal space with `F₁` soft, a section of `F₃` over an open neighbourhood `V` of a
closed set `T` lifts to `F₂` over a smaller open neighbourhood of `T`. -/
theorem exists_lift_of_shortExact {S : ShortComplex (X.Sheaf AddCommGrpCat.{u})}
    (hS : S.ShortExact) [S.X₁.IsSoft] {T : Set X} (hT : IsClosed T) {V : Opens X} (hTV : T ⊆ V)
    (h : ToType (S.X₃.obj.obj (op V))) :
    ∃ (W : Opens X) (hWV : W ≤ V), T ⊆ W ∧ ∃ s : ToType (S.X₂.obj.obj (op W)),
      S.g.hom.app (op W) s = S.X₃.obj.map (homOfLE hWV).op h := by
  have := hS.epi_g
  -- lift `h` near every point of `T`
  choose O _ hxO hOV ℓ hℓ using fun x : T ↦
    TopCat.Sheaf.exists_mem_lift_of_epi (B := Set.univ)
      (fun V' _ y hy ↦ ⟨V', Set.mem_univ _, hy, le_rfl⟩) S.g h x (hTV x.property)
  -- refine to a locally finite family and shrink it twice
  obtain ⟨v, hvo, hTv, hvlf, hvO⟩ := precise_refinement_set hT (fun x : T ↦ (O x : Set X))
    (fun x ↦ (O x).isOpen) (fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, hxO _⟩)
  obtain ⟨w, hTw, hwo, hwv⟩ := exists_subset_iUnion_closure_subset hT hvo
    (fun x _ ↦ hvlf.point_finite x) hTv
  obtain ⟨w', hTw', -, hw'w⟩ := exists_subset_iUnion_closure_subset hT hwo
    (fun x _ ↦ (hvlf.subset fun i ↦ subset_closure.trans (hwv i)).point_finite x) hTw
  have hQO (i : T) : (⟨v i, hvo i⟩ : Opens X) ≤ O i := hvO i
  let c : LiftCover S h :=
    { ι := T
      K := fun i ↦ closure (w' i)
      P := fun i ↦ ⟨w i, hwo i⟩
      Q := fun i ↦ ⟨v i, hvo i⟩
      isClosed_K := fun _ ↦ isClosed_closure
      K_subset := hw'w
      closure_subset := hwv
      Q_le := fun i ↦ (hQO i).trans (hOV i)
      locallyFinite := hvlf.subset hwv
      ℓ := fun i ↦ S.X₂.obj.map (homOfLE (hQO i)).op (ℓ i)
      g_ℓ := fun i ↦ g_hom_app_map_eq (hℓ i) _ }
  -- a maximal partial lift covers every index
  obtain ⟨m, hm⟩ := exists_maximal_of_chains_bounded c.exists_upperBound c.rel_trans
  have hJ (i : c.ι) : i ∈ m.J := by
    obtain ⟨b, hmb, hib⟩ := c.exists_rel_mem hS m i
    exact (hm b hmb).1 hib
  refine ⟨m.N, m.le, fun x hx ↦ ?_, m.s, m.g_s⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hTw' hx)
  exact m.subset i (hJ i) (subset_closure hi)

/-- In a short exact sequence `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` of sheaves of abelian groups on a
paracompact normal space with `F₁` soft, every global section of `F₃` lifts to a global section
of `F₂`. -/
theorem g_hom_app_top_surjective {S : ShortComplex (X.Sheaf AddCommGrpCat.{u})}
    (hS : S.ShortExact) [S.X₁.IsSoft] :
    Function.Surjective (S.g.hom.app (op (⊤ : Opens X))) := fun h ↦ by
  obtain ⟨W, _, hW, s, hs⟩ := exists_lift_of_shortExact hS isClosed_univ (subset_univ _) h
  refine ⟨S.X₂.obj.map (homOfLE fun x _ ↦ hW (mem_univ x)).op s, ?_⟩
  rw [g_hom_app_map_eq hs, Functor.map_apply_eq_self]

/-- In a short exact sequence `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` of sheaves of abelian groups on a
paracompact normal space with `F₁` and `F₂` soft, the quotient `F₃` is soft. -/
theorem of_shortExact_of_isSoft₁₂ {S : ShortComplex (X.Sheaf AddCommGrpCat.{u})} (hS : S.ShortExact)
    [S.X₁.IsSoft] [S.X₂.IsSoft] : S.X₃.IsSoft where
  exists_map_eq T hT V hTV h := by
    obtain ⟨W, hWV, hTW, s, hs⟩ := exists_lift_of_shortExact hS hT hTV h
    obtain ⟨W', hW'W, hTW', t, ht⟩ := IsSoft.exists_map_eq hT hTW s
    refine ⟨W', hW'W.trans hWV, hTW', S.g.hom.app (op ⊤) t, ?_⟩
    rw [← NatTrans.naturality_apply S.g.hom, ht, g_hom_app_map_eq hs]

end TopCat.Sheaf.IsSoft

namespace TopCat.Sheaf

variable {X : TopCat.{u}} [ParacompactSpace X] [NormalSpace X]

/-- Dimension-shifting induction along the embedding `0 ⟶ F ⟶ I ⟶ I/F ⟶ 0` of a soft sheaf into
an injective sheaf: `I` is flasque, hence soft, so the global sections of `I` map onto those of
`I/F`, which is again soft. -/
private theorem subsingleton_H_succ_of_isSoft_aux (n : ℕ) :
    ∀ F : X.Sheaf AddCommGrpCat.{u}, F.IsSoft →
      Subsingleton (_root_.CategoryTheory.Sheaf.H.{u} F (n + 1)) := by
  induction n with
  | zero =>
    intro F hF
    have hS := TauCeti.injectiveCokernelSequence_shortExact F
    have : (TauCeti.injectiveCokernelSequence F).X₁.IsSoft := hF
    exact (F.subsingleton_H_iff_subsingleton_H' 1 CategoryTheory.Limits.isTerminalTop).2
      (_root_.CategoryTheory.Sheaf.H'.subsingleton_X₁_one hS ⊤
        (IsSoft.g_hom_app_top_surjective hS) inferInstance)
  | succ n ih =>
    intro F hF
    have hS := TauCeti.injectiveCokernelSequence_shortExact F
    have : (TauCeti.injectiveCokernelSequence F).X₁.IsSoft := hF
    exact _root_.CategoryTheory.Sheaf.H.subsingleton_X₁ hS (n + 1) (n + 2) rfl
      (ih _ (IsSoft.of_shortExact_of_isSoft₁₂ hS)) inferInstance

/-- A soft sheaf of abelian groups on a paracompact normal space has vanishing cohomology
`Sheaf.H` in every positive degree `n + 1`. -/
instance subsingleton_H_succ_of_isSoft (F : X.Sheaf AddCommGrpCat.{u}) [F.IsSoft] (n : ℕ) :
    Subsingleton (_root_.CategoryTheory.Sheaf.H.{u} F (n + 1)) :=
  subsingleton_H_succ_of_isSoft_aux n F inferInstance

/-- A soft sheaf of abelian groups on a paracompact normal space has vanishing cohomology
`Sheaf.H` in every positive degree `0 < n`. -/
theorem IsSoft.subsingleton_H_of_pos {F : X.Sheaf AddCommGrpCat.{u}} [F.IsSoft] (n : ℕ)
    (hn : 0 < n) : Subsingleton (_root_.CategoryTheory.Sheaf.H.{u} F n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact subsingleton_H_succ_of_isSoft F k

end TopCat.Sheaf

end
