/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Connected.Separates
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.Connected.Clopen
import TauCeti.Topology.Connected.Complement

/-!
# Existence of non-cut points

A point `x` of a connected space is a *cut point* if `{x}ᶜ` is not preconnected, and a *non-cut
point* if it is. A compact connected space with more than one point has at least two non-cut points
(`TauCeti.exists_ne_isPreconnected_compl_singleton`). More precisely, if removing a preconnected set
`c` splits the space into two separated parts, each part contains a non-cut point of the whole space
(`IsPreconnected.exists_mem_isPreconnected_compl_singleton`). So a preconnected set that contains
all the non-cut points is the whole space.

These theorems are usually stated for T₁ spaces, where the two parts of the complement of a point
are open. No separation axiom is assumed here: the parts are separated sets, that is, neither meets
the closure of the other.

## Main results

* `IsPreconnected.exists_mem_isPreconnected_compl_singleton`: in a preconnected space, if the
  complement of a preconnected set is the union of two separated sets, then each of them that is
  nonempty and contained in a compact set contains a non-cut point.
* `Set.Separates.exists_separates_isPreconnected_compl_singleton`: in a compact preconnected
  space, a preconnected set that separates two points separates two non-cut points.
* `IsPreconnected.eq_univ_of_forall_isPreconnected_compl_singleton`: in a compact preconnected
  space, a preconnected set that contains all the non-cut points is the whole space.
* `TauCeti.exists_ne_isPreconnected_compl_singleton`: a compact preconnected space with more than
  one point has two distinct non-cut points.

## References

* J. G. Hocking and G. S. Young, *Topology*, Addison-Wesley, 1961. Theorems 2-18 and 2-19 and
  Corollary 2-20.
* S. B. Nadler, *Continuum Theory: An Introduction*, Dekker, 1992. 6.6 and 6.7.
* B. Honari and Y. Bahrampour, *Cut-point spaces*, Proc. Amer. Math. Soc. 127 (1999), 2797–2803,
  where the existence of non-cut points is proved without a separation axiom.
-/

public section

open Set

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] {c s u v K : Set X} {p q : X}

/-- Let the complement of a preconnected set `c` be the union of two separated sets `u` and `v`.
If `y ∈ u` is a cut point, then `{y}ᶜ` is the union of two separated sets `a` and `b` with `a`
nonempty, `c ⊆ b` and `closure a ⊆ u`. -/
private theorem _root_.IsPreconnected.exists_compl_singleton_eq_union [PreconnectedSpace X]
    (hc : IsPreconnected c) (h : cᶜ = u ∪ v) (huv : Disjoint (closure u) v)
    (hvu : Disjoint u (closure v)) {y : X} (hy : y ∈ u) (hcut : ¬ IsPreconnected {y}ᶜ) :
    ∃ a b : Set X, {y}ᶜ = a ∪ b ∧ Disjoint (closure a) b ∧ Disjoint a (closure b) ∧ a.Nonempty ∧
      c ⊆ b ∧ closure a ⊆ u := by
  have hyc : y ∉ c := h.ge (.inl hy)
  by_contra H
  refine hcut <| hc.of_forall_not_separated (subset_compl_singleton_iff.2 hyc)
    fun b a hba hb ha hcb _ han ↦ ?_
  replace ha := ha.symm
  replace hb := hb.symm
  have hab : {y}ᶜ = a ∪ b := union_comm b a ▸ hba
  refine H ⟨a, b, hab, ha, hb, han, hcb, ?_⟩
  -- `insert y a` contains `closure a`; it is preconnected and misses `c`, so it lies in `u`.
  have hcl : closure a ⊆ insert y a := fun w hw ↦ or_iff_not_imp_left.2 fun hwy ↦
    (hab.le hwy).resolve_right (ha.notMem_of_mem_left hw)
  have hya : IsPreconnected (insert y a) := singleton_union ▸
    isPreconnected_singleton.union_of_compl_eq_union hba hb.symm ha.symm
  refine hcl.trans <| hya.subset_left_of_subset_union_of_disjoint_closure huv hvu ?_
    ⟨y, mem_insert y a, hy⟩
  exact h ▸ insert_subset hyc fun z hz hzc ↦ ha.notMem_of_mem_left (subset_closure hz) (hcb hzc)

/-- In a preconnected space let `{y}ᶜ` be the union of two separated sets `a` and `b`, and let
`{z}ᶜ` be the union of two separated sets `a'` and `b'`, such that `b` meets `b'`. If `z ∈ a`, then
`closure a' ⊆ a`. -/
private theorem closure_subset_of_mem [PreconnectedSpace X] {y z : X} {a b a' b' : Set X}
    (h : {y}ᶜ = a ∪ b) (hab : Disjoint (closure a) b) (hba : Disjoint a (closure b))
    (h' : {z}ᶜ = a' ∪ b') (hab' : Disjoint (closure a') b') (hba' : Disjoint a' (closure b'))
    (hbb' : (b ∩ b').Nonempty) (hz : z ∈ a) : closure a' ⊆ a := by
  have hsub : insert y b ⊆ b' := singleton_union ▸
    isPreconnected_singleton.union_subset_of_compl_eq_union h hab hba h' hab' hba'
      (singleton_subset_iff.2 hz) (hbb'.mono (inter_subset_inter_left _ subset_union_right))
  intro w hw
  have hwb : w ∉ insert y b := fun hwb ↦ hab'.notMem_of_mem_left hw (hsub hwb)
  exact (h.le fun hwy ↦ hwb (.inl hwy)).resolve_right fun hwb' ↦ hwb (.inr hwb')

/-- **Existence of non-cut points on one side.** In a preconnected space let the complement of a
preconnected set `c` be the union of two sets `u` and `v`, neither of which meets the closure of the
other. If `u` is nonempty and contained in a compact set, for instance if the space is compact, then
`u` contains a non-cut point of the space.

If `u` and `v` are disjoint open sets, neither meets the closure of the other by
`Disjoint.closure_left` and `Disjoint.closure_right`. -/
theorem _root_.IsPreconnected.exists_mem_isPreconnected_compl_singleton [PreconnectedSpace X]
    (hc : IsPreconnected c) (h : cᶜ = u ∪ v) (huv : Disjoint (closure u) v)
    (hvu : Disjoint u (closure v)) (hun : u.Nonempty) (hK : IsCompact K) (huK : u ⊆ K) :
    ∃ y ∈ u, IsPreconnected {y}ᶜ := by
  by_contra! hcut
  -- If `c` is empty, replace it by a point `x` of `u`, and `u` by one side of a splitting of
  -- `{x}ᶜ`.
  wlog hcn : c.Nonempty generalizing c u v
  · obtain ⟨x, hx⟩ := hun
    obtain ⟨a, b, hab, ha, hb, han, -, hau⟩ :=
      hc.exists_compl_singleton_eq_union h huv hvu hx (hcut x hx)
    have hau' : a ⊆ u := subset_closure.trans hau
    exact this isPreconnected_singleton hab ha hb han (hau'.trans huK)
      (fun y hy ↦ hcut y (hau' hy)) (singleton_nonempty x)
  -- For each `y ∈ u` choose a side `a y ⊆ u` of a splitting of `{y}ᶜ` with `c` on the other side.
  choose a b hab ha hb han hcb hau using fun y : u ↦
    hc.exists_compl_singleton_eq_union h huv hvu y.property (hcut y y.property)
  have haa (y z : u) (hz : (z : X) ∈ a y) : closure (a z) ⊆ a y :=
    closure_subset_of_mem (hab y) (ha y) (hb y) (hab z) (ha z) (hb z)
      (hcn.mono (subset_inter (hcb y) (hcb z))) hz
  have hau' (y : u) : a y ⊆ u := subset_closure.trans (hau y)
  -- By Zorn's lemma there is `m` such that `m ∈ a z` for all `z ∈ a m`; but `a z ⊆ a m`.
  have := hun.to_subtype
  obtain ⟨m, hm⟩ := exists_maximal_of_nonempty_chains_bounded (r := fun y z : u ↦ (z : X) ∈ a y)
    (fun C hC hCn ↦ by
      obtain ⟨x, hx⟩ := hK.exists_forall_mem_of_isChain (fun y _ ↦ (hau y).trans huK)
        (fun y _ ↦ han y) (fun y _ z _ ↦ haa y z) hC hCn
      obtain ⟨y, hy⟩ := hCn
      exact ⟨⟨x, hau' y (hx y hy)⟩, hx⟩)
    fun {y z _} hyz hzw ↦ haa y z hyz (subset_closure hzw)
  obtain ⟨z, hz⟩ := han m
  exact (hab m).ge (.inl (haa m ⟨z, hau' m hz⟩ hz (subset_closure (hm ⟨z, hau' m hz⟩ hz)))) rfl

/-- In a compact preconnected space, a preconnected set that separates two points separates two
non-cut points. -/
theorem _root_.Set.Separates.exists_separates_isPreconnected_compl_singleton [CompactSpace X]
    [PreconnectedSpace X] (h : s.Separates p q) (hs : IsPreconnected s) :
    ∃ p' q', s.Separates p' q' ∧ IsPreconnected {p'}ᶜ ∧ IsPreconnected {q'}ᶜ := by
  obtain ⟨u, v, hp, hq, h, huv, hvu⟩ := separates_def.1 h
  obtain ⟨p', hp', hp''⟩ := hs.exists_mem_isPreconnected_compl_singleton h.symm huv hvu ⟨p, hp⟩
    isCompact_univ (subset_univ u)
  obtain ⟨q', hq', hq''⟩ := hs.exists_mem_isPreconnected_compl_singleton
    (union_comm u v ▸ h.symm) hvu.symm huv.symm ⟨q, hq⟩ isCompact_univ (subset_univ v)
  exact ⟨p', q', separates_def.2 ⟨u, v, hp', hq', h, huv, hvu⟩, hp'', hq''⟩

/-- In a compact preconnected space, a preconnected set that contains all the non-cut points is the
whole space. -/
theorem _root_.IsPreconnected.eq_univ_of_forall_isPreconnected_compl_singleton [CompactSpace X]
    [PreconnectedSpace X] (hs : IsPreconnected s) (h : ∀ x : X, IsPreconnected {x}ᶜ → x ∈ s) :
    s = univ := by
  refine eq_univ_of_forall fun x ↦ by_contra fun hx ↦ ?_
  obtain ⟨p, q, hpq⟩ := not_isPreconnected_compl_iff_exists_separates.1 (mt (h x) hx)
  obtain ⟨p', q', hpq', hp', hq'⟩ :=
    hpq.exists_separates_isPreconnected_compl_singleton isPreconnected_singleton
  obtain ⟨y, hy, rfl⟩ := hpq'.inter_nonempty hs (h p' hp') (h q' hq')
  exact hx hy

variable (X) in
/-- **Existence of non-cut points.** A compact preconnected space with more than one point has two
distinct non-cut points. -/
theorem exists_ne_isPreconnected_compl_singleton [CompactSpace X] [PreconnectedSpace X]
    [Nontrivial X] : ∃ x y : X, x ≠ y ∧ IsPreconnected {x}ᶜ ∧ IsPreconnected {y}ᶜ := by
  by_contra! h
  have hs : {x : X | IsPreconnected {x}ᶜ}.Subsingleton := fun x hx y hy ↦
    by_contra fun hxy ↦ h x y hxy hx hy
  exact not_subsingleton X <| subsingleton_univ_iff.1 <|
    hs.isPreconnected.eq_univ_of_forall_isPreconnected_compl_singleton (fun _ hx ↦ hx) ▸ hs

end TauCeti
