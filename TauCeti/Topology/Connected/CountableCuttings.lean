/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Connected.Separates

/-!
# Disjoint cuttings of a separable space

A subset of a preconnected space *cuts* the space if its complement is not preconnected. In a
separable preconnected space `X`, let `c i` be pairwise disjoint sets that cut `X`, such that no
`c i` separates two points of the union of the family. Then the family is countable
(`Set.PairwiseDisjoint.countable_of_forall_not_separates`). Indeed, the complement of each `c i` is
then the union of two nonempty separated sets, one of which misses all the sets of the family. Its
unions with `c i`, for the different `i`, are pairwise disjoint and have nonempty interiors. The
sets `c i` need not be closed, and no separation axiom is assumed.

There are two consequences, for a separable preconnected space `X`.

* Of uncountably many pairwise disjoint sets that cut `X`, some set separates two points of the
  union of the family (`Pairwise.exists_separates_of_uncountable`). If the sets are closed, the
  complement of one of them is the union of two disjoint open sets, each of which meets a set of the
  family (`Pairwise.exists_isOpen_union_eq_compl_of_uncountable`).
* For every set `m`, only countably many points `x` of `m` cut `X` without cutting `m`, that is,
  `{x}ᶜ` is not preconnected and `m \ {x}` is preconnected
  (`Set.countable_setOf_not_isPreconnected_compl_and_isPreconnected_sdiff`).

Separability is needed in all of them. Take uncountably many copies of the unit interval, glued at
`0`, with the metric of lengths of paths. The midpoint of each copy cuts the space and has all the
other midpoints on one side. So no midpoint separates two others, and for the set `m` of the points
at distance at most `1 / 2` from the centre, no midpoint cuts `m`.

## References

* S. B. Nadler, _Continuum Theory: An Introduction_, Dekker, 1992: Exercise 6.29 (a) and (d)
* C. Zarankiewicz, _Sur les points de division dans les ensembles connexes_, Fundamenta
  Mathematicae 9 (1927), 124–171: Théorème 9

## Tags

cut point, preconnected, separable space, separated sets
-/

public section

open Function Set TopologicalSpace

variable {X ι : Type*} [TopologicalSpace X] [PreconnectedSpace X] [SeparableSpace X]
  {c : ι → Set X}

/-- In a separable preconnected space, consider a family of pairwise disjoint sets, none of which
has a preconnected complement. If no set of the family separates two points of the union of the
family, then the family is countable. -/
theorem Set.PairwiseDisjoint.countable_of_forall_not_separates {a : Set ι}
    (hd : a.PairwiseDisjoint c) (hc : ∀ i ∈ a, ¬ IsPreconnected (c i)ᶜ)
    (h : ∀ i ∈ a, ∀ p ∈ ⋃ j ∈ a, c j, ∀ q ∈ ⋃ j ∈ a, c j, ¬ (c i).Separates p q) :
    a.Countable := by
  -- The complement of `c i` splits into separated sets `u i` and `v i`, the first of which misses
  -- all the sets of the family.
  have key : ∀ i ∈ a, ∃ u v : Set X, u.Nonempty ∧ v.Nonempty ∧ u ∪ v = (c i)ᶜ ∧
      Disjoint (closure u) v ∧ Disjoint u (closure v) ∧ ∀ j ∈ a, Disjoint (c j) u := by
    intro i hi
    obtain ⟨p, q, hpq⟩ := TauCeti.not_isPreconnected_compl_iff_exists_separates.1 (hc i hi)
    obtain ⟨u, v, hp, hq, huv, hu, hv⟩ := separates_def.1 hpq
    by_cases hm : ∀ j ∈ a, Disjoint (c j) u
    · exact ⟨u, v, ⟨p, hp⟩, ⟨q, hq⟩, huv, hu, hv, hm⟩
    · push Not at hm
      obtain ⟨j, hj, hju⟩ := hm
      obtain ⟨x, hxj, hxu⟩ := not_disjoint_iff.1 hju
      exact ⟨v, u, ⟨q, hq⟩, ⟨p, hp⟩, union_comm u v ▸ huv, hv.symm, hu.symm, fun k hk ↦
        disjoint_left.2 fun y hyk hyv ↦ h i hi x (mem_biUnion hj hxj) y (mem_biUnion hk hyk)
          (separates_def.2 ⟨u, v, hxu, hyv, huv, hu, hv⟩)⟩
  choose! u v hune hvne huv hu hv hcu using key
  -- The sets `(v i)ᶜ = c i ∪ u i` have nonempty interiors. They are pairwise disjoint, because
  -- the intersection of two of them is clopen.
  refine PairwiseDisjoint.countable_of_nonempty_interior (s := fun i ↦ (v i)ᶜ)
    (fun i hi j hj hij ↦ ?_) fun i hi ↦ ?_
  · have hsub : (v i)ᶜ ∩ (v j)ᶜ ⊆ u i ∩ u j := by
      rintro x ⟨hxi, hxj⟩
      have hmem : ∀ k ∈ a, x ∉ v k → x ∈ c k ∨ x ∈ u k := fun k hk hxk ↦
        or_iff_not_imp_left.2 fun hxc ↦ ((huv k hk).ge hxc).resolve_right hxk
      obtain hxci | hxui := hmem i hi hxi
      · exact ((hmem j hj hxj).elim (disjoint_left.1 (hd hi hj hij) hxci)
          (disjoint_left.1 (hcu j hj i hi) hxci)).elim
      · exact ⟨hxui, (hmem j hj hxj).resolve_left fun hxcj ↦
          disjoint_left.1 (hcu i hi j hj) hxcj hxui⟩
    have hclopen : IsClopen ((v i)ᶜ ∩ (v j)ᶜ) := by
      constructor
      · refine isClosed_of_closure_subset ((closure_mono hsub).trans ?_)
        exact (closure_inter_subset_inter_closure _ _).trans <|
          inter_subset_inter (hu i hi).subset_compl_right (hu j hj).subset_compl_right
      · refine subset_interior_iff_isOpen.1 (hsub.trans ?_)
        rw [interior_inter, interior_compl, interior_compl]
        exact inter_subset_inter (hv i hi).subset_compl_right (hv j hj).subset_compl_right
    refine disjoint_iff_inter_eq_empty.2 ((isClopen_iff.1 hclopen).resolve_right fun huniv ↦ ?_)
    obtain ⟨x, hx⟩ := hvne i hi
    obtain ⟨hxi, -⟩ := huniv.ge (mem_univ x)
    exact hxi hx
  · rw [interior_compl]
    exact (hune i hi).mono (hv i hi).subset_compl_right

/-- In a separable preconnected space, consider uncountably many pairwise disjoint sets, none of
which has a preconnected complement. Then one of them separates two points of the union of the
family. -/
theorem Pairwise.exists_separates_of_uncountable [Uncountable ι] (hd : Pairwise (Disjoint on c))
    (hc : ∀ i, ¬ IsPreconnected (c i)ᶜ) :
    ∃ i j k, ∃ p ∈ c j, ∃ q ∈ c k, (c i).Separates p q := by
  by_contra! h
  refine not_countable_univ (α := ι) <|
    PairwiseDisjoint.countable_of_forall_not_separates (hd.set_pairwise univ) (fun i _ ↦ hc i)
      fun i _ p hp q hq ↦ ?_
  simp only [mem_univ, iUnion_true, mem_iUnion] at hp hq
  obtain ⟨j, hj⟩ := hp
  obtain ⟨k, hk⟩ := hq
  exact h i j k p hj q hk

/-- In a separable preconnected space, consider uncountably many pairwise disjoint closed sets, none
of which has a preconnected complement. Then the complement of one of them is the union of two
disjoint open sets, each of which meets a set of the family. -/
theorem Pairwise.exists_isOpen_union_eq_compl_of_uncountable [Uncountable ι]
    (hd : Pairwise (Disjoint on c)) (hcl : ∀ i, IsClosed (c i))
    (hc : ∀ i, ¬ IsPreconnected (c i)ᶜ) :
    ∃ i, ∃ u v : Set X, IsOpen u ∧ IsOpen v ∧ Disjoint u v ∧ u ∪ v = (c i)ᶜ ∧
      (∃ j, (c j ∩ u).Nonempty) ∧ ∃ j, (c j ∩ v).Nonempty := by
  obtain ⟨i, j, k, p, hp, q, hq, h⟩ := hd.exists_separates_of_uncountable hc
  obtain ⟨u, v, hu, hv, huv, heq, hpu, hqv⟩ := (hcl i).separates_iff_exists_isOpen.1 h
  exact ⟨i, u, v, hu, hv, huv, heq, ⟨j, p, hp, hpu⟩, k, q, hq, hqv⟩

/-- In a separable preconnected space, only countably many points of a set `m` cut the space without
cutting `m`. -/
theorem Set.countable_setOf_not_isPreconnected_compl_and_isPreconnected_sdiff (m : Set X) :
    {x ∈ m | ¬ IsPreconnected {x}ᶜ ∧ IsPreconnected (m \ {x})}.Countable := by
  refine PairwiseDisjoint.countable_of_forall_not_separates (c := fun x ↦ {x})
    (fun _ _ _ _ ↦ disjoint_singleton.2) (fun _ ⟨_, hx, _⟩ ↦ hx) ?_
  rw [biUnion_of_singleton]
  rintro x ⟨-, -, hx⟩ p ⟨hp, -⟩ q ⟨hq, -⟩ h
  simpa using h.inter_nonempty hx ⟨hp, h.notMem_left⟩ ⟨hq, h.notMem_right⟩
