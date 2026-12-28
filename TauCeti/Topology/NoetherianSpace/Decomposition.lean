/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.NoetherianSpace

/-!
# Locally finite covers by irreducible closed sets and irredundant decompositions

Let `s = ⋃ i, C i` be a locally finite union of irreducible closed sets (in particular, a finite
union). An irreducible set contained in a locally finite union of closed sets lies in one of them,
so the maximal irreducible subsets of `s` are exactly the inclusion-maximal members `C i`, whether
or not the cover contains redundant or repeated members. Since `s` is closed, these are also the
maximal irreducible closed subsets of `s`. In particular two locally finite covers of the same set
by irreducible closed sets have the same maximal members.

The union is *irredundant* when no member is contained in another, that is, when the members form
an antichain for inclusion. Then every member is maximal, so an irredundant locally finite
decomposition is unique, also as an indexed family up to a unique bijection of the indices. Every
closed set with finitely many irreducible components—in particular every closed subset of a
Noetherian space—has a unique irredundant finite decomposition into irreducible closed sets.
The type of irreducible components of a Noetherian space is finite.

## Main results

* `IsIrreducible.exists_subset_of_subset_iUnion`,
  `IsIrreducible.exists_mem_subset_of_subset_sUnion`: an irreducible subset of a locally finite
  union of closed sets lies in one of them.
* `LocallyFinite.maximal_isIrreducible_subset_sUnion_iff`,
  `LocallyFinite.maximal_isIrreducible_subset_iUnion_iff`: the maximal irreducible subsets of a
  locally finite union of irreducible closed sets are its inclusion-maximal members.
* `IsClosed.maximal_isClosed_and_isIrreducible_subset_iff`: the maximal irreducible closed subsets
  of a closed set are its maximal irreducible subsets.
* `LocallyFinite.maximal_isClosed_and_isIrreducible_subset_iUnion_iff`: the maximal irreducible
  closed subsets of a locally finite union of irreducible closed sets are its inclusion-maximal
  members.
* `LocallyFinite.setOf_maximal_mem_eq_of_sUnion_eq`: two locally finite covers of the same set by
  irreducible closed sets have the same maximal members.
* `LocallyFinite.irreducibleComponents_eq_setOf_maximal_mem`: the irreducible components of a space
  covered by a locally finite family of irreducible closed sets are the inclusion-maximal members.
* `LocallyFinite.exists_eq_of_subset_iUnion_of_iUnion_subset`: an irreducible, inclusion-maximal
  member of a locally finite closed family `C` that is covered by a locally finite family `D` of
  irreducible closed sets contained in `⋃ j, C j` equals an inclusion-maximal member of `D`.
* `LocallyFinite.eq_setOf_maximal_isIrreducible_of_isAntichain`: the members of an irredundant
  locally finite decomposition into irreducible closed sets are the maximal irreducible subsets of
  the union.
* `LocallyFinite.existsUnique_equiv_eq_of_iUnion_eq`: two irredundant locally finite decompositions
  of the same set agree up to a unique bijection of their indices.
* `IsClosed.existsUnique_finite_isAntichain_isIrreducible`: every closed set with finitely many
  irreducible components (in particular, every closed subset of a Noetherian space) has a unique
  irredundant finite decomposition into irreducible closed sets.

## References

* The Stacks Project, Tag 0052, *Noetherian topological spaces*.
* G. Baumslag, A. Myasnikov, V. Remeslennikov, *Algebraic geometry over groups I. Algebraic sets
  and ideal theory*, J. Algebra 219 (1999), §3.6, Proposition 11.
-/

public section

open TopologicalSpace

variable {X : Type*} [TopologicalSpace X]

/-- A Noetherian space has finitely many irreducible components. -/
instance TopologicalSpace.NoetherianSpace.finite_irreducibleComponents_subtype
    [NoetherianSpace X] : Finite (irreducibleComponents X) :=
  NoetherianSpace.finite_irreducibleComponents.to_subtype

/-- An irreducible subset of a locally finite union of closed sets is contained in one of them. -/
theorem IsIrreducible.exists_subset_of_subset_iUnion {Z : Set X} (hZ : IsIrreducible Z)
    {ι : Type*} {C : ι → Set X} (hC : LocallyFinite C) (hc : ∀ i, IsClosed (C i))
    (hZC : Z ⊆ ⋃ i, C i) : ∃ i, Z ⊆ C i := by
  obtain ⟨z, hz⟩ := hZ.nonempty
  have hF := hC.point_finite z
  have hKc : IsClosed (⋃ i : {i // z ∉ C i}, C i) :=
    (hC.comp_injective Subtype.val_injective).isClosed_iUnion fun i ↦ hc i
  have hsub : Z ⊆ ⋃ i ∈ {i | z ∈ C i}, C i := by
    refine (isPreirreducible_iff_isClosed_union_isClosed.1 hZ.2 _ _ hKc
      (hF.isClosed_biUnion fun i _ ↦ hc i) fun x hx ↦ ?_).resolve_left fun hZK ↦ ?_
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hZC hx)
      by_cases hzi : z ∈ C i
      · exact Or.inr (Set.mem_biUnion hzi hi)
      · exact Or.inl (Set.mem_iUnion.2 ⟨⟨i, hzi⟩, hi⟩)
    · obtain ⟨⟨i, hzi⟩, hi⟩ := Set.mem_iUnion.1 (hZK hz)
      exact hzi hi
  have hF' : (C '' {i | z ∈ C i}).Finite := hF.image C
  obtain ⟨t, ht, hZt⟩ := isIrreducible_iff_sUnion_isClosed.1 hZ hF'.toFinset
    (by simpa [hF'.mem_toFinset] using fun i _ ↦ hc i)
    (by simpa [Set.sUnion_image] using hsub)
  obtain ⟨i, -, rfl⟩ := hF'.mem_toFinset.1 ht
  exact ⟨i, hZt⟩

/-- An irreducible subset of a locally finite union of closed sets is contained in one of them. -/
theorem IsIrreducible.exists_mem_subset_of_subset_sUnion {Z : Set X} (hZ : IsIrreducible Z)
    {S : Set (Set X)} (hS : LocallyFinite ((↑) : S → Set X)) (hSc : ∀ t ∈ S, IsClosed t)
    (hZS : Z ⊆ ⋃₀ S) : ∃ t ∈ S, Z ⊆ t := by
  simpa using hZ.exists_subset_of_subset_iUnion hS (fun t ↦ hSc t t.property)
    (Set.sUnion_eq_iUnion ▸ hZS)

/-! ### Maximal members of a locally finite cover -/

/-- The maximal irreducible subsets of a locally finite union of irreducible closed sets are
exactly the inclusion-maximal members of the union. The members need not be pairwise
incomparable. -/
theorem LocallyFinite.maximal_isIrreducible_subset_sUnion_iff {S : Set (Set X)}
    (hS : LocallyFinite ((↑) : S → Set X)) (hSc : ∀ t ∈ S, IsClosed t)
    (hSi : ∀ t ∈ S, IsIrreducible t) {Z : Set X} :
    Maximal (fun Z ↦ IsIrreducible Z ∧ Z ⊆ ⋃₀ S) Z ↔ Maximal (· ∈ S) Z := by
  refine ⟨fun hZ ↦ ?_, fun hZ ↦ ⟨⟨hSi Z hZ.1, Set.subset_sUnion_of_mem hZ.1⟩, fun W hW hZW ↦ ?_⟩⟩
  · obtain ⟨t, ht, hZt⟩ := hZ.1.1.exists_mem_subset_of_subset_sUnion hS hSc hZ.1.2
    obtain rfl : Z = t := hZt.antisymm (hZ.2 ⟨hSi t ht, Set.subset_sUnion_of_mem ht⟩ hZt)
    exact ⟨ht, fun u hu hZu ↦ hZ.2 ⟨hSi u hu, Set.subset_sUnion_of_mem hu⟩ hZu⟩
  · obtain ⟨t, ht, hWt⟩ := hW.1.exists_mem_subset_of_subset_sUnion hS hSc hW.2
    exact hWt.trans (hZ.2 ht (hZW.trans hWt))

/-- The maximal irreducible closed subsets of a closed set are its maximal irreducible subsets. -/
theorem IsClosed.maximal_isClosed_and_isIrreducible_subset_iff {Y : Set X} (hY : IsClosed Y)
    {Z : Set X} :
    Maximal (fun Z ↦ IsClosed Z ∧ IsIrreducible Z ∧ Z ⊆ Y) Z ↔
      Maximal (fun Z ↦ IsIrreducible Z ∧ Z ⊆ Y) Z := by
  refine ⟨fun hZ ↦ ⟨hZ.1.2, fun W hW hZW ↦ subset_closure.trans ?_⟩, fun hZ ↦ ?_⟩
  · exact hZ.2 ⟨isClosed_closure, hW.1.closure, closure_minimal hW.2 hY⟩
      (hZW.trans subset_closure)
  · have hc : IsClosed Z := closure_subset_iff_isClosed.1 <|
      hZ.2 ⟨hZ.1.1.closure, closure_minimal hZ.1.2 hY⟩ subset_closure
    exact ⟨⟨hc, hZ.1⟩, fun W hW hZW ↦ hZ.2 hW.2 hZW⟩

/-- If a locally finite family of irreducible closed sets `C i` covers a set, then its maximal
irreducible subsets are exactly the inclusion-maximal `C i`. The family may contain repeated
members and members contained in other members. -/
theorem LocallyFinite.maximal_isIrreducible_subset_iUnion_iff {ι : Type*} {C : ι → Set X}
    (hC : LocallyFinite C) (hc : ∀ i, IsClosed (C i)) (hi : ∀ i, IsIrreducible (C i))
    {Z : Set X} :
    Maximal (fun Z ↦ IsIrreducible Z ∧ Z ⊆ ⋃ i, C i) Z ↔
      ∃ i, Z = C i ∧ ∀ j, C i ⊆ C j → C j ⊆ C i := by
  rw [← Set.sUnion_range, hC.on_range.maximal_isIrreducible_subset_sUnion_iff
    (Set.forall_mem_range.2 hc) (Set.forall_mem_range.2 hi)]
  constructor
  · rintro ⟨⟨i, rfl⟩, h⟩
    exact ⟨i, rfl, fun j hj ↦ h ⟨j, rfl⟩ hj⟩
  · rintro ⟨i, rfl, h⟩
    exact ⟨⟨i, rfl⟩, by rintro _ ⟨j, rfl⟩ hj; exact h j hj⟩

/-- If a locally finite family of irreducible closed sets `C i` covers a set, then its maximal
irreducible closed subsets are exactly the inclusion-maximal `C i`. The family may contain repeated
members and members contained in other members. -/
theorem LocallyFinite.maximal_isClosed_and_isIrreducible_subset_iUnion_iff {ι : Type*}
    {C : ι → Set X} (hC : LocallyFinite C) (hc : ∀ i, IsClosed (C i))
    (hi : ∀ i, IsIrreducible (C i)) {Z : Set X} :
    Maximal (fun Z ↦ IsClosed Z ∧ IsIrreducible Z ∧ Z ⊆ ⋃ i, C i) Z ↔
      ∃ i, Z = C i ∧ ∀ j, C i ⊆ C j → C j ⊆ C i := by
  rw [(hC.isClosed_iUnion hc).maximal_isClosed_and_isIrreducible_subset_iff,
    hC.maximal_isIrreducible_subset_iUnion_iff hc hi]

/-- Two locally finite families of irreducible closed sets with the same union have the same
inclusion-maximal members: adding or removing members contained in other members changes
neither. -/
theorem LocallyFinite.setOf_maximal_mem_eq_of_sUnion_eq {S T : Set (Set X)}
    (hS : LocallyFinite ((↑) : S → Set X)) (hSc : ∀ t ∈ S, IsClosed t)
    (hSi : ∀ t ∈ S, IsIrreducible t) (hT : LocallyFinite ((↑) : T → Set X))
    (hTc : ∀ t ∈ T, IsClosed t) (hTi : ∀ t ∈ T, IsIrreducible t) (h : ⋃₀ S = ⋃₀ T) :
    {Z | Maximal (· ∈ S) Z} = {Z | Maximal (· ∈ T) Z} := by
  refine Set.ext fun Z ↦ (hS.maximal_isIrreducible_subset_sUnion_iff hSc hSi).symm.trans ?_
  rw [h]
  exact hT.maximal_isIrreducible_subset_sUnion_iff hTc hTi

/-- If a locally finite family of irreducible closed sets covers the whole space, then the
irreducible components of the space are the inclusion-maximal members of the cover. -/
theorem LocallyFinite.irreducibleComponents_eq_setOf_maximal_mem {S : Set (Set X)}
    (hS : LocallyFinite ((↑) : S → Set X)) (hSc : ∀ t ∈ S, IsClosed t)
    (hSi : ∀ t ∈ S, IsIrreducible t) (hSU : ⋃₀ S = Set.univ) :
    irreducibleComponents X = {Z | Maximal (· ∈ S) Z} := by
  refine Set.ext fun Z ↦ Iff.trans ?_ (hS.maximal_isIrreducible_subset_sUnion_iff hSc hSi)
  simp [irreducibleComponents, hSU]

/-- If `C i` is an irreducible, inclusion-maximal member of a locally finite family of closed sets
`C` and `D` is a locally finite family of irreducible closed sets with
`C i ⊆ ⋃ k, D k ⊆ ⋃ j, C j`, then `C i` equals an inclusion-maximal `D k`. The other `C j` need
not be irreducible, and members of either family may be repeated or contained in one another. -/
theorem LocallyFinite.exists_eq_of_subset_iUnion_of_iUnion_subset {ι κ : Type*} {C : ι → Set X}
    {D : κ → Set X} (hClf : LocallyFinite C) (hCc : ∀ j, IsClosed (C j))
    (hDlf : LocallyFinite D) (hDc : ∀ k, IsClosed (D k)) (hDi : ∀ k, IsIrreducible (D k))
    {i : ι} (hCD : C i ⊆ ⋃ k, D k) (hDC : ⋃ k, D k ⊆ ⋃ j, C j) (hCi : IsIrreducible (C i))
    (hC : ∀ j, C i ⊆ C j → C j ⊆ C i) :
    ∃ k, C i = D k ∧ ∀ l, D k ⊆ D l → D l ⊆ D k := by
  refine (hDlf.maximal_isIrreducible_subset_iUnion_iff hDc hDi).1
    ⟨⟨hCi, hCD⟩, fun W hW hCW ↦ ?_⟩
  obtain ⟨j, hj⟩ := hW.1.exists_subset_of_subset_iUnion hClf hCc (hW.2.trans hDC)
  exact hj.trans (hC j (hCW.trans hj))

/-! ### Irredundant decompositions -/

/-- The members of an irredundant locally finite decomposition into irreducible closed sets are
exactly the maximal irreducible subsets of their union. In particular such a decomposition is
unique. -/
theorem LocallyFinite.eq_setOf_maximal_isIrreducible_of_isAntichain {S : Set (Set X)}
    (hS : LocallyFinite ((↑) : S → Set X)) (hSc : ∀ t ∈ S, IsClosed t)
    (hSi : ∀ t ∈ S, IsIrreducible t) (hSa : IsAntichain (· ⊆ ·) S) :
    S = {Z | Maximal (fun Z ↦ IsIrreducible Z ∧ Z ⊆ ⋃₀ S) Z} :=
  Set.ext fun _ ↦ hSa.maximal_mem_iff.symm.trans
    (hS.maximal_isIrreducible_subset_sUnion_iff hSc hSi).symm

/-- Two irredundant locally finite decompositions of the same set into irreducible closed sets
agree up to a unique bijection of their indices. -/
theorem LocallyFinite.existsUnique_equiv_eq_of_iUnion_eq {ι κ : Type*} {C : ι → Set X}
    {D : κ → Set X} (hClf : LocallyFinite C) (hCc : ∀ i, IsClosed (C i))
    (hCi : ∀ i, IsIrreducible (C i)) (hC : ∀ i j, C i ⊆ C j → i = j)
    (hDlf : LocallyFinite D) (hDc : ∀ k, IsClosed (D k)) (hDi : ∀ k, IsIrreducible (D k))
    (hD : ∀ k l, D k ⊆ D l → k = l) (h : ⋃ i, C i = ⋃ k, D k) :
    ∃! e : ι ≃ κ, ∀ i, C i = D (e i) := by
  choose f hf _ using fun i ↦ hClf.exists_eq_of_subset_iUnion_of_iUnion_subset hCc hDlf hDc hDi
    ((Set.subset_iUnion C i).trans h.le) h.ge (hCi i)
    fun j hj ↦ (congrArg C (hC i j hj)).superset
  refine ⟨Equiv.ofBijective f ⟨fun i j hij ↦ hC i j ?_, fun k ↦ ?_⟩, hf, fun e he ↦ ?_⟩
  · rw [hf i, hf j, hij]
  · obtain ⟨i, hi, -⟩ := hDlf.exists_eq_of_subset_iUnion_of_iUnion_subset hDc hClf hCc hCi
      ((Set.subset_iUnion D k).trans h.ge) h.le (hDi k)
      fun l hl ↦ (congrArg D (hD k l hl)).superset
    exact ⟨i, hD _ _ ((hf i).symm.trans hi.symm).le⟩
  · exact Equiv.ext fun i ↦ hD _ _ ((he i).symm.trans (hf i)).le

/-- Every closed set with finitely many irreducible components—in particular, every closed subset
of a Noetherian space—has a unique irredundant finite decomposition into irreducible closed sets. -/
theorem IsClosed.existsUnique_finite_isAntichain_isIrreducible {s : Set X} (hs : IsClosed s)
    [Finite (irreducibleComponents s)] :
    ∃! S : Set (Set X), S.Finite ∧ (∀ t ∈ S, IsClosed t) ∧ (∀ t ∈ S, IsIrreducible t) ∧
      IsAntichain (· ⊆ ·) S ∧ s = ⋃₀ S := by
  let S : Set (Set X) := ((↑) '' ·) '' irreducibleComponents s
  have hSf : S.Finite := (Set.toFinite (irreducibleComponents s)).image _
  have hSc : ∀ t ∈ S, IsClosed t := by
    rintro _ ⟨C, hC, rfl⟩
    exact hs.isClosedEmbedding_subtypeVal.isClosedMap _
      (isClosed_of_mem_irreducibleComponents C hC)
  have hSi : ∀ t ∈ S, IsIrreducible t := by
    rintro _ ⟨C, hC, rfl⟩
    exact hC.1.image _ continuous_subtypeVal.continuousOn
  have hSanti : IsAntichain (· ⊆ ·) S := by
    rintro _ ⟨C, hC, rfl⟩ _ ⟨D, hD, rfl⟩ hne hCD
    exact hne (congrArg _ (hC.eq_of_subset hD.1
      ((Set.image_subset_image_iff Subtype.val_injective).1 hCD)))
  have hsU : s = ⋃₀ S := by
    simp [S, ← Set.image_iUnion₂, ← Set.sUnion_eq_biUnion, sUnion_irreducibleComponents]
  refine ⟨S, ⟨hSf, hSc, hSi, hSanti, hsU⟩, ?_⟩
  rintro T ⟨hTf, hTc, hTi, hTanti, hTs⟩
  have := hSf.to_subtype
  have := hTf.to_subtype
  rw [(locallyFinite_of_finite _).eq_setOf_maximal_isIrreducible_of_isAntichain hTc hTi hTanti,
    (locallyFinite_of_finite _).eq_setOf_maximal_isIrreducible_of_isAntichain hSc hSi hSanti,
    ← hTs, ← hsU]
