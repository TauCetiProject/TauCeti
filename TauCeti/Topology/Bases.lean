/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Bases
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Separation.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Topology.Sets.VietorisTopology

/-!
# Topological bases, second countability and cardinality

A second-countable `T₀` space has at most continuum many points, since a point is determined by
the basic open sets containing it. An open-cover criterion also establishes second countability
of a preconnected space from second-countable pieces with countably many neighbours.
Open neighbourhood bases at all points, such as the balls of a metric, together form a basis of the
topology. In a second-countable space, the neighbourhoods of a compact set have a countable basis.
Whether a continuous map is inducing can be checked on a family of sets generating the topology of
its source.

## Main results

* `TauCeti.isTopologicalBasis_of_hasBasis_nhds`: the union of neighbourhood bases of open sets at
  all points is a basis of the topology.
* `Continuous.isInducing_of_eq_generateFrom`: a continuous map is inducing if every member of a
  family generating the topology of its source is the preimage of an open set.
* `Subtype.instSecondCountableTopology`: every subtype `Subtype p` of a second-countable space is
  second countable, covering `SetLike` carriers as well as `Set` subtypes.
* `TauCeti.secondCountableTopology_of_isOpen_cover`: a preconnected space covered by open
  second-countable subsets, each meeting only countably many cover members, is second countable.
* `TauCeti.secondCountableTopology_union`: the union of two open second-countable subsets is
  second countable.
* `TauCeti.secondCountableTopology_of_preimage_isOpen_cover`: a preconnected space mapping into a
  second-countable space whose image is covered by open sets with preimages covered by pairwise
  disjoint open second-countable pieces is second countable.
* `WellFounded.countable_range_min_of_isOpen_cover`: a least-index choice in a well-ordered open
  cover takes countably many values on any second-countable subset of the union.
* `TauCeti.mk_le_continuum_of_secondCountableTopology`: a second-countable `T₀` space has at most
  `𝔠` points; in particular so does every Polish space.
* `Pairwise.lift_mk_le_of_isOpen_disjoint_of_denseRange`: a pairwise disjoint family of nonempty
  open sets has cardinality at most that of any dense-range index type.
* `countable_setOf_eventually_nhdsNE_of_asymm`: a countable basis bounds the number of
  points where an asymmetric relation holds against all sufficiently close distinct points.
* `IsCompact.isCountablyGenerated_nhdsSet`: the filter of neighbourhoods of a compact subset of a
  second-countable space is countably generated.

## References

* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156,
  Springer, 1995, Corollary 6.3.
* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Proposition 4.40, for the open-cover chain argument.
-/

public section

open Set Function Cardinal TopologicalSpace

open scoped Topology

namespace TauCeti

/-- A continuous map `f` is inducing if every member of a family `S` that generates the topology of
its source, such as a basis, is the preimage of an open set. -/
theorem _root_.Continuous.isInducing_of_eq_generateFrom {X Y : Type*} [t : TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : Continuous f) {S : Set (Set X)} (hS : t = generateFrom S)
    (h : ∀ U ∈ S, ∃ W, IsOpen W ∧ f ⁻¹' W = U) : Topology.IsInducing f := by
  refine ⟨le_antisymm hf.le_induced (hS ▸ le_generateFrom fun U hU ↦ ?_)⟩
  obtain ⟨W, hW, rfl⟩ := h U hU
  exact isOpen_induced hW

/-- If every point has a neighbourhood basis of open sets, then these sets together form a basis of
the topology. For instance, the balls of positive radius of a pseudometric space do. -/
theorem isTopologicalBasis_of_hasBasis_nhds {X : Type*} {ι : Sort*} [TopologicalSpace X]
    {p : X → ι → Prop} {s : X → ι → Set X} (h : ∀ x, (𝓝 x).HasBasis (p x) (s x))
    (ho : ∀ x i, p x i → IsOpen (s x i)) :
    IsTopologicalBasis {U | ∃ x i, p x i ∧ U = s x i} := by
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ fun x U hx hU ↦ ?_
  · rintro _ ⟨x, i, hi, rfl⟩
    exact ho x i hi
  · obtain ⟨i, hi, hiU⟩ := (h x).mem_iff.1 (hU.mem_nhds hx)
    exact ⟨_, ⟨x, i, hi, rfl⟩, mem_of_mem_nhds ((h x).mem_of_mem hi), hiU⟩

/-- For an asymmetric relation `r` on a second-countable space, there are only countably many
points `x` such that `r y x` holds for all sufficiently close `y ≠ x`. -/
theorem countable_setOf_eventually_nhdsNE_of_asymm {α : Type*} [TopologicalSpace α]
    [SecondCountableTopology α] (r : α → α → Prop) [Std.Asymm r] :
    {x | ∀ᶠ y in 𝓝[≠] x, r y x}.Countable := by
  let points (U : countableBasis α) : Set α :=
    {x ∈ (U : Set α) | ∀ y ∈ (U : Set α), y ≠ x → r y x}
  have hpoints (U : countableBasis α) : (points U).Subsingleton := by
    intro x hx y hy
    by_contra hxy
    have hyx : y ≠ x := fun h ↦ hxy h.symm
    exact Std.Asymm.asymm _ _ (hy.2 x hx.1 hxy) (hx.2 y hy.1 hyx)
  refine (countable_iUnion fun U ↦ (hpoints U).countable).mono ?_
  intro x hx
  have hn : {y | y ≠ x → r y x} ∈ 𝓝 x :=
    (eventually_nhdsWithin_iff.mp hx).mono fun _ hy hne ↦ hy (mem_compl_singleton_iff.mpr hne)
  obtain ⟨U, hU, hxU, hsub⟩ := (isBasis_countableBasis α).mem_nhds_iff.mp hn
  exact mem_iUnion.mpr ⟨⟨U, hU⟩, hxU, fun y hy ↦ hsub hy⟩

end TauCeti

universe u v

/-- Every subtype of a second-countable space is second countable. -/
instance Subtype.instSecondCountableTopology {α : Type*} [TopologicalSpace α]
    [SecondCountableTopology α] (p : α → Prop) : SecondCountableTopology (Subtype p) :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

/-- In a second-countable space, the filter of neighbourhoods of a compact set is countably
generated. No separation axiom is needed. -/
theorem IsCompact.isCountablyGenerated_nhdsSet {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] {K : Set X} (hK : IsCompact K) :
    (𝓝ˢ K).IsCountablyGenerated := by
  -- The compact sets with the Vietoris topology form a second-countable space. The unions of the
  -- members of a countable basis at `K` in that space are a basis of the neighbourhoods of `K`.
  obtain ⟨V, hV⟩ := (𝓝 (⟨K, hK⟩ : Compacts X)).exists_antitone_basis
  refine Filter.HasBasis.isCountablyGenerated (p := fun _ ↦ True)
    (s := fun n : ℕ ↦ ⋃ L ∈ V n, (L : Set X)) ⟨fun t ↦ ⟨fun ht ↦ ?_, ?_⟩⟩
  · obtain ⟨O, hO, hKO, hOt⟩ := mem_nhdsSet_iff_exists.1 ht
    obtain ⟨n, hn⟩ := hV.mem_iff.1 ((Compacts.isOpen_subsets_of_isOpen hO).mem_nhds hKO)
    exact ⟨n, trivial, iUnion₂_subset fun L hL ↦ (hn hL).trans hOt⟩
  · rintro ⟨n, -, hn⟩
    obtain ⟨W, hWV, hW, hKW⟩ := mem_nhds_iff.1 (hV.mem n)
    exact mem_nhdsSet_iff_exists.2 ⟨_, Compacts.isOpen_biUnion_coe_of_isOpen hW,
      subset_biUnion_of_mem (u := fun L : Compacts X ↦ (L : Set X)) hKW,
      (biUnion_subset_biUnion_left hWV).trans hn⟩

/-- A pairwise disjoint family of nonempty open sets has lifted index cardinality at most that of
any dense-range map into the ambient space. -/
theorem _root_.Pairwise.lift_mk_le_of_isOpen_disjoint_of_denseRange
    {X : Type*} [TopologicalSpace X] {ι : Type u} {α : Type v}
    {U : ι → Set X} (hUo : ∀ i, IsOpen (U i))
    (hd : Pairwise (Function.onFun Disjoint U))
    (hne : ∀ i, (U i).Nonempty) {ψ : α → X} (hψ : DenseRange ψ) :
    Cardinal.lift.{v} #ι ≤ Cardinal.lift.{u} #α := by
  choose q hq using fun i ↦ hψ.exists_mem_open (hUo i) (hne i)
  refine Cardinal.lift_mk_le'.2 ⟨⟨q, fun i₁ i₂ heq ↦ by_contra fun hne' ↦ ?_⟩⟩
  exact (hd hne').notMem_of_mem_left (hq i₁) (heq ▸ hq i₂)

namespace TauCeti

/-- **A second-countable `T₀` space has at most continuum many points.** A point is determined
by the members of a countable basis containing it. In particular a Polish space has at most `𝔠`
points. -/
theorem mk_le_continuum_of_secondCountableTopology (X : Type u) [TopologicalSpace X]
    [SecondCountableTopology X] [T0Space X] : #X ≤ 𝔠 := by
  obtain ⟨b, hbc, hb⟩ := exists_countable_basis X
  have : Countable b := hbc.to_subtype
  have hinj : Injective fun x : X => {s : b | x ∈ (s : Set X)} := fun x y hxy =>
    hb.2.eq_iff.2 fun s hs => by simpa using congrArg (⟨s, hs⟩ ∈ ·) hxy
  calc #X ≤ #(Set b) := mk_le_of_injective hinj
    _ = 2 ^ #b := mk_set
    _ ≤ 2 ^ ℵ₀ := power_le_power_left two_ne_zero mk_le_aleph0
    _ = 𝔠 := two_power_aleph0

variable {E : Type*} [TopologicalSpace E]

/-- Let `V` be a cover of a preconnected space by open second-countable subsets, each of which
meets only countably many members of the cover. Then the space is second countable. -/
theorem secondCountableTopology_of_isOpen_cover [PreconnectedSpace E] {ι : Type*}
    (V : ι → Set E) (hVo : ∀ i, IsOpen (V i)) (hcover : ⋃ i, V i = Set.univ)
    (hV : ∀ i, SecondCountableTopology (V i))
    (hadj : ∀ i, {j | (V i ∩ V j).Nonempty}.Countable) : SecondCountableTopology E := by
  rcases isEmpty_or_nonempty E with hE | ⟨⟨x₀⟩⟩
  · exact secondCountableTopology_of_countable_cover (U := fun _ : Empty ↦ (∅ : Set E))
      (fun _ ↦ isOpen_empty) (Set.eq_univ_of_forall fun x ↦ hE.elim x)
  obtain ⟨a₀, ha₀⟩ := mem_iUnion.mp (hcover.symm ▸ mem_univ x₀ : x₀ ∈ ⋃ i, V i)
  let reach : ℕ → Set ι := fun k ↦
    Nat.rec {a₀} (fun _ s ↦ ⋃ a ∈ s, {j | (V a ∩ V j).Nonempty}) k
  have hreach_succ (k : ℕ) : reach (k + 1) = ⋃ a ∈ reach k, {j | (V a ∩ V j).Nonempty} := rfl
  have hcount : ∀ k, (reach k).Countable := by
    intro k
    induction k with
    | zero => exact countable_singleton a₀
    | succ k ih => rw [hreach_succ]; exact ih.biUnion fun a _ ↦ hadj a
  set R := ⋃ k, reach k
  have hRc : R.Countable := countable_iUnion hcount
  have hstep {a b : ι} (ha : a ∈ R) (hab : (V a ∩ V b).Nonempty) : b ∈ R := by
    obtain ⟨k, hk⟩ := mem_iUnion.mp ha
    exact mem_iUnion.mpr ⟨k + 1, by rw [hreach_succ]; exact mem_biUnion hk hab⟩
  set W := ⋃ a ∈ R, V a with hW
  have hWo : IsOpen W := isOpen_biUnion fun a _ ↦ hVo a
  have hWc : IsClosed W := by
    refine isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_)
    obtain ⟨b, hb⟩ := mem_iUnion.mp (hcover.symm ▸ mem_univ x : x ∈ ⋃ i, V i)
    refine ⟨V b, fun y hy hyW ↦ ?_, hVo b, hb⟩
    obtain ⟨a, ha, hya⟩ := mem_iUnion₂.mp hyW
    exact hx (mem_iUnion₂.mpr ⟨b, hstep ha ⟨y, hya, hy⟩, hb⟩)
  have hWu : W = Set.univ :=
    IsClopen.eq_univ ⟨hWc, hWo⟩ ⟨x₀, mem_iUnion₂.mpr ⟨a₀, mem_iUnion.mpr ⟨0, rfl⟩, ha₀⟩⟩
  have := hRc.to_subtype
  exact secondCountableTopology_of_countable_cover (U := fun a : R ↦ V a) (fun a ↦ hVo a)
    (by rw [← hWu, hW, biUnion_eq_iUnion])

/-- Let `f : E → X` map a preconnected space `E` into a second-countable space `X`. Suppose `U` is a
family of open sets in `X` covering `range f`, and for each `i` the preimage `f ⁻¹' U i` is covered
by a pairwise disjoint family `S i` of open second-countable subsets of `E`. Then `E` is second
countable. -/
theorem secondCountableTopology_of_preimage_isOpen_cover [PreconnectedSpace E]
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    {ι : Type*} {κ : ι → Type*} (f : E → X)
    (U : ι → Set X) (hUo : ∀ i, IsOpen (U i)) (hU : range f ⊆ ⋃ i, U i)
    (S : ∀ i, κ i → Set E) (hSo : ∀ i j, IsOpen (S i j))
    (hSsc : ∀ i j, SecondCountableTopology (S i j))
    (hSd : ∀ i, Pairwise (Disjoint on S i))
    (hSU : ∀ i, f ⁻¹' U i ⊆ ⋃ j, S i j) : SecondCountableTopology E := by
  obtain ⟨T, hTc, hTcover⟩ := isOpen_iUnion_countable U hUo
  have := hTc.to_subtype
  let V : (Σ i : T, κ i.val) → Set E := fun a ↦ S a.1.val a.2
  have hVo (a) : IsOpen (V a) := hSo a.1.val a.2
  have hVsc (a) : SecondCountableTopology (V a) := hSsc a.1.val a.2
  refine secondCountableTopology_of_isOpen_cover V hVo ?_ hVsc fun a ↦ ?_
  · refine eq_univ_of_forall fun e ↦ ?_
    have hx : f e ∈ ⋃ i ∈ T, U i := hTcover ▸ hU (mem_range_self e)
    obtain ⟨i, hiT, hei⟩ := mem_iUnion₂.mp hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hSU i hei)
    exact mem_iUnion.mpr ⟨⟨⟨i, hiT⟩, j⟩, hj⟩
  · have hsub : {b | (V a ∩ V b).Nonempty} ⊆
        ⋃ i : T, Sigma.mk i '' {j | (V a ∩ S i.val j).Nonempty} := by
      rintro ⟨i, j⟩ hb
      exact mem_iUnion.mpr ⟨i, j, hb, rfl⟩
    refine Countable.mono hsub (countable_iUnion fun i ↦ Countable.image ?_ _)
    have := (hVsc a).to_separableSpace
    exact Set.PairwiseDisjoint.countable_of_isOpen
      (s := fun j ↦ ((↑) : V a → E) ⁻¹' S i.val j)
      (a := {j | (V a ∩ S i.val j).Nonempty})
      (fun j₁ _ j₂ _ hne ↦ (hSd i.val hne).preimage _)
      (fun j _ ↦ (hSo i.val j).preimage continuous_subtypeVal)
      (fun j ⟨e, he, he'⟩ ↦ ⟨⟨e, he⟩, he'⟩)

/-- The union of two open subsets that are second countable in the subspace topology is second
countable. -/
theorem secondCountableTopology_union {X : Type*} [TopologicalSpace X] {s t : Set X}
    (hs : IsOpen s) (ht : IsOpen t) [SecondCountableTopology s] [SecondCountableTopology t] :
    SecondCountableTopology ↥(s ∪ t) := by
  -- Cover `s ∪ t` by the preimages of `s` and `t`, each homeomorphic to `s` or `t`.
  have (b : Bool) : SecondCountableTopology
      ↥(cond b (Subtype.val ⁻¹' s : Set ↥(s ∪ t)) (Subtype.val ⁻¹' t)) := by
    cases b
    · exact ((Topology.IsEmbedding.subtypeVal.comp .subtypeVal).codRestrict t
        fun x ↦ x.property).secondCountableTopology
    · exact ((Topology.IsEmbedding.subtypeVal.comp .subtypeVal).codRestrict s
        fun x ↦ x.property).secondCountableTopology
  refine secondCountableTopology_of_countable_cover
    (U := fun b ↦ cond b (Subtype.val ⁻¹' s : Set ↥(s ∪ t)) (Subtype.val ⁻¹' t))
    (fun b ↦ by cases b <;> exact IsOpen.preimage continuous_subtypeVal ‹_›) ?_
  rw [← union_eq_iUnion, ← preimage_union, Subtype.coe_preimage_self]

/-- Let `V` be an open cover, indexed by a well-founded trichotomous order, of a subset `t` of
`X` that is second countable in the subspace topology. Choosing for each point of `t` the least
index of a cover member containing it takes only countably many values. -/
theorem _root_.WellFounded.countable_range_min_of_isOpen_cover {X ι : Type*} [TopologicalSpace X]
    {r : ι → ι → Prop} [Std.Trichotomous r] (wf : WellFounded r) {V : ι → Set X}
    (hV : ∀ i, IsOpen (V i)) {t : Set X} [SecondCountableTopology t] (ht : t ⊆ ⋃ i, V i) :
    (range fun x : t ↦ wf.min {i | x.val ∈ V i} (mem_iUnion.mp (ht x.property))).Countable := by
  let B := {b : Set t | b ∈ countableBasis t ∧ ∃ i, b ⊆ Subtype.val ⁻¹' V i}
  have hB : B.Countable := (countable_countableBasis t).mono fun _ hb ↦ hb.1
  have : Countable B := hB.to_subtype
  let m (b : B) := wf.min {i | b.val ⊆ Subtype.val ⁻¹' V i} b.property.2
  refine (countable_range m).mono ?_
  rintro _ ⟨x, rfl⟩
  set j := wf.min {i | x.val ∈ V i} (mem_iUnion.mp (ht x.property))
  have hxj : x.val ∈ V j := wf.prop_min (mem_iUnion.mp (ht x.property))
  obtain ⟨b, hb, hxb, hbj⟩ := (isBasis_countableBasis t).mem_nhds_iff.mp
    (((hV j).preimage continuous_subtypeVal).mem_nhds (mem_preimage.2 hxj))
  refine ⟨⟨b, hb, j, hbj⟩, ?_⟩
  -- The least index for `b` is at most `j`, and it contains `x`, so it is also at least `j`.
  apply Std.Trichotomous.trichotomous (r := r)
  · exact wf.not_lt_min {i | x.val ∈ V i} ((wf.prop_min (p := fun i ↦ b ⊆ Subtype.val ⁻¹' V i)
      ⟨j, hbj⟩) hxb)
  · exact wf.not_lt_min {i | b ⊆ Subtype.val ⁻¹' V i} hbj

end TauCeti
