/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Bases
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Separation.Basic
public import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Topological bases, second countability and cardinality

Open neighbourhood bases at all points, such as the balls of a metric, together form a basis of the
topology, and in a second-countable space the neighbourhoods of a compact set are countably
generated. A `T₀` space with basis `b` has cardinality at most `2 ^ #b`, so every second-countable
`T₀` space has at most continuum many points. A star-countable open cover of a preconnected set has
only countably many members meeting the set, giving open-cover criteria for second countability.

## Main results

* `TauCeti.isTopologicalBasis_of_hasBasis_nhds`: the union of neighbourhood bases of open sets at
  all points is a basis of the topology.
* `IsCompact.isCountablyGenerated_nhdsSet`: the filter of neighbourhoods of a compact subset of a
  second-countable space is countably generated.
* `Subtype.instSecondCountableTopology`: every subtype `Subtype p` of a second-countable space is
  second countable, covering `SetLike` carriers as well as `Set` subtypes.
* `TauCeti.secondCountableTopology_iUnion` and `TauCeti.secondCountableTopology_union`: countable
  and binary unions of open second-countable subsets are second countable.
* `IsPreconnected.countable_setOf_inter_nonempty_of_isOpen_cover`: in an open cover of a
  preconnected set where each member meets only countably many others inside the set, only
  countably many members meet the set.
* `TauCeti.secondCountableTopology_of_isOpen_cover`: a preconnected space covered by open
  second-countable subsets, each meeting only countably many cover members, is second countable.
* `TauCeti.secondCountableTopology_of_preimage_isOpen_cover`: a preconnected space mapping with
  Lindelöf range into a space whose range is covered by open sets with preimages covered by
  pairwise disjoint open second-countable pieces is second countable.
* `TopologicalSpace.IsTopologicalBasis.mk_le_two_power` and
  `TauCeti.mk_le_continuum_of_secondCountableTopology`: a `T₀` space with basis `b` has at most
  `2 ^ #b` points, and a second-countable `T₀` space has at most `𝔠` points.
* `Pairwise.lift_mk_le_of_isOpen_disjoint_of_denseRange`: a pairwise disjoint family of nonempty
  open sets has cardinality at most that of any dense-range index type.
* `TauCeti.countable_setOf_eventually_nhdsNE_of_antisymm`: in a second-countable space, an
  antisymmetric relation holds against all sufficiently close distinct points at only countably
  many points.
* `WellFounded.countable_range_min_of_isOpen_cover`: a least-index choice in a well-ordered open
  cover takes countably many values on any second-countable subset of the union.

## References

* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156,
  Springer, 1995, Corollary 6.3.
* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Proposition 4.40, for the open-cover chain argument.
-/

public section

open Set Function Cardinal TopologicalSpace

open scoped Topology

universe u v

/-! ### Bases and neighbourhood bases -/

/-- If every point has a neighbourhood basis of open sets, then these sets together form a basis of
the topology. For instance, the balls of positive radius of a pseudometric space do. -/
theorem TauCeti.isTopologicalBasis_of_hasBasis_nhds {X : Type*} {ι : X → Sort*} [TopologicalSpace X]
    {p : ∀ x, ι x → Prop} {s : ∀ x, ι x → Set X} (h : ∀ x, (𝓝 x).HasBasis (p x) (s x))
    (ho : ∀ x i, p x i → IsOpen (s x i)) :
    IsTopologicalBasis {U | ∃ x i, p x i ∧ U = s x i} := by
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ fun x U hx hU ↦ ?_
  · rintro _ ⟨x, i, hi, rfl⟩
    exact ho x i hi
  · obtain ⟨i, hi, hiU⟩ := (h x).mem_iff.1 (hU.mem_nhds hx)
    exact ⟨_, ⟨x, i, hi, rfl⟩, mem_of_mem_nhds ((h x).mem_of_mem hi), hiU⟩

/-- In a second-countable space, the filter of neighbourhoods of a compact set is countably
generated. No separation axiom is needed. -/
theorem IsCompact.isCountablyGenerated_nhdsSet {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] {K : Set X} (hK : IsCompact K) :
    (𝓝ˢ K).IsCountablyGenerated := by
  refine Filter.HasBasis.isCountablyGenerated
    (p := fun F : Finset (countableBasis X) ↦ K ⊆ ⋃ U ∈ F, (U : Set X))
    (s := fun F : Finset (countableBasis X) ↦ ⋃ U ∈ F, (U : Set X)) ⟨fun t ↦ ⟨fun ht ↦ ?_, ?_⟩⟩
  · obtain ⟨O, hO, hKO, hOt⟩ := mem_nhdsSet_iff_exists.1 ht
    have hcov : K ⊆ ⋃ U ∈ {U : countableBasis X | (U : Set X) ⊆ O}, (U : Set X) := fun x hx ↦ by
      obtain ⟨U, hU, hxU, hUO⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open (hKO hx) hO
      exact mem_biUnion (x := (⟨U, hU⟩ : countableBasis X)) hUO hxU
    obtain ⟨B, hBO, hBfin, hKB⟩ := hK.elim_finite_subcover_image
      (fun U _ ↦ isOpen_of_mem_countableBasis U.property) hcov
    exact ⟨hBfin.toFinset, by simpa only [Set.Finite.mem_toFinset] using hKB,
      iUnion₂_subset fun U hU ↦ (hBO (hBfin.mem_toFinset.mp hU)).trans hOt⟩
  · rintro ⟨F, hKF, hFt⟩
    exact mem_nhdsSet_iff_exists.2
      ⟨_, isOpen_biUnion fun U _ ↦ isOpen_of_mem_countableBasis U.property, hKF, hFt⟩

/-! ### Subtypes, unions, and covers for second countability -/

/-- Every subtype of a second-countable space is second countable. -/
instance Subtype.instSecondCountableTopology {α : Type*} [TopologicalSpace α]
    [SecondCountableTopology α] (p : α → Prop) : SecondCountableTopology (Subtype p) :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

/-- A countable union of open subsets that are second countable in the subspace topology is second
countable. -/
theorem TauCeti.secondCountableTopology_iUnion {X : Type*} {ι : Sort*} [TopologicalSpace X]
    [Countable ι] {U : ι → Set X} (hU : ∀ i, IsOpen (U i))
    [∀ i, SecondCountableTopology (U i)] : SecondCountableTopology ↥(⋃ i, U i) := by
  have (i : ι) : SecondCountableTopology ↥((Subtype.val : ↥(⋃ j, U j) → X) ⁻¹' U i) :=
    ((Topology.IsEmbedding.subtypeVal.comp .subtypeVal).codRestrict (U i)
      fun x ↦ x.property).secondCountableTopology
  refine secondCountableTopology_of_countable_cover
    (U := fun i ↦ (Subtype.val : ↥(⋃ j, U j) → X) ⁻¹' U i)
    (fun i ↦ (hU i).preimage continuous_subtypeVal) ?_
  rw [← preimage_iUnion, Subtype.coe_preimage_self]

/-- The union of two open subsets that are second countable in the subspace topology is second
countable. -/
theorem TauCeti.secondCountableTopology_union {X : Type*} [TopologicalSpace X] {s t : Set X}
    (hs : IsOpen s) (ht : IsOpen t) [SecondCountableTopology s] [SecondCountableTopology t] :
    SecondCountableTopology ↥(s ∪ t) := by
  have (b : Bool) : SecondCountableTopology ↥(cond b s t) := by cases b <;> assumption
  have := TauCeti.secondCountableTopology_iUnion (U := fun b : Bool ↦ cond b s t)
    fun b ↦ by cases b <;> assumption
  exact (Topology.IsEmbedding.inclusion union_eq_iUnion.subset).secondCountableTopology

/-- If a preconnected set `s` is covered by open sets `V`, each meeting only countably many
members of `V` inside `s`, then only countably many members of `V` meet `s`. -/
theorem IsPreconnected.countable_setOf_inter_nonempty_of_isOpen_cover {E ι : Type*}
    [TopologicalSpace E] {s : Set E} (hs : IsPreconnected s) {V : ι → Set E}
    (hVo : ∀ i, IsOpen (V i)) (hcover : s ⊆ ⋃ i, V i)
    (hadj : ∀ i, {j | (s ∩ (V i ∩ V j)).Nonempty}.Countable) :
    {i | (s ∩ V i).Nonempty}.Countable := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  obtain ⟨a₀, ha₀⟩ := mem_iUnion.mp (hcover hx₀)
  let reach : ℕ → Set ι := Nat.rec {a₀} fun _ t ↦ ⋃ a ∈ t, {j | (s ∩ (V a ∩ V j)).Nonempty}
  have hcount : ∀ k, (reach k).Countable := fun k ↦ by
    induction k with
    | zero => exact countable_singleton a₀
    | succ k ih => exact ih.biUnion fun a _ ↦ hadj a
  let R : Set ι := ⋃ k, reach k
  have hstep {a b : ι} (ha : a ∈ R) (hab : (s ∩ (V a ∩ V b)).Nonempty) : b ∈ R := by
    obtain ⟨k, hk⟩ := mem_iUnion.mp ha
    exact mem_iUnion.mpr ⟨k + 1, mem_biUnion hk hab⟩
  refine (countable_iUnion hcount).mono fun i ⟨x, hxs, hxi⟩ ↦ by_contra fun hiR ↦ ?_
  have hdisj : (s ∩ ((⋃ a ∈ R, V a) ∩ (⋃ a ∈ Rᶜ, V a))).Nonempty := by
    refine hs (⋃ a ∈ R, V a) (⋃ a ∈ Rᶜ, V a) (isOpen_biUnion fun a _ ↦ hVo a)
      (isOpen_biUnion fun a _ ↦ hVo a) (fun y hy ↦ ?_)
      ⟨x₀, hx₀, mem_biUnion (mem_iUnion.mpr ⟨0, rfl⟩) ha₀⟩ ⟨x, hxs, mem_biUnion hiR hxi⟩
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hcover hy)
    exact (em (a ∈ R)).imp (fun h ↦ mem_biUnion h ha) (fun h ↦ mem_biUnion h ha)
  obtain ⟨y, hys, hy₁, hy₂⟩ := hdisj
  obtain ⟨a, haR, hya⟩ := mem_iUnion₂.mp hy₁
  obtain ⟨b, hbR, hyb⟩ := mem_iUnion₂.mp hy₂
  exact hbR (hstep haR ⟨y, hys, hya, hyb⟩)

/-- Let `V` be a cover of a preconnected space by open second-countable subsets, each of which
meets only countably many members of the cover. Then the space is second countable. -/
theorem TauCeti.secondCountableTopology_of_isOpen_cover {E ι : Type*} [TopologicalSpace E]
    [PreconnectedSpace E] (V : ι → Set E) (hVo : ∀ i, IsOpen (V i)) (hcover : ⋃ i, V i = Set.univ)
    (hV : ∀ i, SecondCountableTopology (V i))
    (hadj : ∀ i, {j | (V i ∩ V j).Nonempty}.Countable) : SecondCountableTopology E := by
  have hI : {i | (V i).Nonempty}.Countable := by
    simpa only [univ_inter] using
      isPreconnected_univ.countable_setOf_inter_nonempty_of_isOpen_cover hVo hcover.superset
        (by simpa only [univ_inter] using hadj)
  have : Countable {i | (V i).Nonempty} := hI.to_subtype
  refine secondCountableTopology_of_countable_cover
    (U := fun i : {i | (V i).Nonempty} ↦ V i) (fun i ↦ hVo i) (eq_univ_of_forall fun x ↦ ?_)
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.symm ▸ mem_univ x)
  exact mem_iUnion.mpr ⟨⟨i, x, hi⟩, hi⟩

/-- Let `f : E → X` map a preconnected space `E` into `X` with Lindelöf range. Suppose `U` is a
family of open sets in `X` covering `range f`, and for each `i` the preimage `f ⁻¹' U i` is covered
by a pairwise disjoint family `S i` of open second-countable subsets of `E`. Then `E` is second
countable. -/
theorem TauCeti.secondCountableTopology_of_preimage_isOpen_cover {E X : Type*} [TopologicalSpace E]
    [PreconnectedSpace E] [TopologicalSpace X] {ι : Type*} {κ : ι → Type*} (f : E → X)
    (hf : IsLindelof (range f)) (U : ι → Set X) (hUo : ∀ i, IsOpen (U i))
    (hU : range f ⊆ ⋃ i, U i) (S : ∀ i, κ i → Set E) (hSo : ∀ i j, IsOpen (S i j))
    (hSsc : ∀ i j, SecondCountableTopology (S i j)) (hSd : ∀ i, Pairwise (Disjoint on S i))
    (hSU : ∀ i, f ⁻¹' U i ⊆ ⋃ j, S i j) : SecondCountableTopology E := by
  obtain ⟨T, hTc, hTcover⟩ := hf.elim_countable_subcover U hUo hU
  have := hTc.to_subtype
  let V : (Σ i : T, κ i.val) → Set E := fun a ↦ S a.1.val a.2
  have hVo (a) : IsOpen (V a) := hSo a.1.val a.2
  have hVsc (a) : SecondCountableTopology (V a) := hSsc a.1.val a.2
  refine TauCeti.secondCountableTopology_of_isOpen_cover V hVo ?_ hVsc fun a ↦ ?_
  · refine eq_univ_of_forall fun e ↦ ?_
    obtain ⟨i, hiT, hei⟩ := mem_iUnion₂.mp (hTcover (mem_range_self e))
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

/-! ### Cardinality and countability bounds -/

/-- A `T₀` space with a topological basis `b` has cardinality at most `2 ^ #b`. -/
theorem TopologicalSpace.IsTopologicalBasis.mk_le_two_power {X : Type u} [TopologicalSpace X]
    [T0Space X] {b : Set (Set X)} (hb : IsTopologicalBasis b) : #X ≤ 2 ^ #b := by
  have hinj : Injective fun x : X ↦ {s : b | x ∈ (s : Set X)} := fun x y hxy ↦
    hb.eq_iff.2 fun s hs ↦ by simpa using congrArg (⟨s, hs⟩ ∈ ·) hxy
  exact (mk_le_of_injective hinj).trans_eq mk_set

/-- **A second-countable `T₀` space has at most continuum many points.** In particular a Polish
space has at most `𝔠` points. -/
theorem TauCeti.mk_le_continuum_of_secondCountableTopology (X : Type u) [TopologicalSpace X]
    [SecondCountableTopology X] [T0Space X] : #X ≤ 𝔠 :=
  calc #X ≤ 2 ^ #(countableBasis X) := (isBasis_countableBasis X).mk_le_two_power
    _ ≤ 2 ^ ℵ₀ := power_le_power_left two_ne_zero mk_le_aleph0
    _ = 𝔠 := two_power_aleph0

/-- A pairwise disjoint family of nonempty open sets has lifted index cardinality at most that of
any dense-range map into the ambient space. -/
theorem Pairwise.lift_mk_le_of_isOpen_disjoint_of_denseRange
    {X : Type*} [TopologicalSpace X] {ι : Type u} {α : Type v}
    {U : ι → Set X} (hd : Pairwise (Disjoint on U)) (hUo : ∀ i, IsOpen (U i))
    (hne : ∀ i, (U i).Nonempty) {ψ : α → X} (hψ : DenseRange ψ) :
    Cardinal.lift.{v} #ι ≤ Cardinal.lift.{u} #α := by
  choose q hq using fun i ↦ hψ.exists_mem_open (hUo i) (hne i)
  refine Cardinal.lift_mk_le'.2 ⟨⟨q, fun i₁ i₂ heq ↦ by_contra fun hne' ↦ ?_⟩⟩
  exact (hd hne').notMem_of_mem_left (hq i₁) (heq ▸ hq i₂)

/-- For an antisymmetric relation `r` on a second-countable space, there are only countably many
points `x` such that `r y x` holds for all sufficiently close `y ≠ x`. -/
theorem TauCeti.countable_setOf_eventually_nhdsNE_of_antisymm {α : Type*} [TopologicalSpace α]
    [SecondCountableTopology α] (r : α → α → Prop) [Std.Antisymm r] :
    {x | ∀ᶠ y in 𝓝[≠] x, r y x}.Countable := by
  let points (U : countableBasis α) : Set α :=
    {x ∈ (U : Set α) | ∀ y ∈ (U : Set α), y ≠ x → r y x}
  have hpoints (U : countableBasis α) : (points U).Subsingleton := fun x hx y hy ↦
    by_contra fun hxy ↦
      hxy (Std.Antisymm.antisymm _ _ (hy.2 x hx.1 hxy) (hx.2 y hy.1 (Ne.symm hxy)))
  refine (countable_iUnion fun U ↦ (hpoints U).countable).mono fun x hx ↦ ?_
  obtain ⟨U, hU, hxU, hsub⟩ := (isBasis_countableBasis α).mem_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp hx)
  exact mem_iUnion.mpr ⟨⟨U, hU⟩, hxU, fun y hy hne ↦ hsub hy hne⟩

/-- Let `V` be an open cover, indexed by a well-founded trichotomous order, of a subset `t` of
`X` that is second countable in the subspace topology. Choosing for each point of `t` the least
index of a cover member containing it takes only countably many values. -/
theorem WellFounded.countable_range_min_of_isOpen_cover {X ι : Type*} [TopologicalSpace X]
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
