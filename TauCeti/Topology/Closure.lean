/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Inseparable
public import Mathlib.Topology.NhdsWithin
public import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.DiscreteSubset
import TauCeti.Data.Set.Lattice

/-!
# Closures and neighbourhoods

The Seifert--van Kampen theorem takes as input two sets whose interiors cover the space. A common
choice is the complement of a set `s` together with a set `t` surrounding it. Their interiors
cover the space exactly when `closure s ⊆ interior t`. For a closed point `p`, any neighbourhood of
`p` qualifies. Likewise, an open set `U` and the complement of a closed set `K ⊆ U` have interiors
covering the space; this is the cover used by excision onto a neighbourhood.

A point `y₀` adherent to a set `B` but not in it is approached by `B` in every neighbourhood, so no
neighbourhood of `y₀` lies in a set disjoint from `B` together with `y₀` itself. In particular, a
point adherent to two disjoint sets but in neither has no neighbourhood that misses one of them
away from the point.

A set containing a punctured neighbourhood of a non-isolated point `x` has `x` in its closure.
A neighbourhood of `y` relative to a set `R` has interior points arbitrarily close to `y` when `R`
has: `y` lies in the closure of its interior once `y` lies in the closure of the interior of `R`.

Let a finite family of sets cover an open set `U`, each set of the family lying inside or outside
`s`, such that a member meeting the closure of another lies in that closure. Then every point of
`closure s ∩ U` lies in a member contained in the closure of a member contained in `s`. This is how
the closure of a set is described through a stratification adapted to it. In such a family with
open union, the members having a given point `x` in their closure still have open union, namely
the union of all members minus the closures of the others; so a stratification near `x` can be
shrunk to the strata adherent to `x`.

Membership in a closed set passes to limits, so pointwise limits of maps into a closed set map
into it.

In a T1 space, when the closure of a set `P` adds only finitely many points, near any point the
closure adds only that point. In particular, when `P = R '' S` records the points of a set `S`,
read back by a map `π`, and the added points are not read back into `S`, the points of the closure
read back into `S` are records, form an open set, and surround every point of the closure.

## Main declarations

* `Disjoint.compl_eq_closure_union_of_compl_eq_union`: if the complement of `c` is the union of `a`
  and `b`, and `b` does not meet the closure of `a`, then `bᶜ = closure a ∪ c`.
* `TauCeti.interior_compl_union_interior_eq_univ_iff`: the interiors of `sᶜ` and `t` cover the
  space if and only if `closure s ⊆ interior t`.
* `TauCeti.interior_compl_singleton_union_interior_eq_univ`: the interiors of the complement of a
  closed point and of a neighbourhood of that point cover the space.
* `TauCeti.interior_union_interior_compl_eq_univ`: the interiors of an open set `U` and of the
  complement of a closed set `K ⊆ U` cover the space.
* `TauCeti.not_subset_union_singleton_of_mem_closure`: an open neighbourhood of a point of
  `closure B \ B` is not contained in `A ∪ {y₀}` for any `A` disjoint from `B`.
* `TauCeti.exists_mem_subset_closure_of_mem_closure_inter`: in a finite cover of an open set `U`
  by sets inside or outside `s` satisfying the frontier condition, a point of `closure s ∩ U` lies
  in a member contained in the closure of a member contained in `s`.
* `TauCeti.isOpen_sUnion_sep_mem_closure`: in a finite family with open union satisfying the
  frontier condition, the members having a given point in their closure have open union.
* `TauCeti.mem_closure_of_mem_nhdsNE`: a set containing a punctured neighbourhood of a
  non-isolated point has that point in its closure.
* `TauCeti.mem_closure_interior_of_mem_nhdsWithin`: a neighbourhood of `y` relative to `R` has
  `y` in the closure of its interior when `R` has.
* `TauCeti.mapsTo_of_tendsto_of_isClosed`: pointwise limits of maps into a closed set map into
  it.
* `TauCeti.subset_closure_range_domRestrict_preimage`: the values of a family that lie in an open
  set contained in the closure of its range are dense in that set.
* `TauCeti.mem_closure_iff_mem_closure_image_of_isInducing_domRestrict`: closure membership along
  a continuous map `f` that is inducing on a subset `s` containing the set, assuming `f '' s` is
  closed and `s` is saturated under `f` (`f ⁻¹' (f '' s) ⊆ s`).
* `TauCeti.closure_eq_of_isInducing_domRestrict`: transferring a closure computation along an
  injective continuous map `f` that is inducing on a subset `s` containing the set, assuming
  `f '' s` is closed.
* `TauCeti.subset_closure_range_subtypeVal_inter`: the points of `L` lying in an open set
  contained in the closure of `L` are dense in that set.
* `TauCeti.subset_closure_range_subtypeVal_inter_of_subset`: if the points of `L` lying in `s`
  are dense in `s`, those lying in an open subset of `s` are dense in it.
* `TauCeti.nhdsWithin_closure_le_nhdsWithin_insert`: if the closure of `P` adds finitely many
  points, then near any point `w` it contains only `w` and points of `P`.
* `TauCeti.isOpen_setOf_mem_and_eventually_mem_of_closure_image_subset`: in the closure of the
  records `R '' S` of the points of `S`, adding only finitely many points not read back into `S`,
  the points read back into `S` are records, form an open set, and surround every point.
* `IsOpen.closure_sdiff_of_isClosed`: the closure of an open set with a closed subset removed.
* `TauCeti.interior_biUnion_of_isClosed_of_pairwiseDisjoint`: the interior of a finite union of
  pairwise-disjoint closed sets is the union of their interiors.
* `IsOpen.closure_sdiff_biUnion`: the closure of an open set with finitely many pairwise-disjoint
  closed subsets removed.
* `Dense.mem_of_nonempty_interior_closure_singleton`: a dense set stable under generization
  contains every point whose closure has nonempty interior.
* `Dense.frequently_mem_nhdsWithin`: a dense set occurs frequently in `𝓝[t] x` for any open set
  `t` whose filter `𝓝[t] x` is nontrivial.
* `Continuous.closure_image_of_dense`: the image of a dense set under a continuous map has the same
  closure as the whole range.
-/

public section

open Set Topology

/-- Closed sets that meet the same open sets are equal. -/
theorem IsClosed.eq_of_inter_nonempty_iff {X : Type*} [TopologicalSpace X] {s t : Set X}
    (hs : IsClosed s) (ht : IsClosed t)
    (h : ∀ U, IsOpen U → ((s ∩ U).Nonempty ↔ (t ∩ U).Nonempty)) : s = t := by
  ext x
  rw [← hs.closure_eq, ← ht.closure_eq]
  simp only [mem_closure_iff]
  exact forall_congr' fun U ↦ forall_congr' fun hU ↦ forall_congr' fun _ ↦ by
    simpa only [inter_comm U] using h U hU

/-- Let the complement of `c` be the union of two sets `a` and `b` such that `b` does not meet the
closure of `a`. Then the complement of `b` is the union of `closure a` and `c`. -/
theorem Disjoint.compl_eq_closure_union_of_compl_eq_union {X : Type*} [TopologicalSpace X]
    {a b c : Set X} (hab : Disjoint (closure a) b) (h : cᶜ = a ∪ b) : bᶜ = closure a ∪ c := by
  ext z
  have hz := Set.ext_iff.1 h z
  have hd : z ∈ closure a → z ∉ b := (disjoint_left.1 hab ·)
  have hcl : z ∈ a → z ∈ closure a := (subset_closure ·)
  grind

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

/-- The interiors of `sᶜ` and `t` cover the space if and only if `t` is a neighbourhood of every
point of the closure of `s`. -/
theorem interior_compl_union_interior_eq_univ_iff {s t : Set X} :
    interior sᶜ ∪ interior t = univ ↔ closure s ⊆ interior t := by
  rw [interior_compl, ← compl_subset_iff_union, compl_compl]

/-- The complement of a closed point `p` and a neighbourhood of `p` have interiors covering the
space. -/
theorem interior_compl_singleton_union_interior_eq_univ {p : X} (hp : IsClosed ({p} : Set X))
    {B : Set X} (hB : B ∈ 𝓝 p) : interior {p}ᶜ ∪ interior B = univ :=
  interior_compl_union_interior_eq_univ_iff.2 <| by
    rwa [hp.closure_eq, singleton_subset_iff, mem_interior_iff_mem_nhds]

/-- If the open set `U` contains the closed set `K`, the interiors of `U` and `Kᶜ` cover the
space. -/
theorem interior_union_interior_compl_eq_univ {U K : Set X} (hU : IsOpen U) (hK : IsClosed K)
    (hKU : K ⊆ U) : interior U ∪ interior Kᶜ = univ := by
  rw [union_comm, interior_compl_union_interior_eq_univ_iff, hK.closure_eq, hU.interior_eq]
  exact hKU

/-- An open set `N` around a point `y₀` of `closure B \ B` is not contained in `A ∪ {y₀}` for any
`A` disjoint from `B`: `N` meets `B` at a point other than `y₀`. -/
theorem not_subset_union_singleton_of_mem_closure {A B N : Set X} {y₀ : X} (hN : IsOpen N)
    (hy₀N : y₀ ∈ N) (hy₀ : y₀ ∈ closure B) (hAB : Disjoint A B) (hy₀B : y₀ ∉ B) :
    ¬N ⊆ A ∪ {y₀} := fun hNA ↦ by
  obtain ⟨y, hyN, hyB⟩ := mem_closure_iff.1 hy₀ N hN hy₀N
  rcases hNA hyN with hyA | rfl
  · exact disjoint_left.1 hAB hyA hyB
  · exact hy₀B hyB

/-- Let a finite family `𝒞` cover an open set `U`, each member lying inside or outside `s`, such
that a member meeting the closure of another member lies in that closure. Then every point of
`closure s ∩ U` lies in a member contained in the closure of a member contained in `s`. -/
theorem exists_mem_subset_closure_of_mem_closure_inter {s U : Set X} {𝒞 : Set (Set X)}
    (hU : IsOpen U) (h𝒞fin : 𝒞.Finite) (h𝒞cov : U ⊆ ⋃₀ 𝒞) (hs : ∀ C ∈ 𝒞, C ⊆ s ∨ Disjoint C s)
    (h𝒞front : ∀ B ∈ 𝒞, ∀ C ∈ 𝒞, (B ∩ closure C).Nonempty → B ⊆ closure C)
    {y : X} (hy : y ∈ closure s ∩ U) :
    ∃ B ∈ 𝒞, y ∈ B ∧ ∃ C ∈ 𝒞, C ⊆ s ∧ B ⊆ closure C := by
  obtain ⟨B, hB, hyB⟩ := mem_sUnion.1 (h𝒞cov hy.2)
  -- Since `U` is open, `y` lies in the closure of `s ∩ U`, inside the union of the members in `s`.
  have hyC : y ∈ closure (⋃ C ∈ {C ∈ 𝒞 | C ⊆ s}, C) := by
    rw [← sUnion_eq_biUnion, sUnion_sep_subset_eq_inter hs]
    exact closure_mono (inter_subset_inter_right s h𝒞cov) <|
      closure_mono (inter_comm U s).subset (hU.inter_closure ⟨hy.2, hy.1⟩)
  rw [(h𝒞fin.subset (sep_subset _ _)).closure_biUnion] at hyC
  obtain ⟨C, ⟨hC, hCs⟩, hyC⟩ := mem_iUnion₂.1 hyC
  exact ⟨B, hB, hyB, C, hC, hCs, h𝒞front B hB C hC ⟨y, hyB, hyC⟩⟩

/-- Let a finite family `𝒞` have open union, such that a member meeting the closure of another
member lies in that closure. Then for every point `x`, the members having `x` in their closure have
open union. -/
theorem isOpen_sUnion_sep_mem_closure {𝒞 : Set (Set X)} (h𝒞fin : 𝒞.Finite)
    (h𝒞o : IsOpen (⋃₀ 𝒞))
    (h𝒞front : ∀ B ∈ 𝒞, ∀ C ∈ 𝒞, (B ∩ closure C).Nonempty → B ⊆ closure C) (x : X) :
    IsOpen (⋃₀ {C ∈ 𝒞 | x ∈ closure C}) := by
  -- A member meeting the closure of a member `D` with `x ∉ closure D` has `x ∉ closure` too.
  have heq : ⋃₀ {C ∈ 𝒞 | x ∈ closure C} =
      ⋃₀ 𝒞 \ ⋃ D ∈ {D ∈ 𝒞 | x ∉ closure D}, closure D := by
    ext y
    simp only [mem_sUnion, mem_sep_iff, mem_sdiff, mem_iUnion₂, not_exists]
    refine ⟨fun ⟨C, ⟨hC, hxC⟩, hyC⟩ ↦ ⟨⟨C, hC, hyC⟩, fun D ⟨hD, hxD⟩ hyD ↦ hxD ?_⟩,
      fun ⟨⟨C, hC, hyC⟩, h⟩ ↦ ⟨C, ⟨hC, by_contra fun hxC ↦ h C ⟨hC, hxC⟩ (subset_closure hyC)⟩,
        hyC⟩⟩
    exact closure_minimal (h𝒞front C hC D hD ⟨y, hyC, hyD⟩) isClosed_closure hxC
  rw [heq]
  exact h𝒞o.sdiff <| (h𝒞fin.subset (sep_subset _ _)).isClosed_biUnion fun _ _ ↦ isClosed_closure

/-- A set containing a punctured neighbourhood of a non-isolated point `x` has `x` in its
closure. -/
theorem mem_closure_of_mem_nhdsNE {s : Set X} {x : X} [(𝓝[≠] x).NeBot] (hs : s ∈ 𝓝[≠] x) :
    x ∈ closure s :=
  mem_closure_iff_nhdsWithin_neBot.2 (Filter.neBot_of_le (nhdsWithin_le_of_mem hs))

/-- A neighbourhood `s` of `y` relative to a set `R` has `y` in the closure of its interior when
`R` has: near `y`, the interior of `R` lies in the interior of `s`. -/
theorem mem_closure_interior_of_mem_nhdsWithin {R s : Set X} {y : X} (hs : s ∈ 𝓝[R] y)
    (hy : y ∈ closure (interior R)) : y ∈ closure (interior s) := by
  obtain ⟨U, hU, hyU, hUs⟩ := mem_nhdsWithin.mp hs
  refine closure_mono (fun z hz => interior_mono hUs ?_) (hU.inter_closure ⟨hyU, hy⟩)
  rwa [interior_inter, hU.interior_eq]

/-- Pointwise limits of maps into a closed set `L` map into `L`: if every `u m` maps `S` into
`L` and `u m s → v s` for every `s ∈ S`, then `v` maps `S` into `L`. -/
theorem mapsTo_of_tendsto_of_isClosed {α ι : Type*} {l : Filter ι} [l.NeBot] {L : Set X}
    (hL : IsClosed L) {S : Set α} {u : ι → α → X} {v : α → X} (hu : ∀ m, MapsTo (u m) S L)
    (hv : ∀ s ∈ S, Filter.Tendsto (fun m ↦ u m s) l (𝓝 (v s))) :
    MapsTo v S L :=
  fun s hs ↦ hL.mem_of_tendsto (hv s hs) (Filter.Eventually.of_forall fun m ↦ hu m hs)

/-- When an open set `s` lies in the closure of the values of `c`, the values of `c` lying in `s`
are dense in `s`. -/
theorem subset_closure_range_domRestrict_preimage {α : Type*} {c : α → X} {s : Set X}
    (hs : IsOpen s) (h : s ⊆ closure (range c)) :
    s ⊆ closure (range ((c ⁻¹' s).domRestrict c)) := by
  rw [range_domRestrict, image_preimage_eq_inter_range]
  exact fun x hx ↦ hs.inter_closure ⟨hx, h hx⟩

/-- If `f` is continuous, `f '' s` is closed with `f ⁻¹' (f '' s) ⊆ s`, and `s.domRestrict f` is
inducing, then closure membership for any `t ⊆ s` can be tested in the target space. -/
theorem mem_closure_iff_mem_closure_image_of_isInducing_domRestrict {Y : Type*}
    [TopologicalSpace Y] {f : X → Y} (hf : Continuous f) {s t : Set X} (hfs : IsClosed (f '' s))
    (hpre : f ⁻¹' (f '' s) ⊆ s) (hind : IsInducing (s.domRestrict f)) (ht : t ⊆ s) {x : X} :
    x ∈ closure t ↔ f x ∈ closure (f '' t) := by
  refine ⟨fun hx ↦ mem_closure_image hf.continuousAt hx, fun hx ↦ ?_⟩
  have hxs : x ∈ s := hpre <| by
    rw [mem_preimage, ← hfs.closure_eq]
    exact closure_mono (image_mono ht) hx
  have himg : s.domRestrict f '' ((↑) ⁻¹' t : Set s) = f '' t := by
    rw [Set.image_domRestrict, Set.inter_eq_left.mpr ht]
  have hx' : (⟨x, hxs⟩ : s) ∈ closure ((↑) ⁻¹' t : Set s) := by
    rw [hind.closure_eq_preimage_closure_image, mem_preimage, domRestrict_apply, himg]
    exact hx
  exact closure_mono (image_preimage_subset _ _)
    (mem_closure_image continuous_subtypeVal.continuousAt hx')

/-- If `f` is continuous and injective, `f '' s` is closed, and `s.domRestrict f` is inducing,
then any closure identity `closure (f '' t) = f '' u` with `t ⊆ s` pulls back to
`closure t = u`. -/
theorem closure_eq_of_isInducing_domRestrict {Y : Type*} [TopologicalSpace Y] {f : X → Y}
    (hf : Continuous f) (hf_inj : Function.Injective f) {s t u : Set X} (hfs : IsClosed (f '' s))
    (hind : IsInducing (s.domRestrict f)) (ht : t ⊆ s) (hfu : closure (f '' t) = f '' u) :
    closure t = u := by
  ext x
  rw [mem_closure_iff_mem_closure_image_of_isInducing_domRestrict hf hfs
      (hf_inj.preimage_image s).subset hind ht,
    hfu, hf_inj.mem_set_image]

/-- When an open set `s` lies in the closure of `L`, the points of `L` lying in `s` are dense in
`s`. -/
theorem subset_closure_range_subtypeVal_inter {L s : Set X} (hs : IsOpen s)
    (h : s ⊆ closure L) : s ⊆ closure (range (Subtype.val : ↥(L ∩ s) → X)) := by
  rw [Subtype.range_coe, inter_comm]
  exact fun x hx ↦ hs.inter_closure ⟨hx, h hx⟩

/-- When the points of `L` lying in `s` are dense in `s`, the points of `L` lying in an open subset
`t` of `s` are dense in `t`. -/
theorem subset_closure_range_subtypeVal_inter_of_subset {L s t : Set X} (ht : IsOpen t)
    (hts : t ⊆ s) (h : s ⊆ closure (range (Subtype.val : ↥(L ∩ s) → X))) :
    t ⊆ closure (range (Subtype.val : ↥(L ∩ t) → X)) :=
  subset_closure_range_subtypeVal_inter ht fun _ hx ↦
    closure_mono (range_subset_iff.2 fun d ↦ d.property.1) (h (hts hx))

/-- If the closure of `P` adds only finitely many points to `P`, then near any point `w` the
closure of `P` contains only `w` and points of `P`. -/
theorem nhdsWithin_closure_le_nhdsWithin_insert [T1Space X] {P : Set X}
    (hP : (closure P \ P).Finite) (w : X) : 𝓝[closure P] w ≤ 𝓝[insert w P] w := by
  have hfar : ((closure P \ P) \ {w})ᶜ ∈ 𝓝 w := hP.sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
  refine nhdsWithin_le_of_mem (mem_nhdsWithin_iff_exists_mem_nhds_inter.2
    ⟨_, hfar, fun x ⟨hx, hxc⟩ ↦ ?_⟩)
  by_contra hxP
  rw [mem_insert_iff, not_or] at hxP
  exact hx ⟨⟨hxc, hxP.2⟩, hxP.1⟩

/-- **The records in the closure of the records of a set.** Let `R : Y → X` record the points of a
set `S`, read back by `π : X → Y`, and let the limits of records of points of `S` be such records
or points of a finite set `B`, none of which `π` sends into `S`. In the closure of the records of
the points of `S`, the points that `π` sends into `S` form an open set, on which each point is the
record of its image under `π`; the other points are those of `B`; and near every point the other
points are sent into `S`. -/
theorem isOpen_setOf_mem_and_eventually_mem_of_closure_image_subset [T1Space X]
    {Y : Type*} {R : Y → X} {π : X → Y} {S : Set Y} {B : Set X}
    (hπR : ∀ y ∈ S, π (R y) = y) (hcl : closure (R '' S) ⊆ R '' S ∪ B)
    (hBS : ∀ w ∈ B, π w ∉ S) (hB : B.Finite) :
    IsOpen {w : closure (R '' S) | π w ∈ S} ∧
      (∀ w : closure (R '' S), π w ∈ S → (w : X) = R (π w)) ∧
      (∀ w : closure (R '' S), (w : X) ∈ B ↔ π w ∉ S) ∧
      ∀ x : closure (R '' S), ∀ᶠ w : closure (R '' S) in 𝓝[≠] x, π w ∈ S := by
  have hB' (w : closure (R '' S)) : (w : X) ∈ B ↔ π w ∉ S :=
    ⟨hBS w, fun hw ↦ (hcl w.property).resolve_left fun ⟨y, hy, hyw⟩ ↦
      hw (by rw [← hyw, hπR y hy]; exact hy)⟩
  have hfin : ((↑) ⁻¹' B : Set (closure (R '' S))).Finite :=
    hB.preimage Subtype.val_injective.injOn
  refine ⟨?_, fun w hw ↦ ?_, hB', fun x ↦ ?_⟩
  · have : {w : closure (R '' S) | π w ∈ S} = ((↑) ⁻¹' B)ᶜ := by
      ext w
      exact ((not_congr (hB' w)).trans not_not).symm
    rw [this]
    exact hfin.isClosed.isOpen_compl
  · rcases hcl w.property with ⟨y, hy, hyw⟩ | hw'
    · rw [← hyw, hπR y hy]
    · exact absurd hw ((hB' w).1 hw')
  · -- The points of `B` are finitely many, so they avoid a punctured neighbourhood of `x`.
    filter_upwards [mem_codiscrete_iff_forall_mem_nhdsNE.1 hfin.compl_mem_codiscrete x] with w hw
    by_contra hwS
    exact hw ((hB' w).2 hwS)

section FiniteHoles

variable {ι : Type*}

/-- Removing a closed subset `K ⊆ U` from an open set `U` gives a set whose closure is
`closure U \ interior K`. -/
theorem _root_.IsOpen.closure_sdiff_of_isClosed {U K : Set X} (hU : IsOpen U) (hK : IsClosed K)
    (hKU : K ⊆ U) : closure (U \ K) = closure U \ interior K := by
  have hcodisj : Codisjoint (interior U) (interior Kᶜ) :=
    codisjoint_iff.mpr (interior_union_interior_compl_eq_univ hU hK hKU)
  rw [sdiff_eq, closure_inter_of_codisjoint_interior hcodisj, closure_compl, sdiff_eq]

/-- The interior of a finite union of pairwise-disjoint closed sets is the union of their
interiors. -/
theorem interior_biUnion_of_isClosed_of_pairwiseDisjoint {s : Finset ι} {K : ι → Set X}
    (hK : ∀ i ∈ s, IsClosed (K i)) (hdisj : (s : Set ι).PairwiseDisjoint K) :
    interior (⋃ i ∈ s, K i) = ⋃ i ∈ s, interior (K i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have hKi : IsClosed (K i) := hK i (Finset.mem_insert_self i t)
    have ht' : ∀ j ∈ t, IsClosed (K j) := fun j hj ↦ hK j (Finset.mem_insert_of_mem hj)
    have hKt : IsClosed (⋃ j ∈ t, K j) := t.finite_toSet.isClosed_biUnion ht'
    have hdisj_it : Disjoint (closure (K i)) (closure (⋃ j ∈ t, K j)) := by
      rw [hKi.closure_eq, hKt.closure_eq]
      exact Set.disjoint_iUnion₂_right.mpr fun j hj ↦ hdisj (Finset.mem_insert_self i t)
        (Finset.mem_insert_of_mem hj) (fun h ↦ hi (h ▸ hj))
    rw [Finset.set_biUnion_insert, interior_union_of_disjoint_closure hdisj_it,
      ih ht' (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert i t))),
      Finset.set_biUnion_insert]

/-- Removing finitely many pairwise-disjoint closed subsets `K i ⊆ U` (`i ∈ s`) from an open set
`U` gives a set whose closure is `closure U \ ⋃ i ∈ s, interior (K i)`. -/
theorem _root_.IsOpen.closure_sdiff_biUnion {U : Set X} (hU : IsOpen U) (s : Finset ι)
    {K : ι → Set X} (hK : ∀ i ∈ s, IsClosed (K i)) (hsub : ∀ i ∈ s, K i ⊆ U)
    (hdisj : (s : Set ι).PairwiseDisjoint K) :
    closure (U \ ⋃ i ∈ s, K i) = closure U \ ⋃ i ∈ s, interior (K i) := by
  have hK_star : IsClosed (⋃ i ∈ s, K i) := s.finite_toSet.isClosed_biUnion hK
  rw [hU.closure_sdiff_of_isClosed hK_star (iUnion₂_subset hsub),
    interior_biUnion_of_isClosed_of_pairwiseDisjoint hK hdisj]

end FiniteHoles

end TauCeti

/-- A dense set stable under generization contains every point whose closure has nonempty
interior. -/
theorem Dense.mem_of_nonempty_interior_closure_singleton
    {X : Type*} [TopologicalSpace X] {s : Set X} (hd : Dense s)
    (hs : StableUnderGeneralization s) {x : X} (hx : (interior (closure {x})).Nonempty) :
    x ∈ s := by
  obtain ⟨y, hys, hy⟩ := hd.exists_mem_open isOpen_interior hx
  exact hs (specializes_iff_mem_closure.mpr (interior_subset hy)) hys

/-- A dense set `D` occurs frequently in `𝓝[t] x` whenever `t` is open and `𝓝[t] x` is
nontrivial. -/
theorem Dense.frequently_mem_nhdsWithin {X : Type*} [TopologicalSpace X] {D t : Set X}
    (hD : Dense D) (ht : IsOpen t) {x : X} [h : (𝓝[t] x).NeBot] :
    ∃ᶠ y in 𝓝[t] x, y ∈ D := by
  rw [Filter.frequently_mem_iff_neBot, ← nhdsWithin_inter', ← mem_closure_iff_nhdsWithin_neBot]
  exact closure_minimal (hD.open_subset_closure_inter ht) isClosed_closure
    (mem_closure_iff_nhdsWithin_neBot.mpr h)

/-- The image of a dense set under a continuous map is dense in the closure of the whole range;
compare `Continuous.range_subset_closure_image_dense`. -/
theorem Continuous.closure_image_of_dense {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {s : Set X} (hf : Continuous f) (hs : Dense s) :
    closure (f '' s) = closure (range f) := by
  rw [← closure_image_closure hf, hs.closure_eq, image_univ]
