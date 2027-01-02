/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Perfect
public import Mathlib.Topology.Constructions
public import Mathlib.Order.Filter.EventuallyConst
import TauCeti.Topology.DiscreteSubset

/-!
# Perfect sets and spaces: embeddings, homeomorphisms, products, and discrete subsets

An embedding carries a set onto a preperfect set if and only if the set is preperfect
(`Topology.IsEmbedding.preperfect_image`), and its range is preperfect if and only if its domain
is a perfect space (`Topology.IsEmbedding.preperfect_range`). A closed embedding likewise
preserves and reflects perfect sets (`Topology.IsClosedEmbedding.perfect_image`) and perfect spaces
as ranges (`Topology.IsClosedEmbedding.perfect_range`). In particular, homeomorphisms preserve
preperfect sets, perfect sets, and perfect spaces (`Homeomorph.preperfect_image`,
`Homeomorph.perfect_image`, `Homeomorph.perfectSpace_iff`, `Homeomorph.perfectSpace`).

In any topological space, removing a subset `S` whose trace `U ∩ S` is discrete from a preperfect
set `U` leaves `U \ S` dense in `U` (`Preperfect.subset_closure_sdiff_of_isDiscrete`, specialized to
open sets in perfect spaces by `IsOpen.subset_closure_sdiff_of_isDiscrete`), so continuous maps into
a Hausdorff space are determined on `U` by their values on `U \ S`
(`Preperfect.eqOn_of_continuousOn_of_eqOn_sdiff_of_isDiscrete`,
`IsOpen.eqOn_of_continuousOn_of_eqOn_sdiff_of_isDiscrete`).

A nonempty preperfect set is nontrivial (`Preperfect.nontrivial`), and in particular a nonempty
space without isolated points is nontrivial (`PerfectSpace.nontrivial`). In a `T₁` space without
isolated points every neighbourhood of a point is infinite, so the injective families indexed by a
finite type are dense (`TauCeti.dense_setOf_injective`). For an arbitrary index type and without
separation axioms, the families with two given entries distinct are dense
(`TauCeti.dense_setOf_apply_ne`). A product `∀ i, π i` of topological
spaces is perfect if and only if either infinitely many factors are nontrivial or some
factor is itself a perfect space (`TauCeti.perfectSpace_pi_iff`), with no separation axiom needed.
In particular, a product of infinitely many nontrivial spaces is perfect
(`TauCeti.perfectSpace_pi`), covering Cantor space `ℕ → Bool` and Baire space `ℕ → ℕ`. A binary
product `X × Y` is perfect if and only if one of its factors is (`TauCeti.perfectSpace_prod_iff`,
with the instances `TauCeti.perfectSpace_prod_left` and `TauCeti.perfectSpace_prod_right`).

A map is not constant near a point `x` that is isolated in its fibre but not in the space
(`TauCeti.not_eventuallyConst_nhds_of_eventually_ne`), for instance if the fibre of `x` is finite
and the space is `T₁` (`TauCeti.not_eventuallyConst_nhds_of_finite_preimage_singleton`).

## Main results

* `Topology.IsEmbedding.preperfect_image`, `Topology.IsEmbedding.preperfect_range`,
  `Topology.IsClosedEmbedding.perfect_image`, `Topology.IsClosedEmbedding.perfect_range`:
  preservation and reflection of preperfect sets, perfect sets, and perfect spaces along embeddings
  and closed embeddings.
* `Homeomorph.preperfect_image`, `Homeomorph.perfect_image`, `Homeomorph.perfectSpace_iff`,
  `Homeomorph.perfectSpace`: preservation of preperfect sets, perfect sets, and perfect spaces
  under homeomorphisms.
* `Preperfect.subset_closure_sdiff_of_isDiscrete`,
  `IsOpen.subset_closure_sdiff_of_isDiscrete`,
  `Preperfect.eqOn_of_continuousOn_of_eqOn_sdiff_of_isDiscrete`,
  `IsOpen.eqOn_of_continuousOn_of_eqOn_sdiff_of_isDiscrete`: density and continuous-extension
  uniqueness across discrete subsets of preperfect sets and open sets in perfect spaces.
* `Preperfect.nontrivial`, `PerfectSpace.nontrivial`: nonempty preperfect sets and nonempty perfect
  spaces have at least two distinct points.
* `TauCeti.dense_setOf_injective`: in a `T₁` perfect space, injective families over a finite
  type are dense.
* `TauCeti.dense_setOf_apply_ne`: in a perfect space, the families with two given entries distinct
  are dense.
* `TauCeti.perfectSpace_pi_iff`, `TauCeti.perfectSpace_pi`: exact characterization of perfect
  product spaces, and the instance for infinite products of nontrivial spaces.
* `TauCeti.perfectSpace_prod_iff`, `TauCeti.perfectSpace_prod_left`,
  `TauCeti.perfectSpace_prod_right`: the same for binary products.

## References

* The argument for Cantor space follows `accPt_univ_natBool` in
  `cameronfreer/infinitary-logic` at commit `518a366cba97b1ae8c4dc64a297a396939bc3e0b`,
  `InfinitaryLogic/Descriptive/PerfectAntichain.lean`; here it is stated as an exact
  characterization of arbitrary products of topological spaces.
-/

public section

open Filter Set Topology

section Embeddings

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- An embedding carries a set onto a preperfect set if and only if the set is preperfect. -/
theorem Topology.IsEmbedding.preperfect_image {f : X → Y} (hf : IsEmbedding f) {C : Set X} :
    Preperfect (f '' C) ↔ Preperfect C := by
  simp only [Preperfect, forall_mem_image, accPt_principal_iff_clusterPt, ← hf.mapClusterPt_iff,
    MapClusterPt, map_principal, image_sdiff hf.injective, image_singleton]

/-- The range of an embedding is preperfect if and only if the domain is a perfect space. -/
theorem Topology.IsEmbedding.preperfect_range {f : X → Y} (hf : IsEmbedding f) :
    Preperfect (range f) ↔ PerfectSpace X := by
  rw [← image_univ, hf.preperfect_image, perfectSpace_def]

/-- A closed embedding carries a set onto a perfect set if and only if the set is perfect. -/
theorem Topology.IsClosedEmbedding.perfect_image {f : X → Y} (hf : IsClosedEmbedding f)
    {C : Set X} : Perfect (f '' C) ↔ Perfect C := by
  simp only [perfect_def, hf.isClosed_iff_image_isClosed, hf.isEmbedding.preperfect_image]

/-- The range of a closed embedding is perfect if and only if the domain is a perfect space. -/
theorem Topology.IsClosedEmbedding.perfect_range {f : X → Y} (hf : IsClosedEmbedding f) :
    Perfect (range f) ↔ PerfectSpace X := by
  rw [← image_univ, hf.perfect_image, perfect_def, perfectSpace_def, and_iff_right isClosed_univ]

namespace Homeomorph

/-- The image of a set under a homeomorphism is preperfect exactly when the set is preperfect. -/
@[simp]
theorem preperfect_image (h : X ≃ₜ Y) {C : Set X} : Preperfect (h '' C) ↔ Preperfect C :=
  h.isEmbedding.preperfect_image

/-- The image of a set under a homeomorphism is perfect exactly when the set is perfect. -/
@[simp]
theorem perfect_image (h : X ≃ₜ Y) {C : Set X} : Perfect (h '' C) ↔ Perfect C :=
  h.isClosedEmbedding.perfect_image

/-- Two homeomorphic spaces are perfect together. -/
theorem perfectSpace_iff (h : X ≃ₜ Y) : PerfectSpace X ↔ PerfectSpace Y := by
  rw [← h.isEmbedding.preperfect_range, h.range_coe, perfectSpace_def]

/-- A homeomorphic image of a perfect space is a perfect space. -/
protected theorem perfectSpace [PerfectSpace X] (h : X ≃ₜ Y) : PerfectSpace Y :=
  h.perfectSpace_iff.1 ‹_›

end Homeomorph

end Embeddings

section DiscreteSubset

variable {X : Type*} [TopologicalSpace X]

/-- Every preperfect set `U` is contained in the closure of `U \ S` whenever `U ∩ S` is discrete. -/
theorem Preperfect.subset_closure_sdiff_of_isDiscrete {U S : Set X} (hU : Preperfect U)
    (hS : IsDiscrete (U ∩ S)) : U ⊆ closure (U \ S) := fun x hx ↦ by
  by_cases hxS : x ∈ S
  · rw [mem_closure_iff_nhdsWithin_neBot]
    exact (accPt_principal_iff_nhdsWithin.1 (hU x hx)).mono
      (le_inf nhdsWithin_le_nhds (le_principal_iff.2 (hS.sdiff_mem_nhdsWithin hx hxS)))
  · exact subset_closure ⟨hx, hxS⟩

/-- In a perfect space, every open set `U` is contained in the closure of `U \ S` whenever `U ∩ S`
is discrete. -/
theorem IsOpen.subset_closure_sdiff_of_isDiscrete [PerfectSpace X] {U S : Set X}
    (hU : IsOpen U) (hS : IsDiscrete (U ∩ S)) : U ⊆ closure (U \ S) :=
  hU.preperfect.subset_closure_sdiff_of_isDiscrete hS

/-- **Uniqueness of continuous extensions across a discrete set.** If `U` is preperfect and `U ∩ S`
is discrete, any two maps into a `T₂` space that are continuous on `U` and agree on `U \ S` agree on
all of `U`. -/
theorem Preperfect.eqOn_of_continuousOn_of_eqOn_sdiff_of_isDiscrete {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] {g₁ g₂ : X → Y} {U S : Set X} (hU : Preperfect U)
    (hS : IsDiscrete (U ∩ S)) (hg₁ : ContinuousOn g₁ U) (hg₂ : ContinuousOn g₂ U)
    (heq : EqOn g₁ g₂ (U \ S)) : EqOn g₁ g₂ U :=
  heq.of_subset_closure hg₁ hg₂ sdiff_subset (hU.subset_closure_sdiff_of_isDiscrete hS)

/-- **Uniqueness of continuous extensions across a discrete set in a perfect space.** If `U` is open
in a perfect space and `U ∩ S` is discrete, any two maps into a `T₂` space that are continuous on
`U` and agree on `U \ S` agree on all of `U`. -/
theorem IsOpen.eqOn_of_continuousOn_of_eqOn_sdiff_of_isDiscrete [PerfectSpace X] {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] {g₁ g₂ : X → Y} {U S : Set X} (hU : IsOpen U)
    (hS : IsDiscrete (U ∩ S)) (hg₁ : ContinuousOn g₁ U) (hg₂ : ContinuousOn g₂ U)
    (heq : EqOn g₁ g₂ (U \ S)) : EqOn g₁ g₂ U :=
  hU.preperfect.eqOn_of_continuousOn_of_eqOn_sdiff_of_isDiscrete hS hg₁ hg₂ heq

end DiscreteSubset

/-- A nonempty preperfect set is nontrivial: every point is an accumulation point, so the set
contains a second point. -/
theorem Preperfect.nontrivial {X : Type*} [TopologicalSpace X] {U : Set X}
    (hU : Preperfect U) (hne : U.Nonempty) : U.Nontrivial := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hyU, hyx⟩ := preperfect_iff_nhds.1 hU x hx univ univ_mem
  exact ⟨x, hx, y, hyU.2, hyx.symm⟩

/-- A nonempty space without isolated points is nontrivial: the punctured neighbourhoods of any
point contain a second point. -/
theorem PerfectSpace.nontrivial (X : Type*) [TopologicalSpace X] [PerfectSpace X] [Nonempty X] :
    Nontrivial X :=
  nontrivial_univ_iff.1 (PerfectSpace.univ_preperfect.nontrivial univ_nonempty)

namespace TauCeti

/-- **Injective families are dense.** In a `T₁` space without isolated points, the injective
families indexed by a finite type are dense in the space of all families: near any family, its
entries can be moved apart, since every neighbourhood of a point is infinite. -/
theorem dense_setOf_injective {X : Type*} [TopologicalSpace X] [T1Space X] [PerfectSpace X]
    {L : Type*} [Finite L] : Dense {z : L → X | Function.Injective z} := by
  classical
  cases nonempty_fintype L
  refine dense_iff_inter_open.2 fun U hU ⟨z, hz⟩ ↦ ?_
  obtain ⟨V, hV, hVU⟩ := isOpen_pi_iff'.1 hU z hz
  -- Choose the entries one label at a time, each in its open set and off the previous ones.
  have key (s : Finset L) : ∃ w : L → X, (∀ l, w l ∈ V l) ∧ InjOn w s := by
    induction s using Finset.induction_on with
    | empty => exact ⟨z, fun l ↦ (hV l).2, by simp⟩
    | insert a s ha ih =>
      obtain ⟨w, hwV, hw⟩ := ih
      obtain ⟨y, hyV, hy⟩ := ((infinite_of_mem_nhds (z a) ((hV a).1.mem_nhds (hV a).2)).sdiff
        (s.finite_toSet.image w)).nonempty
      have heq : EqOn (Function.update w a y) w s := fun l hl ↦
        Function.update_of_ne (ne_of_mem_of_not_mem hl ha) _ _
      refine ⟨Function.update w a y, fun l ↦ ?_, ?_⟩
      · rcases eq_or_ne l a with rfl | hl
        · simpa using hyV
        · simpa [hl] using hwV l
      · rw [Finset.coe_insert, injOn_insert (by simpa using ha), heq.image_eq,
          Function.update_self]
        exact ⟨hw.congr heq.symm, hy⟩
  obtain ⟨w, hwV, hw⟩ := key Finset.univ
  exact ⟨w, hVU fun l _ ↦ hwV l, fun l l' h ↦ hw (by simp) (by simp) h⟩

/-- In a product, the points with two given coordinates distinct are dense when the factor has no
isolated points. -/
theorem dense_setOf_apply_ne {ι X : Type*} [TopologicalSpace X] [PerfectSpace X]
    {i j : ι} (hij : i ≠ j) : Dense {x : ι → X | x i ≠ x j} := by
  classical
  intro x
  -- Move the coordinate `i` of `x` towards its old value, through values other than `x j`.
  have hx := mem_closure_image (continuous_const.update i continuous_id).continuousAt
    (dense_compl_singleton (x j) (x i)) (f := Function.update x i)
  rw [Function.update_eq_self] at hx
  refine closure_mono ?_ hx
  rintro _ ⟨y, hy, rfl⟩
  simpa [hij.symm] using hy

/-- **Characterization of perfect product spaces.** A product `∀ i, π i` of topological spaces is
perfect if and only if either infinitely many factors are nontrivial or some factor is itself a
perfect space (which includes the case where some factor is empty). No separation assumption is
needed on the factors. -/
theorem perfectSpace_pi_iff {ι : Type*} {π : ι → Type*} [∀ i, TopologicalSpace (π i)] :
    PerfectSpace (∀ i, π i) ↔ {i | Nontrivial (π i)}.Infinite ∨ ∃ i, PerfectSpace (π i) := by
  classical
  constructor
  · intro h
    by_contra! h'
    obtain ⟨hfin, hnot⟩ := h'
    have hiso : ∀ i, ∃ a : π i, IsOpen ({a} : Set (π i)) := fun i ↦ by
      have hi := hnot i
      rw [perfectSpace_iff_forall_not_isolated] at hi
      push Not at hi
      obtain ⟨a, ha⟩ := hi
      exact ⟨a, (isOpen_singleton_iff_punctured_nhds a).2 ha⟩
    choose x hx using hiso
    have hopen : IsOpen ({x} : Set (∀ i, π i)) := by
      have heq : ({x} : Set (∀ i, π i)) = Set.pi {i | Nontrivial (π i)} fun i ↦ {x i} := by
        ext y
        refine ⟨fun hy i _ ↦ by rw [mem_singleton_iff.1 hy]; rfl, fun hy ↦ funext fun i ↦ ?_⟩
        by_cases hi : Nontrivial (π i)
        · exact hy i hi
        · exact (not_nontrivial_iff_subsingleton.1 hi).elim _ _
      rw [heq]
      exact isOpen_set_pi hfin fun i _ ↦ hx i
    exact (PerfectSpace.not_isolated x).ne ((isOpen_singleton_iff_punctured_nhds x).1 hopen)
  · intro h
    refine ⟨preperfect_iff_nhds.2 fun x _ U hU ↦ ?_⟩
    rw [nhds_pi, Filter.mem_pi] at hU
    obtain ⟨I, hI, V, hV, hVU⟩ := hU
    have hstep : ∃ n, ∃ z : π n, (n ∈ I → z ∈ V n) ∧ z ≠ x n := by
      rcases h with hinf | ⟨n, hn⟩
      · obtain ⟨n, hn, hnI⟩ := hinf.exists_notMem_finite hI
        have : Nontrivial (π n) := hn
        obtain ⟨z, hz⟩ := exists_ne (x n)
        exact ⟨n, z, fun h ↦ absurd h hnI, hz⟩
      · obtain ⟨z, hzV, hzx⟩ :=
          preperfect_iff_nhds.1 hn.univ_preperfect (x n) trivial (V n) (hV n)
        exact ⟨n, z, fun _ ↦ hzV.1, hzx⟩
    obtain ⟨n, z, hzI, hzx⟩ := hstep
    refine ⟨Function.update x n z, ⟨hVU fun i hi ↦ ?_, trivial⟩,
      fun h ↦ hzx (by simpa using congrFun h n)⟩
    by_cases hin : i = n
    · subst hin
      simpa using hzI hi
    · rw [Function.update_of_ne hin]
      exact mem_of_mem_nhds (hV i)

/-- **A product of infinitely many nontrivial spaces is perfect**, with no separation assumption on
the factors. In particular Cantor space `ℕ → Bool` and Baire space `ℕ → ℕ` are perfect. -/
instance perfectSpace_pi {ι : Type*} {π : ι → Type*} [∀ i, TopologicalSpace (π i)]
    [Infinite ι] [∀ i, Nontrivial (π i)] : PerfectSpace (∀ i, π i) :=
  perfectSpace_pi_iff.2 (Or.inl (infinite_univ.mono fun _ _ ↦ inferInstance))

section Prod

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **A product with a perfect first factor is perfect**: a point `(x, y)` is approximated by the
points `(x', y)` with `x' ≠ x`. No assumption is made on the second factor. -/
instance perfectSpace_prod_left [PerfectSpace X] : PerfectSpace (X × Y) := by
  refine ⟨preperfect_iff_nhds.2 fun p _ U hU ↦ ?_⟩
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hU
  obtain ⟨x, hxA, hx⟩ := preperfect_iff_nhds.1 PerfectSpace.univ_preperfect p.1 trivial A hA
  exact ⟨(x, p.2), ⟨hAB ⟨hxA.1, mem_of_mem_nhds hB⟩, trivial⟩, fun h ↦ hx (congrArg Prod.fst h)⟩

/-- **A product with a perfect second factor is perfect.** No assumption is made on the first
factor. -/
instance perfectSpace_prod_right [PerfectSpace Y] : PerfectSpace (X × Y) :=
  (Homeomorph.prodComm Y X).perfectSpace

/-- **Characterization of perfect binary products.** A product `X × Y` is perfect if and only if
one of the factors is (which includes the case where some factor is empty): a pair of isolated
points is an isolated point of the product. No separation assumption is needed. -/
theorem perfectSpace_prod_iff : PerfectSpace (X × Y) ↔ PerfectSpace X ∨ PerfectSpace Y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun _ ↦ inferInstance) fun _ ↦ inferInstance⟩
  by_contra! hXY
  obtain ⟨hX, hY⟩ := hXY
  simp only [perfectSpace_iff_forall_not_isolated, not_forall, not_neBot,
    ← isOpen_singleton_iff_punctured_nhds] at hX hY
  obtain ⟨x, hx⟩ := hX
  obtain ⟨y, hy⟩ := hY
  have hopen : IsOpen ({(x, y)} : Set (X × Y)) := singleton_prod_singleton (a := x) (b := y) ▸
    hx.prod hy
  exact (PerfectSpace.not_isolated (x, y)).ne ((isOpen_singleton_iff_punctured_nhds _).1 hopen)

end Prod

section EventuallyConst

variable {X Y : Type*} [TopologicalSpace X] {f : X → Y} {x : X} [(𝓝[≠] x).NeBot]

/-- A map is not constant near a point which is isolated in its fibre, but is not an isolated point
of the space. -/
theorem not_eventuallyConst_nhds_of_eventually_ne (h : ∀ᶠ y in 𝓝[≠] x, f y ≠ f x) :
    ¬ EventuallyConst f (𝓝 x) := fun hc ↦ by
  have : Nonempty Y := ⟨f x⟩
  obtain ⟨c, hc⟩ := eventuallyConst_iff_exists_eventuallyEq.1 hc
  obtain ⟨y, hy, hne⟩ := ((hc.filter_mono nhdsWithin_le_nhds).and h).exists
  exact hne (hy.trans hc.eq_of_nhds.symm)

/-- In a `T₁` space, a map with a finite fibre through a point which is not isolated is not constant
near that point. -/
theorem not_eventuallyConst_nhds_of_finite_preimage_singleton [T1Space X]
    (h : (f ⁻¹' {f x}).Finite) : ¬ EventuallyConst f (𝓝 x) := by
  refine not_eventuallyConst_nhds_of_eventually_ne ?_
  filter_upwards [nhdsNE_le_cofinite x h.compl_mem_cofinite] with y hy using hy

end EventuallyConst

end TauCeti
