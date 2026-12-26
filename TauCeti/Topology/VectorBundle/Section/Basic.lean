/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.PartitionOfUnity
public import Mathlib.Topology.VectorBundle.Basic

import TauCeti.Topology.VectorBundle.RestrictScalars
import TauCeti.Topology.VectorBundle.Smul
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Continuous sections of vector bundles and partitions of unity

This file develops the arithmetic of continuous sections of a topological vector bundle and uses
it to glue local sections along a partition of unity.

A section `s : Π x, E x` is continuous when `x ↦ TotalSpace.mk' F x (s x)` is continuous.
Over the base set of a trivialization `e`, this is equivalent to continuity of the coordinate
function `x ↦ (e ⟨x, s x⟩).2` (`Bundle.Trivialization.continuousAt_section_iff` and
`Bundle.Trivialization.continuousOn_section_iff`), with no atlas or linearity assumption on `e`.
A continuous family of maps of the fibres over a subset of the base sends the vectors with a
constant coordinate in `e` to a continuous section over the base set
(`Bundle.Trivialization.continuous_mk_apply_symm`).
Sums, finite sums, scalar multiples by continuous functions and locally finite sums of continuous
sections are continuous (`ContinuousAt.add_section`, `ContinuousAt.smul_section`,
`ContinuousAt.sum_section`, `Continuous.finsum_section_of_locallyFinite`; for global scalar
multiples use `Continuous.smul_totalSpace`), and a function with
closed support inside an open set multiplies a section continuous on that set into a globally
continuous section (`ContinuousOn.smul_section_of_tsupport`). For global continuity of
fibrewise sums and differences along a varying base map from another space, use
`Continuous.add_totalSpace`, `Continuous.sub_totalSpace` and `Continuous.sum_totalSpace`.
The continuous sections form `TauCeti.VectorBundle.continuousSectionsSubmodule`.

A section continuous at a point and nonzero there stays nonzero nearby
(`ContinuousAt.eventually_section_ne_zero`), and two sections continuous at a point agree there once
they agree at points arbitrarily close to it (`ContinuousAt.section_eq_of_frequently_eq`).

A linear trivialization reconstructs a section from arbitrary model coordinates by
`Bundle.Trivialization.sectionFromCoordinates`, with the two coordinate inverse laws on its base
set. This construction is purely topological and requires no manifold structure.

The main result, `TauCeti.exists_continuous_section_forall_mem_convex_of_local`, is the bundle form
of `exists_continuous_forall_mem_convex_of_local`: over a normal paracompact base, if convex
fibrewise conditions can be met by sections that are continuous near each point, then they are met
by a single global continuous section. This is how continuous fibre metrics, and other
fibrewise-convex structures on bundles over paracompact bases, are constructed.
Its affine counterpart `TauCeti.exists_continuous_section_map_eq_of_local` solves a fibrewise
linear equation `A x (s x) = c x` globally once it is solvable locally; it applies to bundles over
any normed `ℝ`-algebra, in particular to complex bundles. Local solutions can be built from
single vectors with `FiberBundle.continuousOn_extend`: Mathlib's extension `FiberBundle.extend` of
a vector of a fibre is a section continuous near its base point.

The statements and proofs are the continuous counterparts of Mathlib's smooth section API
`ContMDiffWithinAt.add_section`, `ContMDiffOn.smul_section_of_tsupport` and
`exists_contMDiffSection_forall_mem_convex_of_local`.
-/

public section

open Bundle Filter Function Set
open scoped Topology

namespace Bundle.Trivialization

variable {B F : Type*} [TopologicalSpace B] [TopologicalSpace F] {E : B → Type*}
  [TopologicalSpace (TotalSpace F E)] (e : Trivialization F (π F E)) {s : ∀ x, E x}

/-- Within the base set of a trivialization `e`, a section is continuous at a point within a set
exactly when its coordinate function read in `e` is. -/
theorem continuousWithinAt_section_iff {a : Set B} {x₀ : B} (hx₀ : x₀ ∈ e.baseSet) :
    ContinuousWithinAt (fun x ↦ TotalSpace.mk' F x (s x)) a x₀ ↔
      ContinuousWithinAt (fun x ↦ (e ⟨x, s x⟩).2) a x₀ := by
  rw [ContinuousWithinAt, e.tendsto_nhds_iff (e.mem_source.mpr hx₀)]
  exact and_iff_right (tendsto_nhdsWithin_of_tendsto_nhds continuousAt_id)

/-- Within the base set of a trivialization `e`, a section is continuous at a point exactly when
its coordinate function read in `e` is. -/
theorem continuousAt_section_iff {x₀ : B} (hx₀ : x₀ ∈ e.baseSet) :
    ContinuousAt (fun x ↦ TotalSpace.mk' F x (s x)) x₀ ↔
      ContinuousAt (fun x ↦ (e ⟨x, s x⟩).2) x₀ := by
  simp_rw [← continuousWithinAt_univ]
  exact e.continuousWithinAt_section_iff hx₀

/-- On a subset of the base set of a trivialization `e`, a section is continuous exactly when its
coordinate function read in `e` is. -/
theorem continuousOn_section_iff {a : Set B} (ha : a ⊆ e.baseSet) :
    ContinuousOn (fun x ↦ TotalSpace.mk' F x (s x)) a ↔
      ContinuousOn (fun x ↦ (e ⟨x, s x⟩).2) a :=
  forall₂_congr fun _ hx ↦ e.continuousWithinAt_section_iff (ha hx)

/-- Let `P` be a family of maps `E x → E' x` over a subset `S` of the base that is continuous on the
part of the total space over `S`. Over the points of `S` in the base set of a trivialization `e`
of `E`, the image under `P` of the vector with constant coordinate `v` in `e` is continuous. -/
theorem continuous_mk_apply_symm [∀ b, Zero (E b)] {F' : Type*} {E' : B → Type*}
    [TopologicalSpace (TotalSpace F' E')] {S : Set B} {P : ∀ x : S, E x → E' x}
    (hP : Continuous fun v : {v : TotalSpace F E // v.proj ∈ S} ↦
      (⟨v.val.proj, P ⟨v.val.proj, v.property⟩ v.val.snd⟩ : TotalSpace F' E')) (v : F) :
    Continuous fun x : (Subtype.val ⁻¹' e.baseSet : Set S) ↦
      (⟨(x : S), P x (e.symm (x : S) v)⟩ : TotalSpace F' E') := by
  have h : Continuous fun x : (Subtype.val ⁻¹' e.baseSet : Set S) ↦
      (⟨(x : S), e.symm (x : S) v⟩ : TotalSpace F E) :=
    e.continuousOn_symm.comp_continuous
      ((continuous_subtypeVal.comp continuous_subtypeVal).prodMk continuous_const)
      fun x ↦ ⟨x.property, trivial⟩
  exact hP.comp (h.subtype_mk fun x ↦ (x : S).property)

end Bundle.Trivialization

section MovingBase

variable {𝕜 B F : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : B → Type*}
  [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle 𝕜 F E]

variable {Y : Type*} [TopologicalSpace Y] {b : Y → B} {s t : ∀ y, E (b y)}
  {u : Set Y} {y₀ : Y}

variable (𝕜) in
include 𝕜 in
/-- The fibrewise sum of maps into a vector bundle over a common, possibly varying, base map,
both continuous at a point within a set, is continuous there. -/
theorem ContinuousWithinAt.add_totalSpace
    (hs : ContinuousWithinAt (fun y ↦ TotalSpace.mk' F (b y) (s y)) u y₀)
    (ht : ContinuousWithinAt (fun y ↦ TotalSpace.mk' F (b y) (t y)) u y₀) :
    ContinuousWithinAt (fun y ↦ TotalSpace.mk' F (b y) (s y + t y)) u y₀ := by
  rw [FiberBundle.continuousWithinAt_totalSpace] at hs ht ⊢
  obtain ⟨h, h₀⟩ :=
    (trivializationAt F E (b y₀)).toPretrivialization.snd_apply_mk_op_eventuallyEq_and_eq 𝕜
      (s := s) (t := t) (fun _ g ↦ g.map_add) hs.1 (mem_baseSet_trivializationAt F E (b y₀))
  exact ⟨hs.1, (hs.2.add ht.2).congr_of_eventuallyEq h h₀⟩

variable (𝕜) in
include 𝕜 in
/-- The fibrewise sum of maps into a vector bundle over a common, possibly varying, base map,
both continuous at a point, is continuous there. -/
theorem ContinuousAt.add_totalSpace
    (hs : ContinuousAt (fun y ↦ TotalSpace.mk' F (b y) (s y)) y₀)
    (ht : ContinuousAt (fun y ↦ TotalSpace.mk' F (b y) (t y)) y₀) :
    ContinuousAt (fun y ↦ TotalSpace.mk' F (b y) (s y + t y)) y₀ := by
  rw [← continuousWithinAt_univ] at hs ht ⊢
  exact hs.add_totalSpace 𝕜 ht

variable (𝕜) in
include 𝕜 in
/-- The fibrewise sum of continuous maps into a vector bundle over a common, possibly
varying, base map is continuous. -/
theorem Continuous.add_totalSpace
    (hs : Continuous (fun y ↦ TotalSpace.mk' F (b y) (s y)))
    (ht : Continuous (fun y ↦ TotalSpace.mk' F (b y) (t y))) :
    Continuous (fun y ↦ TotalSpace.mk' F (b y) (s y + t y)) :=
  continuous_iff_continuousAt.2 fun _ ↦ hs.continuousAt.add_totalSpace 𝕜 ht.continuousAt

variable (𝕜) in
include 𝕜 in
/-- The fibrewise sum of a finite family of maps into a vector bundle over a common, possibly
varying base map is continuous. -/
theorem Continuous.sum_totalSpace {ι : Type*} (S : Finset ι) (s : ι → ∀ y, E (b y))
    (hb : Continuous b)
    (hs : ∀ i ∈ S, Continuous (fun y ↦ TotalSpace.mk' F (b y) (s i y))) :
    Continuous (fun y ↦ TotalSpace.mk' F (b y) (∑ i ∈ S, s i y)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      have hzero : Continuous fun y ↦ TotalSpace.mk' F (b y) (0 : E (b y)) :=
        (Trivialization.continuous_zeroSection 𝕜 (F := F) (E := E)).comp hb
      simpa only [Finset.sum_empty] using hzero
  | insert i S hi ih =>
      have hterm : Continuous fun y ↦ TotalSpace.mk' F (b y) (s i y) :=
        hs i (Finset.mem_insert_self i S)
      have hrest : Continuous fun y ↦ TotalSpace.mk' F (b y) (∑ j ∈ S, s j y) :=
        ih (fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
      refine (hterm.add_totalSpace 𝕜 hrest).congr fun y ↦ ?_
      rw [Finset.sum_insert hi]

end MovingBase

section MovingBaseSub

variable {𝕜 B F : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : B → Type*}
  [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle 𝕜 F E]

variable {Y : Type*} [TopologicalSpace Y] {b : Y → B} {s t : ∀ y, E (b y)}
  {u : Set Y} {y₀ : Y}

variable (𝕜) in
include 𝕜 in
/-- The fibrewise difference of maps into a vector bundle over a common, possibly varying, base
map, both continuous at a point within a set, is continuous there. -/
theorem ContinuousWithinAt.sub_totalSpace
    (hs : ContinuousWithinAt (fun y ↦ TotalSpace.mk' F (b y) (s y)) u y₀)
    (ht : ContinuousWithinAt (fun y ↦ TotalSpace.mk' F (b y) (t y)) u y₀) :
    ContinuousWithinAt (fun y ↦ TotalSpace.mk' F (b y) (s y - t y)) u y₀ := by
  rw [FiberBundle.continuousWithinAt_totalSpace] at hs ht ⊢
  obtain ⟨h, h₀⟩ :=
    (trivializationAt F E (b y₀)).toPretrivialization.snd_apply_mk_op_eventuallyEq_and_eq 𝕜
      (s := s) (t := t) (fun _ g ↦ g.map_sub) hs.1 (mem_baseSet_trivializationAt F E (b y₀))
  exact ⟨hs.1, (hs.2.sub ht.2).congr_of_eventuallyEq h h₀⟩

variable (𝕜) in
include 𝕜 in
/-- The fibrewise difference of continuous maps into a vector bundle over a common, possibly
varying, base map is continuous. -/
theorem Continuous.sub_totalSpace
    (hs : Continuous (fun y ↦ TotalSpace.mk' F (b y) (s y)))
    (ht : Continuous (fun y ↦ TotalSpace.mk' F (b y) (t y))) :
    Continuous (fun y ↦ TotalSpace.mk' F (b y) (s y - t y)) :=
  continuous_iff_continuousAt.2 fun _ ↦ (continuousWithinAt_univ _ _).1 <|
    hs.continuousWithinAt.sub_totalSpace 𝕜 ht.continuousWithinAt

end MovingBaseSub

/-- Two sections of a fibre bundle with Hausdorff model fibre, both continuous at a point, agree
there as soon as they agree at points arbitrarily close to it. No separation of the base or of the
total space is needed. -/
theorem ContinuousAt.section_eq_of_frequently_eq {B F : Type*} [TopologicalSpace B]
    [TopologicalSpace F] [T2Space F] {E : B → Type*} [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] {s t : ∀ x, E x} {x₀ : B}
    (hs : ContinuousAt (fun x ↦ TotalSpace.mk' F x (s x)) x₀)
    (ht : ContinuousAt (fun x ↦ TotalSpace.mk' F x (t x)) x₀)
    (hst : ∃ᶠ x in 𝓝 x₀, s x = t x) : s x₀ = t x₀ := by
  let e := trivializationAt F E x₀
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have h : (e ⟨x₀, s x₀⟩).2 = (e ⟨x₀, t x₀⟩).2 :=
    tendsto_nhds_unique_of_frequently_eq ((e.continuousAt_section_iff hx₀).1 hs)
      ((e.continuousAt_section_iff hx₀).1 ht) (hst.mono fun x hx ↦ by rw [hx])
  exact TotalSpace.mk_injective x₀ (e.injOn (e.mem_source.2 hx₀) (e.mem_source.2 hx₀)
    (Prod.ext ((e.coe_fst' (x := ⟨x₀, s x₀⟩) hx₀).trans
      (e.coe_fst' (x := ⟨x₀, t x₀⟩) hx₀).symm) h))

section Operations

variable {𝕜 B F : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : B → Type*}
  [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  {f : B → 𝕜} {s t : ∀ x, E x} {u : Set B} {x₀ : B}

variable (𝕜) in
include 𝕜 in
/-- The sum of two sections continuous at a point within a set is continuous there. -/
theorem ContinuousWithinAt.add_section
    (hs : ContinuousWithinAt (fun x ↦ TotalSpace.mk' F x (s x)) u x₀)
    (ht : ContinuousWithinAt (fun x ↦ TotalSpace.mk' F x (t x)) u x₀) :
    ContinuousWithinAt (fun x ↦ TotalSpace.mk' F x (s x + t x)) u x₀ :=
  hs.add_totalSpace (b := id) 𝕜 ht

variable (𝕜) in
include 𝕜 in
/-- The sum of two sections continuous at a point is continuous there. -/
theorem ContinuousAt.add_section (hs : ContinuousAt (fun x ↦ TotalSpace.mk' F x (s x)) x₀)
    (ht : ContinuousAt (fun x ↦ TotalSpace.mk' F x (t x)) x₀) :
    ContinuousAt (fun x ↦ TotalSpace.mk' F x (s x + t x)) x₀ :=
  hs.add_totalSpace (b := id) 𝕜 ht

variable (𝕜) in
include 𝕜 in
/-- The sum of two sections continuous on a set is continuous on it. -/
theorem ContinuousOn.add_section (hs : ContinuousOn (fun x ↦ TotalSpace.mk' F x (s x)) u)
    (ht : ContinuousOn (fun x ↦ TotalSpace.mk' F x (t x)) u) :
    ContinuousOn (fun x ↦ TotalSpace.mk' F x (s x + t x)) u :=
  fun x hx ↦ (hs x hx).add_section 𝕜 (ht x hx)

variable (𝕜) in
include 𝕜 in
/-- The sum of two continuous sections is continuous. -/
theorem Continuous.add_section (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x))
    (ht : Continuous fun x ↦ TotalSpace.mk' F x (t x)) :
    Continuous fun x ↦ TotalSpace.mk' F x (s x + t x) :=
  hs.add_totalSpace (b := id) 𝕜 ht

variable (𝕜) in
include 𝕜 in
/-- A section that is continuous at a point and nonzero there is nonzero near that point. -/
theorem ContinuousAt.eventually_section_ne_zero
    (hs : ContinuousAt (fun x ↦ TotalSpace.mk' F x (s x)) x₀) (hs₀ : s x₀ ≠ 0) :
    ∀ᶠ x in 𝓝 x₀, s x ≠ 0 := by
  let e := trivializationAt F E x₀
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  filter_upwards [e.open_baseSet.mem_nhds hx₀, ((e.continuousAt_section_iff hx₀).1 hs).eventually_ne
    ((e.snd_apply_ne_zero_iff 𝕜 (v := ⟨x₀, s x₀⟩) hx₀).2 hs₀)] with x hx hsx
  exact (e.snd_apply_ne_zero_iff 𝕜 (v := ⟨x, s x⟩) hx).1 hsx

/-- The product of a scalar function and a section, both continuous at a point within a set, is
continuous there. -/
theorem ContinuousWithinAt.smul_section (hf : ContinuousWithinAt f u x₀)
    (hs : ContinuousWithinAt (fun x ↦ TotalSpace.mk' F x (s x)) u x₀) :
    ContinuousWithinAt (fun x ↦ TotalSpace.mk' F x (f x • s x)) u x₀ :=
  (TauCeti.VectorBundle.continuous_smul 𝕜 F E).continuousAt.comp_continuousWithinAt (hf.prodMk hs)

/-- The product of a scalar function and a section, both continuous at a point, is continuous
there. -/
theorem ContinuousAt.smul_section (hf : ContinuousAt f x₀)
    (hs : ContinuousAt (fun x ↦ TotalSpace.mk' F x (s x)) x₀) :
    ContinuousAt (fun x ↦ TotalSpace.mk' F x (f x • s x)) x₀ := by
  rw [← continuousWithinAt_univ] at hf hs ⊢
  exact hf.smul_section hs

/-- The product of a scalar function and a section, both continuous on a set, is continuous on
it. -/
theorem ContinuousOn.smul_section (hf : ContinuousOn f u)
    (hs : ContinuousOn (fun x ↦ TotalSpace.mk' F x (s x)) u) :
    ContinuousOn (fun x ↦ TotalSpace.mk' F x (f x • s x)) u :=
  fun x hx ↦ (hf x hx).smul_section (hs x hx)

/-- The product `f • s` of a continuous scalar function `f` and a section `s` is continuous as soon
as `s` is continuous on an open set containing the closed support of `f`. This is the vector
bundle analogue of `continuous_of_tsupport`. -/
theorem ContinuousOn.smul_section_of_tsupport (hf : Continuous f) (hu : IsOpen u)
    (hfu : tsupport f ⊆ u) (hs : ContinuousOn (fun x ↦ TotalSpace.mk' F x (s x)) u) :
    Continuous fun x ↦ TotalSpace.mk' F x (f x • s x) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  by_cases hx : x ∈ tsupport f
  · exact hf.continuousAt.smul_section (hs.continuousAt (hu.mem_nhds (hfu hx)))
  · -- Away from the closed support of `f`, the section `f • s` is the zero section.
    refine (Trivialization.continuousAt_zeroSection 𝕜 (F := F) (E := E) x).congr ?_
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
    simp [zeroSection, image_eq_zero_of_notMem_tsupport hy]

variable {ι : Type*} {t : ι → ∀ x, E x}

variable (𝕜) in
include 𝕜 in
/-- A finite sum of sections continuous at a point is continuous there. -/
theorem ContinuousAt.sum_section {I : Finset ι}
    (ht : ∀ i ∈ I, ContinuousAt (fun x ↦ TotalSpace.mk' F x (t i x)) x₀) :
    ContinuousAt (fun x ↦ TotalSpace.mk' F x (∑ i ∈ I, t i x)) x₀ := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    -- The zero section is `fun x ↦ TotalSpace.mk' F x 0` by definition.
    exact Trivialization.continuousAt_zeroSection 𝕜 x₀
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (ht i (Finset.mem_insert_self i I)).add_section 𝕜
      (ih fun j hj ↦ ht j (Finset.mem_insert_of_mem hj))

variable (𝕜) in
include 𝕜 in
/-- The sum of a locally finite family of continuous sections is continuous. -/
theorem Continuous.finsum_section_of_locallyFinite
    (hlf : LocallyFinite fun i ↦ {x | t i x ≠ 0})
    (ht : ∀ i, Continuous fun x ↦ TotalSpace.mk' F x (t i x)) :
    Continuous fun x ↦ TotalSpace.mk' F x (∑ᶠ i, t i x) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  -- Near `x`, only the finitely many sections whose support meets a neighbourhood contribute.
  obtain ⟨U, hU, hfin⟩ := hlf x
  refine (ContinuousAt.sum_section 𝕜 (I := hfin.toFinset) fun i _ ↦ (ht i).continuousAt).congr ?_
  filter_upwards [hU] with y hy
  rw [finsum_eq_sum_of_support_subset _ fun i hi ↦ hfin.mem_toFinset.mpr ⟨y, hi, hy⟩]

omit [VectorBundle 𝕜 F E] in
/-- The section with constant coordinates `v` in a linear trivialization `e` is continuous on the
base set of `e`. -/
theorem Bundle.Trivialization.continuousOn_mk_symmL (e : Trivialization F (π F E))
    [e.IsLinear 𝕜] (v : F) :
    ContinuousOn (fun x ↦ TotalSpace.mk' F x (e.symmL 𝕜 x v)) e.baseSet :=
  (e.continuousOn_symm_prodMk_left (v := v)).congr fun x hx ↦ by
    rw [e.symmL_apply hx]
    exact e.mk_symm hx v

namespace TauCeti.VectorBundle

variable (𝕜 F E)

/-- The submodule of sections whose maps into the total space are continuous. -/
def continuousSectionsSubmodule : Submodule 𝕜 (∀ b, E b) where
  carrier := {s | Continuous fun b ↦ TotalSpace.mk' F b (s b)}
  zero_mem' := Bundle.Trivialization.continuous_zeroSection 𝕜
  add_mem' hs ht := Continuous.add_section 𝕜 hs ht
  smul_mem' c {_} hs :=
    (continuous_smul 𝕜 F E).comp ((continuous_const (y := c)).prodMk hs)

/-- Membership in the submodule means continuity of the section as a map into the total space. -/
@[simp]
theorem mem_continuousSectionsSubmodule (s : ∀ b, E b) :
    s ∈ continuousSectionsSubmodule 𝕜 F E ↔
      Continuous fun b ↦ TotalSpace.mk' F b (s b) := by
  rfl

end TauCeti.VectorBundle

variable (𝕜) in
include 𝕜 in
/-- The negative of a continuous section is continuous. -/
theorem Continuous.neg_section (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x)) :
    Continuous fun x ↦ TotalSpace.mk' F x (-s x) :=
  (TauCeti.VectorBundle.continuousSectionsSubmodule 𝕜 F E).neg_mem hs

end Operations

namespace FiberBundle

variable {B : Type*} (F : Type*) [TopologicalSpace B] [TopologicalSpace F] {E : B → Type*}
  [∀ x, Zero (E x)] [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E]

/-- The extension `FiberBundle.extend F v₀` of a vector `v₀ ∈ E x₀`, which has constant coordinates
in the trivialization at `x₀`, is a section continuous on the base set of that trivialization, an
open neighbourhood of `x₀` (`FiberBundle.mem_baseSet_trivializationAt'`). -/
theorem continuousOn_extend {x₀ : B} (v₀ : E x₀) :
    ContinuousOn (fun x ↦ TotalSpace.mk' F x (extend F v₀ x)) (trivializationAt F E x₀).baseSet :=
  (trivializationAt F E x₀).continuousOn_symm_prodMk_left.congr fun x hx ↦ by
    rw [extend]
    exact (trivializationAt F E x₀).mk_symm hx _

end FiberBundle

namespace TauCeti

section ConvexGluing

variable {B F : Type*} [TopologicalSpace B] [NormalSpace B] [ParacompactSpace B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type*}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- Let `E` be a real vector bundle over a normal paracompact space and `t x ⊆ E x` a family of
convex sets. If near each point some section, continuous there, lies in `t`, then a single
continuous global section lies in `t` everywhere. This is the vector bundle version of
`exists_continuous_forall_mem_convex_of_local`. -/
theorem exists_continuous_section_forall_mem_convex_of_local (t : ∀ x, Set (E x))
    (ht : ∀ x, Convex ℝ (t x))
    (H : ∀ x₀ : B, ∃ U ∈ 𝓝 x₀, ∃ s : ∀ x, E x,
      ContinuousOn (fun x ↦ TotalSpace.mk' F x (s x)) U ∧ ∀ y ∈ U, s y ∈ t y) :
    ∃ s : ∀ x, E x, Continuous (fun x ↦ TotalSpace.mk' F x (s x)) ∧ ∀ x, s x ∈ t x := by
  choose U hU s hsc hst using H
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ (fun x ↦ interior (U x))
    (fun x ↦ isOpen_interior) fun x _ ↦ mem_iUnion.2 ⟨x, mem_interior_iff_mem_nhds.2 (hU x)⟩
  refine ⟨fun x ↦ ∑ᶠ i, ρ i x • s i x, ?_, fun x ↦ ?_⟩
  · refine Continuous.finsum_section_of_locallyFinite ℝ
      (ρ.locallyFinite.subset fun i x (hx : ρ i x • s i x ≠ 0) ↦ left_ne_zero_of_smul hx) fun i ↦ ?_
    exact ContinuousOn.smul_section_of_tsupport (ρ i).continuous isOpen_interior (hρ i)
      ((hsc i).mono interior_subset)
  · refine (ht x).finsum_mem (fun i ↦ ρ.nonneg i x) (ρ.sum_eq_one (mem_univ x)) fun i hi ↦ ?_
    exact hst i x (interior_subset (hρ i (subset_closure hi)))

end ConvexGluing

section AffineGluing

variable {𝕜 B F : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [TopologicalSpace B] [NormalSpace B] [ParacompactSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : B → Type*}
  [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  {G : B → Type*} [∀ x, AddCommMonoid (G x)] [∀ x, Module 𝕜 (G x)]

/-- Let `A x : E x → G x` be a family of linear maps out of the fibres of a vector bundle over a
normal paracompact space, and `c x ∈ G x`. If near each point the equation `A x (s x) = c x` has
a solution `s` which is a section continuous there, then it has a global continuous solution.
The scalar field `𝕜` may be any normed `ℝ`-algebra, for instance `ℝ` or `ℂ`. -/
theorem exists_continuous_section_map_eq_of_local (A : ∀ x, E x →ₗ[𝕜] G x) (c : ∀ x, G x)
    (H : ∀ x₀ : B, ∃ U ∈ 𝓝 x₀, ∃ s : ∀ x, E x,
      ContinuousOn (fun x ↦ TotalSpace.mk' F x (s x)) U ∧ ∀ y ∈ U, A y (s y) = c y) :
    ∃ s : ∀ x, E x, Continuous (fun x ↦ TotalSpace.mk' F x (s x)) ∧ ∀ x, A x (s x) = c x := by
  -- Restrict the scalars of `F`, `E` and `G` to `ℝ` and glue along the convex sets of solutions.
  -- The `ℝ`-actions are defined through `algebraMap ℝ 𝕜`, so the scalar towers hold by `rfl`.
  let : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ 𝕜 F
  have : IsScalarTower ℝ 𝕜 F := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let (x : B) : Module ℝ (E x) := Module.compHom (E x) (algebraMap ℝ 𝕜)
  have (x : B) : IsScalarTower ℝ 𝕜 (E x) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let (x : B) : Module ℝ (G x) := Module.compHom (G x) (algebraMap ℝ 𝕜)
  have (x : B) : IsScalarTower ℝ 𝕜 (G x) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : VectorBundle ℝ F E := VectorBundle.restrictScalars ℝ 𝕜 F E
  simpa only [mem_preimage, mem_singleton_iff] using
    exists_continuous_section_forall_mem_convex_of_local (fun x ↦ A x ⁻¹' {c x})
      (fun x ↦ (convex_singleton (c x)).linear_preimage ((A x).restrictScalars ℝ))
      (by simpa only [mem_preimage, mem_singleton_iff] using H)

end AffineGluing

end TauCeti

namespace Bundle.Trivialization

variable {𝕜 M F : Type*} [NontriviallyNormedField 𝕜]
  [TopologicalSpace M] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V]
  (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)) [e.IsLinear 𝕜]

/-- Reconstruct a section from its model coordinates in a chosen frame. -/
noncomputable def sectionFromCoordinates (A : M → F) (x : M) : V x := e.symmL 𝕜 x (A x)

/-- Evaluate the reconstructed section through the native inverse frame map. -/
@[simp]
theorem sectionFromCoordinates_apply (A : M → F) (x : M) :
    sectionFromCoordinates (𝕜 := 𝕜) e A x = e.symmL 𝕜 x (A x) := by rfl

/-- Reading the reconstructed section in the same frame recovers the model field. -/
theorem continuousLinearMapAt_sectionFromCoordinates (A : M → F) {x : M}
    (hx : x ∈ e.baseSet) :
    e.continuousLinearMapAt 𝕜 x (sectionFromCoordinates (𝕜 := 𝕜) e A x) = A x := by
  rw [sectionFromCoordinates_apply, e.continuousLinearMapAt_symmL hx]

/-- Reconstructing the coordinates of a section recovers it on the frame domain. -/
theorem sectionFromCoordinates_continuousLinearMapAt (s : ∀ x, V x) {x : M}
    (hx : x ∈ e.baseSet) :
    sectionFromCoordinates (𝕜 := 𝕜) e (fun y ↦ e.continuousLinearMapAt 𝕜 y (s y)) x = s x := by
  rw [sectionFromCoordinates_apply, e.symmL_continuousLinearMapAt hx]


end Bundle.Trivialization
