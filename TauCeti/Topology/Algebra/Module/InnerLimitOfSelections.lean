/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Basic
public import TauCeti.Topology.Sets.OuterInnerLimit

/-!
# Limits of selections from a family of submodules

A selection belongs to the given submodule eventually along a filter. Its limit belongs
to every closed submodule that contains the given submodules frequently.
The set of these limits is a submodule contained in the Painlevé–Kuratowski inner limit.
For a sequence in a first countable space the two sets coincide. For a principal filter
at one index, the selection must equal its value there in a Hausdorff space. The inner
limit at that index also contains the closure of the submodule.
-/

public section

open Filter Set
open scoped Topology

variable {R E α : Type*} [Semiring R] [TopologicalSpace E] [AddCommMonoid E] [ContinuousAdd E]
  [Module R E] [ContinuousConstSMul R E] {V W : α → Submodule R E} {l : Filter α}

/-- The inner limit obtained from convergent selections of a family of submodules. -/
noncomputable def Filter.innerLimitOfSelections (l : Filter α) (V : α → Submodule R E) :
    Submodule R E where
  carrier := {x | ∃ f : α → E, (∀ᶠ t in l, f t ∈ V t) ∧ Tendsto f l (𝓝 x)}
  zero_mem' := ⟨fun _ ↦ 0, Eventually.of_forall fun t ↦ (V t).zero_mem, tendsto_const_nhds⟩
  add_mem' := by
    rintro x y ⟨f, hf, hx⟩ ⟨g, hg, hy⟩
    exact ⟨fun t ↦ f t + g t, (hf.and hg).mono fun t h ↦ (V t).add_mem h.1 h.2, hx.add hy⟩
  smul_mem' := by
    rintro r x ⟨f, hf, hx⟩
    exact ⟨fun t ↦ r • f t, hf.mono fun t h ↦ (V t).smul_mem r h, hx.const_smul r⟩

theorem Filter.mem_innerLimitOfSelections_iff {x : E} :
    x ∈ innerLimitOfSelections l V ↔
      ∃ f : α → E, (∀ᶠ t in l, f t ∈ V t) ∧ Tendsto f l (𝓝 x) :=
  Iff.rfl

/-- Every convergent selection gives a point of the inner limit. -/
theorem Filter.innerLimitOfSelections_subset_innerLimit (l : Filter α) (V : α → Submodule R E) :
    (innerLimitOfSelections l V : Set E) ⊆ TauCeti.innerLimit l (fun t ↦ (V t : Set E)) := by
  rintro x ⟨f, hf, hx⟩
  exact TauCeti.mem_innerLimit_of_tendsto hf hx

/-- In a first countable space every point of the inner limit of a sequence of
submodules is the limit of a selection. -/
theorem Filter.coe_innerLimitOfSelections_atTop [FirstCountableTopology E]
    (V : ℕ → Submodule R E) :
    (innerLimitOfSelections atTop V : Set E) =
      TauCeti.innerLimit atTop (fun n ↦ (V n : Set E)) := by
  ext x
  exact mem_innerLimitOfSelections_iff.trans TauCeti.mem_innerLimit_iff_exists_seq.symm

theorem Filter.Eventually.innerLimitOfSelections_mono (h : ∀ᶠ t in l, W t ≤ V t) :
    innerLimitOfSelections l W ≤ innerLimitOfSelections l V := by
  rintro x ⟨f, hf, hx⟩
  exact ⟨f, (hf.and h).mono fun _ ht ↦ ht.2 ht.1, hx⟩

theorem IsClosed.innerLimitOfSelections_le {A : Submodule R E} (ha : IsClosed (A : Set E))
    (h : ∃ᶠ t in l, V t ≤ A) : innerLimitOfSelections l V ≤ A := by
  rintro x ⟨f, hf, hx⟩
  exact ha.mem_of_frequently_of_tendsto ((h.and_eventually hf).mono fun _ ht ↦ ht.1 ht.2) hx

/-- Intersecting each submodule with the kernel of a continuous linear map
strictly decreases the inner limit if the map detects a limit vector. -/
theorem Filter.innerLimitOfSelections_inf_ker_lt [l.NeBot] {F : Type*} [AddCommMonoid F]
    [Module R F] [TopologicalSpace F] [T1Space F] {f : E →ₗ[R] F} {x : E}
    (hf : Continuous f) (hx : x ∈ innerLimitOfSelections l V) (hne : f x ≠ 0) :
    innerLimitOfSelections l (fun t ↦ V t ⊓ LinearMap.ker f) < innerLimitOfSelections l V := by
  refine lt_of_le_not_ge
    (Filter.Eventually.innerLimitOfSelections_mono (.of_forall fun _ ↦ inf_le_left)) ?_
  intro hle
  have hc : IsClosed (LinearMap.ker f : Set E) := isClosed_singleton.preimage hf
  have hk : innerLimitOfSelections l (fun t ↦ V t ⊓ LinearMap.ker f) ≤ LinearMap.ker f :=
    hc.innerLimitOfSelections_le (Eventually.of_forall fun _ ↦ inf_le_right).frequently
  exact hne (LinearMap.mem_ker.mp (hk (hle hx)))
