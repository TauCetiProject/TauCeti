/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Order.Lattice
import Mathlib.Data.Fintype.Order

/-!
# Continuity of indexed suprema and infima

In a conditionally complete lattice with continuous binary suprema, the pointwise supremum
`x ↦ ⨆ i, f i x` of a finite family of continuous functions is continuous, and dually for
infima. An empty family has the constant supremum `sSup ∅`. These are the indexed-supremum
forms of Mathlib's `Continuous.finset_sup'_apply` and `Continuous.finset_inf'_apply`, convenient
when the supremum is written with `⨆` over a finite type, such as a `Finset` coerced to a type.

For arbitrary index types, a family that is pointwise bounded above and eventually dominated
outside a nonempty finite index set reduces to that finite supremum
(`TauCeti.ciSup_eq_ciSup_of_notMem_le`) and therefore has a continuous pointwise supremum
(`TauCeti.continuous_ciSup_of_eventually_le`).

In a conditionally complete linear order, near a point at which a finite family is continuous,
only the indices attaining the supremum at that point can attain it
(`TauCeti.eventually_forall_eq_ciSup_imp_eq_ciSup`); this localizes the supremum to the active
indices, as in the computation of generalized derivatives of a pointwise maximum.

If the suprema of finite families `f k`, indexed by possibly varying finite types, tend to `a`
along a filter, then for every `y > a` eventually all members of the family lie below `y`
(`TauCeti.eventually_forall_lt_of_tendsto_ciSup`), as for the eigenvalues of a sequence of
matrices of growing size whose largest eigenvalue converges.

Conversely, the suprema of families `f k`, finite or not, tend to `a` if for every `y > a`
eventually all members are below `y`, and for every `y < a` eventually some member exceeds `y`
(`TauCeti.tendsto_ciSup_of_eventually_forall_lt_of_eventually_exists_lt`).
-/

public section

open Function Set Filter Topology

namespace TauCeti

variable {X L ι : Type*} [TopologicalSpace X] [ConditionallyCompleteLattice L]

/-- The pointwise supremum of a finite family of continuous functions is continuous. -/
theorem continuous_ciSup_of_finite [Finite ι] [TopologicalSpace L] [ContinuousSup L]
    {f : ι → X → L} (hf : ∀ i, Continuous (f i)) : Continuous fun x ↦ ⨆ i, f i x := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact continuous_const.congr fun x ↦ (iSup_of_empty' (fun i ↦ f i x)).symm
  · have := Fintype.ofFinite ι
    simp_rw [← Finset.sup'_univ_eq_ciSup]
    exact Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ hf i

/-- The pointwise infimum of a finite family of continuous functions is continuous. -/
theorem continuous_ciInf_of_finite [Finite ι] [TopologicalSpace L] [ContinuousInf L]
    {f : ι → X → L} (hf : ∀ i, Continuous (f i)) : Continuous fun x ↦ ⨅ i, f i x :=
  continuous_ciSup_of_finite (L := Lᵒᵈ) hf

/-- If a bounded-above family `f : ι → L` is dominated outside a nonempty finite set `I : Finset ι`
by the finite supremum `⨆ i : I, f i`, then its supremum `⨆ i, f i` equals `⨆ i : I, f i`. -/
theorem ciSup_eq_ciSup_of_notMem_le {f : ι → L} (hbdd : BddAbove (range f))
    {I : Finset ι} (hIne : I.Nonempty) (hI : ∀ j ∉ I, f j ≤ ⨆ i : I, f i) :
    ⨆ i, f i = ⨆ i : I, f i := by
  have : Nonempty I := hIne.to_subtype
  have : Nonempty ι := ⟨hIne.choose⟩
  refine le_antisymm (ciSup_le fun j ↦ ?_) (ciSup_le fun i : I ↦ le_ciSup hbdd i.val)
  by_cases hj : j ∈ I
  · exact le_ciSup (finite_range (fun i : I ↦ f i)).bddAbove ⟨j, hj⟩
  · exact hI j hj

/-- The pointwise supremum of a pointwise bounded-above family of continuous functions into a
conditionally complete lattice with continuous binary suprema is continuous if around every point
it is eventually dominated outside a nonempty finite index set by the supremum over that finite
set. -/
theorem continuous_ciSup_of_eventually_le [TopologicalSpace L] [ContinuousSup L] {f : ι → X → L}
    (hf : ∀ i, Continuous (f i)) (hbdd : ∀ x, BddAbove (range fun i ↦ f i x))
    (hevent : ∀ x₀, ∃ I : Finset ι, I.Nonempty ∧ ∀ᶠ x in 𝓝 x₀, ∀ j ∉ I, f j x ≤ ⨆ i : I, f i x) :
    Continuous fun x ↦ ⨆ i, f i x := by
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  obtain ⟨I, hIne, hI⟩ := hevent x₀
  exact (TauCeti.continuous_ciSup_of_finite fun i : I ↦ hf i.val).continuousAt.congr
    (hI.mono fun x hx ↦ (ciSup_eq_ciSup_of_notMem_le (hbdd x) hIne hx).symm)

/-- Near a point `x` at which a finite family of functions into a conditionally complete linear
order is continuous, every index attaining the supremum of the family also attains it at `x`. -/
theorem eventually_forall_eq_ciSup_imp_eq_ciSup {α : Type*} [ConditionallyCompleteLinearOrder α]
    [TopologicalSpace α] [OrderClosedTopology α] [Finite ι] {f : ι → X → α} {x : X}
    (hc : ∀ i, ContinuousAt (f i) x) :
    ∀ᶠ y in 𝓝 x, ∀ i, f i y = ⨆ j, f j y → f i x = ⨆ j, f j x := by
  refine eventually_all.2 fun i ↦ ?_
  have : Nonempty ι := ⟨i⟩
  by_cases hi : f i x = ⨆ j, f j x
  · exact .of_forall fun _ _ ↦ hi
  obtain ⟨k, hk⟩ := exists_eq_ciSup_of_finite (f := fun j ↦ f j x)
  have hlt : f i x < f k x := by
    rw [hk]
    exact lt_of_le_of_ne (le_ciSup (Finite.bddAbove_range fun j ↦ f j x) i) hi
  filter_upwards [(hc i).eventually_lt (hc k) hlt] with y hy hiy
  exact absurd (hiy ▸ le_ciSup (Finite.bddAbove_range fun j ↦ f j y) k) (not_le.2 hy)

/-- If the suprema `⨆ j, f k j` of finite families tend to `a` along `l` and `a < y`, then
eventually along `l` every member `f k j` of the family is less than `y`. -/
theorem eventually_forall_lt_of_tendsto_ciSup {α κ : Type*} [ConditionallyCompleteLinearOrder α]
    [TopologicalSpace α] [OrderClosedTopology α] {ι : κ → Type*} [∀ k, Finite (ι k)]
    {l : Filter κ} {f : ∀ k, ι k → α} {a y : α} (h : Tendsto (fun k ↦ ⨆ j, f k j) l (𝓝 a))
    (hy : a < y) : ∀ᶠ k in l, ∀ j, f k j < y :=
  (h.eventually_lt_const hy).mono fun k hk j ↦ (Finite.le_ciSup (f k) j).trans_lt hk

/-- The suprema `⨆ j, f k j` of nonempty families tend to `a` along `l` if for every `y > a`
eventually every member `f k j` is less than `y`, and for every `y < a` eventually some member
`f k j` is greater than `y`. The families need not be bounded above for every `k`. -/
theorem tendsto_ciSup_of_eventually_forall_lt_of_eventually_exists_lt {α κ : Type*}
    [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α]
    {ι : κ → Type*} [∀ k, Nonempty (ι k)] {l : Filter κ} {f : ∀ k, ι k → α} {a : α}
    (hgt : ∀ y > a, ∀ᶠ k in l, ∀ j, f k j < y) (hlt : ∀ y < a, ∀ᶠ k in l, ∃ j, y < f k j) :
    Tendsto (fun k ↦ ⨆ j, f k j) l (𝓝 a) := by
  refine tendsto_order.2 ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · -- The families are eventually bounded above, even if `a` is the greatest element.
    have hbdd : ∀ᶠ k in l, BddAbove (range (f k)) := by
      rcases isTop_or_exists_gt a with ha | ⟨z, hz⟩
      · exact .of_forall fun k ↦ ⟨a, forall_mem_range.2 fun j ↦ ha _⟩
      · exact (hgt z hz).mono fun k hk ↦ ⟨z, forall_mem_range.2 fun j ↦ (hk j).le⟩
    filter_upwards [hlt y hy, hbdd] with k ⟨j, hj⟩ hk
    exact hj.trans_le (le_ciSup hk j)
  · by_cases hay : ∃ z, a < z ∧ z < y
    · obtain ⟨z, haz, hzy⟩ := hay
      exact (hgt z haz).mono fun k hk ↦ (ciSup_le fun j ↦ (hk j).le).trans_lt hzy
    · -- Without a point between `a` and `y`, every member is at most `a`.
      push Not at hay
      exact (hgt y hy).mono fun k hk ↦
        (ciSup_le fun j ↦ not_lt.1 fun h ↦ (hay _ h).not_gt (hk j)).trans_lt hy

end TauCeti
