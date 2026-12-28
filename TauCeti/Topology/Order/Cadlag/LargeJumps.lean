/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.Defs
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.Order.LeftRightLim
public import TauCeti.Order.LeftStep
import Mathlib.Topology.Order.AtTopBotIxx
import TauCeti.Order.Interval.Set.Subdivision
import TauCeti.Topology.Order.Cadlag.Jumps
import TauCeti.Topology.Order.LeftStep

/-!
# The size of the jumps of a path, and the finiteness of the large jumps

The *extended jump size* of a path `f` at a time `t` is the upper limit of the distances
`edist (f s) (f t)` as `s` increases to `t` through the times strictly before `t`. If `t` is not
isolated on the left and `f` has a left limit at `t`, it is the distance from this left limit to
`f t`; if `t` has a predecessor `s`, it is `edist (f s) (f t)`; and it is `0` at a least time. On
`ℕ` the jump size at `n + 1` is therefore the size of the increment from `n` to `n + 1`, whereas the
distance from Mathlib's `Function.leftLim` to the value is `0` at every time that is isolated on the
left.

The main result is that a càdlàg path has finitely many jumps of size at least `ε` before any given
time, for every `ε > 0`.

## Main definitions

* `TauCeti.eJumpSize f t`: the extended jump size of `f` at `t`.

## Main statements

* `TauCeti.eJumpSize_eq_edist_of_tendsto`, `TauCeti.eJumpSize_of_covBy`,
  `TauCeti.eJumpSize_eq_edist_leftLim`: the jump size as a distance.
* `TauCeti.eJumpSize_eq_zero_iff`: the jump size vanishes if and only if the values before `t`
  converge to the value at `t`.
* `TauCeti.exists_seq_finset_tendsto_edist_leftStep`: the jump sizes of all paths with left limits
  are limits of distances between values at `t` and at left steps of `t`, along one sequence of
  finite sets of times.
* `ContinuousWithinAt.continuousAt_iff_eJumpSize_eq_zero`: at a time that covers no point and at
  which it is right-continuous, a path is continuous if and only if its jump size vanishes.
* `IsRightContinuous.continuous_iff_forall_eJumpSize_eq_zero`: on a densely ordered time set, a
  right-continuous path is continuous if and only if all its jump sizes vanish.
* `IsCadlag.finite_setOf_le_eJumpSize_inter_Iic`: finiteness of the large jumps.

## References

* J. Jacod, A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition, Springer,
  2003, Chapter I, 1.32.

## Provenance

The finiteness of the large jumps, with the convention that the jump at a time with a predecessor is
the increment from this predecessor, follows the file `BrownianMotion/GeneralTheory/JumpTimes.lean`
by Rémy Degenne, declaration `IsCadlag.finite_setOf_le_norm_jump_inter_Iic`, of brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne. The proof
here is different: it uses the partition lemma `IsCadlag.exists_partition_edist_lt`. The
approximation by left steps is adapted from the file
`BrownianMotion/StochasticIntegral/LeftLimitProcess.lean` by Rémy Degenne, at the same commit.
-/

public section

open Filter Function Set
open scoped ENNReal Topology

namespace TauCeti

section Preorder

variable {ι E : Type*} [Preorder ι] [PseudoEMetricSpace E] {f g : ι → E} {t : ι}

/-- The **extended jump size** of `f` at `t`: the upper limit of `edist (f s) (f t)` as `s`
increases to `t` through the times strictly before `t`. It is the distance from the left limit of
`f` at `t` to `f t` when `t` is approached from the left, the distance from `f s` to `f t` when `t`
covers `s`, and `0` when there is no time before `t`. -/
noncomputable def eJumpSize (f : ι → E) (t : ι) : ℝ≥0∞ :=
  limsup (fun s : Iio t ↦ edist (f s) (f t)) atTop

/-- The extended jump size as an upper limit over the times strictly before `t`. -/
theorem eJumpSize_def (f : ι → E) (t : ι) :
    eJumpSize f t = limsup (fun s : Iio t ↦ edist (f s) (f t)) atTop := (rfl)

/-- There is no jump at a minimal time. -/
theorem eJumpSize_of_isMin (ht : IsMin t) (f : ι → E) : eJumpSize f t = 0 := by
  have : IsEmpty (Iio t) := isEmpty_coe_sort.2 ht.Iio_eq
  rw [eJumpSize_def, filter_eq_bot_of_isEmpty atTop, limsup_bot, bot_eq_zero]

/-- There is no jump at the least time. -/
@[simp]
theorem eJumpSize_bot [OrderBot ι] (f : ι → E) : eJumpSize f ⊥ = 0 :=
  eJumpSize_of_isMin isMin_bot f

/-- There is no jump at time `0` when it is the least time, for example on `ℕ` or `ℝ≥0`. -/
@[simp]
theorem eJumpSize_zero [Zero ι] [IsBotZeroClass ι] (f : ι → E) : eJumpSize f 0 = 0 :=
  eJumpSize_of_isMin isBot_zero.isMin f

/-- A constant path has no jump. -/
@[simp]
theorem eJumpSize_const (c : E) (t : ι) : eJumpSize (fun _ ↦ c) t = 0 := by
  simp_rw [eJumpSize_def, edist_self]
  exact limsup_const_bot

/-- The jump size at `t` only depends on the values up to time `t`. -/
theorem eJumpSize_congr (h : ∀ s ≤ t, f s = g s) : eJumpSize f t = eJumpSize g t := by
  simp only [eJumpSize_def, h t le_rfl, fun s : Iio t ↦ h s (le_of_lt s.property)]

end Preorder

section LinearOrder

variable {ι E : Type*} [LinearOrder ι] [PseudoEMetricSpace E] {f : ι → E} {s t : ι} {l : E}

/-- If the values of `f` before `t` converge to `l`, their distances to `f t` converge to the jump
size of `f` at `t`. This includes the case of a least time `t`. -/
theorem tendsto_edist_eJumpSize (h : Tendsto (fun s : Iio t ↦ f s) atTop (𝓝 l)) :
    Tendsto (fun s : Iio t ↦ edist (f s) (f t)) atTop (𝓝 (eJumpSize f t)) := by
  rcases isEmpty_or_nonempty (Iio t) with ht | ht
  · rw [filter_eq_bot_of_isEmpty atTop]
    exact tendsto_bot
  · have hl := h.edist (tendsto_const_nhds (x := f t))
    rwa [eJumpSize_def, hl.limsup_eq]

/-- If the values of `f` before `t` converge to `l`, the jump size at `t` is the distance from `l`
to `f t`. -/
theorem eJumpSize_eq_edist_of_tendsto (ht : ¬ IsMin t)
    (h : Tendsto (fun s : Iio t ↦ f s) atTop (𝓝 l)) : eJumpSize f t = edist l (f t) := by
  have : Nonempty (Iio t) :=
    nonempty_coe_sort.2 (ne_empty_iff_nonempty.1 (mt Iio_eq_empty_iff.1 ht))
  exact tendsto_nhds_unique (tendsto_edist_eJumpSize h) (h.edist tendsto_const_nhds)

/-- The jump size at a time `t` covering `s` is the size of the increment from `s` to `t`. -/
theorem eJumpSize_of_covBy (h : s ⋖ t) (f : ι → E) : eJumpSize f t = edist (f s) (f t) := by
  refine eJumpSize_eq_edist_of_tendsto (fun ht ↦ ht.not_lt h.lt) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop (⟨s, h.lt⟩ : Iio t)] with r hr
  exact congrArg f (le_antisymm (Subtype.coe_le_coe.2 hr) (h.le_of_lt r.property))

/-- On `ℕ`, the jump size at `n + 1` is the size of the increment from `n` to `n + 1`. -/
@[simp]
theorem eJumpSize_nat_add_one (f : ℕ → E) (n : ℕ) :
    eJumpSize f (n + 1) = edist (f n) (f (n + 1)) :=
  eJumpSize_of_covBy (Order.covBy_add_one n) f

/-- The jump size vanishes if and only if the values of `f` before `t` converge to its value at
`t`. -/
theorem eJumpSize_eq_zero_iff :
    eJumpSize f t = 0 ↔ Tendsto (fun s : Iio t ↦ f s) atTop (𝓝 (f t)) := by
  rw [tendsto_iff_edist_tendsto_0]
  refine ⟨fun h ↦ tendsto_of_le_liminf_of_limsup_le zero_le (eJumpSize_def f t ▸ h.le), fun h ↦ ?_⟩
  rcases isEmpty_or_nonempty (Iio t) with ht | ht
  · exact eJumpSize_of_isMin (Iio_eq_empty_iff.1 (isEmpty_coe_sort.1 ht)) f
  · rw [eJumpSize_def, h.limsup_eq]

variable [TopologicalSpace ι] [OrderTopology ι]

/-- At a time that covers no point, the jump size is the distance from the left limit to the
value. -/
theorem eJumpSize_eq_edist_leftLim (ht : ∀ s, ¬ s ⋖ t) (h : ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) :
    eJumpSize f t = edist (f.leftLim t) (f t) := by
  by_cases hmin : IsMin t
  · rw [eJumpSize_of_isMin hmin, leftLim_eq_of_isBot hmin.isBot, edist_self]
  · exact eJumpSize_eq_edist_of_tendsto hmin
      ((tendsto_comp_coe_Iio_atTop ht).2 (tendsto_leftLim_of_tendsto h))

/-- At a time that covers no point, the jump size vanishes if and only if the path is
left-continuous. -/
theorem eJumpSize_eq_zero_iff_continuousWithinAt (ht : ∀ s, ¬ s ⋖ t) :
    eJumpSize f t = 0 ↔ ContinuousWithinAt f (Iio t) t := by
  rw [eJumpSize_eq_zero_iff, ContinuousWithinAt]
  exact tendsto_comp_coe_Iio_atTop ht

variable (ι E) in
/-- There is a sequence of finite sets of times such that, for every path and every time `t` at
which the path has a left limit, the jump size at `t` is the limit of the distances between the
values of the path at `t` and at the left steps of `t` along these sets. -/
theorem exists_seq_finset_tendsto_edist_leftStep [OrderBot ι] [SecondCountableTopology ι] :
    ∃ s : ℕ → Finset ι, ∀ (f : ι → E) (t : ι), (∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) →
      Tendsto (fun n ↦ edist (f ((s n).leftStep t)) (f t)) atTop (𝓝 (eJumpSize f t)) := by
  obtain ⟨s, -, hs, hs'⟩ := exists_seq_finset_tendsto_leftStep ι
  refine ⟨s, fun f t ⟨l, hl⟩ ↦ ?_⟩
  rcases eq_or_ne t ⊥ with rfl | ht
  · simp
  by_cases hcov : ∃ p, p ⋖ t
  · obtain ⟨p, hp⟩ := hcov
    rw [eJumpSize_of_covBy hp]
    exact tendsto_const_nhds.congr' ((hs p t hp).mono fun n hn ↦
      congrArg (fun r ↦ edist (f r) (f t)) hn.symm)
  · have hlim := (tendsto_edist_eJumpSize ((tendsto_comp_coe_Iio_atTop (not_exists.1 hcov)).2 hl))
    exact ((tendsto_comp_coe_Iio_atTop (f := fun r ↦ edist (f r) (f t)) (not_exists.1 hcov)).1
      hlim).comp (hs' t ht (not_exists.1 hcov))

end LinearOrder

end TauCeti

open TauCeti

section Continuity

variable {ι E : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [PseudoEMetricSpace E] {f : ι → E}

/-- At a time that covers no point and at which it is right-continuous, a path is continuous if and
only if it has no jump. -/
theorem ContinuousWithinAt.continuousAt_iff_eJumpSize_eq_zero {t : ι}
    (hf : ContinuousWithinAt f (Ioi t) t) (ht : ∀ s, ¬ s ⋖ t) :
    ContinuousAt f t ↔ eJumpSize f t = 0 := by
  rw [continuousAt_iff_continuous_left'_right', eJumpSize_eq_zero_iff_continuousWithinAt ht,
    and_iff_left hf]

/-- On a densely ordered time set, a right-continuous path is continuous if and only if it has no
jump. -/
theorem IsRightContinuous.continuous_iff_forall_eJumpSize_eq_zero [DenselyOrdered ι]
    (hf : IsRightContinuous f) : Continuous f ↔ ∀ t, eJumpSize f t = 0 :=
  continuous_iff_continuousAt.trans <| forall_congr' fun _ ↦
    (hf _).continuousAt_iff_eJumpSize_eq_zero fun _ ↦ not_covBy_of_denselyOrdered

end Continuity

namespace IsCadlag

variable {ι E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [PseudoEMetricSpace E] {f : ι → E}

/-- **Finiteness of the large jumps.** A càdlàg path has finitely many jumps of size at least
`ε > 0` up to any time `b`. -/
theorem finite_setOf_le_eJumpSize_inter_Iic (hf : IsCadlag f) {ε : ℝ≥0∞} (hε : 0 < ε) (b : ι) :
    ({t | ε ≤ eJumpSize f t} ∩ Iic b).Finite := by
  obtain ⟨δ, hδ, hδε⟩ := exists_between hε
  obtain ⟨v, p, hp0, hpb, -, hosc⟩ := hf.exists_partition_edist_lt hδ b
  -- The large jumps up to time `b` occur at the partition points.
  refine (finite_range p).subset fun t ⟨ht, htb⟩ ↦ ?_
  by_contra hne
  have hb : ⊥ ≠ b := fun h ↦ hne ⟨0, hp0.trans (le_bot_iff.1 (h ▸ htb)).symm⟩
  obtain ⟨i, hit, hti⟩ :=
    exists_mem_Icc_castSucc_succ_of_map_zero_of_map_last hb hp0 hpb ⟨bot_le, htb⟩
  replace hit : p i.castSucc < t := hit.lt_of_ne fun h ↦ hne ⟨_, h⟩
  replace hti : t < p i.succ := hti.lt_of_ne fun h ↦ hne ⟨_, h.symm⟩
  refine (hδε.trans_le ht).not_ge ((eJumpSize_def f t).trans_le ((limsup_le_iff).2 fun y hy ↦ ?_))
  filter_upwards [eventually_ge_atTop (⟨_, hit⟩ : Iio t)] with s hs
  exact (hosc i s ⟨hs, s.property.trans hti⟩ t ⟨hit.le, hti⟩).trans hy

end IsCadlag
