/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import TauCeti.Topology.Order.LeftLimOrPred
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Jumps of functions on a linear order

The jump of a function `f : T → E` at a point `t` of a linear order is the difference
`Function.jump f t = f t - Function.leftLimOrPred f t` between the value of `f` at `t` and its left
value there. It is written `Δ f t`, with a notation which is available after
`open scoped TauCeti.Jump`. Hence

* if `t` covers `s`, the jump at `t` is the increment `f t - f s`;
* otherwise it is `f t - Function.leftLim f t`, and in particular it is `0` at the least point.

On `ℕ` the jump at `n` is `f n - f (n - 1)`, and on `ℝ≥0` the jump at `t > 0` is the difference
between the value and the left limit. The difference `f t - Function.leftLim f t` is not a good
notion of jump on every order: on `ℕ` it vanishes for every function `f`, as all points are isolated
from the left.

A function which has a limit from the left at `t` and no jump at `t` is continuous from the left at
`t`. The hypothesis on the limit cannot be omitted, because the jump is also `0` at the points
without an immediate predecessor where `f` has no limit from the left. Conversely a function which
is continuous from the left at `t` has no jump at `t` if `t` is not isolated from the left.

## Main definitions

* `Function.jump f t`: the jump of `f` at `t`.

## Main statements

* `CovBy.jump_eq`, `TauCeti.jump_of_not_covBy`, `TauCeti.jump_nat`: values of the jump.
* `Set.EqOn.jump_eq`: the jump at `t` only depends on the function on `(-∞, t]`.
* `TauCeti.jump_eq_zero_iff_continuousWithinAt`: at a point which is not isolated from the left, a
  function with a limit from the left has no jump if and only if it is continuous from the left.
* `TauCeti.jump_add`, `TauCeti.jump_sub`, `TauCeti.jump_neg`, `TauCeti.jump_finsetSum`,
  `TauCeti.jump_const_smul`, `ContinuousLinearMap.jump_comp`: for functions with limits from the
  left, the jump is additive and commutes with multiplication by scalars and with continuous linear
  maps.
* `ContinuousAt.jump_comp`: the jump of `φ ∘ f`, if `f` has a limit from the left and `φ` is
  continuous at the left value of `f`.
* `TauCeti.jump_comp_min_const`: the jumps of a function stopped at a point.
* `TauCeti.norm_jump_le`, `TauCeti.eNorm_jump_le`: bounds on the jump by a bound on the function.
* `TendstoUniformlyOn.tendsto_jump`, `TendstoUniformlyOn.jump_eq_zero`: jumps of uniform limits.
* `Monotone.jump_nonneg`, `Monotone.le_sub_jump`: jumps of monotone functions.

## References

* C. Dellacherie and P.-A. Meyer, *Probabilities and Potential B*, North-Holland, 1982, Chapter VI.

## Provenance

The definition of the jump and the statements are adapted from the file
`BrownianMotion/StochasticIntegral/Jump.lean` by Rémy Degenne of the
[brownian-motion](https://github.com/RemyDegenne/brownian-motion) project, Copyright (c) 2026 Rémy
Degenne, Apache 2.0, at commit `3d15729500be9c7306cd6afa050b24e05d0d98f5`. Here the jump is defined
from the left value of the function, most proofs are reduced to properties of left values, and
several statements have weaker hypotheses.
-/

public section

open Filter Function Set
open scoped ENNReal Topology

variable {T E F : Type*} [LinearOrder T]

/-- The **jump** `f t - Function.leftLimOrPred f t` of a function `f` at a point `t`. It is
`f t - f s` if `t` covers a point `s`, and `f t - Function.leftLim f t` otherwise. -/
noncomputable def Function.jump [TopologicalSpace E] [Sub E] (f : T → E) (t : T) : E :=
  f t - leftLimOrPred f t

@[inherit_doc Function.jump]
scoped[TauCeti.Jump] notation "Δ" => Function.jump

open scoped TauCeti.Jump

namespace TauCeti

section Values

variable [TopologicalSpace E] {f g : T → E} {s t : T}

/-- The jump is the difference between the value and the left value. -/
theorem jump_def [Sub E] (f : T → E) (t : T) : Δ f t = f t - leftLimOrPred f t := (rfl)

/-- At a point `t` which covers `s`, the jump is the increment `f t - f s`. -/
theorem _root_.CovBy.jump_eq [Sub E] (h : s ⋖ t) (f : T → E) : Δ f t = f t - f s := by
  rw [jump_def, h.leftLimOrPred_eq]

/-- At a point without an immediate predecessor, the jump is `f t - Function.leftLim f t`. -/
theorem jump_of_not_covBy [Sub E] (h : ∀ s, ¬ s ⋖ t) (f : T → E) :
    Δ f t = f t - leftLim f t := by
  rw [jump_def, leftLimOrPred_of_not_covBy h]

/-- On `ℕ`, the jump at `n` is the increment `f n - f (n - 1)`. -/
@[simp]
theorem jump_nat [Sub E] (f : ℕ → E) (n : ℕ) : Δ f n = f n - f (n - 1) := by
  rw [jump_def, leftLimOrPred_nat]

/-- The jump at `t` only depends on the function on `(-∞, t]`. -/
theorem _root_.Set.EqOn.jump_eq [Sub E] (h : EqOn f g (Iic t)) : Δ f t = Δ g t := by
  rw [jump_def, jump_def, h.leftLimOrPred_eq, h self_mem_Iic]

section AddGroup

variable [AddGroup E]

/-- The jump at the least point is `0`. -/
theorem _root_.IsMin.jump_eq_zero (ht : IsMin t) (f : T → E) : Δ f t = 0 := by
  rw [jump_def, ht.leftLimOrPred_eq, sub_self]

/-- The jump at the bottom element is `0`. -/
@[simp]
theorem jump_bot [OrderBot T] (f : T → E) : Δ f ⊥ = 0 :=
  isMin_bot.jump_eq_zero f

/-- A constant function has no jumps. -/
@[simp]
theorem jump_const [T1Space E] (c : E) (t : T) : Δ (fun _ ↦ c) t = 0 := by
  rw [jump_def, leftLimOrPred_const, sub_self]

/-- The zero function has no jumps. -/
@[simp]
theorem jump_zero [T1Space E] (t : T) : Δ (0 : T → E) t = 0 :=
  jump_const 0 t

/-- The jump added to the left value is the value. -/
@[simp]
theorem jump_add_leftLimOrPred (f : T → E) (t : T) : Δ f t + leftLimOrPred f t = f t := by
  rw [jump_def, sub_add_cancel]

/-- A function has no jump at `t` if and only if its left value at `t` is its value. -/
theorem jump_eq_zero_iff : Δ f t = 0 ↔ leftLimOrPred f t = f t := by
  rw [jump_def, sub_eq_zero, eq_comm]

/-- The jumps of a function stopped at `u` are the jumps of the function up to `u`. -/
theorem jump_comp_min_const [T1Space E] (f : T → E) (t u : T) :
    Δ (fun s ↦ f (min s u)) t = if t ≤ u then Δ f t else 0 := by
  rw [jump_def, leftLimOrPred_comp_min_const]
  split_ifs with htu
  · rw [min_eq_left htu, jump_def]
  · rw [min_eq_right (not_le.1 htu).le, sub_self]

end AddGroup

section AddCommGroup

variable [AddCommGroup E]

/-- The left value added to the jump is the value. -/
@[simp]
theorem leftLimOrPred_add_jump (f : T → E) (t : T) : leftLimOrPred f t + Δ f t = f t := by
  rw [jump_def, add_sub_cancel]

/-- The value minus the jump is the left value. -/
@[simp]
theorem sub_jump (f : T → E) (t : T) : f t - Δ f t = leftLimOrPred f t := by
  rw [jump_def, sub_sub_cancel]

end AddCommGroup

end Values

section Continuity

variable [TopologicalSpace T] [OrderTopology T] [TopologicalSpace E] {f : T → E} {t : T}

/-- At a point which is not isolated from the left, the jump is `f t - Function.leftLim f t`. -/
theorem jump_eq_sub_leftLim [Sub E] [(𝓝[<] t).NeBot] (f : T → E) :
    Δ f t = f t - leftLim f t := by
  rw [jump_def, leftLimOrPred_eq_leftLim]

variable [AddGroup E]

/-- At a point which is not isolated from the left, a function which is continuous from the left has
no jump. -/
theorem _root_.ContinuousWithinAt.jump_eq_zero [T2Space E] [(𝓝[<] t).NeBot]
    (hf : ContinuousWithinAt f (Iio t) t) : Δ f t = 0 := by
  rw [jump_eq_zero_iff, leftLimOrPred_eq_leftLim]
  exact leftLim_eq_of_tendsto hf

/-- At a point which is not isolated from the left, a continuous function has no jump. -/
theorem _root_.ContinuousAt.jump_eq_zero [T2Space E] [(𝓝[<] t).NeBot] (hf : ContinuousAt f t) :
    Δ f t = 0 :=
  hf.continuousWithinAt.jump_eq_zero

/-- A function which has a limit from the left at `t` and no jump at `t` is continuous from the left
at `t`. -/
theorem continuousWithinAt_Iic_of_jump_eq_zero (hf : ∃ l, Tendsto f (𝓝[<] t) (𝓝 l))
    (h : Δ f t = 0) : ContinuousWithinAt f (Iic t) t :=
  continuousWithinAt_Iic_of_leftLimOrPred_eq hf (jump_eq_zero_iff.1 h)

/-- At a point which is not isolated from the left, a function which has a limit from the left has
no jump if and only if it is continuous from the left. -/
theorem jump_eq_zero_iff_continuousWithinAt [T2Space E] [(𝓝[<] t).NeBot]
    (hf : ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) : Δ f t = 0 ↔ ContinuousWithinAt f (Iic t) t :=
  ⟨continuousWithinAt_Iic_of_jump_eq_zero hf,
    fun h ↦ (continuousWithinAt_Iio_iff_Iic.2 h).jump_eq_zero⟩

omit [TopologicalSpace T] [OrderTopology T] in
/-- A function which vanishes strictly before `t` and has no jump at `t` vanishes at `t`, provided
that it also vanishes at `t` if `t` is the least point. -/
theorem eq_zero_of_jump_eq_zero [T1Space E] (h : ∀ s < t, f s = 0) (hjump : Δ f t = 0)
    (hmin : IsMin t → f t = 0) : f t = 0 := by
  by_cases ht : IsMin t
  · exact hmin ht
  obtain ⟨s, hst⟩ := not_isMin_iff.1 ht
  rw [← jump_eq_zero_iff.1 hjump]
  exact leftLimOrPred_eq_of_forall_mem_Ico hst fun r hr ↦ h r hr.2

end Continuity

section Algebra

variable [TopologicalSpace E] [TopologicalSpace F] [AddCommGroup E] [T2Space E]

/-- The jump of `-f` is the opposite of the jump of `f`, whether `f` has limits from the left or
not. -/
@[simp]
theorem jump_neg [ContinuousNeg E] (f : T → E) (t : T) : Δ (-f) t = -Δ f t := by
  have h : leftLimOrPred (-f) t = -leftLimOrPred f t := (Homeomorph.neg E).leftLimOrPred_comp f t
  rw [jump_def, jump_def, h, Pi.neg_apply, neg_sub_neg, neg_sub]

variable [TopologicalSpace T] [OrderTopology T] {f g : T → E} {t : T}

/-- The jump of the sum of two functions with limits from the left is the sum of the jumps. -/
theorem jump_add [ContinuousAdd E] (hf : ∃ l, Tendsto f (𝓝[<] t) (𝓝 l))
    (hg : ∃ l, Tendsto g (𝓝[<] t) (𝓝 l)) : Δ (f + g) t = Δ f t + Δ g t := by
  rw [jump_def, jump_def, jump_def, leftLimOrPred_add hf hg, Pi.add_apply, add_sub_add_comm]

/-- The jump of the difference of two functions with limits from the left is the difference of the
jumps. -/
theorem jump_sub [ContinuousSub E] (hf : ∃ l, Tendsto f (𝓝[<] t) (𝓝 l))
    (hg : ∃ l, Tendsto g (𝓝[<] t) (𝓝 l)) : Δ (f - g) t = Δ f t - Δ g t := by
  rw [jump_def, jump_def, jump_def, leftLimOrPred_sub hf hg, Pi.sub_apply, sub_sub_sub_comm]

/-- The jump of a multiple of a function with a limit from the left. -/
theorem jump_const_smul {E : Type*} [TopologicalSpace E] [AddGroup E] [T2Space E] {f : T → E}
    {R : Type*} [DistribSMul R E] [ContinuousConstSMul R E] (c : R)
    (hf : ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) : Δ (c • f) t = c • Δ f t := by
  rw [jump_def, jump_def, leftLimOrPred_const_smul c hf, Pi.smul_apply, smul_sub]

/-- The jump of a finite sum of functions with limits from the left is the sum of the jumps. -/
theorem jump_finsetSum [ContinuousAdd E] {κ : Type*} {s : Finset κ} {f : κ → T → E}
    (hf : ∀ i ∈ s, ∃ l, Tendsto (f i) (𝓝[<] t) (𝓝 l)) :
    Δ (fun u ↦ ∑ i ∈ s, f i u) t = ∑ i ∈ s, Δ (f i) t := by
  have h : leftLimOrPred (fun u ↦ ∑ i ∈ s, f i u) t = ∑ i ∈ s, leftLimOrPred (f i) t := by
    by_cases ht : IsMin t
    · simp only [ht.leftLimOrPred_eq]
    · exact leftLimOrPred_eq_of_tendsto ht
        (tendsto_finsetSum s fun i hi ↦ tendsto_coe_Iio_leftLimOrPred (hf i hi))
  simp only [jump_def, h, Finset.sum_sub_distrib]

omit [T2Space E] in
/-- If `f` has a limit from the left at `t` and `φ` is continuous at the left value `f t - Δ f t`
of `f`, the jump of `φ ∘ f` at `t` is the difference between the values of `φ` at `f t` and at this
left value. -/
theorem _root_.ContinuousAt.jump_comp [T2Space F] [Sub F] {φ : E → F}
    (hφ : ContinuousAt φ (leftLimOrPred f t)) (hf : ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) :
    Δ (fun s ↦ φ (f s)) t = φ (f t) - φ (f t - Δ f t) := by
  rw [jump_def, hφ.leftLimOrPred_comp hf, sub_jump]

omit [T2Space E] in
/-- The jump commutes with continuous linear maps, for functions with a limit from the left. -/
theorem _root_.ContinuousLinearMap.jump_comp [T2Space F] [AddCommGroup F] {R S : Type*} [Semiring R]
    [Semiring S] {σ : R →+* S} [Module R E] [Module S F] (L : E →SL[σ] F)
    (hf : ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) : Δ (fun s ↦ L (f s)) t = L (Δ f t) := by
  rw [L.continuous.continuousAt.jump_comp hf, map_sub, sub_sub_cancel]

end Algebra

section Bounds

variable [SeminormedAddGroup E] {f : T → E} {t : T}

/-- If `f` is bounded by `C` on `(-∞, t]`, its jump at `t` is bounded by `2 * C`. -/
theorem norm_jump_le {C : ℝ} (h : ∀ s ≤ t, ‖f s‖ ≤ C) : ‖Δ f t‖ ≤ 2 * C := by
  have hleft : ‖leftLimOrPred f t‖ ≤ C :=
    (isClosed_le continuous_norm continuous_const).leftLimOrPred_mem_of_forall_le
      (A := {x | ‖x‖ ≤ C}) h
  rw [jump_def, two_mul]
  exact norm_sub_le_of_le (h t le_rfl) hleft

/-- The left value of `f` at `t` is bounded by the supremum of the norm of `f` on `(-∞, t]`. -/
theorem eNorm_leftLimOrPred_le_iSup {E : Type*} [TopologicalSpace E] [ContinuousENorm E]
    (f : T → E) (t : T) : ‖leftLimOrPred f t‖ₑ ≤ ⨆ s ≤ t, ‖f s‖ₑ :=
  (isClosed_le continuous_eNorm continuous_const).leftLimOrPred_mem_of_forall_le
    (A := {x | ‖x‖ₑ ≤ ⨆ s ≤ t, ‖f s‖ₑ}) fun s hs ↦
      le_iSup₂ (f := fun s (_ : s ≤ t) ↦ ‖f s‖ₑ) s hs

/-- The jump of `f` at `t` is bounded by twice the supremum of the norm of `f` on `(-∞, t]`. -/
theorem eNorm_jump_le (f : T → E) (t : T) : ‖Δ f t‖ₑ ≤ 2 * ⨆ s ≤ t, ‖f s‖ₑ := by
  rw [jump_def, two_mul]
  exact eNorm_sub_le.trans (add_le_add (le_iSup₂ (f := fun s (_ : s ≤ t) ↦ ‖f s‖ₑ) t le_rfl)
    (eNorm_leftLimOrPred_le_iSup f t))

end Bounds

/-- If `f` has a limit from the left at a point `t` which is not the least one, and
`f s + c ≤ f t` for all `s < t`, then the jump of `f` at `t` is at least `c`. If `E` is a
conditionally complete linear order with its order topology, a monotone function has a limit from
the left at every point, by `Monotone.tendsto_leftLim`. -/
theorem le_jump_of_forall_lt [TopologicalSpace T] [OrderTopology T] [TopologicalSpace E]
    [AddCommGroup E] [Preorder E] [IsOrderedAddMonoid E] [ClosedIicTopology E] {f : T → E} {t : T}
    {c : E} (ht : ¬ IsMin t) (hf : ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) (h : ∀ s < t, f s + c ≤ f t) :
    c ≤ Δ f t := by
  have hleft : leftLimOrPred f t ≤ f t - c :=
    isClosed_Iic.leftLimOrPred_mem_of_forall_lt ht hf fun s hs ↦ le_sub_iff_add_le.2 (h s hs)
  rw [jump_def]
  exact le_sub_comm.1 hleft

end TauCeti

namespace TendstoUniformlyOn

variable [TopologicalSpace T] [OrderTopology T] [UniformSpace E] {κ : Type*}
  {p : Filter κ} {H : κ → T → E} {f : T → E} {t : T}

/-- If functions with limits from the left at `t` converge uniformly on `(-∞, t]` to a function `f`
which also has a limit from the left at `t`, then their jumps at `t` converge to the jump
of `f`. -/
theorem tendsto_jump [Sub E] [ContinuousSub E] (h : TendstoUniformlyOn H f p (Iic t))
    (hH : ∀ᶠ n in p, ∃ l, Tendsto (H n) (𝓝[<] t) (𝓝 l)) (hf : ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) :
    Tendsto (fun n ↦ Δ (H n) t) p (𝓝 (Δ f t)) := by
  simpa only [TauCeti.jump_def] using
    (h.tendsto_at self_mem_Iic).sub (h.tendsto_leftLimOrPred hH hf)

/-- If functions which frequently have a limit from the left and no jump at `t` converge uniformly
on `(-∞, t]`, then the limit has no jump at `t`. -/
theorem jump_eq_zero [AddGroup E] [T2Space E] (h : TendstoUniformlyOn H f p (Iic t))
    (hH : ∃ᶠ n in p, (∃ l, Tendsto (H n) (𝓝[<] t) (𝓝 l)) ∧ Δ (H n) t = 0) : Δ f t = 0 := by
  by_cases hcov : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := hcov
    simp only [hs.jump_eq, sub_eq_zero] at hH ⊢
    exact tendsto_nhds_unique_of_frequently_eq (h.tendsto_at self_mem_Iic) (h.tendsto_at hs.le)
      (hH.mono fun _ hn ↦ hn.2)
  rcases eq_or_neBot (𝓝[<] t) with hbot | hbot
  · exact ((nhdsLT_eq_bot_iff.1 hbot).resolve_right hcov).isMin.jump_eq_zero f
  refine ContinuousWithinAt.jump_eq_zero (continuousWithinAt_Iio_iff_Iic.2 <|
    continuousWithinAt_of_locally_uniform_approx_of_continuousWithinAt self_mem_Iic fun u hu ↦ ?_)
  obtain ⟨n, hn, hlim, hjump⟩ := ((h u hu).and_frequently hH).exists
  exact ⟨Iic t, self_mem_nhdsWithin, H n,
    TauCeti.continuousWithinAt_Iic_of_jump_eq_zero hlim hjump, hn⟩

end TendstoUniformlyOn

namespace Monotone

variable [Preorder E] [TopologicalSpace E] {f : T → E} {s t : T}

/-- The jumps of a monotone function are nonnegative. -/
theorem jump_nonneg [AddGroup E] [AddRightMono E] [ClosedIicTopology E] (hf : Monotone f) (t : T) :
    0 ≤ Δ f t := by
  rw [TauCeti.jump_def, sub_nonneg]
  exact hf.leftLimOrPred_le le_rfl

/-- The left value `f t - Δ f t` of a monotone function at `t` dominates its values strictly before
`t`. -/
theorem le_sub_jump [AddCommGroup E] [ClosedIciTopology E] (hf : Monotone f) (h : s < t) :
    f s ≤ f t - Δ f t := by
  rw [TauCeti.sub_jump]
  exact hf.le_leftLimOrPred h

end Monotone
