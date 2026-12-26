/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Order.LeftRightLim
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Jumps of functions on a linear order

For a function `f : T → E` on a linear order with values in a topological additive group,
`Function.jump f t`, with the scoped notation `Δ f t`, is the jump of `f` at `t`:

* `f t - f s` if `t` covers some `s` (`s ⋖ t`), so that a jump at a time with a predecessor is the
  increment from the predecessor;
* `f t - Function.leftLim f t` otherwise.

In particular `Δ f ⊥ = 0`, and on `ℕ` the jump is the increment `Δ f n = f n - f (n - 1)`
(`jump_nat`). The difference `f t - Function.leftLim f t` alone would not do: at a point isolated
from the left, Mathlib's `Function.leftLim f t` is `f t`, so on `ℕ` that difference vanishes for
every `f`. With the predecessor convention a single notion of jump is correct both on discrete
time sets such as `ℕ` and `Fin n` and on continuous ones such as `ℝ≥0`, and a process "without
jumps" (`Δ f = 0`) is the right replacement of a continuous one on every time set. The left value
of `f` at `t` is `f t - Δ f t`.

## Main statements

* `jump_of_covBy`, `jump_of_not_covBy`, `jump_of_nhdsLT_ne_bot`, `jump_of_isBot`, `jump_nat`: the
  values of the jump in the possible cases.
* `jump_congr`, `leftLim_congr`: the jump and the left limit at `t` only depend on the values of
  the function on `Iic t`.
* `ContinuousWithinAt.jump_eq_zero` and `continuousWithinAt_Iic_of_jump_eq_zero`: at a time which
  is not isolated from the left, a function with a left limit has no jump exactly when it is
  continuous from the left.
* `jump_add`, `jump_sub`, `jump_neg`, `jump_finsetSum`, `ContinuousLinearMap.jump_comp`: for
  functions with left limits, the jump is additive and commutes with continuous linear maps.
* `jump_comp_of_continuous`: the jump of `g ∘ f` for a continuous `g`.
* `jump_comp_min`: the jump of `s ↦ f (min a s)` at `t` is `Δ f t` if `t ≤ a` and `0` otherwise.
* `norm_jump_le`, `eNorm_jump_le`, `eNorm_sub_jump_le_iSup`: bounds on jumps and left values.
* `jump_eq_zero_of_tendstoUniformly`, `tendsto_jump_of_tendstoUniformlyOn`: jumps of uniform
  limits.
* `jump_nonneg_of_monotone`, `le_sub_jump_of_monotone`, `le_jump_of_forall_lt`: jumps of monotone
  real functions.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `BrownianMotion/StochasticIntegral/Jump.lean` by Rémy Degenne, declarations
`Function.jump` and all the lemmas of this file. The order and the values are here only assumed
to be a linear order and a topological additive group (or a uniform or normed one) where the
statements allow it, and `Filter.EventuallyEq.leftLim_eq` replaces `leftLim_congr'` without its
hypothesis `𝓝[<] t ≠ ⊥`.

## References

* C. Dellacherie and P.-A. Meyer, *Probabilities and Potential B*, North-Holland, 1982,
  Chapter VI.
-/

public section

open Filter Set

open scoped Topology

variable {T E : Type*} [LinearOrder T] {f g : T → E} {t : T}

open Classical in
/-- The jump of a function `f` at `t`: the increment `f t - f s` if `t` covers some `s`, and
`f t - Function.leftLim f t` otherwise. In particular the jump at a bottom element is `0`, and on
`ℕ` the jump at `n` is `f n - f (n - 1)` (`jump_nat`). -/
noncomputable def Function.jump [TopologicalSpace E] [AddGroup E] (f : T → E) (t : T) : E :=
  if h : ∃ s, s ⋖ t then f t - f h.choose else f t - Function.leftLim f t

@[inherit_doc Function.jump]
scoped[Function] notation "Δ" => Function.jump

open Function

section Basic

variable [TopologicalSpace E] [AddGroup E]

/-- At a time `t` covering `s`, the jump is the increment `f t - f s`. -/
lemma jump_of_covBy {s : T} (h : s ⋖ t) : Δ f t = f t - f s := by
  have h_exists : ∃ s, s ⋖ t := ⟨s, h⟩
  rw [jump, dite_eq_left h_exists, CovBy.unique_left h_exists.choose_spec h]

/-- At a time `t` covering no point, the jump is `f t - Function.leftLim f t`. -/
lemma jump_of_not_covBy (h : ∀ s, ¬ s ⋖ t) : Δ f t = f t - Function.leftLim f t := by
  rw [jump, dite_eq_right (by simpa using h)]

/-- At a bottom element, the jump vanishes. -/
@[simp]
lemma jump_of_isBot (h : IsBot t) : Δ f t = 0 := by
  rw [jump_of_not_covBy fun s hs ↦ (h s).not_gt hs.lt, leftLim_eq_of_isBot h, sub_self]

/-- The jump at the bottom element vanishes. -/
lemma jump_bot [OrderBot T] : Δ f ⊥ = 0 := jump_of_isBot isBot_bot

/-- The jump on `ℕ` is the increment from the previous time. -/
@[simp]
lemma jump_nat {f : ℕ → E} (n : ℕ) : Δ f n = f n - f (n - 1) := by
  cases n with
  | zero => simp
  | succ n => simp [jump_of_covBy (Order.covBy_add_one n)]

/-- A constant function has no jumps. -/
@[simp]
lemma jump_const [T2Space E] (c : E) (t : T) : Δ (fun _ : T ↦ c) t = 0 := by
  let : TopologicalSpace T := Preorder.topology T
  have : OrderTopology T := ⟨rfl⟩
  by_cases h_cov : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := h_cov
    rw [jump_of_covBy hs, sub_self]
  push Not at h_cov
  rw [jump_of_not_covBy h_cov]
  rcases eq_or_neBot (𝓝[<] t) with h | h
  · rw [leftLim_eq_of_eq_bot _ h, sub_self]
  · rw [leftLim_eq_of_tendsto tendsto_const_nhds, sub_self]

/-- The zero function has no jumps. -/
@[simp]
lemma jump_zero [T2Space E] : Δ (0 : T → E) t = 0 := jump_const 0 t

end Basic

section LeftLim

variable [TopologicalSpace E]

/-- The left limit at a bottom element is the value there. -/
@[simp]
lemma leftLim_bot [OrderBot T] (f : T → E) : Function.leftLim f ⊥ = f ⊥ :=
  leftLim_eq_of_isBot isBot_bot

/-- The left limit of `f` at `t` only depends on the germ of `f` at `𝓝[<] t` and on `f t`. -/
lemma Filter.EventuallyEq.leftLim_eq [TopologicalSpace T] [OrderTopology T] [T2Space E]
    (h : f =ᶠ[𝓝[<] t] g) (ht : f t = g t) :
    Function.leftLim f t = Function.leftLim g t := by
  rcases eq_or_neBot (𝓝[<] t) with h_bot | h_ne
  · rw [leftLim_eq_of_eq_bot _ h_bot, leftLim_eq_of_eq_bot _ h_bot, ht]
  by_cases h_tendsto : ∃ y, Tendsto f (𝓝[<] t) (𝓝 y)
  · obtain ⟨y, hy⟩ := h_tendsto
    rw [leftLim_eq_of_tendsto hy, leftLim_eq_of_tendsto (hy.congr' h)]
  have hg_tendsto : ¬ ∃ y, Tendsto g (𝓝[<] t) (𝓝 y) :=
    fun ⟨y, hy⟩ ↦ h_tendsto ⟨y, hy.congr' h.symm⟩
  rw [leftLim_eq_of_not_tendsto _ h_tendsto, leftLim_eq_of_not_tendsto _ hg_tendsto, ht]

/-- The left limit of `f` at `t` only depends on the values of `f` on `Iic t`. -/
lemma leftLim_congr [T2Space E] (h : ∀ s ≤ t, f s = g s) :
    Function.leftLim f t = Function.leftLim g t := by
  let : TopologicalSpace T := Preorder.topology T
  have : OrderTopology T := ⟨rfl⟩
  exact Filter.EventuallyEq.leftLim_eq
    (eventually_nhdsWithin_of_forall fun s (hs : s < t) ↦ h s hs.le) (h t le_rfl)

/-- The jump of `f` at `t` only depends on the values of `f` on `Iic t`. -/
lemma jump_congr [AddGroup E] [T2Space E] (h : ∀ s ≤ t, f s = g s) : Δ f t = Δ g t := by
  by_cases h_cov : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := h_cov
    rw [jump_of_covBy hs, jump_of_covBy hs, h t le_rfl, h s hs.le]
  · push Not at h_cov
    rw [jump_of_not_covBy h_cov, jump_of_not_covBy h_cov, h t le_rfl, leftLim_congr h]

/-- At a time covering no point, the left limit plus the jump is the value. -/
lemma leftLim_add_jump_of_not_covBy [AddCommGroup E] (h : ∀ s, ¬ s ⋖ t) :
    Function.leftLim f t + Δ f t = f t := by
  rw [jump_of_not_covBy h, add_sub_cancel]

end LeftLim

section Topology

variable [TopologicalSpace T] [OrderTopology T] [TopologicalSpace E]

/-- At a time which is not isolated from the left, the jump is `f t - Function.leftLim f t`. -/
lemma jump_of_nhdsLT_ne_bot [AddGroup E] (h : 𝓝[<] t ≠ ⊥) :
    Δ f t = f t - Function.leftLim f t :=
  jump_of_not_covBy fun _ hs ↦ h hs.nhdsLT

/-- At a time which is not isolated from the left, the left limit plus the jump is the value. -/
lemma leftLim_add_jump_of_ne_bot [AddCommGroup E] (h : 𝓝[<] t ≠ ⊥) :
    Function.leftLim f t + Δ f t = f t :=
  leftLim_add_jump_of_not_covBy fun _ hs ↦ h hs.nhdsLT

/-- At a time which is not isolated from the left, a function converging from the left to its
value has no jump. -/
lemma jump_eq_zero_of_tendsto [AddGroup E] [T2Space E] (h : 𝓝[<] t ≠ ⊥)
    (h' : Tendsto f (𝓝[<] t) (𝓝 (f t))) :
    Δ f t = 0 := by
  have : (𝓝[<] t).NeBot := ⟨h⟩
  rw [jump_of_nhdsLT_ne_bot h, leftLim_eq_of_tendsto h', sub_self]

/-- At a time which is not isolated from the left, a function continuous from the left has no
jump. -/
lemma ContinuousWithinAt.jump_eq_zero [AddGroup E] [T2Space E]
    (h' : 𝓝[<] t ≠ ⊥) (h : ContinuousWithinAt f (Iic t) t) :
    Δ f t = 0 :=
  jump_eq_zero_of_tendsto h' (h.tendsto.mono_left (nhdsWithin_mono _ Iio_subset_Iic_self))

/-- At a time which is not isolated from the left, a continuous function has no jump. -/
lemma ContinuousAt.jump_eq_zero [AddGroup E] [T2Space E] (h' : 𝓝[<] t ≠ ⊥)
    (h : ContinuousAt f t) :
    Δ f t = 0 :=
  h.continuousWithinAt.jump_eq_zero h'

end Topology

/-- A time which covers no point is a bottom element or is not isolated from the left. -/
private lemma isBot_or_nhdsLT_neBot_of_not_covBy [TopologicalSpace T] [OrderTopology T]
    (h : ∀ s, ¬ s ⋖ t) :
    IsBot t ∨ (𝓝[<] t).NeBot := by
  by_cases hb : IsBot t
  · exact .inl hb
  · refine .inr ⟨?_⟩
    rw [ne_eq, nhdsLT_eq_bot_iff, not_or, not_exists]
    exact ⟨hb, h⟩

section JumpAlgebra

variable {F : Type*} [TopologicalSpace E] [TopologicalSpace F]

/-- The jump of a sum of functions with left limits is the sum of the jumps. -/
lemma jump_add [TopologicalSpace T] [OrderTopology T] [AddCommGroup E] [ContinuousAdd E]
    [T2Space E] (hf : ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) (hg : ∃ l, Tendsto g (𝓝[<] t) (𝓝 l)) :
    Δ (f + g) t = Δ f t + Δ g t := by
  by_cases h_cov : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := h_cov
    simp only [jump_of_covBy hs, Pi.add_apply]
    abel
  push Not at h_cov
  rcases isBot_or_nhdsLT_neBot_of_not_covBy h_cov with hb | hne
  · simp [jump_of_isBot hb]
  obtain ⟨l, hl⟩ := hf
  obtain ⟨l', hl'⟩ := hg
  rw [jump_of_not_covBy h_cov, jump_of_not_covBy h_cov, jump_of_not_covBy h_cov,
    leftLim_eq_of_tendsto hl, leftLim_eq_of_tendsto hl',
    leftLim_eq_of_tendsto (f := f + g) (hl.add hl'), Pi.add_apply]
  abel

/-- The jump of `-f` is the opposite of the jump of `f`. -/
lemma jump_neg [AddCommGroup E] [ContinuousNeg E] [T2Space E] : Δ (-f) t = -Δ f t := by
  let : TopologicalSpace T := Preorder.topology T
  have : OrderTopology T := ⟨rfl⟩
  by_cases h_cov : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := h_cov
    simp only [jump_of_covBy hs, Pi.neg_apply]
    abel
  push Not at h_cov
  rcases isBot_or_nhdsLT_neBot_of_not_covBy h_cov with hb | hne
  · simp [jump_of_isBot hb]
  rw [jump_of_not_covBy h_cov, jump_of_not_covBy h_cov]
  by_cases hf : ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)
  · obtain ⟨l, hl⟩ := hf
    rw [leftLim_eq_of_tendsto hl, leftLim_eq_of_tendsto (f := -f) hl.neg, Pi.neg_apply]
    abel
  · have hf' : ¬ ∃ l, Tendsto (-f) (𝓝[<] t) (𝓝 l) :=
      fun ⟨l, hl⟩ ↦ hf ⟨-l, by simpa using hl.neg⟩
    simp [leftLim_eq_of_not_tendsto _ hf, leftLim_eq_of_not_tendsto _ hf']

/-- The jump of a difference of functions with left limits is the difference of the jumps. -/
lemma jump_sub [TopologicalSpace T] [OrderTopology T] [AddCommGroup E] [IsTopologicalAddGroup E]
    [T2Space E] (hf : ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) (hg : ∃ l, Tendsto g (𝓝[<] t) (𝓝 l)) :
    Δ (f - g) t = Δ f t - Δ g t := by
  obtain ⟨l', hl'⟩ := hg
  rw [sub_eq_add_neg, jump_add (g := -g) hf ⟨-l', hl'.neg⟩, jump_neg, sub_eq_add_neg]

/-- The jump of a finite sum of functions with left limits is the sum of the jumps. -/
lemma jump_finsetSum [TopologicalSpace T] [OrderTopology T] [AddCommGroup E] [ContinuousAdd E]
    [T2Space E] {ι : Type*} {s : Finset ι} {f : ι → T → E}
    (hf : ∀ i ∈ s, ∃ l, Tendsto (f i) (𝓝[<] t) (𝓝 l)) :
    Δ (fun u ↦ ∑ i ∈ s, f i u) t = ∑ i ∈ s, Δ (f i) t := by
  classical
  choose! l hl using hf
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    have h_lim : ∃ l', Tendsto (fun u ↦ ∑ j ∈ s, f j u) (𝓝[<] t) (𝓝 l') :=
      ⟨_, tendsto_finsetSum _ fun j hj ↦ hl j (Finset.mem_insert_of_mem hj)⟩
    simp_rw [Finset.sum_insert his]
    rw [show (fun u ↦ f i u + ∑ j ∈ s, f j u) = f i + fun u ↦ ∑ j ∈ s, f j u from rfl,
      jump_add ⟨_, hl i (Finset.mem_insert_self i s)⟩ h_lim,
      ih fun j hj ↦ hl j (Finset.mem_insert_of_mem hj)]

/-- The jump commutes with continuous linear maps, for functions with left limits. -/
lemma ContinuousLinearMap.jump_comp [TopologicalSpace T] [OrderTopology T] {R : Type*} [Semiring R]
    [AddCommGroup E] [Module R E] [T2Space E] [AddCommGroup F] [Module R F] [T2Space F]
    (L : E →L[R] F) (hf : ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) :
    Δ (fun u ↦ L (f u)) t = L (Δ f t) := by
  by_cases h_cov : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := h_cov
    simp [jump_of_covBy hs]
  push Not at h_cov
  rcases isBot_or_nhdsLT_neBot_of_not_covBy h_cov with hb | hne
  · simp [jump_of_isBot hb]
  obtain ⟨l, hl⟩ := hf
  rw [jump_of_not_covBy h_cov, jump_of_not_covBy h_cov, leftLim_eq_of_tendsto hl,
    leftLim_eq_of_tendsto (f := fun u ↦ L (f u)) ((L.continuous.tendsto l).comp hl), map_sub]

/-- A function with a left limit at `t` and no jump at `t` is continuous from the left at `t`. -/
lemma continuousWithinAt_Iic_of_jump_eq_zero [TopologicalSpace T] [OrderTopology T] [AddGroup E]
    [T2Space E] (hf : ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) (h : Δ f t = 0) :
    ContinuousWithinAt f (Iic t) t := by
  rw [← continuousWithinAt_Iio_iff_Iic, ContinuousWithinAt]
  by_cases h_cov : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := h_cov
    rw [hs.nhdsLT]
    exact tendsto_bot
  push Not at h_cov
  rcases isBot_or_nhdsLT_neBot_of_not_covBy h_cov with hb | hne
  · rw [nhdsLT_eq_bot_iff.2 (.inl hb)]
    exact tendsto_bot
  obtain ⟨l, hl⟩ := hf
  rw [jump_of_not_covBy h_cov, leftLim_eq_of_tendsto hl, sub_eq_zero] at h
  rwa [h]

/-- If `f` has a left limit at `t`, so does `s ↦ f (min a s)`. -/
lemma exists_tendsto_nhdsLT_comp_min [TopologicalSpace T] [OrderTopology T] (a : T)
    (hf : ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) :
    ∃ l, Tendsto (fun s ↦ f (min a s)) (𝓝[<] t) (𝓝 l) := by
  rcases le_or_gt t a with hta | hat
  · obtain ⟨l, hl⟩ := hf
    refine ⟨l, hl.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
    rw [min_eq_right (hs.trans_le hta).le]
  · refine ⟨f a, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsLT hat] with s hs
    rw [min_eq_left hs.1.le]

/-- The jump of `s ↦ f (min a s)` at `t` is the jump of `f` if `t ≤ a`, and `0` otherwise. -/
lemma jump_comp_min [AddGroup E] [T2Space E] (a : T) :
    Δ (fun s ↦ f (min a s)) t = if t ≤ a then Δ f t else 0 := by
  let : TopologicalSpace T := Preorder.topology T
  have : OrderTopology T := ⟨rfl⟩
  split_ifs with hta
  · exact jump_congr fun s hs ↦ by rw [min_eq_right (hs.trans hta)]
  push Not at hta
  by_cases h_cov : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := h_cov
    rw [jump_of_covBy hs, min_eq_left hta.le, min_eq_left (hs.le_of_lt hta), sub_self]
  push Not at h_cov
  rcases isBot_or_nhdsLT_neBot_of_not_covBy h_cov with hb | hne
  · exact jump_of_isBot hb
  have h_lim : Tendsto (fun s ↦ f (min a s)) (𝓝[<] t) (𝓝 (f a)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hta] with s hs
    rw [min_eq_left hs.1.le]
  rw [jump_of_not_covBy h_cov, leftLim_eq_of_tendsto h_lim, min_eq_left hta.le, sub_self]

/-- The jump of `g ∘ f` for a continuous `g` and a function `f` with a left limit at `t` is
`g (f t) - g (f t - Δ f t)`, where `f t - Δ f t` is the left value of `f` at `t`. -/
lemma jump_comp_of_continuous [TopologicalSpace T] [OrderTopology T] [AddCommGroup E] [T2Space E]
    [AddGroup F] [T2Space F] {g : E → F} (hg : Continuous g)
    (hf : ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) :
    Δ (fun s ↦ g (f s)) t = g (f t) - g (f t - Δ f t) := by
  by_cases h_cov : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := h_cov
    rw [jump_of_covBy hs, jump_of_covBy hs, sub_sub_cancel]
  push Not at h_cov
  rcases isBot_or_nhdsLT_neBot_of_not_covBy h_cov with hb | hne
  · simp [jump_of_isBot hb]
  obtain ⟨l, hl⟩ := hf
  rw [jump_of_not_covBy h_cov, jump_of_not_covBy h_cov, sub_sub_cancel, leftLim_eq_of_tendsto hl,
    leftLim_eq_of_tendsto (f := fun s ↦ g (f s)) ((hg.tendsto l).comp hl)]

end JumpAlgebra

section UniformLimit

variable [TopologicalSpace T] [OrderTopology T] [UniformSpace E] [AddGroup E] [T2Space E]

/-- A uniform limit of functions which have left limits and no jump at `t` has no jump at `t`. -/
lemma jump_eq_zero_of_tendstoUniformly {κ : Type*} {p : Filter κ} [p.NeBot] {F : κ → T → E}
    (hF : TendstoUniformly F f p) (hF_lim : ∀ n, ∃ l, Tendsto (F n) (𝓝[<] t) (𝓝 l))
    (hF_jump : ∀ n, Δ (F n) t = 0) :
    Δ f t = 0 := by
  by_cases h_cov : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := h_cov
    rw [jump_of_covBy hs, sub_eq_zero]
    refine tendsto_nhds_unique (hF.tendsto_at t) ((hF.tendsto_at s).congr fun n ↦ ?_)
    have := hF_jump n
    rwa [jump_of_covBy hs, sub_eq_zero, eq_comm] at this
  push Not at h_cov
  rcases isBot_or_nhdsLT_neBot_of_not_covBy h_cov with hb | hne
  · exact jump_of_isBot hb
  have hcont : ContinuousWithinAt f (Iic t) t := by
    refine continuousWithinAt_of_locally_uniform_approx_of_continuousWithinAt self_mem_Iic
      fun u hu ↦ ?_
    obtain ⟨n, hn⟩ := (hF u hu).exists
    exact ⟨univ, univ_mem, F n,
      continuousWithinAt_Iic_of_jump_eq_zero (hF_lim n) (hF_jump n), fun y _ ↦ hn y⟩
  exact hcont.jump_eq_zero hne.ne

end UniformLimit

section JumpBounds

/-! ### Bounds on jumps and jumps of uniform limits -/

variable [NormedAddCommGroup E]

/-- A function bounded by `C` on `Iic t` has a jump at `t` of norm at most `2 * C`. -/
lemma norm_jump_le {C : ℝ} (h : ∀ s ≤ t, ‖g s‖ ≤ C) : ‖Δ g t‖ ≤ 2 * C := by
  let : TopologicalSpace T := Preorder.topology T
  have : OrderTopology T := ⟨rfl⟩
  have h_left : ‖Function.leftLim g t‖ ≤ C := by
    rcases eq_or_neBot (𝓝[<] t) with hne | hne
    · rw [leftLim_eq_of_eq_bot _ hne]
      exact h t le_rfl
    by_cases hlim : ∃ l, Tendsto g (𝓝[<] t) (𝓝 l)
    · obtain ⟨l, hl⟩ := hlim
      rw [leftLim_eq_of_tendsto hl]
      refine le_of_tendsto hl.norm ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : s < t) using h s hs.le
    · rw [leftLim_eq_of_not_tendsto _ hlim]
      exact h t le_rfl
  have h_sub (a b : E) (ha : ‖a‖ ≤ C) (hb : ‖b‖ ≤ C) : ‖a - b‖ ≤ 2 * C := by
    linarith [norm_sub_le a b]
  by_cases h_cov : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := h_cov
    rw [jump_of_covBy hs]
    exact h_sub _ _ (h t le_rfl) (h s hs.le)
  · push Not at h_cov
    rw [jump_of_not_covBy h_cov]
    exact h_sub _ _ (h t le_rfl) h_left

variable [TopologicalSpace T] [OrderTopology T]

/-- The jump of a function with a left limit at `t` is bounded by twice the supremum of its norm
on `Iic t`. -/
lemma eNorm_jump_le (hf : ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) :
    ‖Δ f t‖ₑ ≤ 2 * ⨆ s ≤ t, ‖f s‖ₑ := by
  set S := ⨆ s ≤ t, ‖f s‖ₑ
  have hS (s : T) (hs : s ≤ t) : ‖f s‖ₑ ≤ S := le_iSup₂ (f := fun s _ ↦ ‖f s‖ₑ) s hs
  have h_sub (a b : E) (ha : ‖a‖ₑ ≤ S) (hb : ‖b‖ₑ ≤ S) : ‖a - b‖ₑ ≤ 2 * S := by
    rw [two_mul]
    exact eNorm_sub_le.trans (add_le_add ha hb)
  by_cases h_cov : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := h_cov
    rw [jump_of_covBy hs]
    exact h_sub _ _ (hS t le_rfl) (hS s hs.le)
  push Not at h_cov
  rw [jump_of_not_covBy h_cov]
  refine h_sub _ _ (hS t le_rfl) ?_
  rcases eq_or_neBot (𝓝[<] t) with h | h
  · rw [leftLim_eq_of_eq_bot _ h]
    exact hS t le_rfl
  · exact le_of_tendsto (tendsto_leftLim_of_tendsto hf).eNorm
      (eventually_nhdsWithin_of_forall fun s (hs : s < t) ↦ hS s hs.le)

/-- The left value `f t - Δ f t` of a function with a left limit at `t` is bounded by the supremum
of the norms of the values of `f`. -/
lemma eNorm_sub_jump_le_iSup (hf : ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) :
    ‖f t - Δ f t‖ₑ ≤ ⨆ s, ‖f s‖ₑ := by
  by_cases h_cov : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := h_cov
    rw [jump_of_covBy hs, sub_sub_cancel]
    exact le_iSup (fun s ↦ ‖f s‖ₑ) s
  push Not at h_cov
  rcases isBot_or_nhdsLT_neBot_of_not_covBy h_cov with hb | hne
  · rw [jump_of_isBot hb, sub_zero]
    exact le_iSup (fun s ↦ ‖f s‖ₑ) t
  obtain ⟨l, hl⟩ := hf
  rw [jump_of_not_covBy h_cov, sub_sub_cancel, leftLim_eq_of_tendsto hl]
  exact le_of_tendsto' hl.eNorm fun s ↦ le_iSup (fun s ↦ ‖f s‖ₑ) s

/-- If functions with left limits at `t` converge to `f` uniformly on `Iic t`, and `f` has a left
limit at `t`, then their jumps at `t` converge to the jump of `f` at `t`. -/
lemma tendsto_jump_of_tendstoUniformlyOn {κ : Type*} {p : Filter κ} {F : κ → T → E}
    (hF : TendstoUniformlyOn F f p (Iic t))
    (hF_lim : ∀ᶠ n in p, ∃ l, Tendsto (F n) (𝓝[<] t) (𝓝 l))
    (hf : ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) :
    Tendsto (fun n ↦ Δ (F n) t) p (𝓝 (Δ f t)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hF (ε / 3) (by positivity), hF_lim]
    with n hn hn_lim
  rw [dist_eq_norm, ← jump_sub hn_lim hf]
  refine (norm_jump_le (C := ε / 3) fun s hs ↦ ?_).trans_lt (by linarith)
  rw [Pi.sub_apply, ← dist_eq_norm, dist_comm]
  exact (hn s hs).le

end JumpBounds

section Monotone

/-! ### Jumps of monotone real functions -/

/-- The jumps of a monotone real function are nonnegative. -/
lemma jump_nonneg_of_monotone {f : T → ℝ} (hf : Monotone f) : 0 ≤ Δ f t := by
  by_cases h_cov : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := h_cov
    rw [jump_of_covBy hs, sub_nonneg]
    exact hf hs.le
  push Not at h_cov
  rw [jump_of_not_covBy h_cov, sub_nonneg]
  exact hf.leftLim_le le_rfl

/-- For a monotone real function, the left value `g a - Δ g a` at `a` dominates the values strictly
before `a`. -/
lemma le_sub_jump_of_monotone {g : T → ℝ} (hg : Monotone g) {x a : T} (hxa : x < a) :
    g x ≤ g a - Δ g a := by
  by_cases h_cov : ∃ s, s ⋖ a
  · obtain ⟨s, hs⟩ := h_cov
    rw [jump_of_covBy hs, sub_sub_cancel]
    exact hg (hs.le_of_lt hxa)
  push Not at h_cov
  rw [jump_of_not_covBy h_cov, sub_sub_cancel]
  exact hg.le_leftLim hxa

/-- If `f b + c ≤ f a` for all `b < a` and `a ≠ ⊥`, then the jump of the monotone real function `f`
at `a` is at least `c`. -/
lemma le_jump_of_forall_lt [OrderBot T] {f : T → ℝ} (hf : Monotone f) {a : T} (ha : a ≠ ⊥) {c : ℝ}
    (hc : ∀ b < a, f b + c ≤ f a) :
    c ≤ Δ f a := by
  let : TopologicalSpace T := Preorder.topology T
  have : OrderTopology T := ⟨rfl⟩
  by_cases h : ∃ b, b ⋖ a
  · obtain ⟨b, hb⟩ := h
    rw [jump_of_covBy hb]
    linarith [hc b hb.lt]
  push Not at h
  have h_ne : (𝓝[<] a).NeBot :=
    (isBot_or_nhdsLT_neBot_of_not_covBy h).resolve_left fun h_bot ↦ ha h_bot.eq_bot
  have h_le : Function.leftLim f a ≤ f a - c :=
    le_of_tendsto (hf.tendsto_leftLim a)
      (eventually_nhdsWithin_of_forall fun b hb ↦ by linarith [hc b hb])
  rw [jump_of_not_covBy h]
  linarith

end Monotone

/-- A function which vanishes at `⊥` and before `t`, and has no jump at `t`, vanishes at `t`. -/
lemma eq_zero_of_jump_eq_zero [OrderBot T] [TopologicalSpace E] [AddGroup E] [T2Space E]
    (h : ∀ s < t, g s = 0) (hj : Δ g t = 0) (hbot : g ⊥ = 0) :
    g t = 0 := by
  let : TopologicalSpace T := Preorder.topology T
  have : OrderTopology T := ⟨rfl⟩
  by_cases h_cov : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := h_cov
    rwa [jump_of_covBy hs, h s hs.lt, sub_zero] at hj
  push Not at h_cov
  rcases isBot_or_nhdsLT_neBot_of_not_covBy h_cov with hb | hne
  · rwa [hb.eq_bot]
  have h_lim : Tendsto g (𝓝[<] t) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs using (h s hs).symm
  rwa [jump_of_not_covBy h_cov, leftLim_eq_of_tendsto h_lim, sub_zero] at hj
