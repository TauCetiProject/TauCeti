/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Sigmoid
public import TauCeti.Topology.Path.Extend.Ioo

/-!
# The path traced by a curve on the real line with limits at both ends

A continuous curve `g : ℝ → X` which converges to `a` at `-∞` and to `b` at `+∞` traverses a path
from `a` to `b` (`Path.ofTendstoAtBotAtTop`): read `g` along the logit `s ↦ log (s / (1 - s))`,
which maps the open unit interval increasingly onto the real line, and complete it by the two
limits. Its inverse is the sigmoid, so the path passes through `g t` at the parameter
`unitInterval.sigmoid t` (`Path.ofTendstoAtBotAtTop_apply_sigmoid`). This is how a trajectory or a
family of loops parametrized by the whole real line, such as the loops of a Floer cylinder between
its two asymptotic orbits, becomes a path or a homotopy.

The construction is `Path.ofContinuousOnIoo` on `(0, 1)` composed with the logit. It asks nothing of
`X` beyond a topology: the endpoints are given, not recovered as limits.

## Main declarations

* `Path.ofTendstoAtBotAtTop`: the path traced by a curve on the real line with limits at `±∞`.
* `Path.ofTendstoAtBotAtTop_apply_of_mem_Ioo`, `Path.ofTendstoAtBotAtTop_apply_sigmoid`: its values
  on the interior of the unit interval.
* `Path.ofTendstoAtBotAtTop_eq_refl`: a constant curve traces the constant path.
* `Path.range_ofTendstoAtBotAtTop`, `Path.ofTendstoAtBotAtTop_injective`: its range is the curve
  together with its two ends, and it is injective, so its range is an arc, when the curve is
  injective and its two ends are distinct and not on the curve.
* `Path.ofTendstoAtBotAtTop_comp_apply`: the path traced by `g ∘ φ` is the path traced by `g`, read
  along the path traced by `sigmoid ∘ φ`.
-/

public section

open Filter Set Topology
open scoped unitInterval

namespace Path

variable {X : Type*} [TopologicalSpace X] {a b : X} {g : ℝ → X}

/-- **The path traced by a curve on the real line with limits at both ends.** If `g` is continuous
and tends to `a` at `-∞` and to `b` at `+∞`, it traverses a path from `a` to `b`: at `s ∈ (0, 1)`
the path is `g (log (s / (1 - s)))` (`Path.ofTendstoAtBotAtTop_apply_of_mem_Ioo`), so it passes
through `g t` at `unitInterval.sigmoid t` (`Path.ofTendstoAtBotAtTop_apply_sigmoid`), and its ends
are the two limits. -/
noncomputable def ofTendstoAtBotAtTop (hg : Continuous g) (ha : Tendsto g atBot (𝓝 a))
    (hb : Tendsto g atTop (𝓝 b)) : Path a b :=
  Path.ofContinuousOnIoo zero_lt_one (hg.comp_continuousOn Real.continuousOn_log_div_one_sub)
    (ha.comp Real.tendsto_log_div_one_sub_nhdsGT_zero)
    (hb.comp Real.tendsto_log_div_one_sub_nhdsLT_one)

/-- On the interior of the unit interval, the path traced by `g` is `g` read along the logit. -/
theorem ofTendstoAtBotAtTop_apply_of_mem_Ioo (hg : Continuous g) (ha : Tendsto g atBot (𝓝 a))
    (hb : Tendsto g atTop (𝓝 b)) {s : I} (hs : s ∈ Ioo (0 : I) 1) :
    ofTendstoAtBotAtTop hg ha hb s = g (Real.log (s / (1 - s))) := by
  rw [ofTendstoAtBotAtTop, ofContinuousOnIoo_apply_of_mem_Ioo _ _ _ _ hs]
  simp [AffineMap.lineMap_apply_ring]

/-- **The path traced by `g` passes through `g t` at the sigmoid of `t`.** -/
@[simp]
theorem ofTendstoAtBotAtTop_apply_sigmoid (hg : Continuous g) (ha : Tendsto g atBot (𝓝 a))
    (hb : Tendsto g atTop (𝓝 b)) (t : ℝ) :
    ofTendstoAtBotAtTop hg ha hb (unitInterval.sigmoid t) = g t := by
  rw [ofTendstoAtBotAtTop_apply_of_mem_Ioo hg ha hb
    ⟨unitInterval.sigmoid_pos t, unitInterval.sigmoid_lt_one t⟩]
  exact congrArg g (Real.log_sigmoid_div_one_sub t)

/-- **A constant curve traces the constant path.** -/
theorem ofTendstoAtBotAtTop_eq_refl (hg : Continuous g) (ha : Tendsto g atBot (𝓝 a))
    (ha' : Tendsto g atTop (𝓝 a)) (hga : ∀ t, g t = a) :
    ofTendstoAtBotAtTop hg ha ha' = Path.refl a := by
  ext s
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (x := s) ⟨unitInterval.nonneg', unitInterval.le_one'⟩
    with rfl | rfl | hs
  · simp
  · simp
  rw [ofTendstoAtBotAtTop_apply_of_mem_Ioo _ _ _ hs, hga, refl_apply]

/-- **The range of the path traced by `g`** consists of its two ends and the values of `g`. -/
theorem range_ofTendstoAtBotAtTop (hg : Continuous g) (ha : Tendsto g atBot (𝓝 a))
    (hb : Tendsto g atTop (𝓝 b)) :
    range (ofTendstoAtBotAtTop hg ha hb) = insert a (insert b (range g)) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨s, rfl⟩
    rcases unitInterval.eq_zero_or_eq_one_or_exists_sigmoid_eq s with rfl | rfl | ⟨t, rfl⟩ <;> simp
  · rintro _ (rfl | rfl | ⟨t, rfl⟩)
    · exact ⟨0, Path.source _⟩
    · exact ⟨1, Path.target _⟩
    · exact ⟨_, ofTendstoAtBotAtTop_apply_sigmoid hg ha hb t⟩

/-- **The path traced by an injective curve is injective** when its two ends are distinct and are
not values of the curve. -/
theorem ofTendstoAtBotAtTop_injective (hg : Continuous g) (ha : Tendsto g atBot (𝓝 a))
    (hb : Tendsto g atTop (𝓝 b)) (hinj : Function.Injective g) (hag : a ∉ range g)
    (hbg : b ∉ range g) (hab : a ≠ b) : Function.Injective (ofTendstoAtBotAtTop hg ha hb) := by
  intro s s' h
  rcases unitInterval.eq_zero_or_eq_one_or_exists_sigmoid_eq s with rfl | rfl | ⟨t, rfl⟩ <;>
    rcases unitInterval.eq_zero_or_eq_one_or_exists_sigmoid_eq s' with rfl | rfl | ⟨t', rfl⟩ <;>
    simp only [Path.source, Path.target, ofTendstoAtBotAtTop_apply_sigmoid] at h
  all_goals first
    | rfl
    | exact (hab h).elim
    | exact (hab h.symm).elim
    | exact (hag ⟨_, h.symm⟩).elim
    | exact (hag ⟨_, h⟩).elim
    | exact (hbg ⟨_, h.symm⟩).elim
    | exact (hbg ⟨_, h⟩).elim
    | rw [hinj h]

/-- **Reading a curve through a change of the real variable.** Let `g' = g ∘ φ` for a map
`φ : ℝ → ℝ`, and let `ρ` be the path in the unit interval traced by `s ↦ sigmoid (φ s)`, from its
limit `α` at `-∞` to its limit `β` at `+∞`. If the path traced by `g` passes at `α` and `β` through
the limits `a'` and `b'` of `g'`, then the path traced by `g'` is the path traced by `g`, read along
`ρ`. For instance a translation `φ s = s + c` gives a path `ρ` from `0` to `1`, and a truncation
`φ s = min s L` a path from `0` to `sigmoid L`. -/
theorem ofTendstoAtBotAtTop_comp_apply {g' : ℝ → X} {φ : ℝ → ℝ} {a' b' : X} {α β : I}
    (hg : Continuous g) (ha : Tendsto g atBot (𝓝 a)) (hb : Tendsto g atTop (𝓝 b))
    (hg' : Continuous g') (ha' : Tendsto g' atBot (𝓝 a')) (hb' : Tendsto g' atTop (𝓝 b'))
    (hρ : Continuous fun s ↦ unitInterval.sigmoid (φ s))
    (hα : Tendsto (fun s ↦ unitInterval.sigmoid (φ s)) atBot (𝓝 α))
    (hβ : Tendsto (fun s ↦ unitInterval.sigmoid (φ s)) atTop (𝓝 β)) (hgφ : ∀ s, g' s = g (φ s))
    (hα' : ofTendstoAtBotAtTop hg ha hb α = a') (hβ' : ofTendstoAtBotAtTop hg ha hb β = b')
    (s : I) :
    ofTendstoAtBotAtTop hg' ha' hb' s =
      ofTendstoAtBotAtTop hg ha hb (ofTendstoAtBotAtTop hρ hα hβ s) := by
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (x := s) ⟨unitInterval.nonneg', unitInterval.le_one'⟩
    with rfl | rfl | hs
  · simp [hα']
  · simp [hβ']
  rw [ofTendstoAtBotAtTop_apply_of_mem_Ioo _ _ _ hs, ofTendstoAtBotAtTop_apply_of_mem_Ioo _ _ _ hs,
    ofTendstoAtBotAtTop_apply_sigmoid, hgφ]

end Path
