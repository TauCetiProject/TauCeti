/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Path
public import TauCeti.Topology.Path.Extend.Real

/-!
# The homotopy class of the path traced by a curve on the real line

A continuous curve `g : ℝ → X` with limits at `±∞` traces a path between its limits
(`Path.ofTendstoAtBotAtTop`). Its homotopy class does not depend on the parametrization of the
curve: if `g` runs along a path `p`, that is `g t = p (φ t)` for a continuous `φ : ℝ → [0, 1]`
going from `0` to `1`, then the path traced by `g` is homotopic to `p`
(`Path.homotopic_ofTendstoAtBotAtTop`). In particular the translates of a curve trace homotopic
paths (`Path.homotopic_ofTendstoAtBotAtTop_comp_add_right`).
-/

public section

open Filter Set Topology
open scoped unitInterval

namespace Path

variable {X : Type*} [TopologicalSpace X] {a b : X} {g : ℝ → X}

/-- **A curve running along a path traces the path up to homotopy.** If `g t = p (φ t)` for a path
`p` from `a` to `b` and a continuous map `φ : ℝ → [0, 1]` with limits `0` at `-∞` and `1` at `+∞`,
then `p` is homotopic to the path traced by `g`, which is `p` reparametrized by the path traced
by `φ`. -/
theorem homotopic_ofTendstoAtBotAtTop (p : Path a b) {φ : ℝ → I} (hφ : Continuous φ)
    (h₀ : Tendsto φ atBot (𝓝 0)) (h₁ : Tendsto φ atTop (𝓝 1)) (hg : Continuous g)
    (ha : Tendsto g atBot (𝓝 a)) (hb : Tendsto g atTop (𝓝 b)) (hgφ : ∀ t, g t = p (φ t)) :
    p.Homotopic (ofTendstoAtBotAtTop hg ha hb) := by
  set ρ := ofTendstoAtBotAtTop hφ h₀ h₁
  have hρ : p.reparam ρ ρ.continuous ρ.source ρ.target = ofTendstoAtBotAtTop hg ha hb := by
    ext s
    rcases unitInterval.eq_zero_or_eq_one_or_exists_sigmoid_eq s with rfl | rfl | ⟨t, rfl⟩ <;>
      simp [ρ, hgφ]
  exact ⟨(Path.Homotopy.reparam p ρ ρ.continuous ρ.source ρ.target).cast rfl hρ⟩

/-- **The translates of a curve trace homotopic paths.** -/
theorem homotopic_ofTendstoAtBotAtTop_comp_add_right (c : ℝ) (hg : Continuous g)
    (ha : Tendsto g atBot (𝓝 a)) (hb : Tendsto g atTop (𝓝 b)) {g' : ℝ → X} (hg' : Continuous g')
    (ha' : Tendsto g' atBot (𝓝 a)) (hb' : Tendsto g' atTop (𝓝 b)) (h : ∀ t, g' t = g (t + c)) :
    (ofTendstoAtBotAtTop hg ha hb).Homotopic (ofTendstoAtBotAtTop hg' ha' hb') :=
  homotopic_ofTendstoAtBotAtTop _
    (unitInterval.continuous_sigmoid.comp (continuous_id.add continuous_const))
    (unitInterval.tendsto_sigmoid_atBot.comp (tendsto_atBot_add_const_right _ c tendsto_id))
    (unitInterval.tendsto_sigmoid_atTop.comp (tendsto_atTop_add_const_right _ c tendsto_id))
    hg' ha' hb' fun t ↦ by simp [h]

end Path
