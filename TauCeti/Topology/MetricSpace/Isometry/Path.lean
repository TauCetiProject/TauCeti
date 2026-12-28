/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.Path
public import TauCeti.Topology.UnitInterval.Basic
import Mathlib.Analysis.Normed.Field.Basic

/-!
# The path along an isometry of an interval

An isometry `f` from `[0, d(a, b)]` to a pseudometric space with `f 0 = a` and `f (d(a, b)) = b`,
run at constant speed, is a path from `a` to `b` on `[0, 1]`.

## Main definitions

* `Isometry.toPath`: the path `t ↦ f (t * d(a, b))` from `a` to `b`.

## Main results

* `Isometry.coe_toPath`: this path is `f` after the interpolation from `0` to `d(a, b)`.
* `Isometry.dist_toPath`: this path has constant speed `d(a, b)`.
* `Isometry.range_toPath`: this path has the same range as `f`.
* `Isometry.toPath_eq_refl`: for `a = b` this path is the constant path.
* `Isometry.injective_toPath_iff`: this path is injective if and only if `a ≠ b`.
-/

public section

open Set

variable {X : Type*} [PseudoMetricSpace X] {a b : X} {f : Icc (0 : ℝ) (dist a b) → X}

/-- An isometry `f : [0, d(a, b)] → X` from `a` to `b` as a path run at constant speed:
`t ↦ f (t * d(a, b))` on `[0, 1]`. -/
noncomputable def Isometry.toPath (hf : Isometry f)
    (hf0 : f ⟨0, left_mem_Icc.2 dist_nonneg⟩ = a)
    (hf1 : f ⟨dist a b, right_mem_Icc.2 dist_nonneg⟩ = b) : Path a b where
  toFun t := f ⟨t * dist a b, unitInterval.coe_mul_mem_Icc t dist_nonneg⟩
  continuous_toFun := hf.continuous.comp (by fun_prop)
  source' := by simpa using hf0
  target' := by simpa using hf1

/-- The path along an isometry `f` from `a` to `b` is at `f (t * d(a, b))` at time `t`. -/
@[simp]
theorem Isometry.toPath_apply (hf : Isometry f)
    (hf0 : f ⟨0, left_mem_Icc.2 dist_nonneg⟩ = a)
    (hf1 : f ⟨dist a b, right_mem_Icc.2 dist_nonneg⟩ = b) (t : unitInterval) :
    hf.toPath hf0 hf1 t = f ⟨t * dist a b, unitInterval.coe_mul_mem_Icc t dist_nonneg⟩ :=
  (rfl)

/-- The path along an isometry from `a` to `b` has constant speed `d(a, b)`: its positions at times
`s` and `t` are at distance `|s - t| * d(a, b)`. This is used by `simp` before
`Isometry.toPath_apply` rewrites the two positions. -/
@[simp↓]
theorem Isometry.dist_toPath (hf : Isometry f)
    (hf0 : f ⟨0, left_mem_Icc.2 dist_nonneg⟩ = a)
    (hf1 : f ⟨dist a b, right_mem_Icc.2 dist_nonneg⟩ = b) (s t : unitInterval) :
    dist (hf.toPath hf0 hf1 s) (hf.toPath hf0 hf1 t) = |(s : ℝ) - t| * dist a b := by
  rw [toPath_apply, toPath_apply, hf.dist_eq, Subtype.dist_eq, dist_mul_right₀, Real.dist_eq,
    Real.norm_of_nonneg dist_nonneg]

/-- The path along an isometry `f` from `a` to `b` is `f` after the interpolation from `0` to
`d(a, b)`. -/
theorem Isometry.coe_toPath (hf : Isometry f)
    (hf0 : f ⟨0, left_mem_Icc.2 dist_nonneg⟩ = a)
    (hf1 : f ⟨dist a b, right_mem_Icc.2 dist_nonneg⟩ = b) :
    ⇑(hf.toPath hf0 hf1) = f ∘ Icc.convexComb ⟨0, left_mem_Icc.2 dist_nonneg⟩
      ⟨dist a b, right_mem_Icc.2 dist_nonneg⟩ := by
  ext t
  simp [Icc.convexComb]

/-- The path along an isometry `f` from `a` to `b` has the same range as `f`. If `d(a, b) = 0`, this
range is `{a}`. -/
@[simp]
theorem Isometry.range_toPath (hf : Isometry f)
    (hf0 : f ⟨0, left_mem_Icc.2 dist_nonneg⟩ = a)
    (hf1 : f ⟨dist a b, right_mem_Icc.2 dist_nonneg⟩ = b) :
    range (hf.toPath hf0 hf1) = range f := by
  rw [hf.coe_toPath]
  exact Function.Surjective.range_comp
    (fun s ↦ ⟨_, (Icc.eq_convexComb (y := s) s.property.1 s.property.2).symm⟩) f

-- Not a simp lemma: it would rewrite the path before `Isometry.range_toPath` and
-- `Isometry.injective_toPath_iff`, which also cover this case, can be applied.
/-- The path along an isometry from `a` to `a`, whose domain `[0, d(a, a)]` is a point, is the
constant path. -/
theorem Isometry.toPath_eq_refl {f : Icc (0 : ℝ) (dist a a) → X} (hf : Isometry f)
    (hf0 : f ⟨0, left_mem_Icc.2 dist_nonneg⟩ = a)
    (hf1 : f ⟨dist a a, right_mem_Icc.2 dist_nonneg⟩ = a) :
    hf.toPath hf0 hf1 = Path.refl a := by
  ext t
  simpa using hf0

/-- The path along an isometry from `a` to `b` is injective if and only if `a ≠ b`. For `a = b` it
is constant, by `Isometry.toPath_eq_refl`. -/
@[simp]
theorem Isometry.injective_toPath_iff (hf : Isometry f)
    (hf0 : f ⟨0, left_mem_Icc.2 dist_nonneg⟩ = a)
    (hf1 : f ⟨dist a b, right_mem_Icc.2 dist_nonneg⟩ = b) :
    Function.Injective (hf.toPath hf0 hf1) ↔ a ≠ b := by
  refine ⟨?_, fun hab ↦ ?_⟩
  · rintro h rfl
    rw [hf.toPath_eq_refl] at h
    exact Function.not_injective_const (α := unitInterval) (b := a) h
  · rw [hf.coe_toPath]
    exact hf.injective.comp <| Icc.convexComb_injective fun h ↦
      hab (hf0.symm.trans ((congrArg f h).trans hf1))
