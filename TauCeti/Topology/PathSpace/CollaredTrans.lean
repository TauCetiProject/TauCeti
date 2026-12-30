/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import TauCeti.AlgebraicTopology.FundamentalGroupoid.Basic
public import TauCeti.Topology.PathSpace.Prepend
public import TauCeti.Topology.UnitInterval.SmoothTransition
import TauCeti.Geometry.Manifold.ContMDiff.Curve
import TauCeti.Topology.Path.Map

/-!
# Collared concatenation of paths

The concatenation `γ₁.trans γ₂` of two paths runs through each of them at double speed, so even
when `γ₁` and `γ₂` are smooth it is in general not smooth where they meet, nor, for loops, where it
closes up. The **collared concatenation** `Path.collaredTrans γ₁ γ₂` reparametrizes it by the map
`Path.collaredTransReparam` of the unit interval: it runs through `γ₁` as `t ↦ γ₁ (β (6 t - 1))` on
`[0, 1/2]` and through `γ₂` as `t ↦ γ₂ (β (6 t - 4))` on `[1/2, 1]`, with
`β = Real.smoothTransition` (`Path.collaredTrans_apply_of_le`, `Path.collaredTrans_apply_of_lt`).
So it rests at its start, at the junction and at its end on the collars `[0, 1/6]`, `[1/3, 2/3]`
and `[5/6, 1]`, and the collared concatenation of two smooth loops based at a point is smooth as a
periodic map. The collared concatenation of two constant paths is constant
(`Path.collaredTrans_refl`). On the two halves `t ↦ t / 2` and `t ↦ (1 + t) / 2` of the unit
interval it runs through `γ₁` and `γ₂` along `t ↦ β (3 t - 1)`
(`Path.collaredTrans_apply_half_left`, `Path.collaredTrans_apply_half_right`). The same holds for
a map `g` of the unit interval given by these formulas with maps `g₁` and `g₂` of the unit interval
in place of `γ₁` and `γ₂`, such as a frame along the collared concatenation: on the first half if
`g t = g₁ (β (6 t - 1))` for `t ≤ 1 / 2` (`TauCeti.apply_half_left_of_collaredTrans_shape`), and on
the second half if moreover `g t = g₂ (β (6 t - 4))` for `1 / 2 < t` and `g₁ 1 = g₂ 0`
(`TauCeti.apply_half_right_of_collaredTrans_shape`).

For loops `a` and `b` based at one point, a `1`-periodic curve which runs along `a.collaredTrans b`
runs along `b.collaredTrans a` half a period later (`Path.collaredTrans_apply_eq_of_periodic`).

Being a reparametrization, the collared concatenation is joined to the concatenation by the
straight-line reparametrization homotopy `Path.reparamHomotopy`, which is continuous on the whole
path space. Its trace at `γ₁.trans γ₂` is the path of paths `Path.collaredTransPath γ₁ γ₂`, which
commutes with pointwise images (`Path.collaredTransPath_apply_of_apply`). Its class is the
isomorphism `Path.collaredTransHom γ₁ γ₂ : γ₁.trans γ₂ ⟶ γ₁.collaredTrans γ₂` in the fundamental
groupoid of the path space, an identity for constant paths (`Path.collaredTransHom_refl`).

## Main definitions

* `Path.transReparam f g`: a map of the unit interval to itself under which the
  concatenation of two paths runs through them along `Real.smoothTransition ∘ f` and
  `Real.smoothTransition ∘ g`. It is continuous for continuous `f` and `g` with `1 ≤ f r` for
  `1 ≤ r` and `g r ≤ 0` for `r ≤ 0`.
* `Path.collaredTransReparam`: the reparametrization of the unit interval.
* `Path.collaredTrans γ₁ γ₂`: the collared concatenation of two paths.
* `Path.collaredTransPath γ₁ γ₂`: the path of paths from the concatenation to the collared
  concatenation.
* `Path.collaredTransHom γ₁ γ₂`: the class joining the concatenation to the collared
  concatenation in the fundamental groupoid of the path space.
-/

public section

noncomputable section

open Set CategoryTheory
open scoped Manifold

namespace Path

variable {X : Type*} [TopologicalSpace X] {a b c : X}

/-- The map of the unit interval to itself that is `t ↦ β (f (3 t)) / 2` on `[0, 1/2]` and
`t ↦ (1 + β (g (3 t - 2))) / 2` on `(1/2, 1]`, where `β = Real.smoothTransition`
(`Path.coe_transReparam_of_le`, `Path.coe_transReparam_of_lt`): the curve concatenation
`TauCeti.curveConcat` of `r ↦ β (f r) / 2` and `r ↦ (1 + β (g r)) / 2`. Under it the
concatenation `γ₁.trans γ₂` of two paths runs through `γ₁` along `β ∘ f` and then through `γ₂`
along `β ∘ g`, each at triple speed. It is continuous when `f` and `g` are continuous, `β ∘ f` rests
at `1` from time `1` on and `β ∘ g` rests at `0` up to time `0` (`Path.continuous_transReparam`). It
fixes `0` when `β (f 0) = 0` and `1` when `β (g 1) = 1` (`Path.transReparam_zero`,
`Path.transReparam_one`). -/
def transReparam (f g : ℝ → ℝ) (t : unitInterval) : unitInterval :=
  ⟨TauCeti.curveConcat (fun r ↦ Real.smoothTransition (f r) / 2)
    (fun r ↦ (1 + Real.smoothTransition (g r)) / 2) t, by
    rcases le_or_gt (t : ℝ) 2⁻¹ with ht | ht
    · rw [TauCeti.curveConcat_of_le ht]
      have h₀ := Real.smoothTransition.nonneg (f (3 * t))
      have h₁ := Real.smoothTransition.le_one (f (3 * t))
      constructor <;> linarith
    · rw [TauCeti.curveConcat_of_lt ht]
      have h₀ := Real.smoothTransition.nonneg (g (3 * t - 2))
      have h₁ := Real.smoothTransition.le_one (g (3 * t - 2))
      constructor <;> linarith⟩

variable {f g : ℝ → ℝ}

private theorem coe_transReparam (t : unitInterval) :
    (transReparam f g t : ℝ) = TauCeti.curveConcat (fun r ↦ Real.smoothTransition (f r) / 2)
      (fun r ↦ (1 + Real.smoothTransition (g r)) / 2) t :=
  (rfl)

/-- On `[0, 1/2]` the reparametrization `Path.transReparam f g` is `t ↦ β (f (3 t)) / 2`. -/
theorem coe_transReparam_of_le {t : unitInterval} (ht : (t : ℝ) ≤ 1 / 2) :
    (transReparam f g t : ℝ) = Real.smoothTransition (f (3 * t)) / 2 := by
  rw [coe_transReparam, TauCeti.curveConcat_of_le (by linarith)]

/-- On `(1/2, 1]` the reparametrization `Path.transReparam f g` is
`t ↦ (1 + β (g (3 t - 2))) / 2`. -/
theorem coe_transReparam_of_lt {t : unitInterval} (ht : 1 / 2 < (t : ℝ)) :
    (transReparam f g t : ℝ) = (1 + Real.smoothTransition (g (3 * t - 2))) / 2 := by
  rw [coe_transReparam, TauCeti.curveConcat_of_lt (by linarith)]

/-- The reparametrization `Path.transReparam f g` is continuous when `f` and `g` are, `f` is at
least `1` from time `1` on and `g` is at most `0` up to time `0`. -/
theorem continuous_transReparam (hf : Continuous f) (hg : Continuous g)
    (hf₁ : ∀ r, 1 ≤ r → 1 ≤ f r) (hg₀ : ∀ r ≤ 0, g r ≤ 0) : Continuous (transReparam f g) :=
  ((ContMDiff.curveConcat (I := 𝓘(ℝ, ℝ)) (n := 0) (y := 1 / 2)
    (γ₁ := fun r ↦ Real.smoothTransition (f r) / 2)
    (γ₂ := fun r ↦ (1 + Real.smoothTransition (g r)) / 2)
    (contMDiff_zero_iff.2 ((Real.smoothTransition.continuous.comp hf).div_const 2))
    (contMDiff_zero_iff.2
      ((continuous_const.add (Real.smoothTransition.continuous.comp hg)).div_const 2))
    (fun r hr ↦ by rw [Real.smoothTransition.one_of_one_le (hf₁ r hr)])
    (fun r hr ↦ by
      rw [Real.smoothTransition.zero_of_nonpos (hg₀ r hr)]
      norm_num)).continuous.comp continuous_subtypeVal).subtype_mk _

/-- The reparametrization `Path.transReparam f g` fixes `0` when `f 0 ≤ 0`. -/
theorem transReparam_zero (hf : f 0 ≤ 0) : transReparam f g 0 = 0 :=
  Subtype.ext <| by
    rw [coe_transReparam_of_le (by norm_num), Icc.coe_zero, mul_zero,
      Real.smoothTransition.zero_of_nonpos hf, zero_div]

/-- The reparametrization `Path.transReparam f g` fixes `1` when `1 ≤ g 1`. -/
theorem transReparam_one (hg : 1 ≤ g 1) : transReparam f g 1 = 1 :=
  Subtype.ext <| by
    rw [coe_transReparam_of_lt (by norm_num), Icc.coe_one]
    norm_num [Real.smoothTransition.one_of_one_le hg]

/-- The reparametrization `Path.transReparam id id`, under which the concatenation of two paths runs
through them along `Real.smoothTransition` at triple speed, is continuous. -/
theorem continuous_transReparam_id_id : Continuous (transReparam id id) :=
  continuous_transReparam continuous_id continuous_id (fun _ h ↦ h) fun _ h ↦ h

/-- The reparametrization of the unit interval under which the concatenation of two paths becomes
their collared concatenation `Path.collaredTrans`: `t ↦ β (6 t - 1) / 2` on `[0, 1/2]` and
`t ↦ (1 + β (6 t - 4)) / 2` on `(1/2, 1]`, where `β = Real.smoothTransition`. It is
`Path.transReparam` for `r ↦ 2 r - 1` and `r ↦ 2 r`. -/
def collaredTransReparam : unitInterval → unitInterval :=
  transReparam (fun r ↦ 2 * r - 1) (fun r ↦ 2 * r)

/-- On `[0, 1/2]` the reparametrization of the collared concatenation is `t ↦ β (6 t - 1) / 2`. -/
theorem coe_collaredTransReparam_of_le {t : unitInterval} (ht : (t : ℝ) ≤ 1 / 2) :
    (collaredTransReparam t : ℝ) = Real.smoothTransition (6 * t - 1) / 2 := by
  rw [collaredTransReparam, coe_transReparam_of_le ht, ← mul_assoc]
  norm_num

/-- On `(1/2, 1]` the reparametrization of the collared concatenation is
`t ↦ (1 + β (6 t - 4)) / 2`. -/
theorem coe_collaredTransReparam_of_lt {t : unitInterval} (ht : 1 / 2 < (t : ℝ)) :
    (collaredTransReparam t : ℝ) = (1 + Real.smoothTransition (6 * t - 4)) / 2 := by
  rw [collaredTransReparam, coe_transReparam_of_lt ht, mul_sub, ← mul_assoc]
  norm_num

/-- The reparametrization of the collared concatenation is continuous. -/
theorem continuous_collaredTransReparam : Continuous collaredTransReparam :=
  continuous_transReparam (by fun_prop) (by fun_prop) (fun _ hr ↦ by linarith)
    fun _ hr ↦ by linarith

/-- The reparametrization of the collared concatenation fixes `0`. -/
@[simp]
theorem collaredTransReparam_zero : collaredTransReparam 0 = 0 :=
  transReparam_zero (by norm_num)

/-- The reparametrization of the collared concatenation fixes `1`. -/
@[simp]
theorem collaredTransReparam_one : collaredTransReparam 1 = 1 :=
  transReparam_one (by norm_num)

/-- The **collared concatenation** of two paths: their concatenation `γ₁.trans γ₂`,
reparametrized so that it runs through `γ₁` as `t ↦ γ₁ (β (6 t - 1))` on `[0, 1/2]` and through
`γ₂` as `t ↦ γ₂ (β (6 t - 4))` on `[1/2, 1]`, with `β = Real.smoothTransition`. It rests at its
start, at the junction and at its end on the collars `[0, 1/6]`, `[1/3, 2/3]` and `[5/6, 1]`, so
that the collared concatenation of two smooth loops based at a point is smooth, unlike their
concatenation. It is joined to the concatenation by `Path.collaredTransHom`. -/
@[expose]
def collaredTrans (γ₁ : Path a b) (γ₂ : Path b c) : Path a c :=
  (γ₁.trans γ₂).reparam collaredTransReparam continuous_collaredTransReparam
    collaredTransReparam_zero collaredTransReparam_one

theorem collaredTrans_def (γ₁ : Path a b) (γ₂ : Path b c) :
    γ₁.collaredTrans γ₂ = (γ₁.trans γ₂).reparam collaredTransReparam
      continuous_collaredTransReparam collaredTransReparam_zero collaredTransReparam_one :=
  (rfl)

/-- On `[0, 1/2]` the collared concatenation runs through the first path. -/
theorem collaredTrans_apply_of_le (γ₁ : Path a b) (γ₂ : Path b c) {t : unitInterval}
    (ht : (t : ℝ) ≤ 1 / 2) :
    γ₁.collaredTrans γ₂ t = γ₁.extend (Real.smoothTransition (6 * t - 1)) := by
  have hβ₀ := Real.smoothTransition.nonneg (6 * (t : ℝ) - 1)
  have hβ₁ := Real.smoothTransition.le_one (6 * (t : ℝ) - 1)
  have hc : (collaredTransReparam t : ℝ) ≤ 1 / 2 := by
    rw [coe_collaredTransReparam_of_le ht]
    linarith
  rw [collaredTrans_def, coe_reparam, Function.comp_apply, trans_apply, dite_eq_left hc,
    extend_apply _ ⟨hβ₀, hβ₁⟩]
  congr 1
  ext
  simp only [coe_collaredTransReparam_of_le ht]
  ring

/-- On `(1/2, 1]` the collared concatenation runs through the second path. -/
theorem collaredTrans_apply_of_lt (γ₁ : Path a b) (γ₂ : Path b c) {t : unitInterval}
    (ht : 1 / 2 < (t : ℝ)) :
    γ₁.collaredTrans γ₂ t = γ₂.extend (Real.smoothTransition (6 * t - 4)) := by
  have hβ₀ := Real.smoothTransition.nonneg (6 * (t : ℝ) - 4)
  have hβ₁ := Real.smoothTransition.le_one (6 * (t : ℝ) - 4)
  rw [collaredTrans_def, coe_reparam, Function.comp_apply, trans_apply, extend_apply _ ⟨hβ₀, hβ₁⟩]
  split_ifs with h
  · -- While `γ₂` has not started, the concatenation rests at the junction point.
    rw [coe_collaredTransReparam_of_lt ht] at h
    have hz : Real.smoothTransition (6 * (t : ℝ) - 4) = 0 := by linarith
    have h₂ : 2 * (collaredTransReparam t : ℝ) = 1 := by
      rw [coe_collaredTransReparam_of_lt ht, hz]
      norm_num
    rw [← extend_apply, h₂, extend_one]
    exact ((congrArg γ₂ (Subtype.ext hz : (⟨_, hβ₀, hβ₁⟩ : unitInterval) = 0)).trans
      γ₂.source).symm
  · congr 1
    ext
    simp only [coe_collaredTransReparam_of_lt ht]
    ring

/-- On `[0, 1/2]` the collared concatenation runs through the first path along
`t ↦ β (6 t - 1)`, with `β = unitInterval.smoothTransition`. -/
theorem collaredTrans_apply_of_le' (γ₁ : Path a b) (γ₂ : Path b c) {t : unitInterval}
    (ht : (t : ℝ) ≤ 1 / 2) :
    γ₁.collaredTrans γ₂ t = γ₁ (unitInterval.smoothTransition (6 * t - 1)) := by
  rw [collaredTrans_apply_of_le _ _ ht,
    extend_apply _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩]
  exact congrArg γ₁ (Subtype.ext (unitInterval.coe_smoothTransition _).symm)

/-- On `(1/2, 1]` the collared concatenation runs through the second path along
`t ↦ β (6 t - 4)`, with `β = unitInterval.smoothTransition`. -/
theorem collaredTrans_apply_of_lt' (γ₁ : Path a b) (γ₂ : Path b c) {t : unitInterval}
    (ht : 1 / 2 < (t : ℝ)) :
    γ₁.collaredTrans γ₂ t = γ₂ (unitInterval.smoothTransition (6 * t - 4)) := by
  rw [collaredTrans_apply_of_lt _ _ ht,
    extend_apply _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩]
  exact congrArg γ₂ (Subtype.ext (unitInterval.coe_smoothTransition _).symm)

end Path

namespace TauCeti

/-! ### Maps shaped like the collared concatenation

The following lemmas are about a map `g` of the unit interval which runs through `g₁` along
`t ↦ β (6 t - 1)` on `[0, 1/2]`, or through `g₂` along `t ↦ β (6 t - 4)` on `(1/2, 1]`, as the
collared concatenation does (`Path.collaredTrans_apply_of_le'`, `Path.collaredTrans_apply_of_lt'`).
Besides the collared concatenation itself, such maps are for instance frames along it built from
frames along the two paths. On the two halves `t ↦ t / 2` and `t ↦ (1 + t) / 2` of the unit
interval, `g` runs through `g₁` and `g₂` along the same reparametrization `t ↦ β (3 t - 1)`. On the
second half this needs both formulas and `g₁ 1 = g₂ 0`, since the point `1/2` belongs to the
first formula. -/

variable {Y : Type*} {g g₁ g₂ : unitInterval → Y}

/-- A map which runs through `g₁` as the collared concatenation does starts where `g₁` starts. -/
theorem apply_zero_of_collaredTrans_shape
    (hg₁ : ∀ t : unitInterval, (t : ℝ) ≤ 1 / 2 →
      g t = g₁ (unitInterval.smoothTransition (6 * t - 1))) : g 0 = g₁ 0 := by
  rw [hg₁ 0 (by norm_num), unitInterval.smoothTransition_of_nonpos (by norm_num)]

/-- A map which runs through `g₂` as the collared concatenation does ends where `g₂` ends. -/
theorem apply_one_of_collaredTrans_shape
    (hg₂ : ∀ t : unitInterval, 1 / 2 < (t : ℝ) →
      g t = g₂ (unitInterval.smoothTransition (6 * t - 4))) : g 1 = g₂ 1 := by
  rw [hg₂ 1 (by norm_num), unitInterval.smoothTransition_of_one_le (by norm_num)]

/-- At the point `s = t / 2` of the first half, a map which runs through `g₁` as the collared
concatenation does is `g₁ (β (3 t - 1))`. -/
theorem apply_half_left_of_collaredTrans_shape
    (hg₁ : ∀ t : unitInterval, (t : ℝ) ≤ 1 / 2 →
      g t = g₁ (unitInterval.smoothTransition (6 * t - 1)))
    {s t : unitInterval} (hs : (s : ℝ) = t / 2) :
    g s = g₁ (unitInterval.smoothTransition (3 * t - 1)) := by
  rw [hg₁ _ (by rw [hs]; linarith [t.property.2]), hs,
    show 6 * ((t : ℝ) / 2) - 1 = 3 * t - 1 by ring]

/-- At the point `s = (1 + t) / 2` of the second half, a map which runs through `g₁` and then `g₂`
as the collared concatenation does, with `g₁ 1 = g₂ 0`, is `g₂ (β (3 t - 1))`. -/
theorem apply_half_right_of_collaredTrans_shape
    (hg₁ : ∀ t : unitInterval, (t : ℝ) ≤ 1 / 2 →
      g t = g₁ (unitInterval.smoothTransition (6 * t - 1)))
    (hg₂ : ∀ t : unitInterval, 1 / 2 < (t : ℝ) →
      g t = g₂ (unitInterval.smoothTransition (6 * t - 4)))
    (h₁₂ : g₁ 1 = g₂ 0) {s t : unitInterval} (hs : (s : ℝ) = (1 + t) / 2) :
    g s = g₂ (unitInterval.smoothTransition (3 * t - 1)) := by
  rcases t.property.1.lt_or_eq with ht | ht
  · rw [hg₂ _ (by rw [hs]; linarith), hs,
      show 6 * ((1 + (t : ℝ)) / 2) - 4 = 3 * t - 1 by ring]
  · rw [hg₁ _ (by rw [hs, ← ht]; norm_num), hs, ← ht,
      unitInterval.smoothTransition_of_one_le (by norm_num), h₁₂,
      unitInterval.smoothTransition_of_nonpos (by norm_num)]

end TauCeti

namespace Path

variable {X : Type*} [TopologicalSpace X] {a b c : X}

/-- At the point `s = t / 2` of the first half, the collared concatenation is `γ₁ (β (3 t - 1))`,
with `β = unitInterval.smoothTransition`. -/
theorem collaredTrans_apply_half_left (γ₁ : Path a b) (γ₂ : Path b c) {s t : unitInterval}
    (hs : (s : ℝ) = t / 2) :
    γ₁.collaredTrans γ₂ s = γ₁ (unitInterval.smoothTransition (3 * t - 1)) :=
  TauCeti.apply_half_left_of_collaredTrans_shape (fun _ ↦ collaredTrans_apply_of_le' γ₁ γ₂) hs

/-- At the point `s = (1 + t) / 2` of the second half, the collared concatenation is
`γ₂ (β (3 t - 1))`, with `β = unitInterval.smoothTransition`. -/
theorem collaredTrans_apply_half_right (γ₁ : Path a b) (γ₂ : Path b c) {s t : unitInterval}
    (hs : (s : ℝ) = (1 + t) / 2) :
    γ₁.collaredTrans γ₂ s = γ₂ (unitInterval.smoothTransition (3 * t - 1)) :=
  TauCeti.apply_half_right_of_collaredTrans_shape (fun _ ↦ collaredTrans_apply_of_le' γ₁ γ₂)
    (fun _ ↦ collaredTrans_apply_of_lt' γ₁ γ₂) (γ₁.target.trans γ₂.source.symm) hs

/-- **Rotating a collared concatenation by half a period exchanges its factors.** If the
`1`-periodic curve `f` runs along the collared concatenation of the loops `a` and `b`, then
`t ↦ f (t + 1/2)` runs along that of `b` and `a`. -/
theorem collaredTrans_apply_eq_of_periodic {x : X} {f : ℝ → X} (hp : Function.Periodic f 1)
    {a b : Path x x} (hf : ∀ t : unitInterval, a.collaredTrans b t = f t) (t : unitInterval) :
    b.collaredTrans a t = f (t + 1 / 2) := by
  have ht₀ := t.property.1
  have ht₁ := t.property.2
  rcases le_or_gt (t : ℝ) (1 / 2) with ht | ht
  · rcases ht₀.eq_or_lt with h₀ | h₀
    · -- At `t = 0` both sides rest at the base point.
      have h := hf ⟨1 / 2, by norm_num, by norm_num⟩
      rw [collaredTrans_apply_of_le _ _ le_rfl,
        Real.smoothTransition.one_of_one_le (by norm_num), Path.extend_one] at h
      rw [← h₀, zero_add, ← h, show t = 0 from Subtype.ext h₀.symm, Path.source]
    · rw [collaredTrans_apply_of_le _ _ ht, ← hf ⟨t + 1 / 2, by linarith, by linarith⟩,
        collaredTrans_apply_of_lt _ _ (by simpa using h₀)]
      congr 2
      ring
  · rw [collaredTrans_apply_of_lt _ _ ht, show (t : ℝ) + 1 / 2 = (t - 1 / 2) + 1 by ring,
      hp, ← hf ⟨t - 1 / 2, by linarith, by linarith⟩,
      collaredTrans_apply_of_le _ _ (by change (t : ℝ) - 1 / 2 ≤ 1 / 2; linarith)]
    congr 2
    ring

/-- The collared concatenation of two constant paths is constant. -/
@[simp]
theorem collaredTrans_refl (a : X) : (refl a).collaredTrans (refl a) = refl a :=
  Path.ext <| funext fun t ↦ by simp [collaredTrans_def]

/-- The straight-line path, in the space of paths from `a` to `c`, from the concatenation of two
paths to their collared concatenation, through the paths `t ↦ (γ₁.trans γ₂) ((1 - r) t + r f(t))`
for the reparametrization `f` of `Path.collaredTrans`. -/
def collaredTransPath (γ₁ : Path a b) (γ₂ : Path b c) :
    Path (γ₁.trans γ₂) (γ₁.collaredTrans γ₂) :=
  (reparamHomotopy collaredTransReparam continuous_collaredTransReparam collaredTransReparam_zero
    collaredTransReparam_one).evalAt (γ₁.trans γ₂)

theorem collaredTransPath_def (γ₁ : Path a b) (γ₂ : Path b c) :
    collaredTransPath γ₁ γ₂ = (reparamHomotopy collaredTransReparam continuous_collaredTransReparam
      collaredTransReparam_zero collaredTransReparam_one).evalAt (γ₁.trans γ₂) :=
  (rfl)

/-- At time `r`, the path `Path.collaredTransPath γ₁ γ₂` is the path at time `r` of the
straight-line reparametrization homotopy of the concatenation to `Path.collaredTransReparam`. -/
theorem collaredTransPath_apply_eq_eval (γ₁ : Path a b) (γ₂ : Path b c) (r : unitInterval) :
    collaredTransPath γ₁ γ₂ r = (Homotopy.reparam (γ₁.trans γ₂) collaredTransReparam
      continuous_collaredTransReparam collaredTransReparam_zero collaredTransReparam_one).eval r :=
  -- `evalAt_apply` states its value through `ContinuousMap.id`, so it is used through `show`.
  (show collaredTransPath γ₁ γ₂ r = _ from ContinuousMap.Homotopy.evalAt_apply _ _ _).trans
    (reparamHomotopy_apply _ _ _ _ _ _)

/-- At time `r`, the path `Path.collaredTransPath γ₁ γ₂` runs along the concatenation
reparametrized by the straight line from the identity of `I` to `Path.collaredTransReparam`. -/
theorem collaredTransPath_apply (γ₁ : Path a b) (γ₂ : Path b c) (r t : unitInterval) :
    collaredTransPath γ₁ γ₂ r t =
      (γ₁.trans γ₂).extend (unitInterval.symm r * t + r * collaredTransReparam t) := by
  rw [collaredTransPath_apply_eq_eval]
  -- The loop `(F.eval r) t` of a homotopy `F` is `F (r, t)` by definition.
  exact Homotopy.reparam_apply (γ₁.trans γ₂) continuous_collaredTransReparam
    collaredTransReparam_zero collaredTransReparam_one (r, t)

/-- If `γ₁` and `γ₂` are pointwise the images under `f` of `δ₁` and `δ₂`, then
`Path.collaredTransPath γ₁ γ₂` is pointwise the image of `Path.collaredTransPath δ₁ δ₂`. -/
theorem collaredTransPath_apply_of_apply {Z : Type*} [TopologicalSpace Z] (f : Z → X)
    {a' b' c' : Z} {γ₁ : Path a b} {γ₂ : Path b c} {δ₁ : Path a' b'} {δ₂ : Path b' c'}
    (h₁ : ∀ t, γ₁ t = f (δ₁ t)) (h₂ : ∀ t, γ₂ t = f (δ₂ t)) (r t : unitInterval) :
    collaredTransPath γ₁ γ₂ r t = f (collaredTransPath δ₁ δ₂ r t) := by
  rw [collaredTransPath_apply, collaredTransPath_apply]
  exact extend_apply_of_apply f (trans_apply_of_apply f h₁ h₂) _

/-- The class of the straight-line path `Path.collaredTransPath γ₁ γ₂` from the concatenation of
two paths to their collared concatenation. It is an isomorphism in the fundamental groupoid of the
path space. -/
def collaredTransHom (γ₁ : Path a b) (γ₂ : Path b c) :
    (⟨γ₁.trans γ₂⟩ : FundamentalGroupoid (Path a c)) ⟶ ⟨γ₁.collaredTrans γ₂⟩ :=
  Homotopic.Quotient.mk (collaredTransPath γ₁ γ₂)

theorem collaredTransHom_def (γ₁ : Path a b) (γ₂ : Path b c) :
    collaredTransHom γ₁ γ₂ = Homotopic.Quotient.mk (collaredTransPath γ₁ γ₂) :=
  (rfl)

/-- For constant paths, the path from the concatenation to the collared concatenation is
constant, so its class is an identity, read along the equality of the two constant paths. -/
theorem collaredTransHom_refl (a : X) :
    collaredTransHom (refl a) (refl a) = eqToHom (by rw [collaredTrans_refl, refl_trans_refl]) := by
  rw [collaredTransHom_def]
  -- Every path in this family is a reparametrization of a constant path, hence constant.
  have h (r : unitInterval) : collaredTransPath (refl a) (refl a) r = (refl a).trans (refl a) :=
    Path.ext <| funext fun t ↦ by
      rw [collaredTransPath_apply]
      simp only [refl_trans_refl, refl_extend, ContinuousMap.const_apply, refl_apply]
  exact Homotopic.Quotient.mk_eq_eqToHom_of_forall_apply_eq _ h

end Path
