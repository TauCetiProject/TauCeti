/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Path

/-!
# Images of paths

Mathlib's `Path.map'` transports a path along a map that is only continuous on the range of the
path, and records the coercion of the image path only for its continuous special case
`Path.map` (`Path.map_coe`). This file supplies the corresponding statement for `Path.map'`,
describes the underlying continuous map of a mapped path after casting its endpoints, and
gives the extension of an image path to the real line (`Path.extend_map`).

It also records that a map carries the concatenation of two composable paths onto the
concatenation of two composable paths exactly when it carries each path onto the corresponding
one (`Path.comp_trans_eq_trans_iff`); unlike `Path.map_trans`, the map need not be continuous.
Likewise it carries a reversed path onto a reversed path exactly when it carries the path onto the
other one (`Path.comp_symm_eq_symm_iff`).
Continuous multiplicative maps preserve pointwise path products, with endpoint transports, both
for arbitrary paths and for loops at `1`.

Finally, concatenation, reversal, constant paths and extension to the real line commute with
taking pointwise images under any map `f`, between paths whose end points need not be the images
of each other's (`Path.trans_apply_of_apply`, `Path.symm_apply_of_apply`,
`Path.refl_apply_of_apply`, `Path.extend_apply_of_apply`). Unlike
`Path.map_trans` and `Path.map_symm`, these compare paths pointwise rather than as mapped paths.

## Main declarations

* `Path.map'_coe` -- the image path `γ.map' h` is the composite `f ∘ γ`.
* `Path.toContinuousMap_cast_map` -- the underlying continuous map of a mapped and cast path is
  the corresponding composite.
* `Path.comp_trans_eq_trans_iff` -- `f ∘ Γ.trans Γ' = γ.trans γ'` if and only if
  `f ∘ Γ = γ` and `f ∘ Γ' = γ'`.
* `Path.comp_symm_eq_symm_iff` -- `f ∘ Γ.symm = γ.symm` if and only if `f ∘ Γ = γ`.
* `Path.map_mul` -- mapping a pointwise product gives the pointwise product of the image paths.
* `Path.cast_map_cast_mul` -- the based-loop form for a map preserving the unit.
* `Path.trans_apply_of_apply`, `Path.symm_apply_of_apply`, `Path.refl_apply_of_apply`,
  `Path.extend_apply_of_apply` -- concatenation, reversal, constant paths and extensions of
  pointwise images are pointwise images.
-/

public section

namespace Path

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x y : X}

/-- The image of a path along a map continuous on its range is the composite path. -/
@[simp, grind =]
theorem map'_coe (γ : Path x y) {f : X → Y} (h : ContinuousOn f (Set.range γ)) :
    ⇑(γ.map' h) = f ∘ γ :=
  rfl

/-- The underlying continuous map of `α.map f.continuous` after casting its endpoints is the
composite of `f` with the underlying continuous map of `α`. -/
theorem toContinuousMap_cast_map {a b : X} (α : Path a b) (f : C(X, Y))
    {a' b' : Y} (ha : a' = f a) (hb : b' = f b) :
    ((α.map f.continuous).cast ha hb).toContinuousMap = f.comp α.toContinuousMap := by
  refine ContinuousMap.ext fun t ↦ ?_
  simp only [coe_toContinuousMap, cast_coe, map_coe, ContinuousMap.comp_apply, Function.comp_apply]

/-- Extending the image of a path along a continuous map `f` to the real line is the composite of
`f` with the extension of the path. -/
@[simp]
theorem extend_map (γ : Path x y) {f : X → Y} (h : Continuous f) (t : ℝ) :
    (γ.map h).extend t = f (γ.extend t) :=
  (rfl)

/-- A map `f` carries the concatenation `Γ.trans Γ'` onto `γ.trans γ'` if and only if it
carries `Γ` onto `γ` and `Γ'` onto `γ'`. -/
theorem comp_trans_eq_trans_iff {z : X} {a b c : Y} {f : X → Y} {Γ : Path x y} {Γ' : Path y z}
    {γ : Path a b} {γ' : Path b c} :
    f ∘ Γ.trans Γ' = γ.trans γ' ↔ f ∘ Γ = γ ∧ f ∘ Γ' = γ' := by
  refine ⟨fun h ↦ ?_, fun ⟨h, h'⟩ ↦ ?_⟩
  · -- `Path.extend` is the composite with `Set.projIcc`, so `h` evaluates along it.
    have he (s : ℝ) : f ((Γ.trans Γ').extend s) = (γ.trans γ').extend s :=
      congrFun h (Set.projIcc 0 1 zero_le_one s)
    refine ⟨funext fun t ↦ ?_, funext fun t ↦ ?_⟩
    · have ht : (t : ℝ) / 2 ≤ 1 / 2 := by linarith [unitInterval.le_one t]
      have hs : 2 * ((t : ℝ) / 2) = t := by ring
      simpa only [Function.comp_apply, extend_trans_of_le_half _ _ ht, hs, extend_extends'] using
        he (t / 2)
    · have ht : 1 / 2 ≤ ((t : ℝ) + 1) / 2 := by linarith [unitInterval.nonneg t]
      have hs : 2 * (((t : ℝ) + 1) / 2) - 1 = t := by ring
      simpa only [Function.comp_apply, extend_trans_of_half_le _ _ ht, hs, extend_extends'] using
        he ((t + 1) / 2)
  · funext t
    simp only [Function.comp_apply, trans_apply, apply_dite f, ← h, ← h']

/-- A map `f` carries the reverse `Γ.symm` onto `γ.symm` if and only if it carries `Γ` onto
`γ`. -/
theorem comp_symm_eq_symm_iff {a b : Y} {f : X → Y} {Γ : Path x y} {γ : Path a b} :
    f ∘ Γ.symm = γ.symm ↔ f ∘ Γ = γ :=
  ⟨fun h ↦ funext fun t ↦ by simpa using congrFun h (unitInterval.symm t),
    fun h ↦ funext fun t ↦ congrFun h (unitInterval.symm t)⟩

/-- A continuous multiplicative map preserves pointwise path products, after transporting the
endpoints along the multiplicativity equalities. -/
@[to_additive /-- A continuous additive map preserves pointwise path sums, after transporting the
endpoints along the additivity equalities. -/]
protected theorem map_mul [Mul X] [ContinuousMul X] [Mul Y] [ContinuousMul Y]
    {a₁ b₁ a₂ b₂ : X} (γ : Path a₁ b₁) (δ : Path a₂ b₂) {f : X → Y}
    (hf : Continuous f) (hmul : ∀ a b, f (a * b) = f a * f b) :
    (γ.mul δ).map hf = ((γ.map hf).mul (δ.map hf)).cast (hmul a₁ a₂) (hmul b₁ b₂) := by
  ext t
  simp [hmul]

/-- A unit-preserving continuous multiplicative map preserves pointwise products of loops based
at the unit, including the transports back to the unit. -/
@[to_additive /-- A zero-preserving continuous additive map preserves pointwise sums of loops
based at zero, including the transports back to zero. -/]
theorem cast_map_cast_mul [MulOneClass X] [ContinuousMul X] [MulOneClass Y] [ContinuousMul Y]
    (γ δ : Path (1 : X) 1) {f : X → Y} (hf : Continuous f) (h₁ : f 1 = 1)
    (hmul : ∀ a b, f (a * b) = f a * f b) :
    (((γ.mul δ).cast (mul_one 1).symm (mul_one 1).symm).map hf).cast h₁.symm h₁.symm =
      (((γ.map hf).cast h₁.symm h₁.symm).mul ((δ.map hf).cast h₁.symm h₁.symm)).cast
        (mul_one 1).symm (mul_one 1).symm := by
  ext t
  simp [hmul]

section Apply

variable {Z : Type*} [TopologicalSpace Z] (f : Z → X)

/-- If two paths are pointwise the images under `f` of two paths, their concatenation is pointwise
the image of the concatenation. -/
theorem trans_apply_of_apply {a b c : X} {a' b' c' : Z} {γ : Path a b} {γ' : Path b c}
    {δ : Path a' b'} {δ' : Path b' c'} (h : ∀ t, γ t = f (δ t)) (h' : ∀ t, γ' t = f (δ' t))
    (t : unitInterval) : (γ.trans γ') t = f ((δ.trans δ') t) := by
  rw [trans_apply, trans_apply]
  split_ifs
  exacts [h _, h' _]

/-- If a path is pointwise the image under `f` of a path, its reverse is pointwise the image of the
reverse. -/
theorem symm_apply_of_apply {a b : X} {a' b' : Z} {γ : Path a b} {δ : Path a' b'}
    (h : ∀ t, γ t = f (δ t)) (t : unitInterval) : γ.symm t = f (δ.symm t) := by
  rw [symm_apply, symm_apply]
  exact h _

/-- A constant path at the image under `f` of a point is pointwise the image of the constant path
at that point. -/
theorem refl_apply_of_apply {a : X} {a' : Z} (h : a = f a') (t : unitInterval) :
    refl a t = f (refl a' t) := by
  rw [refl_apply, refl_apply]
  exact h

/-- If a path is pointwise the image under `f` of a path, its extension to the real line is
pointwise the image of the extension. -/
theorem extend_apply_of_apply {a b : X} {a' b' : Z} {γ : Path a b} {δ : Path a' b'}
    (h : ∀ t, γ t = f (δ t)) (u : ℝ) : γ.extend u = f (δ.extend u) :=
  -- `Path.extend` evaluates the path at the projection of `u` to `[0, 1]`.
  h _

end Apply

end Path

end
