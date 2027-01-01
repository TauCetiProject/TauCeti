/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import TauCeti.RepresentationTheory.FunLeft
public import TauCeti.RepresentationTheory.GFinite
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Algebra.Monoid

/-!
# Functions on a monoid under right translation

A monoid `G` acts on the functions on `G` by right translation, `(R(y) f)(g) = f (g * y)`
(`Representation.rightRegular`). This file relates the action to functions on other monoids.

Pullback along a map `ℓ` from `G` to an additive monoid with `ℓ (x * z) = ℓ x + h` carries the
forward difference with step `h` to the operator `R(z) - 1`. Conversely, pullback along a map `φ`
from an additive monoid to `G` with `φ (m + h) = φ m * z` carries `R(z) - 1` to the forward
difference with step `h`. Pullback along a surjective homomorphism preserves and reflects the
property that the translates of a function span a finite-dimensional space. For a topological monoid
the translates of a continuous function span a space of continuous functions.

## Main results

* `Representation.fwdDiff_iter_comp_eq_rightRegular_sub_one_pow`,
  `Representation.rightRegular_sub_one_pow_comp`: iterated forward differences as powers of
  `R(z) - 1`.
* `Representation.isGFinite_rightRegular_comp_iff`: finiteness of a function under right translation
  can be tested after composition with a surjective homomorphism.
* `Representation.continuous_of_mem_span_rightRegular`: the functions in the span of the right
  translates of a continuous function are continuous.
-/

public section

namespace Representation

section ForwardDiff

open scoped fwdDiff

variable {k G A M : Type*} [Semiring k] [Monoid G] [AddCommGroup A] [Module k A] [AddCommMonoid M]

/-- If `φ (m + h) = φ m * z` for all `m`, then pullback along `φ` carries `R(z) - 1` to the forward
difference with step `h`. -/
theorem fwdDiff_iter_comp_eq_rightRegular_sub_one_pow {φ : M → G} {h : M} {z : G}
    (hφ : ∀ m, φ (m + h) = φ m * z) (f : G → A) (n : ℕ) :
    Δ_[h]^[n] (f ∘ φ) = ((rightRegular k G A z - 1) ^ n) f ∘ φ := by
  have H : Function.Semiconj (fun f : G → A ↦ f ∘ φ)
      (rightRegular k G A z - 1 : Module.End k (G → A)) (fwdDiff h) := fun f ↦ by
    ext m
    simp [fwdDiff, hφ]
  rw [FunLike.coe_pow_eq_iterate]
  exact (H.iterate_right n f).symm

/-- If `ℓ (x * z) = ℓ x + h` for all `x`, then pullback along `ℓ` carries the forward difference
with step `h` to `R(z) - 1`. -/
theorem rightRegular_sub_one_pow_comp {ℓ : G → M} {z : G} {h : M}
    (hℓ : ∀ x, ℓ (x * z) = ℓ x + h) (g : M → A) (n : ℕ) :
    ((rightRegular k G A z - 1) ^ n) (g ∘ ℓ) = Δ_[h]^[n] g ∘ ℓ := by
  have H : Function.Semiconj (fun g : M → A ↦ g ∘ ℓ) (fwdDiff h)
      (rightRegular k G A z - 1 : Module.End k (G → A)) := fun g ↦ by
    ext x
    simp [fwdDiff, hℓ]
  rw [FunLike.coe_pow_eq_iterate]
  exact (H.iterate_right n g).symm

end ForwardDiff

section GFinite

variable {k G H V : Type*} [Field k] [Monoid G] [Monoid H] [AddCommGroup V] [Module k V]
  {p : H →* G}

/-- The right translates of a function `g` on `G` span a finite-dimensional space exactly when those
of `g ∘ p` do, for a surjective homomorphism `p : H →* G`. -/
theorem isGFinite_rightRegular_comp_iff (hp : Function.Surjective p) {g : G → V} :
    (rightRegular k H V).IsGFinite (g ∘ p) ↔ (rightRegular k G V).IsGFinite g := by
  let q : IntertwiningMap ((rightRegular k G V).comp p) (rightRegular k H V) :=
    ⟨LinearMap.funLeft k V p, fun y ↦ LinearMap.ext fun f ↦ funext fun x ↦ by
      simp [LinearMap.funLeft_apply]⟩
  have hq : Function.Injective q := LinearMap.funLeft_injective_of_surjective k V p hp
  have hqg : q g = g ∘ p := by
    ext
    simp [q, LinearMap.funLeft_apply]
  rw [← isGFinite_comp_iff_of_surjective hp, ← hqg]
  exact ⟨.of_injective q hq, .map q⟩

end GFinite

/-- The functions in the span of the right translates of a continuous function are continuous. -/
theorem continuous_of_mem_span_rightRegular {k G V : Type*} [Semiring k] [Monoid G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] [AddCommMonoid V] [Module k V]
    [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul k V] {f g : G → V}
    (hf : Continuous f) (hg : g ∈ Submodule.span k (Set.range fun y ↦ rightRegular k G V y f)) :
    Continuous g := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨y, rfl⟩ := hg
    exact (hf.comp (continuous_mul_const y)).congr fun x ↦ by simp
  | zero => exact continuous_zero
  | add g g' _ _ h h' => exact h.add h'
  | smul c g _ h => exact h.const_smul c

end Representation
