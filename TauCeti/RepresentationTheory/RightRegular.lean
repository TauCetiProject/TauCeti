/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import TauCeti.RepresentationTheory.FunLeft
public import TauCeti.RepresentationTheory.GFinite

/-!
# Functions on a monoid under right translation

A monoid `G` acts on the functions on `G` by right translation, `(R(y) f)(g) = f (g * y)`
(`Representation.rightRegular`). This file relates the action to functions on other monoids.

Pullback along an additive map `ℓ` from `G` to an additive monoid carries the forward differences to
the operators `R(z) - 1`, and so does pullback to an additive monoid along a map that carries a step
to multiplication by `z`. Pullback along a surjective homomorphism preserves and reflects the
property that the translates of a function span a finite-dimensional space. This follows from the
same statement for the vectors of any representation.

## Main results

* `Representation.fwdDiff_iter_comp_eq_rightRegular_sub_one_pow`,
  `Representation.rightRegular_sub_one_pow_comp`: iterated forward differences as powers of
  `R(z) - 1`.
* `Representation.isGFinite_comp_iff_of_surjective`: pullback of a representation along a surjective
  homomorphism preserves and reflects finiteness of a vector.
* `Representation.isGFinite_rightRegular_comp_iff`: finiteness of a function under right translation
  can be tested after composition with a surjective homomorphism.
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

/-- If `ℓ` is additive, then pullback along `ℓ` carries the forward difference with step `ℓ z` to
`R(z) - 1`. -/
theorem rightRegular_sub_one_pow_comp {ℓ : G → M} (hℓ : ∀ x y, ℓ (x * y) = ℓ x + ℓ y) (z : G)
    (g : M → A) (n : ℕ) :
    ((rightRegular k G A z - 1) ^ n) (g ∘ ℓ) = Δ_[ℓ z]^[n] g ∘ ℓ := by
  have H : Function.Semiconj (fun g : M → A ↦ g ∘ ℓ) (fwdDiff (ℓ z))
      (rightRegular k G A z - 1 : Module.End k (G → A)) := fun g ↦ by
    ext x
    simp [fwdDiff, hℓ]
  rw [FunLike.coe_pow_eq_iterate]
  exact (H.iterate_right n g).symm

end ForwardDiff

section GFinite

variable {k G H V : Type*} [Field k] [Monoid G] [Monoid H] [AddCommGroup V] [Module k V]
  {p : H →* G}

/-- Pullback along a surjective homomorphism preserves and reflects finiteness of a vector. -/
theorem isGFinite_comp_iff_of_surjective {ρ : Representation k G V}
    (hp : Function.Surjective p) {v : V} : IsGFinite (ρ.comp p) v ↔ ρ.IsGFinite v := by
  refine ⟨fun hv ↦ ?_, .comp p⟩
  have := (isGFinite_iff _ v).1 hv
  refine .of_forall_apply_mem (W := Submodule.span k (Set.range fun h ↦ ρ.comp p h v))
    (hp.forall.2 fun h ↦ ?_)
  rw [← MonoidHom.comp_apply]
  exact Submodule.subset_span (Set.mem_range_self h)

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

end Representation
