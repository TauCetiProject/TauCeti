/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.InvariantForm
public import TauCeti.RepresentationTheory.Irreducible.Absolute

/-!
# Invariant forms on absolutely irreducible representations

Let `ρ` be an absolutely irreducible representation of a group over a field `k`, in Burnside's
formulation (`Representation.IsAbsolutelyIrreducible`: the operators `ρ g` span all endomorphisms).
Over any field, the invariant bilinear forms of `ρ` are the multiples of any nonzero one
(`TauCeti.Representation.IsInvariantForm.exists_eq_smul_of_isAbsolutelyIrreducible`), and this
file draws the consequence for maps of representations out of `ρ`.

A map of representations from `ρ` to a representation `σ` with an invariant form is a similitude:
it carries the form of `σ` to a multiple of a nonzero invariant form of `ρ`. The multiplier is
nonzero when the map is an equivalence and the form of `σ` is not zero.

This applies to the twist `σ = ρ ∘ f` of `ρ` by an endomorphism `f` of the group, for which every
invariant form of `ρ` is invariant: an operator `T` with `T ∘ ρ g = ρ (f g) ∘ T` for all `g`
multiplies a nonzero invariant form of `ρ` by a scalar.

## Main results

* `TauCeti.Representation.IsInvariantForm.exists_forall_apply_intertwiningMap_eq_mul`: a map of
  representations out of an absolutely irreducible representation multiplies invariant forms by a
  scalar.
* `TauCeti.Representation.IsInvariantForm.exists_ne_zero_forall_apply_equiv_eq_mul`: for an
  equivalence and a nonzero form on the target the scalar is not zero.
-/

public section

open LinearMap (BilinForm)

namespace TauCeti.Representation

variable {k G V W : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  [AddCommMonoid W] [Module k W]
variable {ρ : Representation k G V} {σ : Representation k G W}
variable {B : BilinForm k V} {B' : BilinForm k W}

/-- **Maps of representations out of an absolutely irreducible representation are similitudes.**
Let `ρ` be absolutely irreducible with a nonzero invariant form `B`, and let `B'` be an invariant
form of a representation `σ`. A map of representations `e` from `ρ` to `σ` carries `B'` to a
multiple of `B`: there is a scalar `a` with `B' (e x) (e y) = a * B x y`. -/
theorem IsInvariantForm.exists_forall_apply_intertwiningMap_eq_mul
    (hB : IsInvariantForm ρ B) (hB0 : B ≠ 0) (hρ : ρ.IsAbsolutelyIrreducible)
    (hB' : IsInvariantForm σ B') (e : ρ.IntertwiningMap σ) :
    ∃ a : k, ∀ x y, B' (e x) (e y) = a * B x y := by
  -- The form `B'` pulled back along `e` is invariant for `ρ`.
  have hC : IsInvariantForm ρ (B'.comp e.toLinearMap e.toLinearMap) :=
    isInvariantForm_iff.mpr fun g x y ↦ by
      simpa [e.isIntertwining] using hB'.apply g (e x) (e y)
  obtain ⟨a, ha⟩ := hB.exists_eq_smul_of_isAbsolutelyIrreducible hB0 hρ hC
  exact ⟨a, fun x y ↦ by simpa using congr($ha x y)⟩

/-- **Equivalences out of an absolutely irreducible representation are similitudes with a nonzero
multiplier.** Let `ρ` be absolutely irreducible with a nonzero invariant form `B`, and let `B'` be
a nonzero invariant form of a representation `σ`. An equivalence `e` of `ρ` with `σ` satisfies
`B' (e x) (e y) = a * B x y` for a scalar `a ≠ 0`. -/
theorem IsInvariantForm.exists_ne_zero_forall_apply_equiv_eq_mul
    (hB : IsInvariantForm ρ B) (hB0 : B ≠ 0) (hρ : ρ.IsAbsolutelyIrreducible)
    (hB' : IsInvariantForm σ B') (hB'0 : B' ≠ 0) (e : ρ.Equiv σ) :
    ∃ a : k, a ≠ 0 ∧ ∀ x y, B' (e x) (e y) = a * B x y := by
  obtain ⟨a, ha⟩ := hB.exists_forall_apply_intertwiningMap_eq_mul hB0 hρ hB' e.toIntertwiningMap
  refine ⟨a, fun h0 ↦ hB'0 (LinearMap.ext₂ fun x y ↦ ?_), ha⟩
  -- If the multiplier vanished, `B'` would vanish on the range of `e`, which is everything.
  simpa [h0] using ha (e.symm x) (e.symm y)

end TauCeti.Representation
