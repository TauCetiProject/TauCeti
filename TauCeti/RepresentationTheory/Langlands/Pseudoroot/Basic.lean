/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import TauCeti.GroupTheory.CrossedCocycle.AffineAction
public import TauCeti.GroupTheory.CrossedCocycle.DualAction
import Mathlib.Algebra.CharP.Two

/-!
# Local pseudoroots

The unnormalized Satake transform of an unramified group identifies its spherical Hecke algebra
with the invariants of the relative Weyl group `W₀` for an action on `k[Λ]`, `Λ` the cocharacter
lattice, which is twisted by a cocycle. On the points `Λ →* kˣ` of the dual torus the twisted
action is `w ∗ t = c w * w t`, where `c w = ((w Σ - Σ) / 2)(q)` for the sum `Σ` of the positive
roots. A **pseudoroot** is a point `a` of the dual torus with `a ^ 2 = Σ(q)⁻¹` that is fixed by the
twisted action. Translation by `a` turns the twisted action into the ordinary one. So the choice of
a pseudoroot turns a character of the spherical Hecke algebra, which is a twisted orbit of points,
into an ordinary orbit, the Satake parameter. A square root of `q` gives a pseudoroot, but a
pseudoroot can exist without one.

This file has the part of the theory that does not use the root datum: `Γ` is any group acting by
automorphisms on `X`, the twisted action is the affine action of a crossed cocycle `c` with values
in the characters `X →* kˣ`, and `s` is any character. The cocycle of a root datum and its
pseudoroots are in `TauCeti.RepresentationTheory.Langlands.Pseudoroot.RootDatum`.

A pseudoroot `a` is in particular a trivialization `c = a • 1` of the cocycle
(`TauCeti.IsPseudoroot.eq_smul_one`), and translation by it uses nothing else. So the following
constructions, which are stated for a gauge transform `c' = a • c`, apply to `h.eq_smul_one` for a
pseudoroot `h`:

* `TauCeti.CrossedCocycle.affineOrbitsEquivOfEqSMul`: translation by `a`, from the ordinary to the
  twisted orbits;
* `TauCeti.CrossedCocycle.monoidAlgebraInvariantsEquivOfEqSMul`: the isomorphism from the twisted to
  the ordinary invariants of `k[X]`, for a monoid `X` and a commutative semiring `k`;
* `TauCeti.CrossedCocycle.algHomEquivAffineOrbitsOfEqSMul`: the parameter, an ordinary orbit, of a
  character of the algebra of twisted invariants, for a finite group `Γ`, a commutative group `X`
  and an algebraically closed field `k`.

## Main definitions

* `TauCeti.IsPseudoroot`: the predicate.

## Main results

* `TauCeti.isPseudoroot_iff_eq_smul_one`: a pseudoroot is a trivialization of the cocycle with
  square `s⁻¹`.
* `TauCeti.IsPseudoroot.mul_iff`: the pseudoroots are a torsor under the invariant characters of
  order dividing two.
* `TauCeti.IsPseudoroot.eq_of_charTwo`: uniqueness over a reduced semiring of characteristic two.
* `TauCeti.IsPseudoroot.compDual`: pseudoroots restrict.

## References

* D. Treumann and A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*,
  Ann. of Math. 183 (2016), §7.4. Their pseudoroot is the inverse of the one used here, and their
  twist is the inverse of `c`.
-/

public section

namespace TauCeti

variable {Γ X k : Type*} [Group Γ]

section Defs

variable [MulOneClass X] [CommMonoid k] {α : Γ →* MulAut X}

/-- A **pseudoroot** for a cocycle `c` of characters of `X` and a character `s`: a character `a`
with `a ^ 2 = s⁻¹` which is fixed by the action `θ ↦ c γ * γ θ` twisted by `c`. -/
structure IsPseudoroot (c : CrossedCocycle (α.dualAction kˣ)) (s a : X →* kˣ) : Prop where
  /-- The square of a pseudoroot is `s⁻¹`. -/
  sq_eq : a ^ 2 = s⁻¹
  /-- A pseudoroot is fixed by the twisted action. -/
  affineAction_eq (γ : Γ) : c.affineAction γ a = a

variable {c : CrossedCocycle (α.dualAction kˣ)} {s a : X →* kˣ}

/-- A pseudoroot is a trivialization of the cocycle with square `s⁻¹`. -/
theorem isPseudoroot_iff_eq_smul_one :
    IsPseudoroot c s a ↔ a ^ 2 = s⁻¹ ∧ c = a • (1 : CrossedCocycle (α.dualAction kˣ)) := by
  simp only [CrossedCocycle.eq_smul_one_iff, ← CrossedCocycle.affineAction_apply]
  exact ⟨fun h ↦ ⟨h.sq_eq, h.affineAction_eq⟩, fun h ↦ ⟨h.1, h.2⟩⟩

namespace IsPseudoroot

/-- A pseudoroot trivializes the cocycle. -/
theorem eq_smul_one (h : IsPseudoroot c s a) : c = a • (1 : CrossedCocycle (α.dualAction kˣ)) :=
  (isPseudoroot_iff_eq_smul_one.mp h).2

/-- If a pseudoroot exists, then the square of the cocycle is the coboundary of `s`. -/
theorem cocycle_sq_apply (h : IsPseudoroot c s a) (γ : Γ) :
    c γ ^ 2 = α.dualAction kˣ γ s / s := by
  obtain rfl : s = (a ^ 2)⁻¹ := by rw [h.sq_eq, inv_inv]
  rw [h.eq_smul_one]
  simp [div_eq_mul_inv, mul_pow, mul_comm]

/-- **The pseudoroots are a torsor**: if `a` is a pseudoroot, then `a * z` is one exactly when `z`
is an invariant character with `z ^ 2 = 1`. -/
theorem mul_iff (h : IsPseudoroot c s a) {z : X →* kˣ} :
    IsPseudoroot c s (a * z) ↔ z ^ 2 = 1 ∧ ∀ γ, α.dualAction kˣ γ z = z := by
  have hz (γ : Γ) : c.affineAction γ (a * z) = a * z ↔ α.dualAction kˣ γ z = z := by
    rw [h.eq_smul_one, CrossedCocycle.affineAction_smul_mul, mul_right_inj,
      CrossedCocycle.affineAction_one_apply]
  have hsq : (a * z) ^ 2 = s⁻¹ ↔ z ^ 2 = 1 := by rw [mul_pow, h.sq_eq, mul_eq_left]
  exact ⟨fun h' ↦ ⟨hsq.mp h'.sq_eq, fun γ ↦ (hz γ).mp (h'.affineAction_eq γ)⟩,
    fun h' ↦ ⟨hsq.mpr h'.1, fun γ ↦ (hz γ).mpr (h'.2 γ)⟩⟩

end IsPseudoroot

/-- The restriction of a pseudoroot is a pseudoroot. -/
theorem IsPseudoroot.compDual (h : IsPseudoroot c s a) {Δ Y : Type*} [Group Δ] [MulOneClass Y]
    {β : Δ →* MulAut Y} (g : Δ →* Γ) (f : Y →* X) (hf : ∀ δ y, f (β δ y) = α (g δ) (f y)) :
    IsPseudoroot (c.compDual g f hf) (s.comp f) (a.comp f) := by
  refine isPseudoroot_iff_eq_smul_one.mpr ⟨?_, ?_⟩
  · rw [← MonoidHom.inv_comp, ← h.sq_eq]
    ext y
    simp
  · rw [h.eq_smul_one, CrossedCocycle.compDual_smul, CrossedCocycle.compDual_one]

end Defs

/-- **Over a reduced semiring of characteristic two a pseudoroot is unique.** -/
theorem IsPseudoroot.eq_of_charTwo [MulOneClass X] [CommSemiring k] [IsReduced k] [CharP k 2]
    {α : Γ →* MulAut X} {c : CrossedCocycle (α.dualAction kˣ)} {s a a' : X →* kˣ}
    (h : IsPseudoroot c s a) (h' : IsPseudoroot c s a') : a = a' := by
  ext x
  have hsq : (a x : k) ^ 2 = (a' x : k) ^ 2 := by
    simpa using congr(($(h.sq_eq.trans h'.sq_eq.symm) x : k))
  exact CharTwo.add_eq_zero.mp <| IsReduced.eq_zero _
    ⟨2, by rw [CharTwo.add_sq, hsq, CharTwo.add_self_eq_zero]⟩

end TauCeti
