/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.EquationalCriterion
import TauCeti.LinearAlgebra.Dual.FiniteProjective

/-!
# The equational criterion for surjections onto a flat module

Let `p : F → V` be a surjection from a projective module onto a flat module. By the equational
criterion for flatness, each element of the kernel of `p` is killed by an endomorphism of `F`
over `V`.

## Main results

* `Module.Flat.exists_comp_eq_and_apply_eq_zero`: if `p m = 0`, then some endomorphism `h` of `F`
  satisfies `p ∘ h = p` and `h m = 0`.

## References

* [The Stacks Project, Tag 058D](https://stacks.math.columbia.edu/tag/058D), the equational
  criterion for flatness in terms of maps from free modules.
-/

public section

namespace Module.Flat

/-- For a surjection `p : F → V` from a projective module onto a flat module, each `m` in the
kernel of `p` is killed by some endomorphism `h` of `F` over `V`. -/
theorem exists_comp_eq_and_apply_eq_zero {R V F : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [Module.Flat R V] [AddCommGroup F] [Module R F] [Module.Projective R F] {p : F →ₗ[R] V}
    (hp : Function.Surjective p) {m : F} (hm : p m = 0) :
    ∃ h : F →ₗ[R] F, p ∘ₗ h = p ∧ h m = 0 := by
  -- The dual basis lemma writes `m` as a finite combination `∑ⱼ φⱼ(m) bⱼ`. The map `q` takes the
  -- coefficients `φⱼ` and `i` forms the combination of the `bⱼ`.
  obtain ⟨_, b, φ, hm'⟩ := TauCeti.exists_sum_dual_smul_eq_self (R := R) m
  let q := LinearMap.pi φ
  let i := Fintype.linearCombination R b
  have hi : i (q m) = m := by simpa [i, q, Fintype.linearCombination_apply] using hm'
  -- By flatness `p ∘ i` factors as `y ∘ a` through a free module, with `a (q m) = 0`.
  obtain ⟨n, a, y, hy, ha⟩ := exists_factorization_of_apply_eq_zero_of_free (f := q m) (x := p ∘ₗ i)
    (by rw [LinearMap.comp_apply, hi, hm])
  obtain ⟨y', rfl⟩ := Module.projective_lifting_property p y hp
  have hp' : p ∘ₗ (y' ∘ₗ a - i) = 0 := by
    rw [LinearMap.comp_sub, ← LinearMap.comp_assoc, ← hy, sub_self]
  refine ⟨LinearMap.id + (y' ∘ₗ a - i) ∘ₗ q, ?_, by simp [ha, hi]⟩
  rw [LinearMap.comp_add, ← LinearMap.comp_assoc, hp', LinearMap.zero_comp, add_zero,
    LinearMap.comp_id]

end Module.Flat
