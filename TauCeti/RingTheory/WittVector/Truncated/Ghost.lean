/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.WittVector.Truncated

import TauCeti.RingTheory.WittVector.Ramified.PTypical
import TauCeti.RingTheory.WittVector.Units

/-!
# Ghost components of truncated Witt vectors

The first `n` ghost components of a Witt vector depend only on its truncation
to length `n`. When multiplication by `p` on the coefficient ring is injective,
these components determine the entire truncated vector.

## References

* Langer and Zink, *De Rham–Witt cohomology for a proper and smooth morphism*,
  §1.1.
-/

public section

namespace TruncatedWittVector

open scoped nonZeroDivisors

variable {p n : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

/-- The `i`th ghost component of a Witt vector truncated to length `n`. -/
noncomputable def ghostComponent (i : Fin n) : TruncatedWittVector p n R →+* R :=
  (WittVector.truncate n).liftOfRightInverse out truncateFun_out
    ⟨WittVector.ghostComponent i.val, by
      intro x hx
      rw [WittVector.mem_ker_truncate] at hx
      rw [RingHom.mem_ker, WittVector.ghostComponent_apply, aeval_wittPolynomial]
      apply Finset.sum_eq_zero
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [hx j (hj'.trans_le i.isLt), zero_pow, mul_zero]
      exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

/-- Computing a retained ghost component commutes with truncation from full Witt vectors. -/
@[simp]
theorem ghostComponent_wittVector_truncate (i : Fin n) (x : WittVector p R) :
    ghostComponent i (WittVector.truncate n x) = WittVector.ghostComponent i.val x :=
  RingHom.liftOfRightInverse_comp_apply _ _ _ _ _

/-- The finite ghost component is the full ghost component of the zero-padded vector. -/
theorem ghostComponent_apply (i : Fin n) (x : TruncatedWittVector p n R) :
    ghostComponent i x = WittVector.ghostComponent i.val x.out := by
  have hout : WittVector.truncate n x.out = x := truncateFun_out x
  simpa only [hout] using ghostComponent_wittVector_truncate i x.out

/-- Restriction preserves each retained ghost component. -/
@[simp]
theorem ghostComponent_truncate {m : ℕ} (h : n ≤ m) (i : Fin n)
    (x : TruncatedWittVector p m R) :
    ghostComponent i (truncate h x) = ghostComponent (Fin.castLE h i) x := by
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p m R x
  simp only [truncate_wittVector_truncate, ghostComponent_wittVector_truncate, Fin.val_castLE]

/-- The zeroth ghost component of a nonempty truncation is its zeroth Witt coordinate. -/
@[simp low]
theorem ghostComponent_zero (x : TruncatedWittVector p (n + 1) R) :
    ghostComponent 0 x = x.coeff 0 := by
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p (n + 1) R x
  simp only [ghostComponent_wittVector_truncate, WittVector.ghostComponent_apply,
    WittVector.coeff_truncate, Fin.val_zero, wittPolynomial_zero, MvPolynomial.aeval_X]

/-- At every length at least two, the first ghost component is `x₀ ^ p + p * x₁`. -/
theorem ghostComponent_one (x : TruncatedWittVector p (n + 2) R) :
    ghostComponent 1 x = x.coeff 0 ^ p + p * x.coeff 1 := by
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p (n + 2) R x
  simp only [ghostComponent_wittVector_truncate, WittVector.ghostComponent_one,
    WittVector.coeff_truncate, Fin.val_zero, Fin.val_one]

/-- If `p` is a nonzerodivisor, the retained ghost components determine a truncated Witt vector. -/
theorem ghostComponents_injective (hp : (p : R) ∈ R⁰) :
    Function.Injective fun (x : TruncatedWittVector p n R) (i : Fin n) ↦ ghostComponent i x := by
  intro x y h
  ext i
  have hp' : algebraMap ℤ R (p : ℤ) ∈ R⁰ := by simpa using hp
  have hi := TauCeti.eq_of_forall_le_ramifiedGhost_eq (q := p)
    (x := x.out.coeff) (y := y.out.coeff) (n := i.val) hp' (fun j hj ↦ by
      have hghost := congrFun h (⟨j, hj.trans_lt i.isLt⟩ : Fin n)
      simpa only [ghostComponent_apply, TauCeti.ramifiedGhost_natCast_self_coeff] using hghost)
    i.val le_rfl
  simpa only [coeff_out] using hi

end TruncatedWittVector
