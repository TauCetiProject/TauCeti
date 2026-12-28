/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Algebra.Ring.Divisibility.Lemmas

/-!
# Vanishing orders of semi-invariants along a fixed divisor

Let `A` be an algebra over a field `K`, not necessarily commutative. Suppose an algebra
endomorphism `σ` of `A` is the identity modulo the right ideal `x A` (every `q - σ q` has the form
`x * r`) and sends `x` to `ζ • x`, where `ζ ∈ K` is a primitive `e`-th root of unity.
An element `p` transforming by `ζ ^ a`, with `a < e`, is divisible by `x ^ a` on the left, that is,
`p ∈ x ^ a A`; no regularity of `x` is needed. The inverse normal character forces divisibility by
`x ^ (e - 1)`.

This formulation works directly in an algebra, without choosing polynomial coordinates
along the divisor. It applies to the determinant semi-invariant given by the Jacobian of
invariant polynomials. The coefficient field can have arbitrary characteristic; the
primitive-root hypothesis specifies the actual normal character.

## References

* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, Cambridge (1990), Chapter 3.
* R. Kane, *Reflection Groups and Invariant Theory*, Springer (2001), §18.
-/

public section

namespace AlgHom

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- If `σ` is the identity modulo the right ideal `x A` (every `q - σ q` has the form `x * r`),
scales `x` by a primitive `e`-th root `ζ`, and scales `p` by `ζ ^ a` with `a < e`, then `x ^ a`
divides `p` on the left (`p ∈ x ^ a A`). The ring `A` need not be commutative and `x` may be a zero
divisor. -/
theorem pow_dvd_of_apply_eq_pow_smul (σ : A →ₐ[K] A) {x : A}
    {ζ : K} {e a : ℕ} (hζ : IsPrimitiveRoot ζ e) (ha : a < e)
    (hσ : ∀ q, x ∣ q - σ q) (hσx : σ x = ζ • x)
    {p : A} (hp : σ p = ζ ^ a • p) : x ^ a ∣ p := by
  suffices h : ∀ k ≤ a, x ^ k ∣ p from h a le_rfl
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    obtain ⟨q, rfl⟩ := ih (by omega)
    obtain ⟨r, hr⟩ := hσ q
    have hne : ζ ^ k - ζ ^ a ≠ 0 :=
      sub_ne_zero.2 fun h ↦ by have := hζ.pow_inj (by omega) ha h; omega
    -- Comparing `σ (x ^ k * q)` with `ζ ^ a • (x ^ k * q)` modulo `x ^ (k + 1)`.
    have hσk : σ (x ^ k * q) = ζ ^ k • (x ^ k * σ q) := by
      simp [hσx, smul_pow]
    have h : (ζ ^ k - ζ ^ a) • (x ^ k * q) = x ^ (k + 1) * ζ ^ k • r := by
      calc (ζ ^ k - ζ ^ a) • (x ^ k * q)
          = ζ ^ k • (x ^ k * (q - σ q)) := by
            rw [sub_smul, ← hp, hσk, mul_sub, smul_sub]
        _ = x ^ (k + 1) * ζ ^ k • r := by
            rw [hr, ← mul_assoc, ← pow_succ, mul_smul_comm]
    simpa [hne] using dvd_smul_of_dvd (ζ ^ k - ζ ^ a)⁻¹ (Dvd.intro _ h.symm)

/-- An inverse normal character semi-invariant vanishes to order at least `e - 1`
along the divisor fixed by `σ`. For `e = 0` the exponent is `0` and the statement is trivial. -/
theorem pow_sub_one_dvd_of_smul_apply_eq (σ : A →ₐ[K] A) {x : A}
    {ζ : K} {e : ℕ} (hζ : IsPrimitiveRoot ζ e)
    (hσ : ∀ q, x ∣ q - σ q) (hσx : σ x = ζ • x)
    {p : A} (hp : ζ • σ p = p) : x ^ (e - 1) ∣ p := by
  obtain rfl | he := e.eq_zero_or_pos
  · simp
  apply σ.pow_dvd_of_apply_eq_pow_smul hζ (Nat.sub_lt he one_pos) hσ hσx
  have hz : ζ ≠ 0 := (hζ.isUnit he.ne').ne_zero
  apply (smul_right_injective A hz)
  have hpow : ζ * ζ ^ (e - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel he, hζ.pow_eq_one]
  simpa only [smul_smul, hpow, one_smul] using hp

end AlgHom
