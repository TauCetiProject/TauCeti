/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Ring.Hom.InjSurj
import Mathlib.RingTheory.Localization.Integral

/-!
# Derivations vanish on separable elements

Let `S` be a domain and `D` a derivation of `S` vanishing on a subalgebra `B`. Then `D` is
`B`-linear, so `0 = D (p(x)) = p'(x) · D x` whenever `x ∈ S` is a root of a polynomial `p` over
`B`. Hence `D x = 0` as soon as `p'(x) ≠ 0`. Such a polynomial exists in two situations:

* `x` is separable over the fraction field of `B`: clear denominators in the minimal polynomial;
* `S` has characteristic zero and `x` is algebraic over `B`: take a nonzero polynomial `p` over
  `B` of least degree with `p(x) = 0`. It is not constant, so `p'` is nonzero of smaller degree.

Algebraicity alone does not suffice in positive characteristic: in characteristic `q` the
derivation `d/dX` of `𝔽_q[X]` vanishes on the subalgebra `𝔽_q[X^q]`, over which `X` is algebraic,
but not on `X`.

This is the algebraic input to the nonvanishing of the Jacobian determinant of a family of
polynomials over which the polynomial ring is algebraic in characteristic zero
(`SymmetricAlgebra.jacobian_ne_zero`), or separable
(`Representation.jacobian_ne_zero_of_surjective_aeval`).

## Main results

* `Derivation.apply_eq_zero_of_aeval_derivative_ne_zero`: a derivation of a domain vanishing on a
  subalgebra vanishes on every simple root of a polynomial over it.
* `Derivation.apply_eq_zero_of_isAlgebraic`: in a domain of characteristic zero, a derivation
  vanishing on a subalgebra vanishes on every element algebraic over it.
* `Derivation.apply_eq_zero_of_isSeparable`: a derivation of a ring vanishing on a subalgebra
  vanishes on every element separable over the fraction field of the subalgebra.

## References

* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, Cambridge University Press (1990),
  Chapter 3, for this argument in the proof of the Jacobian criterion.
-/

public section

open Polynomial

namespace Derivation

variable {R S : Type*} [CommRing R] [CommRing S] [IsDomain S] [Algebra R S]

/-- If a derivation of a domain `S` vanishes on a subalgebra `B`, then it vanishes on every simple
root `x ∈ S` of a polynomial `p` over `B`: indeed `0 = D (p(x)) = p'(x) · D x`. -/
theorem apply_eq_zero_of_aeval_derivative_ne_zero (D : Derivation R S S) {B : Subalgebra R S}
    (hD : ∀ b ∈ B, D b = 0) {x : S} {p : B[X]} (hp : aeval x p = 0)
    (hp' : aeval x (derivative p) ≠ 0) : D x = 0 := by
  -- Since `D` vanishes on `B`, it is a derivation over `B`.
  let D' : Derivation B S S :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun b s ↦ by
        simp [Subalgebra.smul_def, D.leibniz, hD b b.property]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }
  have h := D'.map_aeval p x
  rw [hp, map_zero, smul_eq_mul] at h
  exact (mul_eq_zero.1 h.symm).resolve_left hp'

/-- In a domain of characteristic zero, a derivation vanishing on a subalgebra `B` vanishes on
every element algebraic over `B`. -/
theorem apply_eq_zero_of_isAlgebraic [CharZero S] (D : Derivation R S S) {B : Subalgebra R S}
    (hD : ∀ b ∈ B, D b = 0) {x : S} (hx : IsAlgebraic B x) : D x = 0 := by
  classical
  -- Choose an annihilating polynomial of `x` over `B` of least degree.
  have hex : ∃ n, ∃ p : B[X], p ≠ 0 ∧ aeval x p = 0 ∧ p.natDegree = n :=
    ⟨_, _, hx.choose_spec.1, hx.choose_spec.2, rfl⟩
  obtain ⟨p, hp0, hpx, hpn⟩ := Nat.find_spec hex
  have hinj : Function.Injective (algebraMap B S) := Subtype.val_injective
  -- It is not constant, so its derivative is nonzero of smaller degree.
  have hp1 : p.natDegree ≠ 0 := by
    intro h0
    rw [eq_C_of_natDegree_eq_zero h0, aeval_C, map_eq_zero_iff _ hinj] at hpx
    exact hp0 (by rw [eq_C_of_natDegree_eq_zero h0, hpx, map_zero])
  have hdp : derivative p ≠ 0 := by
    intro h
    have : derivative (p.map (algebraMap B S)) = 0 := by
      rw [derivative_map, h, Polynomial.map_zero]
    rw [derivative_eq_zero, natDegree_map_eq_of_injective hinj] at this
    exact hp1 this
  exact D.apply_eq_zero_of_aeval_derivative_ne_zero hD hpx fun h ↦
    (natDegree_derivative_lt hp1).not_ge (hpn ▸ Nat.find_min' hex ⟨_, hdp, h, rfl⟩)

omit [IsDomain S] in
/-- **A derivation vanishes on separable elements.** Let `B` be a subalgebra of a ring `S`, let
`K` be the fraction field of `B` and `L` a field extension of `K` containing `S`. A derivation of
`S` vanishing on `B` vanishes on every element of `S` which is separable over `K`. -/
theorem apply_eq_zero_of_isSeparable (D : Derivation R S S) {B : Subalgebra R S}
    (hD : ∀ b ∈ B, D b = 0) (K L : Type*) [Field K] [Field L] [Algebra B K] [IsFractionRing B K]
    [Algebra S L] [FaithfulSMul S L] [Algebra K L] [IsScalarTower B K L] {x : S}
    (hx : IsSeparable K (algebraMap S L x)) : D x = 0 := by
  -- Clear denominators in the minimal polynomial of `x` over `K`.
  obtain ⟨b, hb, hq⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors B) (minpoly K (algebraMap S L x))
  set q := IsLocalization.integerNormalization (nonZeroDivisors B) (minpoly K (algebraMap S L x))
  rw [← algebraMap_smul K b, smul_eq_C_mul] at hq
  have hinj : Function.Injective (algebraMap S L) := FaithfulSMul.algebraMap_injective S L
  have : IsDomain S := Function.Injective.isDomain (algebraMap S L) hinj
  have hbL : algebraMap K L (algebraMap B K b) ≠ 0 := by
    rw [Ne, map_eq_zero]
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  refine D.apply_eq_zero_of_aeval_derivative_ne_zero hD (p := q) (hinj ?_) fun h ↦ ?_
  · rw [← aeval_algebraMap_apply, map_zero, ← aeval_map_algebraMap K, hq, map_mul,
      minpoly.aeval, mul_zero]
  · have h' := congrArg (algebraMap S L) h
    rw [← aeval_algebraMap_apply, map_zero, ← aeval_map_algebraMap K, ← derivative_map, hq,
      derivative_C_mul, map_mul, aeval_C] at h'
    exact (mul_ne_zero hbL (hx.aeval_derivative_ne_zero (minpoly.aeval _ _))) h'

end Derivation
