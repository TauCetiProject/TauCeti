/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DifferentialPolynomial.LambdaBracket.Basic

/-!
# λ-brackets of differential polynomials at constants

Let `{a_λ b} = ∑ (a₍ₙ₎b) λⁿ` be the λ-bracket on differential polynomials over `k` determined by a
matrix `H i j = {yᵢ_λ yⱼ}`. Its value `{a_l b} = ∑ (a₍ₙ₎b) lⁿ` at a constant `l` of `k` is a
differential polynomial, and `{a_l ·}` is a derivation. This file defines this derivation and proves
its rules for an arbitrary matrix `H`.

## Main definitions

* `TauCeti.DifferentialPolynomial.lambdaBracketAt H l a`: the derivation `b ↦ {a_l b}` for `l : k`.

## Main results

* `TauCeti.DifferentialPolynomial.lambdaBracketAt_eq_sum`: the formula `{a_l b} = ∑ (a₍ₙ₎b) lⁿ`.
* `TauCeti.DifferentialPolynomial.lambdaBracketAt_deriv_left`,
  `TauCeti.DifferentialPolynomial.lambdaBracketAt_deriv_right`: sesquilinearity.
* `TauCeti.DifferentialPolynomial.lambdaBracketAt_X_X`: the values on the derivatives of the
  indeterminates.
* `TauCeti.DifferentialPolynomial.map_lambdaBracketAt`: homomorphisms which preserve λ-brackets
  preserve their values at constants.

## Implementation notes

The value at `l` is computed by letting the differential operator `{a_λ b}` act on `1`, where `X`
acts by `∂ + l`.
-/

public section

noncomputable section

namespace TauCeti.DifferentialPolynomial

open Derivation.OperatorRing
open MvPolynomial (C X)
open OreExtension (smul_eq_C_mul)

variable {k ι : Type*} [CommRing k] (H : Matrix ι ι (deriv k ι).OperatorRing)

/-- **The λ-bracket at a constant** `l`: the derivation `b ↦ {a_l b} = ∑ (a₍ₙ₎b) lⁿ`, which depends
linearly on `a`. See `TauCeti.DifferentialPolynomial.lambdaBracketAt_eq_sum` for the formula. -/
def lambdaBracketAt (l : k) : DifferentialPolynomial k ι →ₗ[k]
    Derivation k (DifferentialPolynomial k ι) (DifferentialPolynomial k ι) where
  toFun a := .mk' (LinearMap.applyₗ 1 ∘ₗ
      ((deriv k ι).shiftedOperatorRingEnd (C l)).toLinearMap ∘ₗ
        (lambdaBracket H a : DifferentialPolynomial k ι →ₗ[k] _)) fun b c ↦ by
    simp [smul_eq_C_mul]
  map_add' a b := by ext; simp
  map_smul' r a := by ext; simp

/-- The value at `l` is the action of the differential operator `{a_λ b}` on `1`, where `X` acts by
`∂ + l`. -/
theorem lambdaBracketAt_apply (l : k) (a b : DifferentialPolynomial k ι) :
    lambdaBracketAt H l a b =
      (deriv k ι).shiftedOperatorRingEnd (C l) (lambdaBracket H a b) 1 :=
  (rfl)

/-- The bracket at the constant `l` is the value `∑ (a₍ₙ₎b) lⁿ` of the polynomial `{a_λ b}`. -/
theorem lambdaBracketAt_eq_sum (l : k) (a b : DifferentialPolynomial k ι) :
    lambdaBracketAt H l a b =
      (lambdaBracket H a b).toFinsupp.sum fun n p ↦ p * C l ^ n :=
  Derivation.shiftedOperatorRingEnd_apply_one _ (MvPolynomial.derivation_C _ _) _

/-- **Sesquilinearity on the right** of the bracket at a constant `l`:
`{a_l ∂b} = (∂ + l) {a_l b}`. -/
@[simp]
theorem lambdaBracketAt_deriv_right (l : k) (a b : DifferentialPolynomial k ι) :
    lambdaBracketAt H l a (deriv k ι b) =
      deriv k ι (lambdaBracketAt H l a b) + l • lambdaBracketAt H l a b := by
  simp [lambdaBracketAt_apply, MvPolynomial.smul_eq_C_mul]

/-- **Sesquilinearity on the left** of the bracket at a constant `l`: `{∂a_l b} = -l {a_l b}`. -/
@[simp]
theorem lambdaBracketAt_deriv_left (l : k) (a b : DifferentialPolynomial k ι) :
    lambdaBracketAt H l (deriv k ι a) b = -(l • lambdaBracketAt H l a b) := by
  have h : (C l : DifferentialPolynomial k ι) = l • 1 := MvPolynomial.C_eq_smul_one
  simp [lambdaBracketAt_apply, h]

/-- The bracket at a constant `l` with a constant on the left vanishes. -/
@[simp]
theorem lambdaBracketAt_C_left (l r : k) : lambdaBracketAt H l (C r) = 0 := by
  ext
  simp [lambdaBracketAt_apply]

/-- The bracket at a constant `l` with `1` on the left vanishes. -/
@[simp]
theorem lambdaBracketAt_one_left (l : k) : lambdaBracketAt H l 1 = 0 :=
  lambdaBracketAt_C_left H l 1

/-- The bracket of two derivatives of indeterminates at a constant `l`:
`{yᵢ⁽ᵐ⁾_l yⱼ⁽ⁿ⁾} = (-l)ᵐ (∂ + l)ⁿ {yᵢ_l yⱼ}`, where `{yᵢ_l yⱼ}` is the value at `l` of the
polynomial `H i j`. -/
theorem lambdaBracketAt_X_X (l : k) (p q : ι × ℕ) :
    lambdaBracketAt H l (X p) (X q) = (-l) ^ p.2 • (fun f ↦ deriv k ι f + l • f)^[q.2]
      ((H p.1 q.1).toFinsupp.sum fun n f ↦ f * C l ^ n) := by
  obtain ⟨i, m⟩ := p
  obtain ⟨j, n⟩ := q
  induction m with
  | zero =>
    induction n with
    | zero => simp [lambdaBracketAt_eq_sum]
    | succ n ih =>
      rw [← deriv_X (j, n), lambdaBracketAt_deriv_right, ih]
      simp [Function.iterate_succ_apply']
  | succ m ih =>
    rw [← deriv_X (i, m), lambdaBracketAt_deriv_left, ih]
    simp [smul_smul, pow_succ']

/-- The bracket of the indeterminates themselves at a constant `l` is the value at `l` of the
polynomial `H i j`. -/
theorem lambdaBracketAt_X_zero_X_zero (l : k) (i j : ι) :
    lambdaBracketAt H l (X (i, 0)) (X (j, 0)) =
      (H i j).toFinsupp.sum fun n f ↦ f * C l ^ n := by
  simp [lambdaBracketAt_X_X]

variable {H} in
/-- A homomorphism which preserves λ-brackets and maps the constant `l` to a constant `l'` maps the
bracket at `l` to the bracket at `l'`. -/
theorem map_lambdaBracketAt {K κ : Type*} [CommRing K] {H' : Matrix κ κ (deriv K κ).OperatorRing}
    {φ : DifferentialPolynomial k ι →+* DifferentialPolynomial K κ}
    (hφ : ∀ a, φ (deriv k ι a) = deriv K κ (φ a))
    (hH : ∀ i j, map φ hφ (H i j) = lambdaBracket H' (φ (X (i, 0))) (φ (X (j, 0))))
    {l : k} {l' : K} (hl : φ (C l) = C l') (a b : DifferentialPolynomial k ι) :
    φ (lambdaBracketAt H l a b) = lambdaBracketAt H' l' (φ a) (φ b) := by
  rw [lambdaBracketAt_eq_sum, lambdaBracketAt_eq_sum, ← map_lambdaBracket hφ hH, toFinsupp_map,
    Finsupp.sum_mapRange_index (by simp), map_finsuppSum]
  simp [hl]

end TauCeti.DifferentialPolynomial
