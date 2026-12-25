/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.WignerSmallD.Jacobi
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Jacobi

/-!
# Wigner's small `d`-functions as terminating Gauss series

`TauCeti.SU2.wignerSmallD_eq_hypergeometric` expresses the reduced matrix elements of SU(2)
in terms of `ordinaryHypergeometric` at `sin²(β/2)`. The Jacobi form fixes the phase in
Edmonds's convention. The Gauss series terminates even at `β = π`, and the half-angle powers
retain their signs for angles outside `[0, π]`.

## References

* A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press, 1957,
  (4.1.23), p. 58.
* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*,
  Vol. 1, Kluwer, 1991, §6.3.4, p. 286 (in their convention).
* NIST *Digital Library of Mathematical Functions*, [18.5.7](https://dlmf.nist.gov/18.5.E7).
-/

public section

namespace TauCeti.SU2

/-- **The hypergeometric form of Wigner's small `d`-function** for all real angles.
For `i, k ≤ d`, write `d = 2j`, `i = j + m'` and `k = j + m`. With `a = |m' - m|`,
`b = |m' + m|` and `r = j - max(|m'|, |m|)`, we have

`d^j_{m'm}(β) = (-1)^{max(k - i, 0)} √(r!(d-r)!/((r+a)!(r+b)!)) sin(β/2)^a cos(β/2)^b
· (a + 1)_r / r! · ₂F₁(-r, d - r + 1; a + 1; sin²(β/2))`. -/
theorem wignerSmallD_eq_hypergeometric (d i k : ℕ) (hi : i ≤ d) (hk : k ≤ d) (β : ℝ) :
    let a := Int.natAbs ((i : ℤ) - k)
    let b := Int.natAbs ((d : ℤ) - i - k)
    let r := min (min i k) (min (d - i) (d - k))
    wignerSmallD d i k β =
      (-1) ^ (k - i) *
        Real.sqrt ((r.factorial * (d - r).factorial : ℕ) /
          ((r + a).factorial * (r + b).factorial : ℕ)) *
        Real.sin (β / 2) ^ a * Real.cos (β / 2) ^ b *
        ((ascPochhammer ℝ r).eval ((a : ℝ) + 1) / r.factorial) *
        ordinaryHypergeometric (𝔸 := ℝ) (-(r : ℝ)) ((d - r + 1 : ℕ) : ℝ) ((a : ℝ) + 1)
          (Real.sin (β / 2) ^ 2) := by
  intro a b r
  have hparam : r + a + b = d - r := by omega
  have hcos : Real.cos β = 1 - 2 * Real.sin (β / 2) ^ 2 := by
    rw [← Real.cos_two_mul_eq_one_sub, mul_div_cancel₀ β two_ne_zero]
  rw [wignerSmallD_eq_jacobi d i k hi hk, hcos,
    Polynomial.eval_one_sub_two_mul_jacobi_eq_ordinaryHypergeometric _ _ _ _
      (ascPochhammer_pos _ _ (by positivity)).ne', ← hparam]
  simp only [a, b, r, Nat.cast_add, Nat.cast_one, ← mul_assoc]

end TauCeti.SU2
