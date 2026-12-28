/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.WignerSmallD.Jacobi
public import TauCeti.RingTheory.Polynomial.Jacobi.Gegenbauer

/-!
# The Gegenbauer form of Wigner's small `d`-functions

For integral spin, the central column has equal Jacobi parameters. Its entries can thus be
written using a single family of Gegenbauer polynomials. In Edmonds's convention the two
rows of weights `±n` differ by `(-1)^n`, and the signed power of the sine works for all
real angles.

See A. R. Edmonds, *Angular Momentum in Quantum Mechanics* (1957), (4.1.24) and (4.2.1)–(4.2.6),
and NIST DLMF 18.7.1, 18.7.9 and 18.9.19.
-/

public section

open Polynomial
open scoped Nat

namespace TauCeti.SU2

/-- The central column of the reduced rotation matrix at spin `l`, expressed through
`C_{l-n}^{(n+1/2)}` with `n = |i-l|`. The phase is `(-1)^n` below weight zero and `1`
otherwise. -/
theorem wignerSmallD_eq_gegenbauer (l i : ℕ) (hi : i ≤ 2 * l) (β : ℝ) :
    let n := Int.natAbs ((i : ℤ) - l)
    wignerSmallD (2 * l) i l β =
      (-1) ^ (l - i) * (2 * n - 1)‼ *
        Real.sqrt ((l - n).factorial / (l + n).factorial) * Real.sin β ^ n *
        (gegenbauer (n + 1 / 2 : ℝ) (l - n)).eval (Real.cos β) := by
  intro n
  have hn : n ≤ l := by unfold n; omega
  have hrow : wignerSmallD (2 * l) i l β =
      (-1) ^ (l - i) * wignerSmallD (2 * l) (l + n) l β := by
    rcases le_total l i with h | h
    · have he : l + n = i := by unfold n; omega
      rw [he, Nat.sub_eq_zero_of_le h, pow_zero, one_mul]
    · have he : 2 * l - i = l + n := by unfold n; omega
      have hs : (-1 : ℝ) ^ (i + l) = (-1) ^ (l - i) :=
        neg_one_pow_congr (by simp only [Nat.even_iff]; omega)
      rw [wignerSmallD_reflect _ _ _ hi (by omega), he, hs, show 2 * l - l = l by omega]
  have hpoly := iterate_derivative_jacobi_zero_zero_eq_gegenbauer (R := ℝ) n (l - n)
  rw [Nat.sub_add_cancel hn, map_div₀, map_one, map_ofNat] at hpoly
  rw [hrow, wignerSmallD_eq_ferrers, hpoly, eval_mul, eval_C]
  ring

end TauCeti.SU2
