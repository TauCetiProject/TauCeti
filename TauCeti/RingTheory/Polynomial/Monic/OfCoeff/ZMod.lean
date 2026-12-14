/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.ZMod.AddMulEquiv
public import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Basic
import Mathlib.Tactic.Ring

/-!
# Monic integer lifts of residue tuples modulo `p ^ 2`

A tuple of residues modulo `p ^ 2` is a pair `(a, b)` of tuples of residues modulo `p`, through
`TauCeti.zmodSqPairEquiv`, slot by slot `a i + p * b i`. This file records what that splitting does
to the monic integer polynomial whose lower coefficients are the canonical representatives: it is
the monic lift of `a` plus `p` times the lift of `b` of degree `< n`. This is the form in which
monic polynomials modulo `p ^ 2` are counted fibrewise over their reduction modulo `p`.

## Main results

* `TauCeti.Polynomial.monicOfCoeff_val_zmodSqPairEquiv`: the monic lift of
  `TauCeti.zmodSqPairEquiv p n (a, b)` is `F_a + p B_b`, the monic lift of `a` plus `p` times the
  lift of `b` of degree `< n`.
-/

public section

open Polynomial

namespace TauCeti.Polynomial

variable {p : ℕ}

/-- The polynomial with lower coefficients `(a i).val + p * (b i).val` is the polynomial with lower
coefficients `(a i).val` plus `p` times the polynomial of degree `< n` with coefficients
`(b i).val`. -/
theorem monicOfCoeff_val_zmodSqPairEquiv [NeZero p] {n : ℕ}
    (ab : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    monicOfCoeff (fun i ↦ ((zmodSqPairEquiv p n ab i).val : ℤ)) =
      monicOfCoeff (fun i ↦ ((ab.1 i).val : ℤ)) +
        C (p : ℤ) * ((degreeLTEquiv ℤ n).symm fun i ↦ ((ab.2 i).val : ℤ) : ℤ[X]) := by
  have hc : (fun i ↦ ((zmodSqPairEquiv p n ab i).val : ℤ)) =
      (fun i ↦ ((ab.1 i).val : ℤ)) + (p : ℤ) • fun i ↦ ((ab.2 i).val : ℤ) := by
    ext i
    simp
  rw [hc, monicOfCoeff_eq_X_pow_add, monicOfCoeff_eq_X_pow_add, map_add,
    map_smul, Submodule.coe_add, Submodule.coe_smul, smul_eq_C_mul]
  ring

end TauCeti.Polynomial
