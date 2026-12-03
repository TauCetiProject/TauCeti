/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.Norm.Transitivity

/-!
# The norm of an element through its minimal polynomial

Let `L / K` be a finite extension of fields, `x ∈ L` and `P = minpoly K x`. The tower
`K ⊆ K⟮x⟯ ⊆ L` gives `[L : K⟮x⟯] = [L : K] / deg P`
(`IntermediateField.finrank_div_natDegree_minpoly`), and with it the norm of `x` is a power of
the constant coefficient of `P`:

`N_{L/K}(x) = ((-1) ^ deg P · P(0)) ^ ([L : K] / deg P)`

(`Algebra.norm_eq_coeff_zero_minpoly_pow`). This is the norm counterpart of Mathlib's
`trace_eq_finrank_mul_minpoly_nextCoeff`, written with the exponent `[L : K] / deg P` that the
lifted sums over finite extensions use.
-/

public section

open Module Polynomial

open scoped IntermediateField

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- For `x` in a finite extension `L / K`, `[L : K] / deg (minpoly K x) = [L : K⟮x⟯]`. -/
theorem IntermediateField.finrank_div_natDegree_minpoly (x : L) :
    finrank K L / (minpoly K x).natDegree = finrank K⟮x⟯ L := by
  rw [← adjoin.finrank (.of_finite K x), ← finrank_mul_finrank K K⟮x⟯ L,
    Nat.mul_div_cancel_left _ finrank_pos]

/-- For `x` in a finite extension `L / K` with minimal polynomial `P`,
`N_{L/K}(x) = ((-1) ^ deg P · P(0)) ^ ([L : K] / deg P)`. -/
theorem Algebra.norm_eq_coeff_zero_minpoly_pow (x : L) :
    Algebra.norm K x = ((-1) ^ (minpoly K x).natDegree * (minpoly K x).coeff 0) ^
      (finrank K L / (minpoly K x).natDegree) := by
  have hx : IsIntegral K x := .of_finite K x
  rw [Algebra.norm_eq_norm_adjoin K x, ← IntermediateField.adjoin.powerBasis_gen hx,
    Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,
    IntermediateField.adjoin.powerBasis_dim hx, IntermediateField.adjoin.powerBasis_gen hx,
    IntermediateField.minpoly_gen K x, IntermediateField.finrank_div_natDegree_minpoly]
