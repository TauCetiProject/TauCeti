/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.RimHook
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Algebra
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Generators
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.MurnaghanNakayama

/-!
# The Murnaghan–Nakayama rule in the symmetric functions

In the ring `Λ_R` of symmetric functions over a commutative ring, multiplying a Schur function by
the power sum `p_r`, for `r ≠ 0`, adds rim hooks with signs:

`p_r · s_ν = ∑_μ (-1)^(ht(μ/ν)) s_μ`,

the sum running over the partitions `μ` of `|ν| + r` whose Young diagram contains that of `ν` with
a rim hook as complement (`YoungDiagram.IsRimHook`), and `ht(μ/ν)` being one less than the number
of rows the rim hook meets (`YoungDiagram.rimHookHeight`). The identity descends from the rule in
finitely many variables (`TauCeti.psum_mul_schurPoly`), both in homogeneous degree `n + r`
(`TauCeti.stableSymmetricMul_stableSchur_stablePsum`) and in `Λ_R`
(`TauCeti.SymmetricFunction.of_stablePsum_mul_of_stableSchur`).

## Main results

* `TauCeti.stableSymmetricMul_stableSchur_stablePsum`,
  `TauCeti.SymmetricFunction.of_stablePsum_mul_of_stableSchur`: **the Murnaghan–Nakayama rule**
  `p_r · s_ν = ∑ (-1)^(ht(μ/ν)) s_μ` over rim hooks.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 3, Example 11.
* R. P. Stanley, *Enumerative Combinatorics, Vol. 2*, Theorem 7.17.1.
-/

public section

namespace TauCeti

open MvPolynomial DirectSum YoungDiagram

variable {R : Type*} [CommRing R] {n r : ℕ}

open scoped Classical in
/-- **The Murnaghan–Nakayama rule for Schur functions** in degree `n + r`: for `r ≠ 0`, multiplying
the Schur function `s_ν` of a partition `ν` of `n` by the power sum `p_r` gives the sum of the
`(-1)^(ht(μ/ν)) s_μ` over the partitions `μ` of `n + r` whose Young diagram contains that of `ν`
with a rim hook as complement. -/
theorem stableSymmetricMul_stableSchur_stablePsum (ν : n.Partition) (hr : r ≠ 0) :
    stableSymmetricMul R n r (stableSchur R ν) (stablePsum R hr) =
      ∑ μ : (n + r).Partition with (ofPartition μ).IsRimHook (ofPartition ν),
        (-1 : R) ^ (ofPartition μ).rimHookHeight (ofPartition ν) • stableSchur R μ := by
  refine stableSymmetricSubmodule_ext fun d => Subtype.ext ?_
  rw [coe_stableSymmetricProj_stableSymmetricMul, coe_stableSymmetricProj_stableSchur,
    coe_stableSymmetricProj_stablePsum, mul_comm, psum_mul_schurPoly _ (Nat.pos_of_ne_zero hr),
    map_sum, Submodule.coe_sum]
  simp [coe_stableSymmetricProj_stableSchur, smul_eq_C_mul]

namespace SymmetricFunction

open scoped Classical in
/-- **The Murnaghan–Nakayama rule** in the symmetric functions: for a partition `ν` of `n` and
`r ≠ 0`, `p_r · s_ν = ∑_μ (-1)^(ht(μ/ν)) s_μ`, the sum running over the partitions `μ` of `n + r`
whose Young diagram contains that of `ν` with a rim hook as complement. -/
theorem of_stablePsum_mul_of_stableSchur (ν : n.Partition) (hr : r ≠ 0) :
    DirectSum.of _ r (stablePsum R hr) * DirectSum.of _ n (stableSchur R ν) =
      ∑ μ : (n + r).Partition with (ofPartition μ).IsRimHook (ofPartition ν),
        (-1 : R) ^ (ofPartition μ).rimHookHeight (ofPartition ν) •
          (DirectSum.of _ (n + r) (stableSchur R μ) : SymmetricFunction R) := by
  rw [mul_comm, DirectSum.of_mul_of, gMul_mul_stableSymmetricSubmodule,
    stableSymmetricMul_stableSchur_stablePsum, map_sum]
  simp_rw [DirectSum.of_smul]

end SymmetricFunction

end TauCeti
