/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.ReversePlanePartition
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.PrincipalSpecialization
import TauCeti.Combinatorics.Enumerative.CombinatorialClass.Basic
import TauCeti.RingTheory.PowerSeries.ProdOneSubXPow

/-!
# The hook generating functions of reverse plane partitions

For a Young diagram `μ`, the reverse plane partitions of shape `μ`, the fillings of `μ` by natural
numbers that weakly increase along rows and down columns, are counted by size through the hook
lengths `h(u)` of the cells `u` of `μ`: over every commutative ring,

`(∑_π q^|π|) · ∏_(u ∈ μ) (1 - q^(h(u))) = 1`,

and the sum over the reverse plane partitions with positive entries satisfies the same identity
with right side `q^|μ|`. The coefficients of these series are cardinalities of finite types. The
entry `0` is allowed in a reverse plane partition here; Stanley calls these *weak*, and his reverse
plane partitions are those with positive entries.

Subtracting the row index from each entry turns the semistandard tableaux of shape `μ` into the
reverse plane partitions of shape `μ` and lowers the entry sum by `n(μ) = ∑_((i, j) ∈ μ) i`. So the
stable principal specialization `s_μ(1, q, q², …)`, which counts the tableaux by entry sum, is
`q^(n(μ)) ∑_π q^|π|`, and its product formula gives the first identity. Adding `1` to every entry
gives the second.

## Main results

* `stablePrincipalSpecialization_of_stableSchur_eq_X_pow_mul_powerSeriesMk_natCard` in
  `TauCeti.SymmetricFunction`: `s_μ(1, q, q², …) = q^(n(μ)) ∑_π q^|π|`, over every commutative
  semiring.
* `YoungDiagram.powerSeriesMk_natCard_reversePlanePartition_mul_prod_hookLength`: the hook
  generating function of the reverse plane partitions of shape `μ`.
* `YoungDiagram.natCard_reversePlanePartition_eq_natCard_weight_hookLength`: the reverse plane
  partitions of shape `μ` and size `n` are as many as the functions `a` on the cells of `μ` with
  `∑_u a(u) h(u) = n`.
* `YoungDiagram.powerSeriesMk_natCard_isPositive_reversePlanePartition_mul_prod_hookLength`: the
  hook generating function of those with positive entries.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Theorem 7.22.1 and (7.112).
* A. P. Hillman and R. M. Grassl, *Reverse plane partitions and tableau hook numbers*, J. Combin.
  Theory Ser. A 21 (1976), 216–221, for a bijective proof, which is not the one given here.
* C. Defant (AxiomProver), `EnumerativeCombinatorics/PlanePartition/ReversePlanePartition.lean` in
  the repository AxiomMath/EnumerativeCombinatorics, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache 2.0). The statements and the plan of proof
  follow its `X_pow_rowIndexSum_mul_weakRPPGenFun`,
  `weakRPPGenFun_mul_prod_one_sub_X_pow_hookLength` and
  `rppGenFun_mul_prod_one_sub_X_pow_hookLength`.
-/

public section

open PowerSeries (X)

namespace TauCeti.SymmetricFunction

/-- **The stable principal specialization of a Schur function counts reverse plane partitions**:
`s_μ(1, q, q², …) = q^(n(μ)) ∑_π q^|π|`, where `π` runs over the reverse plane partitions of shape
`μ` and `n(μ) = ∑_((i, j) ∈ μ) i`. -/
theorem stablePrincipalSpecialization_of_stableSchur_eq_X_pow_mul_powerSeriesMk_natCard {R : Type*}
    [CommSemiring R] (μ : YoungDiagram) :
    stablePrincipalSpecialization R (DirectSum.of _ μ.card (stableSchur R (shapePartition μ))) =
      X ^ (∑ c ∈ μ.cells, c.1) *
        PowerSeries.mk fun n ↦ (Nat.card {π : ReversePlanePartition μ // π.size = n} : R) := by
  rw [← CombinatorialClass.powerSeriesMk_natCard_eq_X_pow_mul
    (g := fun T : SemistandardYoungTableau μ ↦ ∑ c ∈ μ.cells, T c.1 c.2)
    (ReversePlanePartition.ssytEquiv μ).symm (∑ c ∈ μ.cells, c.1) fun π ↦ by
      rw [ReversePlanePartition.sum_eq_size_ssytEquiv_add, Equiv.apply_symm_apply]]
  ext n
  rw [coeff_stablePrincipalSpecialization_of_stableSchur, PowerSeries.coeff_mk]

end TauCeti.SymmetricFunction

namespace YoungDiagram

open TauCeti TauCeti.SymmetricFunction

/-- **The hook generating function of reverse plane partitions**: for every Young diagram `μ`,
`(∑_π q^|π|) · ∏_(u ∈ μ) (1 - q^(h(u))) = 1`, where `π` runs over the reverse plane partitions of
shape `μ` and `h(u)` is the hook length of the cell `u`. -/
theorem powerSeriesMk_natCard_reversePlanePartition_mul_prod_hookLength (R : Type*) [CommRing R]
    (μ : YoungDiagram) :
    PowerSeries.mk (fun n ↦ (Nat.card {π : ReversePlanePartition μ // π.size = n} : R)) *
        ∏ c ∈ μ.cells, (1 - X ^ μ.hookLength c) = 1 := by
  apply PowerSeries.X_pow_mul_cancel (k := ∑ c ∈ μ.cells, c.1)
  rw [← mul_assoc,
    ← stablePrincipalSpecialization_of_stableSchur_eq_X_pow_mul_powerSeriesMk_natCard,
    stablePrincipalSpecialization_of_stableSchur_mul_prod, mul_one]

/-- For every `n` there are as many reverse plane partitions of shape `μ` and size `n` as functions
`a` on the cells of `μ` with `∑ u, a u * h u = n`, where `h u` is the hook length of `u`. -/
theorem natCard_reversePlanePartition_eq_natCard_weight_hookLength (μ : YoungDiagram) (n : ℕ) :
    Nat.card {π : ReversePlanePartition μ // π.size = n} =
      Nat.card {a : μ.cells →₀ ℕ // Finsupp.weight (fun u => μ.hookLength u.val) a = n} := by
  have h₁ := μ.powerSeriesMk_natCard_reversePlanePartition_mul_prod_hookLength ℤ
  have h₂ := PowerSeries.mk_natCard_weight_mul_prod_one_sub_X_pow (R := ℤ)
    (d := fun u : μ.cells => μ.hookLength u.val) fun u => (μ.hookLength_pos u.val).ne'
  rw [Finset.prod_coe_sort μ.cells fun c => 1 - X ^ μ.hookLength c] at h₂
  simpa using congrArg (PowerSeries.coeff n)
    (left_inv_eq_right_inv h₁ ((mul_comm _ _).trans h₂))

/-- **The hook generating function of positive reverse plane partitions**: for every Young diagram
`μ`, `(∑_π q^|π|) · ∏_(u ∈ μ) (1 - q^(h(u))) = q^|μ|`, where `π` runs over the reverse plane
partitions of shape `μ` whose entries on `μ` are all positive. -/
theorem powerSeriesMk_natCard_isPositive_reversePlanePartition_mul_prod_hookLength (R : Type*)
    [CommRing R] (μ : YoungDiagram) :
    PowerSeries.mk (fun n ↦
        (Nat.card {π : ReversePlanePartition μ // π.IsPositive ∧ π.size = n} : R)) *
        ∏ c ∈ μ.cells, (1 - X ^ μ.hookLength c) = X ^ μ.card := by
  rw [ReversePlanePartition.powerSeriesMk_natCard_isPositive_eq_X_pow_mul, mul_assoc,
    powerSeriesMk_natCard_reversePlanePartition_mul_prod_hookLength, mul_one]

end YoungDiagram
