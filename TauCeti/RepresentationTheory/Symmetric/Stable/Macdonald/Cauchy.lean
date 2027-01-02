/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Stable.CauchyKernel
public import TauCeti.RepresentationTheory.Symmetric.Stable.Macdonald.Duality

/-!
# The Macdonald Cauchy identity

Over a field of characteristic zero, suppose neither parameter is a root of unity and the
first Macdonald operator has distinct eigenvalues in each degree under consideration.
This holds in particular for algebraically independent `q,t`. The Macdonald functions then
satisfy the Cauchy identity

`∑_λ P_λ(X;q,t) Q_λ(Y;q,t) = exp (∑_{r ≥ 1} (1 - tʳ)/(1 - qʳ) pᵣ(X) pᵣ(Y) / r)`.

In each bidegree `(n,n)`, the finite sum over partitions of `n` is the reproducing tensor
`TauCeti.SymmetricFunction.macdonaldCauchy`. We give the identity both in the degree completion,
with the common degree recorded by a formal variable, and as a coefficientwise convergent sum
in two countable alphabets. No completion of the coefficient field in the parameter `q` is needed.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995],
  Chapter VI, §§2 and 4, for the kernel and its expansion in the dual Macdonald bases.
* The passage from tensors to two alphabets uses
  `TauCeti.SymmetricFunction.twoAlphabetSum_weightedCauchy_eq_subst_exp` and
  `TauCeti.SymmetricFunction.hasSum_twoAlphabetSum_of_sum_tmul_eq`.
-/

public section

namespace TauCeti.Macdonald

open TensorProduct TauCeti.SymmetricFunction
open scoped MvPowerSeries.WithPiTopology

variable {K : Type*} [Field K] [CharZero K]

variable {q : K} {t : Kˣ} (hq : ∀ r, 0 < r → q ^ r ≠ 1)
  (ht : ∀ r, 0 < r → (t : K) ^ r ≠ 1)
include hq ht

/-- **Macdonald's Cauchy identity in degree `n`**: the reproducing tensor for the
`(q,t)`-scalar product is the sum of `P_λ ⊗ Q_λ` over partitions of `n`. -/
theorem macdonaldCauchy_eq_sum_stableMacdonaldP_tmul_stableMacdonaldQ {n : ℕ}
    (hinj : Function.Injective (eigenvalue q (t : K) n 1 : n.Partition → K)) :
    macdonaldCauchy K q t n =
      ∑ lam : n.Partition, stableMacdonaldP q t lam ⊗ₜ[K] stableMacdonaldQ q t lam :=
  ((sum_tmul_eq_macdonaldCauchy_iff_macdonaldHallInner hq ht _ _).mpr
    (macdonaldHallInner_of_stableMacdonaldP_of_stableMacdonaldQ hq ht hinj)).symm

variable (hinj : ∀ n : ℕ, Function.Injective (eigenvalue q (t : K) n 1 : n.Partition → K))
include hinj

/-- **Macdonald's Cauchy identity in the degree completion**: the coefficient of degree `n`
on the left is the sum of `P_λ ⊗ Q_λ` over the partitions of `n` in `Λ_K ⊗ Λ_K`. -/
theorem mk_sum_stableMacdonaldP_tmul_stableMacdonaldQ_eq_subst_exp :
    (PowerSeries.mk fun n => ∑ lam : n.Partition,
      DirectSum.of _ n (stableMacdonaldP q t lam) ⊗ₜ[K]
        DirectSum.of _ n (stableMacdonaldQ q t lam)) =
      (PowerSeries.exp K).subst (PowerSeries.mk fun r =>
        ((r : K)⁻¹ * ((1 - (t : K) ^ r) / (1 - q ^ r))) •
          (psumOrZero K r ⊗ₜ[K] psumOrZero K r)) := by
  rw [← mk_map_lof_macdonaldCauchy_eq_subst_exp]
  simp only [fun n ↦ macdonaldCauchy_eq_sum_stableMacdonaldP_tmul_stableMacdonaldQ hq ht (hinj n),
    map_sum, TensorProduct.map_tmul, DirectSum.lof_eq_of]

/-- **Macdonald's Cauchy identity in two alphabets**: the sum over all partitions of
`P_λ(X;q,t) Q_λ(Y;q,t)` converges coefficientwise to the exponential kernel. -/
theorem hasSum_stableMacdonaldP_mul_stableMacdonaldQ_macdonaldCauchyKernel [TopologicalSpace K] :
    HasSum (fun μ : Σ n : ℕ, n.Partition =>
      MvPowerSeries.rename Function.Embedding.inl
          (toMvPowerSeries K (DirectSum.of _ μ.1 (stableMacdonaldP q t μ.2))) *
        MvPowerSeries.rename Function.Embedding.inr
          (toMvPowerSeries K (DirectSum.of _ μ.1 (stableMacdonaldQ q t μ.2))))
      (macdonaldCauchyKernel K q t) := by
  rw [macdonaldCauchyKernel_eq_twoAlphabetSum]
  exact hasSum_twoAlphabetSum_of_sum_tmul_eq (ι := Nat.Partition)
    (z := macdonaldCauchy K q t) (u := fun _ ↦ stableMacdonaldP q t)
    (v := fun _ ↦ stableMacdonaldQ q t) fun n ↦
    (macdonaldCauchy_eq_sum_stableMacdonaldP_tmul_stableMacdonaldQ hq ht (hinj n)).symm

end TauCeti.Macdonald
