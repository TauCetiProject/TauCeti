/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Stable.WeightedHallInner
public import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference.Kernel
import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference.Triangular
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.GeneratingSeries
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Monomial
import TauCeti.RingTheory.PowerSeries.Exp.Subst
import TauCeti.RingTheory.PowerSeries.Log.Basic
import TauCeti.RepresentationTheory.Symmetric.Stable.ExponentialFormula

/-!
# Macdonald's difference operators are self-adjoint for the `(q, t)`-scalar product

Let `F` be a field of characteristic zero and `q t : F`. Macdonald's Cauchy kernel is the formal sum
over all partitions

`Π(x, y) = ∑_μ z_μ⁻¹ ∏ᵢ (1 - t^μᵢ)/(1 - q^μᵢ) p_μ(x) p_μ(y)`.

We prove that Macdonald's operators `D_N^r` (`TauCeti.Macdonald.difference`) act on it in the same
way through the variables `x = (x₀, …, x_{N-1})` and through the variables `y = (y₀, …, y_{N-1})`,
when `q` is not a root of unity. In each degree this is an identity between tensors of polynomials,
`TauCeti.Macdonald.sum_smul_tmul_comm_of_algebraMap_eq_difference`.

If `t` is not a root of unity either, `Π` is dual to the scalar product
`⟨p_λ, p_μ⟩_(q,t) = δ_(λμ) z_λ ∏ᵢ (1 - q^λᵢ)/(1 - t^λᵢ)` of
`TauCeti.SymmetricFunction.macdonaldHallInner`. A symmetric function of degree `n ≤ N` is determined
by its polynomial in `N` variables, so `D_N^r` acts on the symmetric functions of degree `n`, and
the kernel identity says that this action is self-adjoint. Consequently eigenfunctions of `D_N^r`
with different eigenvalues are orthogonal. This is how the Macdonald functions `P_λ(q, t)`, the
eigenfunctions that are triangular in the monomial symmetric functions, are shown to be orthogonal
for a scalar product that does not mention the number of variables.

The operators take values in the field of rational functions, so the results are stated for
symmetric functions `f`, `f'` such that `f'` in `N` variables is `D_N^r f`.

## Main results

* `TauCeti.Macdonald.sum_smul_tmul_comm_of_algebraMap_eq_difference`: `D_N^r` acts in the same way
  on the two factors of the Cauchy kernel.
* `TauCeti.Macdonald.macdonaldHallInner_left_eq_right_of_algebraMap_eq_difference`: `D_N^r` is
  self-adjoint, `⟨D_N^r f, g⟩_(q,t) = ⟨f, D_N^r g⟩_(q,t)`, on symmetric functions of degree `n ≤ N`.
* `TauCeti.Macdonald.macdonaldHallInner_eq_zero_of_difference_eq_mul`: eigenfunctions of `D_N^r`
  with different eigenvalues are orthogonal.

## Proof

By the exponential formula `TauCeti.subst_exp_mk_inv_smul_eq_mk_sum_partition`,
`Π = exp (∑ₙ (1 - tⁿ)/(1 - qⁿ) pₙ(x) pₙ(y) / n)`. Replacing `xᵢ` by `q xᵢ` for `i ∈ I` adds
`∑_{i ∈ I} ∑ⱼ ((t xᵢ yⱼ)ⁿ - (xᵢ yⱼ)ⁿ) / n` to the exponent, so it multiplies `Π` by
`∏_{i ∈ I} ∏ⱼ (1 - xᵢ yⱼ)/(1 - t xᵢ yⱼ)`. With the alternant form of `D_N^r`, the statement becomes
the kernel identity `TauCeti.Macdonald.sum_powersetCard_prod_sub_mul_prod_ite_comm`. The infinite
sum `Π` is handled as a power series whose variable `X` records the degree.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter VI,
  Section 2, for the kernel `Π` and its duality with the scalar product; Section 3,
  (3.11)–(3.12), for the self-adjointness of the operators; Section 4, for the orthogonality of the
  eigenfunctions.
-/

public section

namespace TauCeti.Macdonald

open Finset MvPolynomial SymmetricFunction
open PowerSeries (exp)
open scoped TensorProduct

/-! ### Exponentials of power sums -/

section Exponential

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- The series `exp (∑ₙ aₙ Xⁿ / n)`. -/
private noncomputable def expSum (a : ℕ → A) : PowerSeries A :=
  (exp A).subst (PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • a n)

private theorem hasSubst_mk (a : ℕ → A) :
    PowerSeries.HasSubst (PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • a n) :=
  .of_constantCoeff_zero' (by simp)

private theorem expSum_mul_expSum (a b : ℕ → A) :
    expSum a * expSum b = expSum fun n ↦ a n + b n := by
  rw [expSum, expSum, ← PowerSeries.subst_exp_add (hasSubst_mk a) (hasSubst_mk b), expSum]
  congr 1
  ext n
  simp

private theorem expSum_congr {a b : ℕ → A} (h : ∀ n, n ≠ 0 → a n = b n) :
    expSum a = expSum b := by
  rw [expSum, expSum]
  congr 1
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [h n hn]

private theorem expSum_sum_pow_mul_prod {κ : Type*} (s : Finset κ) (u : κ → A) :
    expSum (fun n ↦ ∑ k ∈ s, u k ^ n) *
      ∏ k ∈ s, (1 - PowerSeries.C (u k) * PowerSeries.X) = 1 := by
  have h : (PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • ∑ k ∈ s, u k ^ n) =
      ∑ k ∈ s, PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • u k ^ n := by
    ext n
    simp [smul_sum]
  rw [expSum, h, subst_exp_sum fun k _ ↦ hasSubst_mk _, ← prod_mul_distrib]
  exact prod_eq_one fun k _ ↦ PowerSeries.subst_exp_mul_one_sub_C_mul_X (u k)

end Exponential

/-! ### The Cauchy kernel in finitely many variables -/

section Kernel

variable {F : Type*} [Field F] [CharZero F] {N : ℕ}

/-- The coefficient of `p_μ(x) p_μ(y)` in Macdonald's Cauchy kernel. -/
private noncomputable def weight (q t : F) {n : ℕ} (μ : n.Partition) : F :=
  (zPart μ : F)⁻¹ * (μ.parts.map fun k ↦ (1 - t ^ k) / (1 - q ^ k)).prod

variable {A : Type*} [CommRing A] [Algebra ℚ A] [Algebra F A]

/-- The Cauchy kernel `∑_μ z_μ⁻¹ ∏ᵢ (1 - t^μᵢ)/(1 - q^μᵢ) p_μ(x) p_μ(y)`, with `X` recording the
degree, and with the variables `x` and `y` specialized along `φ` and `ψ`. -/
private noncomputable def kernel (q t : F) (φ ψ : MvPolynomial (Fin N) F →ₐ[F] A) :
    PowerSeries A :=
  PowerSeries.mk fun n ↦ ∑ μ : n.Partition,
    weight q t μ • (φ (psumPart (Fin N) F μ) * ψ (psumPart (Fin N) F μ))

private theorem kernel_eq_expSum (q t : F) (φ ψ : MvPolynomial (Fin N) F →ₐ[F] A) :
    kernel q t φ ψ = expSum fun n ↦ algebraMap F A ((1 - t ^ n) / (1 - q ^ n)) *
      (φ (psum (Fin N) F n) * ψ (psum (Fin N) F n)) := by
  let : Algebra ℚ F := DivisionRing.toRatAlgebra
  rw [expSum, subst_exp_mk_inv_smul_eq_mk_sum_partition, kernel]
  ext n
  simp only [PowerSeries.coeff_mk]
  refine sum_congr rfl fun μ _ ↦ ?_
  have hz : algebraMap F A (zPart μ : F)⁻¹ = algebraMap ℚ A (zPart μ : ℚ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ F), ← map_inv₀, ← RingHom.comp_apply]
    exact DFunLike.congr_fun (RingHom.ext_rat _ _) _
  simp only [weight, Multiset.prod_map_mul, psumPart, map_multiset_prod, Multiset.map_map,
    Function.comp_def, Algebra.smul_def, map_mul, hz, mul_assoc]

omit [CharZero F] [Algebra ℚ A] in
/-- Rescaling by `q` the variables `xᵢ`, `i ∈ I`, adds `(qⁿ - 1) ∑_{i ∈ I} xᵢⁿ` to `pₙ`. -/
private theorem map_rescale_psum (q : F) (φ : MvPolynomial (Fin N) F →ₐ[F] A)
    (I : Finset (Fin N)) (n : ℕ) :
    φ (rescale (fun k ↦ if k ∈ I then q else 1) (psum (Fin N) F n)) =
      φ (psum (Fin N) F n) + algebraMap F A (q ^ n - 1) * ∑ i ∈ I, φ (X i) ^ n := by
  rw [psum, map_sum, map_sum, map_sum, ← sum_filter_add_sum_filter_not univ (· ∈ I),
    ← sum_filter_add_sum_filter_not univ (· ∈ I) (fun i ↦ φ (X i ^ n)), mul_sum,
    add_right_comm, filter_mem_eq_inter, univ_inter, ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun i hi ↦ ?_
    simp only [map_pow, rescale_X, hi, ↓reduceIte, map_mul, algHom_C, map_sub, map_one]
    ring
  · refine sum_congr rfl fun i hi ↦ ?_
    simp [(mem_filter.1 hi).2]

/-- Rescaling by `q` the variables `xᵢ`, `i ∈ I`, multiplies the Cauchy kernel by
`∏_{i ∈ I} ∏ⱼ (1 - xᵢ yⱼ) / (1 - t xᵢ yⱼ)`. -/
private theorem kernel_rescale_mul_prod {q t : F} (hq : ∀ k, 0 < k → q ^ k ≠ 1)
    (φ ψ : MvPolynomial (Fin N) F →ₐ[F] A) (I : Finset (Fin N)) :
    kernel q t (φ.comp (rescale fun k ↦ if k ∈ I then q else 1)) ψ *
        ∏ i ∈ I, ∏ j, (1 - PowerSeries.C (algebraMap F A t * φ (X i) * ψ (X j)) * PowerSeries.X) =
      kernel q t φ ψ *
        ∏ i ∈ I, ∏ j, (1 - PowerSeries.C (φ (X i) * ψ (X j)) * PowerSeries.X) := by
  have h₁ := expSum_sum_pow_mul_prod (I ×ˢ (univ : Finset (Fin N)))
    fun p ↦ algebraMap F A t * φ (X p.1) * ψ (X p.2)
  have h₂ := expSum_sum_pow_mul_prod (I ×ˢ (univ : Finset (Fin N)))
    fun p ↦ φ (X p.1) * ψ (X p.2)
  have h : kernel q t (φ.comp (rescale fun k ↦ if k ∈ I then q else 1)) ψ *
      expSum (fun n ↦ ∑ p ∈ I ×ˢ (univ : Finset (Fin N)), (φ (X p.1) * ψ (X p.2)) ^ n) =
      kernel q t φ ψ * expSum fun n ↦ ∑ p ∈ I ×ˢ (univ : Finset (Fin N)),
        (algebraMap F A t * φ (X p.1) * ψ (X p.2)) ^ n := by
    simp only [kernel_eq_expSum, expSum_mul_expSum]
    refine expSum_congr fun n hn ↦ ?_
    have hs (c : A) : ∑ p ∈ I ×ˢ (univ : Finset (Fin N)), (c * φ (X p.1) * ψ (X p.2)) ^ n =
        c ^ n * ((∑ i ∈ I, φ (X i) ^ n) * ψ (psum (Fin N) F n)) := by
      rw [psum, map_sum, sum_mul_sum, sum_product, mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [mul_sum]
      exact sum_congr rfl fun j _ ↦ by rw [map_pow]; ring
    have hw : algebraMap F A ((1 - t ^ n) / (1 - q ^ n)) * algebraMap F A (q ^ n - 1) =
        algebraMap F A t ^ n - 1 := by
      have := sub_ne_zero.2 (hq n (Nat.pos_of_ne_zero hn)).symm
      rw [← map_mul, ← map_pow, ← map_one (algebraMap F A), ← map_sub]
      congr 1
      field_simp
      ring
    have hs₁ := hs 1
    simp only [one_mul, one_pow] at hs₁
    rw [AlgHom.comp_apply, map_rescale_psum, hs, hs₁]
    linear_combination (∑ i ∈ I, φ (X i) ^ n) * ψ (psum (Fin N) F n) * hw
  rw [prod_product] at h₁ h₂
  linear_combination (∏ i ∈ I, ∏ j,
      (1 - PowerSeries.C (algebraMap F A t * φ (X i) * ψ (X j)) * PowerSeries.X)) *
    (∏ i ∈ I, ∏ j, (1 - PowerSeries.C (φ (X i) * ψ (X j)) * PowerSeries.X)) * h -
    kernel q t (φ.comp (rescale fun k ↦ if k ∈ I then q else 1)) ψ *
      (∏ i ∈ I, ∏ j,
        (1 - PowerSeries.C (algebraMap F A t * φ (X i) * ψ (X j)) * PowerSeries.X)) * h₂ +
    kernel q t φ ψ *
      (∏ i ∈ I, ∏ j, (1 - PowerSeries.C (φ (X i) * ψ (X j)) * PowerSeries.X)) * h₁

/-- The factor by which the denominators `1 - t xᵢ yⱼ` times the alternant of `x` times `D_N^r`,
acting on the variables `x`, multiplies the Cauchy kernel (`TauCeti.Macdonald.mul_mk_sum_weight`).
As in `TauCeti.Macdonald.kernel`, `X` records the degree. -/
private noncomputable def factor (t : F) (r : ℕ) (φ ψ : MvPolynomial (Fin N) F →ₐ[F] A) :
    PowerSeries A :=
  ∑ I ∈ (univ : Finset (Fin N)).powersetCard r,
    PowerSeries.C
        (φ (rescale (fun k ↦ if k ∈ I then t else 1) (alternant (Fin N) F fun j ↦ j))) *
      ∏ i, ∏ j, if i ∈ I then 1 - PowerSeries.C (φ (X i) * ψ (X j)) * PowerSeries.X
        else 1 - PowerSeries.C (algebraMap F A t * φ (X i) * ψ (X j)) * PowerSeries.X

omit [CharZero F] [Algebra ℚ A] in
private theorem C_rescale_alternant (φ : MvPolynomial (Fin N) F →ₐ[F] A) (t : F)
    (I : Finset (Fin N)) : PowerSeries.C
        (φ (rescale (fun k ↦ if k ∈ I then t else 1) (alternant (Fin N) F fun j ↦ j))) =
      ∏ i, ∏ j ∈ Ioi i,
        ((if j ∈ I then PowerSeries.C (algebraMap F A t) else 1) * PowerSeries.C (φ (X j)) -
          (if i ∈ I then PowerSeries.C (algebraMap F A t) else 1) * PowerSeries.C (φ (X i))) := by
  rw [alternant_fin_val_eq_vandermonde]
  simp only [map_prod, map_sub, map_mul, rescale_X, algHom_C]
  refine prod_congr rfl fun i _ ↦ prod_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp only [map_one]

omit [CharZero F] [Algebra ℚ A] in
/-- The kernel identity `TauCeti.Macdonald.sum_powersetCard_prod_sub_mul_prod_ite_comm` for the
families `xᵢ X` and `yⱼ`. -/
private theorem factor_mul_comm (t : F) (r : ℕ) (φ ψ : MvPolynomial (Fin N) F →ₐ[F] A) :
    factor t r φ ψ * PowerSeries.C (ψ (alternant (Fin N) F fun j ↦ j)) =
      factor t r ψ φ * PowerSeries.C (φ (alternant (Fin N) F fun j ↦ j)) := by
  have h := sum_powersetCard_prod_sub_mul_prod_ite_comm (PowerSeries.C (algebraMap F A t)) r
    (fun i ↦ PowerSeries.C (φ (X i)) * PowerSeries.X) fun j ↦ PowerSeries.C (ψ (X j))
  have hX (c : Fin N → PowerSeries A) :
      ∏ i, ∏ j ∈ Ioi i, (c j * (PowerSeries.C (φ (X j)) * PowerSeries.X) -
        c i * (PowerSeries.C (φ (X i)) * PowerSeries.X)) =
      PowerSeries.X ^ (∑ i : Fin N, #(Ioi i)) * ∏ i, ∏ j ∈ Ioi i,
        (c j * PowerSeries.C (φ (X j)) - c i * PowerSeries.C (φ (X i))) := by
    simp only [← prod_pow_eq_pow_sum, ← prod_const, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ ↦ prod_congr rfl fun j _ ↦ by ring
  have hψ := C_rescale_alternant ψ t ∅
  have hφ := C_rescale_alternant φ t ∅
  have hX' := hX 1
  simp only [notMem_empty, ↓reduceIte, ← Pi.one_def, rescale_one, AlgHom.id_apply, one_mul,
    Pi.one_apply] at hψ hφ hX'
  simp only [hX fun k ↦ if k ∈ _ then _ else _, hX', ← C_rescale_alternant, ← hψ, ← hφ, mul_assoc,
    ← mul_sum] at h
  rw [mul_left_comm _ (PowerSeries.X ^ _)] at h
  have h₁ (a b : A) : 1 - PowerSeries.C a * (PowerSeries.X * PowerSeries.C b) =
      1 - PowerSeries.C (a * b) * PowerSeries.X := by rw [map_mul]; ring
  have h₂ (a b : A) : 1 - PowerSeries.C b * (PowerSeries.C a * PowerSeries.X) =
      1 - PowerSeries.C (b * a) * PowerSeries.X := by rw [map_mul]; ring
  replace h := PowerSeries.X_pow_mul_cancel h
  simp only [h₁, h₂, ← mul_assoc (PowerSeries.C (algebraMap F A t)), ← map_mul] at h
  simp only [factor]
  exact h

/-- **The Cauchy kernel under a difference operator.** Here `g μ` is `D_N^r p_μ`, given through the
alternant form of `D_N^r`. -/
private theorem mul_mk_sum_weight {q t : F} (hq : ∀ k, 0 < k → q ^ k ≠ 1) (r : ℕ)
    {g : ∀ {n : ℕ}, n.Partition → MvPolynomial (Fin N) F}
    (hg : ∀ {n : ℕ} (μ : n.Partition), alternant (Fin N) F (fun j ↦ j) * g μ =
      ∑ I ∈ (univ : Finset (Fin N)).powersetCard r,
        rescale (fun k ↦ if k ∈ I then t else 1) (alternant (Fin N) F fun j ↦ j) *
          rescale (fun k ↦ if k ∈ I then q else 1) (psumPart (Fin N) F μ))
    (φ ψ : MvPolynomial (Fin N) F →ₐ[F] A) :
    (∏ i, ∏ j, (1 - PowerSeries.C (algebraMap F A t * φ (X i) * ψ (X j)) * PowerSeries.X)) *
        (PowerSeries.C (φ (alternant (Fin N) F fun j ↦ j)) * PowerSeries.mk fun n ↦
          ∑ μ : n.Partition, weight q t μ • (φ (g μ) * ψ (psumPart (Fin N) F μ))) =
      factor t r φ ψ * kernel q t φ ψ := by
  have hD : PowerSeries.C (φ (alternant (Fin N) F fun j ↦ j)) *
      (PowerSeries.mk fun n ↦ ∑ μ : n.Partition,
        weight q t μ • (φ (g μ) * ψ (psumPart (Fin N) F μ))) =
      ∑ I ∈ (univ : Finset (Fin N)).powersetCard r, PowerSeries.C
        (φ (rescale (fun k ↦ if k ∈ I then t else 1) (alternant (Fin N) F fun j ↦ j))) *
          kernel q t (φ.comp (rescale fun k ↦ if k ∈ I then q else 1)) ψ := by
    ext n
    simp only [kernel, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun μ _ ↦ ?_
    rw [mul_smul_comm, ← mul_assoc, ← map_mul, hg, map_sum, sum_mul, smul_sum]
    refine sum_congr rfl fun I _ ↦ ?_
    rw [map_mul, AlgHom.comp_apply, mul_smul_comm, mul_assoc]
  rw [hD, mul_sum, factor, sum_mul]
  refine sum_congr rfl fun I _ ↦ ?_
  rw [mul_left_comm, mul_assoc]
  congr 1
  rw [← prod_mul_prod_compl I, ← prod_mul_prod_compl I (fun i ↦ ∏ j, ite _ _ _),
    prod_congr rfl fun i hi ↦ prod_congr rfl fun j _ ↦ ite_eq_left hi,
    prod_congr rfl fun i hi ↦ prod_congr rfl fun j _ ↦ ite_eq_right (mem_compl.1 hi)]
  linear_combination (∏ i ∈ Iᶜ, ∏ j,
    (1 - PowerSeries.C (algebraMap F A t * φ (X i) * ψ (X j)) * PowerSeries.X)) *
      kernel_rescale_mul_prod hq φ ψ I

omit [Algebra ℚ A] in
/-- **The operator `D_N^r` acts on the Cauchy kernel in the same way through either set of
variables.** Here `g μ` is `D_N^r p_μ`, given through the alternant form of `D_N^r`. -/
private theorem mk_sum_weight_comm [IsDomain A] {q t : F} (hq : ∀ k, 0 < k → q ^ k ≠ 1) (r : ℕ)
    {g : ∀ {n : ℕ}, n.Partition → MvPolynomial (Fin N) F}
    (hg : ∀ {n : ℕ} (μ : n.Partition), alternant (Fin N) F (fun j ↦ j) * g μ =
      ∑ I ∈ (univ : Finset (Fin N)).powersetCard r,
        rescale (fun k ↦ if k ∈ I then t else 1) (alternant (Fin N) F fun j ↦ j) *
          rescale (fun k ↦ if k ∈ I then q else 1) (psumPart (Fin N) F μ))
    {φ ψ : MvPolynomial (Fin N) F →ₐ[F] A} (hφ : Function.Injective φ)
    (hψ : Function.Injective ψ) :
    (PowerSeries.mk fun n ↦ ∑ μ : n.Partition,
        weight q t μ • (φ (g μ) * ψ (psumPart (Fin N) F μ))) =
      PowerSeries.mk fun n ↦ ∑ μ : n.Partition,
        weight q t μ • (φ (psumPart (Fin N) F μ) * ψ (g μ)) := by
  let : Algebra ℚ F := DivisionRing.toRatAlgebra
  let : Algebra ℚ A := Algebra.compHom A (algebraMap ℚ F)
  have h₁ := mul_mk_sum_weight hq r hg φ ψ
  have h₂ := mul_mk_sum_weight hq r hg ψ φ
  have hk : kernel q t ψ φ = kernel q t φ ψ := by
    simp only [kernel, mul_comm (ψ _)]
  rw [prod_comm, hk] at h₂
  simp only [mul_right_comm _ (ψ (X _)) (φ (X _)), mul_comm (ψ (g _))] at h₂
  have hZ : (∏ i, ∏ j, (1 - PowerSeries.C (algebraMap F A t * φ (X i) * ψ (X j)) *
      PowerSeries.X)) ≠ 0 := fun h ↦ by
    simpa [map_prod] using congrArg PowerSeries.constantCoeff h
  have hC {χ : MvPolynomial (Fin N) F →ₐ[F] A} (hχ : Function.Injective χ) :
      PowerSeries.C (χ (alternant (Fin N) F fun j ↦ j)) ≠ 0 :=
    (map_ne_zero_iff _ PowerSeries.C_injective).2 <| (map_ne_zero_iff _ hχ).2 <|
      alternant_ne_zero_of_injective Fin.val_injective
  refine mul_left_cancel₀ (mul_ne_zero hZ (mul_ne_zero (hC hφ) (hC hψ))) ?_
  linear_combination PowerSeries.C (ψ (alternant (Fin N) F fun j ↦ j)) * h₁ -
    PowerSeries.C (φ (alternant (Fin N) F fun j ↦ j)) * h₂ +
    kernel q t φ ψ * factor_mul_comm t r φ ψ

end Kernel

/-! ### Self-adjointness -/

section SelfAdjoint

variable {F : Type*} [Field F] [CharZero F] {N n : ℕ}

/-- **Macdonald's difference operators act in the same way on the two factors of the Cauchy
kernel**: if `g μ` is the polynomial `D_N^r p_μ`, then
`∑_{μ ⊢ n} w_μ g_μ ⊗ p_μ = ∑_{μ ⊢ n} w_μ p_μ ⊗ g_μ` with
`w_μ = z_μ⁻¹ ∏ᵢ (1 - t^μᵢ)/(1 - q^μᵢ)`, provided `q` is not a root of unity. There is no condition
on `n` and `N`, or on `t`. The polynomials `g μ` exist by
`TauCeti.Macdonald.difference_preserves`. -/
theorem sum_smul_tmul_comm_of_algebraMap_eq_difference {q t : F}
    (hq : ∀ k, 0 < k → q ^ k ≠ 1) (r : ℕ) {g : n.Partition → MvPolynomial (Fin N) F}
    (hg : ∀ μ, algebraMap _ (FractionRing (MvPolynomial (Fin N) F)) (g μ) =
      difference q t r (psumPart (Fin N) F μ)) :
    ∑ μ : n.Partition, ((zPart μ : F)⁻¹ *
        (μ.parts.map fun k ↦ (1 - t ^ k) / (1 - q ^ k)).prod) • (g μ ⊗ₜ[F] psumPart (Fin N) F μ) =
      ∑ μ : n.Partition, ((zPart μ : F)⁻¹ *
        (μ.parts.map fun k ↦ (1 - t ^ k) / (1 - q ^ k)).prod) •
          (psumPart (Fin N) F μ ⊗ₜ[F] g μ) := by
  have hinj := IsFractionRing.injective (MvPolynomial (Fin N) F)
    (FractionRing (MvPolynomial (Fin N) F))
  -- the polynomials `D_N^r p_μ`, for the partitions `μ` of all numbers
  choose G _ hG using fun {m : ℕ} (μ : m.Partition) ↦
    difference_preserves q t r _ (psumPart_isSymmetric (σ := Fin N) F μ)
  obtain rfl : g = G := funext fun μ ↦ hinj ((hg μ).trans (hG μ).symm)
  have hG' {m : ℕ} (μ : m.Partition) : alternant (Fin N) F (fun j ↦ j) * G μ =
      ∑ I ∈ (univ : Finset (Fin N)).powersetCard r,
        rescale (fun k ↦ if k ∈ I then t else 1) (alternant (Fin N) F fun j ↦ j) *
          rescale (fun k ↦ if k ∈ I then q else 1) (psumPart (Fin N) F μ) := hinj <| by
    rw [map_mul, hG μ, algebraMap_alternant_mul_difference]
  -- embed the tensor product in the polynomials in two sets of variables
  let e := tensorEquivSum F (Fin N) (Fin N) F
  have hc : Function.Injective (algebraMap F (MvPolynomial (Fin N) F)) :=
    FaithfulSMul.algebraMap_injective _ _
  have h := congrArg (PowerSeries.coeff n) <| mk_sum_weight_comm hq r (g := @G) hG'
    (φ := e.toAlgHom.comp Algebra.TensorProduct.includeLeft)
    (ψ := e.toAlgHom.comp Algebra.TensorProduct.includeRight)
    (e.injective.comp (Algebra.TensorProduct.includeLeft_injective (S := F) hc))
    (e.injective.comp (Algebra.TensorProduct.includeRight_injective hc))
  have he (a b : MvPolynomial (Fin N) F) :
      e.toAlgHom.comp Algebra.TensorProduct.includeLeft a *
        e.toAlgHom.comp Algebra.TensorProduct.includeRight b = e (a ⊗ₜ b) := by
    simp [← map_mul]
  simp only [PowerSeries.coeff_mk, he, ← map_smul, ← map_sum] at h
  exact e.injective h

omit [CharZero F] in
/-- `D_N^r` is linear over the constants on symmetric functions read in `N` variables. -/
private theorem difference_stableSymmetricProj_sum_smul (q t : F) (r : ℕ) {ι : Type*}
    (s : Finset ι) (c : ι → F) (f : ι → stableSymmetricSubmodule F n) :
    difference q t r
        (stableSymmetricProj F n N (∑ i ∈ s, c i • f i) : MvPolynomial (Fin N) F) =
      ∑ i ∈ s, algebraMap F _ (c i) *
        difference q t r (stableSymmetricProj F n N (f i) : MvPolynomial (Fin N) F) := by
  simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul, smul_eq_C_mul,
    difference_sum, difference_C_mul]

omit [CharZero F] in
/-- Linearity of the restriction to `N` variables, in the field of rational functions. -/
private theorem algebraMap_stableSymmetricProj_sum_smul {ι : Type*} (s : Finset ι) (c : ι → F)
    (f : ι → stableSymmetricSubmodule F n) :
    algebraMap _ (FractionRing (MvPolynomial (Fin N) F))
        (stableSymmetricProj F n N (∑ i ∈ s, c i • f i) : MvPolynomial (Fin N) F) =
      ∑ i ∈ s, algebraMap F _ (c i) *
        algebraMap _ _ (stableSymmetricProj F n N (f i) : MvPolynomial (Fin N) F) := by
  simpa only [difference_zero] using difference_stableSymmetricProj_sum_smul 0 0 0 s c f

omit [CharZero F] in
/-- `D_N^r` sends the symmetric functions of degree `n`, read in `N` variables, to symmetric
functions of degree `n`. -/
private theorem exists_algebraMap_stableSymmetricProj_eq_difference (q t : F) (r : ℕ)
    (f : stableSymmetricSubmodule F n) : ∃ g : stableSymmetricSubmodule F n,
      algebraMap _ (FractionRing (MvPolynomial (Fin N) F))
          (stableSymmetricProj F n N g : MvPolynomial (Fin N) F) =
        difference q t r (stableSymmetricProj F n N f : MvPolynomial (Fin N) F) := by
  choose c _ _ hc using exists_algebraMap_sum_smul_msymm_eq_difference_msymm (N := N) (n := n) q t r
  refine ⟨∑ μ, (stableMsymmBasis F n).repr f μ • ∑ ν, c μ ν • stableMsymm F ν, ?_⟩
  conv_rhs => rw [← (stableMsymmBasis F n).sum_repr f]
  rw [difference_stableSymmetricProj_sum_smul, algebraMap_stableSymmetricProj_sum_smul]
  refine sum_congr rfl fun μ _ ↦ congrArg _ ?_
  rw [stableMsymmBasis_apply, coe_stableSymmetricProj_stableMsymm, ← hc]
  simp

/-- The expansion of a symmetric function in the power sums, with the coefficients expressed through
the `(q, t)`-scalar product. -/
private theorem eq_sum_macdonaldHallInner_smul {q t : F} (hq : ∀ k, 0 < k → q ^ k ≠ 1)
    (ht : ∀ k, 0 < k → t ^ k ≠ 1) (f : stableSymmetricSubmodule F n) :
    f = ∑ μ : n.Partition, (((zPart μ : F)⁻¹ *
        (μ.parts.map fun k ↦ (1 - t ^ k) / (1 - q ^ k)).prod) *
      macdonaldHallInner F q t (DirectSum.of _ n f) (DirectSum.of _ n (stablePsumPart F μ))) •
        stablePsumPart F μ := by
  obtain ⟨a, ha⟩ : ∃ a : n.Partition → F, f = ∑ μ, a μ • stablePsumPart F μ := by
    let : Algebra ℚ F := DivisionRing.toRatAlgebra
    exact ⟨_, eq_sum_smul_stablePsumPart f⟩
  nth_rw 1 [ha]
  refine sum_congr rfl fun μ _ ↦ ?_
  congr 1
  have hz : (zPart μ : F) ≠ 0 := Nat.cast_ne_zero.2 (zPart_pos μ).ne'
  have hw : (μ.parts.map fun k ↦ (1 - t ^ k) / (1 - q ^ k)).prod *
      (μ.parts.map fun k ↦ (1 - q ^ k) / (1 - t ^ k)).prod = 1 := by
    rw [← Multiset.prod_map_mul]
    refine Multiset.prod_eq_one fun c hc ↦ ?_
    obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.1 hc
    have h₁ := sub_ne_zero.2 (hq k (μ.parts_pos hk)).symm
    have h₂ := sub_ne_zero.2 (ht k (μ.parts_pos hk)).symm
    field_simp
  have hf : macdonaldHallInner F q t (DirectSum.of _ n f)
      (DirectSum.of _ n (stablePsumPart F μ)) =
      a μ * ((zPart μ : F) * (μ.parts.map fun k ↦ (1 - q ^ k) / (1 - t ^ k)).prod) := by
    rw [ha, ← DirectSum.lof_eq_of F]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, DirectSum.lof_eq_of,
      macdonaldHallInner_of_stablePsumPart_of_stablePsumPart, smul_eq_mul, mul_ite, mul_zero,
      sum_ite_eq', mem_univ, ↓reduceIte]
  rw [hf]
  field_simp
  linear_combination -a μ * hw

/-- If `P μ` is `D_N^r p_μ`, read in `N ≥ n` variables, then `D_N^r f` is
`∑_μ w_μ ⟨f, p_μ⟩_(q,t) P μ`, where `w_μ` is the inverse of `⟨p_μ, p_μ⟩_(q,t)`. -/
private theorem eq_sum_smul_of_algebraMap_eq_difference (hn : n ≤ N) {q t : F}
    (hq : ∀ k, 0 < k → q ^ k ≠ 1) (ht : ∀ k, 0 < k → t ^ k ≠ 1) {r : ℕ}
    {P : n.Partition → stableSymmetricSubmodule F n}
    (hP : ∀ μ, algebraMap _ (FractionRing (MvPolynomial (Fin N) F))
        (stableSymmetricProj F n N (P μ) : MvPolynomial (Fin N) F) =
      difference q t r (stableSymmetricProj F n N (stablePsumPart F μ) : MvPolynomial (Fin N) F))
    {f f' : stableSymmetricSubmodule F n}
    (hf : algebraMap _ (FractionRing (MvPolynomial (Fin N) F))
        (stableSymmetricProj F n N f' : MvPolynomial (Fin N) F) =
      difference q t r (stableSymmetricProj F n N f : MvPolynomial (Fin N) F)) :
    f' = ∑ μ : n.Partition, (((zPart μ : F)⁻¹ *
        (μ.parts.map fun k ↦ (1 - t ^ k) / (1 - q ^ k)).prod) *
      macdonaldHallInner F q t (DirectSum.of _ n f) (DirectSum.of _ n (stablePsumPart F μ))) •
        P μ := by
  refine stableSymmetricProj_injective hn <| Subtype.ext <|
    IsFractionRing.injective _ (FractionRing (MvPolynomial (Fin N) F)) (hf.trans ?_)
  conv_lhs => rw [eq_sum_macdonaldHallInner_smul hq ht f]
  simp only [difference_stableSymmetricProj_sum_smul, algebraMap_stableSymmetricProj_sum_smul, hP]

/-- **Macdonald's difference operators are self-adjoint for the `(q, t)`-scalar product**:
`⟨D_N^r f, g⟩_(q,t) = ⟨f, D_N^r g⟩_(q,t)` for symmetric functions `f` and `g` of degree `n ≤ N`,
when neither `q` nor `t` is a root of unity. Here `D_N^r f` stands for the symmetric function `f'`
of degree `n` whose polynomial in `N` variables is `D_N^r` applied to that of `f`, and similarly
for `g'`. -/
theorem macdonaldHallInner_left_eq_right_of_algebraMap_eq_difference (hn : n ≤ N) {q t : F}
    (hq : ∀ k, 0 < k → q ^ k ≠ 1) (ht : ∀ k, 0 < k → t ^ k ≠ 1) {r : ℕ}
    {f f' g g' : stableSymmetricSubmodule F n}
    (hf : algebraMap _ (FractionRing (MvPolynomial (Fin N) F))
        (stableSymmetricProj F n N f' : MvPolynomial (Fin N) F) =
      difference q t r (stableSymmetricProj F n N f : MvPolynomial (Fin N) F))
    (hg : algebraMap _ (FractionRing (MvPolynomial (Fin N) F))
        (stableSymmetricProj F n N g' : MvPolynomial (Fin N) F) =
      difference q t r (stableSymmetricProj F n N g : MvPolynomial (Fin N) F)) :
    macdonaldHallInner F q t (DirectSum.of _ n f') (DirectSum.of _ n g) =
      macdonaldHallInner F q t (DirectSum.of _ n f) (DirectSum.of _ n g') := by
  -- restriction to `N` variables, and a left inverse
  let j : stableSymmetricSubmodule F n →ₗ[F] MvPolynomial (Fin N) F :=
    (symmetricHomogeneousSubmodule (Fin N) F n).subtype ∘ₗ stableSymmetricProj F n N
  have hj : Function.Injective j := Subtype.val_injective.comp (stableSymmetricProj_injective hn)
  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective
    (V := stableSymmetricSubmodule F n) j (LinearMap.ker_eq_bot_of_injective hj)
  replace hl (x) : l (j x) = x := DFunLike.congr_fun hl x
  -- the scalar product in degree `n`
  let B : LinearMap.BilinForm F (stableSymmetricSubmodule F n) :=
    (macdonaldHallInner F q t).compl₁₂
      (DirectSum.lof F ℕ (fun k ↦ stableSymmetricSubmodule F k) n)
      (DirectSum.lof F ℕ (fun k ↦ stableSymmetricSubmodule F k) n)
  have hB (x y) : macdonaldHallInner F q t (DirectSum.of _ n x) (DirectSum.of _ n y) = B x y := by
    simp [B, DirectSum.lof_eq_of]
  -- the symmetric functions `D_N^r p_μ`
  choose P hP using fun μ : n.Partition ↦
    exists_algebraMap_stableSymmetricProj_eq_difference (N := N) q t r (stablePsumPart F μ)
  have key := congrArg
    ((TensorProduct.lid F F).toLinearMap ∘ₗ TensorProduct.map (B f ∘ₗ l) (B g ∘ₗ l)) <|
    sum_smul_tmul_comm_of_algebraMap_eq_difference hq r (n := n)
      (g := fun μ ↦ j (P μ)) (by simpa [j] using hP)
  have hp (μ : n.Partition) : psumPart (Fin N) F μ = j (stablePsumPart F μ) := by simp [j]
  simp only [map_sum, map_smul, LinearMap.comp_apply, TensorProduct.map_tmul, hp, hl,
    LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, smul_eq_mul] at key
  have hsymm (x y) : B x y = B y x := by
    rw [← hB, ← hB]; exact (isSymm_macdonaldHallInner q t).eq _ _
  rw [hB, hB, eq_sum_smul_of_algebraMap_eq_difference hn hq ht hP hf,
    eq_sum_smul_of_algebraMap_eq_difference hn hq ht hP hg, map_sum, map_sum, LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hB, hsymm (P _) g]
  simp only [mul_assoc] at key ⊢
  exact key.symm.trans (sum_congr rfl fun μ _ ↦ by ring)

/-- **Eigenfunctions of a difference operator with different eigenvalues are orthogonal** for the
`(q, t)`-scalar product: here `f` and `g` are symmetric functions of degree `n` whose polynomials in
`N ≥ n` variables are eigenvectors of `D_N^r`, and neither `q` nor `t` is a root of unity. -/
theorem macdonaldHallInner_eq_zero_of_difference_eq_mul (hn : n ≤ N) {q t : F}
    (hq : ∀ k, 0 < k → q ^ k ≠ 1) (ht : ∀ k, 0 < k → t ^ k ≠ 1) {r : ℕ}
    {f g : stableSymmetricSubmodule F n} {a b : F} (hab : a ≠ b)
    (hf : difference q t r (stableSymmetricProj F n N f : MvPolynomial (Fin N) F) =
      algebraMap F _ a * algebraMap _ _ (stableSymmetricProj F n N f : MvPolynomial (Fin N) F))
    (hg : difference q t r (stableSymmetricProj F n N g : MvPolynomial (Fin N) F) =
      algebraMap F _ b * algebraMap _ _ (stableSymmetricProj F n N g : MvPolynomial (Fin N) F)) :
    macdonaldHallInner F q t (DirectSum.of _ n f) (DirectSum.of _ n g) = 0 := by
  have h := macdonaldHallInner_left_eq_right_of_algebraMap_eq_difference hn hq ht (r := r)
    (f' := a • f) (g' := b • g) (f := f) (g := g) ?_ ?_
  · simp only [← DirectSum.lof_eq_of F, map_smul, LinearMap.smul_apply, smul_eq_mul] at h ⊢
    exact (mul_eq_zero.1 (by linear_combination h)).resolve_left (sub_ne_zero.2 hab)
  · rw [hf, map_smul, Submodule.coe_smul, smul_eq_C_mul, map_mul, ← algebraMap_eq,
      ← IsScalarTower.algebraMap_apply]
  · rw [hg, map_smul, Submodule.coe_smul, smul_eq_C_mul, map_mul, ← algebraMap_eq,
      ← IsScalarTower.algebraMap_apply]

end SelfAdjoint

end TauCeti.Macdonald
