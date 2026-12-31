/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Stable.WeightedHallInner
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.InternalComul
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Algebra.TensorProduct.MapLinear
import TauCeti.LinearAlgebra.PerfectPairing.Casimir
import TauCeti.RepresentationTheory.Symmetric.Stable.ExponentialFormula
import TauCeti.RingTheory.PowerSeries.Exp.Subst

/-!
# Cauchy kernels with power-sum weights

Let `R` be a `ℚ`-algebra and write `Λⁿ` for the symmetric functions of degree `n` over `R`. For a
weight `d : ℕ → R` on the part sizes, the **weighted Cauchy element** of degree `n` is

`Kₙ(d) = ∑_{μ ⊢ n} z_μ⁻¹ ∏ᵢ d(μᵢ) p_μ ⊗ p_μ ∈ Λⁿ ⊗ Λⁿ`.

The weight `1` gives the Cauchy element `Cₙ` of `TauCeti.stableCauchy`, the tensor dual to the Hall
inner product. In general, if `c(r) d(r) = 1` for all `r ≥ 1`, then `Kₙ(d)` is the tensor dual to
the weighted Hall inner product `⟨p_μ, p_ν⟩_c = δ_(μν) z_μ ∏ᵢ c(μᵢ)` of
`TauCeti.SymmetricFunction.weightedHallInner`:

* contracting its first factor against `⟨f, ·⟩_c` returns `f`;
* two families `u`, `v` in `Λⁿ` indexed by the partitions of `n` have `∑_λ u_λ ⊗ v_λ = Kₙ(d)`
  exactly when they are dual, `⟨u_λ, v_μ⟩_c = δ_(λμ)`;
* linear maps `f : Λᵐ → Λⁿ` and `g : Λⁿ → Λᵐ` are adjoint for `⟨·, ·⟩_c` exactly when
  `(f ⊗ id) Kₘ(d) = (id ⊗ g) Kₙ(d)`. In particular an endomorphism `f` of `Λⁿ` is self-adjoint
  exactly when it acts in the same way on the two factors of `Kₙ(d)`.

All degrees together form the **weighted Cauchy kernel**, the formal sum `∑ₙ Kₙ(d)`. It is written
here as the power series `∑ₙ Kₙ(d) Xⁿ` over `Λ_R ⊗ Λ_R`, in which `X` records the degree, and it is
the exponential

`∑ₙ Kₙ(d) Xⁿ = exp (∑_{r ≥ 1} d(r) (pᵣ ⊗ pᵣ) Xʳ / r)`.

For the weight `d(r) = (1 - tʳ)/(1 - qʳ)` this is the kernel `Π(x, y; q, t)` of Macdonald's theory,
dual to the scalar product `⟨·, ·⟩_(q,t)` of `TauCeti.SymmetricFunction.macdonaldHallInner` when
neither `q` nor `t` is a root of unity. The dual-basis criterion then expands it as
`∑_λ P_λ(x) Q_λ(y)` in every pair of dual bases, such as the Macdonald functions `P_λ` and `Q_λ`,
and the criterion for adjoint maps is how one proves that Macdonald's operators are
self-adjoint for `⟨·, ·⟩_(q,t)`.

## Main definitions

* `TauCeti.SymmetricFunction.weightedCauchy R d n`: the weighted Cauchy element `Kₙ(d)`.
* `TauCeti.SymmetricFunction.macdonaldCauchy F q t n`: the term of degree `n` of Macdonald's kernel,
  `∑_{μ ⊢ n} z_μ⁻¹ ∏ᵢ (1 - t^μᵢ)/(1 - q^μᵢ) p_μ ⊗ p_μ`.

## Main results

* `TauCeti.SymmetricFunction.weightedCauchy_one`: the weight `1` gives the Cauchy element.
* `TauCeti.SymmetricFunction.weightedCauchy_neg_one_pow`: the weight `(-1)^(r + 1)` gives the dual
  Cauchy element.
* `TauCeti.SymmetricFunction.lid_rTensor_weightedHallInner_weightedCauchy`,
  `TauCeti.SymmetricFunction.forall_lid_rTensor_weightedHallInner_eq_iff`: `Kₙ(d)` is the unique
  element of `Λⁿ ⊗ Λⁿ` whose contraction against `⟨f, ·⟩_c` is `f` for every `f`.
* `TauCeti.SymmetricFunction.sum_tmul_eq_weightedCauchy_iff_weightedHallInner`: **the dual-basis
  criterion**.
* `TauCeti.SymmetricFunction.rTensor_weightedCauchy_eq_lTensor_weightedCauchy_iff`: **the
  kernel criterion for adjoint maps**.
* `TauCeti.SymmetricFunction.map_lof_weightedCauchy`: `Kₙ(d)`, placed in `Λ_R ⊗ Λ_R`, is the image
  of `hₙ` under the internal coproduct followed by the scaling `pᵣ ↦ d(r) pᵣ` of the first factor.
* `TauCeti.SymmetricFunction.map_lof_weightedCauchy_eq_rTensor`: `Kₙ(d)`, placed in `Λ_R ⊗ Λ_R`, is
  the image of the Cauchy element `Cₙ` under the scaling `pᵣ ↦ d(r) pᵣ` of the first factor.
* `TauCeti.SymmetricFunction.mk_map_lof_weightedCauchy_eq_subst_exp`: **the exponential formula**.
* `TauCeti.SymmetricFunction.lid_rTensor_macdonaldHallInner_macdonaldCauchy`,
  `TauCeti.SymmetricFunction.forall_lid_rTensor_macdonaldHallInner_eq_iff`: the reproducing
  property of Macdonald's kernel, and its uniqueness.
* `TauCeti.SymmetricFunction.sum_tmul_eq_macdonaldCauchy_iff_macdonaldHallInner`,
  `TauCeti.SymmetricFunction.rTensor_macdonaldCauchy_eq_lTensor_macdonaldCauchy_iff`,
  `TauCeti.SymmetricFunction.mk_map_lof_macdonaldCauchy_eq_subst_exp`: the dual-basis criterion,
  the criterion for adjoint maps and the exponential formula for Macdonald's kernel.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 4, (4.1) and (4.6), for the weight `1`, and (4.1′), for the weight `(-1)^(r + 1)`;
  Chapter VI, Section 2: the kernel `Π(x, y; q, t)`, its power-sum expansion and exponential form,
  the dual-basis criterion, and the criterion for self-adjoint operators.

The statements follow those for the weight `1` in
`TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Cauchy.Basic`, in particular
`TauCeti.forall_lid_rTensor_stableHallInner_eq_iff` and
`TauCeti.sum_tmul_eq_stableCauchy_iff_stableHallInner`. If `c(r) d(r) = 1` for all `r ≥ 1`, then
`Kₙ(d)` is the Casimir `LinearMap.casimir` of `⟨·, ·⟩_c` in degree `n`, and the criteria are those
of `TauCeti.LinearAlgebra.PerfectPairing.Casimir`.
-/

public section

namespace TauCeti.SymmetricFunction

open DirectSum PowerSeries TensorProduct

/-! ### The kernel of a general weight -/

section Weighted

variable (R : Type*) [CommRing R] [Algebra ℚ R] {n : ℕ}

/-- **The weighted Cauchy element** `Kₙ(d) = ∑_{μ ⊢ n} z_μ⁻¹ ∏ᵢ d(μᵢ) p_μ ⊗ p_μ` of `Λⁿ ⊗ Λⁿ`. If
`c(r) d(r) = 1` for all `r ≥ 1`, it is the tensor dual to the weighted Hall inner product
`TauCeti.SymmetricFunction.weightedHallInner R c`
(`TauCeti.SymmetricFunction.sum_tmul_eq_weightedCauchy_iff_weightedHallInner`). -/
noncomputable def weightedCauchy (d : ℕ → R) (n : ℕ) :
    stableSymmetricSubmodule R n ⊗[R] stableSymmetricSubmodule R n :=
  ∑ μ : n.Partition, (algebraMap ℚ R (zPart μ : ℚ)⁻¹ * (μ.parts.map d).prod) •
    (stablePsumPart R μ ⊗ₜ[R] stablePsumPart R μ)

variable {R}

/-- The weighted Cauchy element is `∑_μ z_μ⁻¹ ∏ᵢ d(μᵢ) p_μ ⊗ p_μ`. -/
theorem weightedCauchy_def (d : ℕ → R) (n : ℕ) :
    weightedCauchy R d n = ∑ μ : n.Partition,
      (algebraMap ℚ R (zPart μ : ℚ)⁻¹ * (μ.parts.map d).prod) •
        (stablePsumPart R μ ⊗ₜ[R] stablePsumPart R μ) :=
  (rfl)

/-- **The weighted Cauchy element depends only on the weights of positive part sizes.** -/
theorem weightedCauchy_congr {d d' : ℕ → R} (h : ∀ r, 0 < r → d r = d' r) :
    weightedCauchy R d n = weightedCauchy R d' n := by
  simp only [weightedCauchy_def]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Multiset.map_congr rfl fun r hr => h r (μ.parts_pos hr)]

/-- **The weight `1` gives the Cauchy element** `Cₙ`, the tensor dual to the Hall inner product. -/
@[simp]
theorem weightedCauchy_one : weightedCauchy R (fun _ => 1) n = stableCauchy R n := by
  simp [weightedCauchy_def, stableCauchy_eq_sum_smul_stablePsumPart_tmul]

/-- **The weight `(-1)^(r + 1)` gives the dual Cauchy element** `TauCeti.stableDualCauchy`: the
product of the weights of the parts of `μ` is the sign `(-1)^(n - ℓ(μ))` of a permutation of cycle
type `μ`. -/
@[simp]
theorem weightedCauchy_neg_one_pow :
    weightedCauchy R (fun r => (-1) ^ (r + 1)) n = stableDualCauchy R n := by
  rw [weightedCauchy_def, stableDualCauchy_eq_sum_smul_stablePsumPart_tmul]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [μ.prod_map_neg_one_pow_add_one, mul_comm]

/-- **The weighted Cauchy element is symmetric**: it is fixed by the swap of the two factors. -/
@[simp]
theorem comm_weightedCauchy (d : ℕ → R) :
    TensorProduct.comm R _ _ (weightedCauchy R d n) = weightedCauchy R d n := by
  rw [weightedCauchy_def, ← LinearEquiv.coe_toLinearMap,
    map_sum (TensorProduct.comm R _ _).toLinearMap]
  exact Finset.sum_congr rfl fun μ _ => by
    rw [LinearMap.map_smul, LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul]

section Dual

variable {c d : ℕ → R} (hcd : ∀ r, 0 < r → c r * d r = 1)

include hcd

/-- The weights `z_μ ∏ᵢ c(μᵢ)` and `z_μ⁻¹ ∏ᵢ d(μᵢ)` are inverse to each other. -/
private theorem zPart_mul_prod_mul_inv_mul_prod (μ : n.Partition) :
    (zPart μ : R) * (μ.parts.map c).prod *
      (algebraMap ℚ R (zPart μ : ℚ)⁻¹ * (μ.parts.map d).prod) = 1 := by
  have hz : (zPart μ : R) * algebraMap ℚ R (zPart μ : ℚ)⁻¹ = 1 :=
    natCast_mul_algebraMap_inv (Nat.cast_ne_zero.mpr (zPart_pos μ).ne')
  have hprod : (μ.parts.map c).prod * (μ.parts.map d).prod = 1 := by
    rw [← Multiset.prod_map_mul, Multiset.map_congr rfl fun r hr => hcd r (μ.parts_pos hr),
      Multiset.prod_map_one]
  rw [mul_mul_mul_comm, hz, hprod, one_mul]

/-- In degree `n` the weighted Hall inner product is a perfect pairing. -/
private theorem isPerfPair_weightedToDual_stablePsumPartBasis :
    ((stablePsumPartBasis R n).weightedToDual
      fun μ => (zPart μ : R) * (μ.parts.map c).prod).IsPerfPair :=
  Module.Basis.isPerfPair_weightedToDual _ fun μ =>
    .of_mul_eq_one _ (zPart_mul_prod_mul_inv_mul_prod hcd μ)

/-- The weighted Cauchy element is the Casimir of the weighted Hall inner product in degree `n`. -/
private theorem weightedCauchy_eq_casimir
    [((stablePsumPartBasis R n).weightedToDual
      fun μ => (zPart μ : R) * (μ.parts.map c).prod).IsPerfPair] :
    weightedCauchy R d n = ((stablePsumPartBasis R n).weightedToDual
      fun μ => (zPart μ : R) * (μ.parts.map c).prod).casimir := by
  rw [Module.Basis.casimir_weightedToDual _ (zPart_mul_prod_mul_inv_mul_prod hcd),
    weightedCauchy_def]
  simp only [stablePsumPartBasis_apply]

/-- **The weighted Cauchy element is the unique reproducing element**: if `c(r) d(r) = 1` for all
`r ≥ 1`, an element `x` of `Λⁿ ⊗ Λⁿ` whose first factor contracts against `⟨f, ·⟩_c` to `f`, for
every `f` of degree `n`, is `Kₙ(d)`. -/
theorem forall_lid_rTensor_weightedHallInner_eq_iff
    (x : stableSymmetricSubmodule R n ⊗[R] stableSymmetricSubmodule R n) :
    (∀ f, TensorProduct.lid R _
      ((weightedHallInner R c (of _ n f) ∘ₗ lof R ℕ _ n).rTensor _ x) = f) ↔
        x = weightedCauchy R d n := by
  have h (f : stableSymmetricSubmodule R n) : weightedHallInner R c (of _ n f) ∘ₗ lof R ℕ _ n =
      (stablePsumPartBasis R n).weightedToDual
        (fun μ => (zPart μ : R) * (μ.parts.map c).prod) f :=
    LinearMap.ext fun g => by rw [LinearMap.comp_apply, lof_eq_of, weightedHallInner_of_of]
  have := isPerfPair_weightedToDual_stablePsumPartBasis (n := n) hcd
  simp only [h, weightedCauchy_eq_casimir hcd, LinearMap.eq_casimir_iff]

/-- **The weighted Cauchy element reproduces**: if `c(r) d(r) = 1` for all `r ≥ 1`, contracting the
first factor of `Kₙ(d)` against `⟨f, ·⟩_c` returns `f`. -/
theorem lid_rTensor_weightedHallInner_weightedCauchy (f : stableSymmetricSubmodule R n) :
    TensorProduct.lid R _
      ((weightedHallInner R c (of _ n f) ∘ₗ lof R ℕ _ n).rTensor _ (weightedCauchy R d n)) = f :=
  (forall_lid_rTensor_weightedHallInner_eq_iff hcd _).mpr rfl f

/-- **The dual-basis criterion for the weighted form**: if `c(r) d(r) = 1` for all `r ≥ 1`, then
families `u` and `v` of symmetric functions of degree `n` indexed by the partitions of `n` have
`∑_λ u_λ ⊗ v_λ = Kₙ(d)` exactly when `⟨u_λ, v_μ⟩_c = δ_(λμ)`. No basis hypothesis is made. -/
theorem sum_tmul_eq_weightedCauchy_iff_weightedHallInner
    (u v : n.Partition → stableSymmetricSubmodule R n) :
    ∑ μ, u μ ⊗ₜ[R] v μ = weightedCauchy R d n ↔
      ∀ μ ν, weightedHallInner R c (of _ n (u μ)) (of _ n (v ν)) = if μ = ν then 1 else 0 := by
  have := isPerfPair_weightedToDual_stablePsumPartBasis (n := n) hcd
  rw [weightedCauchy_eq_casimir hcd, LinearMap.sum_tmul_eq_casimir_iff _ (stablePsumPartBasis R n),
    forall_comm]
  simp only [← weightedHallInner_of_of, weightedHallInner_comm c (of _ n (v _)), eq_comm]

/-- **The kernel criterion for adjoint maps**: if `c(r) d(r) = 1` for all `r ≥ 1`, then linear maps
`f : Λᵐ → Λⁿ` and `g : Λⁿ → Λᵐ` satisfy `⟨f x, y⟩_c = ⟨x, g y⟩_c` for all `x` and `y` exactly when
`(f ⊗ id) Kₘ(d) = (id ⊗ g) Kₙ(d)`. For `m = n` and `f = g` this characterizes the self-adjoint
endomorphisms. -/
theorem rTensor_weightedCauchy_eq_lTensor_weightedCauchy_iff {m : ℕ}
    (f : stableSymmetricSubmodule R m →ₗ[R] stableSymmetricSubmodule R n)
    (g : stableSymmetricSubmodule R n →ₗ[R] stableSymmetricSubmodule R m) :
    f.rTensor _ (weightedCauchy R d m) = g.lTensor _ (weightedCauchy R d n) ↔
      ∀ x y, weightedHallInner R c (of _ n (f x)) (of _ n y) =
        weightedHallInner R c (of _ m x) (of _ m (g y)) := by
  have := isPerfPair_weightedToDual_stablePsumPartBasis (n := m) hcd
  have := isPerfPair_weightedToDual_stablePsumPartBasis (n := n) hcd
  rw [weightedCauchy_eq_casimir hcd, weightedCauchy_eq_casimir hcd,
    LinearMap.rTensor_casimir_eq_lTensor_casimir_iff, forall_comm]
  simp only [← weightedHallInner_of_of]
  refine forall₂_congr fun x y => ?_
  rw [weightedHallInner_comm c (of _ m (g y)), weightedHallInner_comm c (of _ n y), eq_comm]

end Dual

/-- **The weighted Cauchy element from the internal coproduct**: placed in `Λ_R ⊗ Λ_R`, `Kₙ(d)` is
the image of `hₙ` under the internal coproduct `δ`, followed by the scaling `pᵣ ↦ d(r) pᵣ` of the
power sums in the first factor. -/
theorem map_lof_weightedCauchy (d : ℕ → R) (n : ℕ) :
    TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
        (lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (weightedCauchy R d n) =
      Algebra.TensorProduct.map (psumScale d) (AlgHom.id R (SymmetricFunction R))
        (internalComul R (of _ n (stableHsymm R n))) := by
  rw [stableHsymm_eq_sum_smul_stablePsumPart, weightedCauchy_def, ← lof_eq_of R]
  simp only [map_sum, map_smul, TensorProduct.map_tmul, lof_eq_of, internalComul_of_stablePsumPart,
    Algebra.TensorProduct.map_tmul, psumScale_of_stablePsumPart, AlgHom.id_apply, ← smul_tmul',
    smul_smul]

/-- **The weighted Cauchy element is the Cauchy element with its first factor scaled**: placed in
`Λ_R ⊗ Λ_R`, `Kₙ(d)` is the image of the Cauchy element `Cₙ` under the scaling `pᵣ ↦ d(r) pᵣ` of
the first factor. -/
theorem map_lof_weightedCauchy_eq_rTensor (d : ℕ → R) (n : ℕ) :
    TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
        (lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (weightedCauchy R d n) =
      (psumScale d).toLinearMap.rTensor _
        (TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
          (lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (stableCauchy R n)) := by
  rw [map_lof_weightedCauchy, internalComul_of_stableHsymm, Algebra.TensorProduct.map_apply_eq_map,
    AlgHom.toLinearMap_id, LinearMap.rTensor_def]

/-- **The exponential formula for the weighted Cauchy kernel**: the elements `Kₙ(d)`, placed in
`Λ_R ⊗ Λ_R`, have the generating series
`∑ₙ Kₙ(d) Xⁿ = exp (∑_{r ≥ 1} d(r) (pᵣ ⊗ pᵣ) Xʳ / r)`. The term `r = 0` of the sum vanishes, since
`TauCeti.SymmetricFunction.psumOrZero R 0 = 0`. -/
theorem mk_map_lof_weightedCauchy_eq_subst_exp (d : ℕ → R) :
    (PowerSeries.mk fun n =>
      TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
        (lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (weightedCauchy R d n)) =
      (exp R).subst (PowerSeries.mk fun r =>
        (algebraMap ℚ R (r : ℚ)⁻¹ * d r) • (psumOrZero R r ⊗ₜ[R] psumOrZero R r)) := by
  -- the exponential formula for `aᵣ = d(r) (pᵣ ⊗ pᵣ) = φ pᵣ`, where `φ = (pᵣ ↦ d(r) pᵣ, id) ∘ δ`
  let φ : SymmetricFunction R →ₐ[R] SymmetricFunction R ⊗[R] SymmetricFunction R :=
    (Algebra.TensorProduct.map (psumScale d) (AlgHom.id R _)).comp (internalComul R)
  let : Algebra ℚ (SymmetricFunction R ⊗[R] SymmetricFunction R) :=
    Algebra.compHom _ (algebraMap ℚ R)
  have hφ (r : ℕ) : φ (psumOrZero R r) = d r • (psumOrZero R r ⊗ₜ[R] psumOrZero R r) := by
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    · simp [φ, psumOrZero_of_ne_zero R hr, smul_tmul']
  have hK (n : ℕ) : TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
      (lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (weightedCauchy R d n) =
      φ (of _ n (stableHsymm R n)) := by
    rw [map_lof_weightedCauchy, AlgHom.comp_apply]
  -- the `ℚ`-algebra structure on `Λ_R ⊗ Λ_R` is defined through `R`
  have halg (c : ℚ) : algebraMap ℚ (SymmetricFunction R ⊗[R] SymmetricFunction R) c =
      algebraMap R _ (algebraMap ℚ R c) := rfl
  have hs : HasSubst (PowerSeries.mk fun r =>
      (algebraMap ℚ R (r : ℚ)⁻¹ * d r) • (psumOrZero R r ⊗ₜ[R] psumOrZero R r)) :=
    .of_constantCoeff_zero' (by simp [← coeff_zero_eq_constantCoeff_apply])
  rw [subst_exp_algebraMap hs]
  simp_rw [mul_smul]
  refine Eq.trans ?_ (subst_exp_mk_inv_smul_eq_mk_sum_partition
    fun r => d r • (psumOrZero R r ⊗ₜ[R] psumOrZero R r)).symm
  ext n
  simp only [coeff_mk, hK, stableHsymm_eq_sum_smul_stablePsumPart, map_sum, ← hφ]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← lof_eq_of R, map_smul, map_smul, lof_eq_of, of_stablePsumPart, map_multiset_prod,
    Multiset.map_pmap, Algebra.smul_def, halg, ← Algebra.smul_def]
  simp only [← psumOrZero_of_ne_zero, Multiset.pmap_eq_map]

end Weighted

/-! ### Macdonald's kernel -/

section Macdonald

variable (F : Type*) [Field F] [CharZero F] {n : ℕ}

/-- **The term of degree `n` of Macdonald's kernel** `Π(x, y; q, t)`:
`∑_{μ ⊢ n} z_μ⁻¹ ∏ᵢ (1 - t^μᵢ)/(1 - q^μᵢ) p_μ ⊗ p_μ`, the weighted Cauchy element for the weight
`d(r) = (1 - tʳ)/(1 - qʳ)`. When `qʳ = 1`, the convention `x / 0 = 0` makes `d(r)` zero. If neither
`q` nor `t` is a root of unity, it is the tensor dual to the `(q, t)`-scalar product
(`TauCeti.SymmetricFunction.sum_tmul_eq_macdonaldCauchy_iff_macdonaldHallInner`). -/
noncomputable def macdonaldCauchy (q t : F) (n : ℕ) :
    stableSymmetricSubmodule F n ⊗[F] stableSymmetricSubmodule F n :=
  weightedCauchy F (fun r => (1 - t ^ r) / (1 - q ^ r)) n

variable {F}

/-- The term of degree `n` of Macdonald's kernel is the weighted Cauchy element for the weight
`d(r) = (1 - tʳ)/(1 - qʳ)`. -/
theorem macdonaldCauchy_def (q t : F) (n : ℕ) :
    macdonaldCauchy F q t n = weightedCauchy F (fun r => (1 - t ^ r) / (1 - q ^ r)) n :=
  (rfl)

/-- **Macdonald's kernel is symmetric**: it is fixed by the swap of the two factors. -/
@[simp]
theorem comm_macdonaldCauchy (q t : F) :
    TensorProduct.comm F _ _ (macdonaldCauchy F q t n) = macdonaldCauchy F q t n := by
  rw [macdonaldCauchy_def, comm_weightedCauchy]

/-- **Macdonald's kernel at `q = t` is the Cauchy kernel** when `q` is not a root of unity. -/
theorem macdonaldCauchy_eq_stableCauchy {q : F} (hq : ∀ r, 0 < r → q ^ r ≠ 1) :
    macdonaldCauchy F q q n = stableCauchy F n := by
  rw [← weightedCauchy_one, macdonaldCauchy_def]
  exact weightedCauchy_congr fun r hr => div_self (sub_ne_zero.mpr (hq r hr).symm)

/-- **The exponential formula for Macdonald's kernel**:
`Π(x, y; q, t) = exp (∑_{r ≥ 1} (1 - tʳ)/(1 - qʳ) pᵣ(x) pᵣ(y) / r)`, as a power series over
`Λ_F ⊗ Λ_F` in which `X` records the degree. -/
theorem mk_map_lof_macdonaldCauchy_eq_subst_exp (q t : F) :
    (PowerSeries.mk fun n =>
      TensorProduct.map (lof F ℕ (fun i => stableSymmetricSubmodule F i) n)
        (lof F ℕ (fun i => stableSymmetricSubmodule F i) n) (macdonaldCauchy F q t n)) =
      (exp F).subst (PowerSeries.mk fun r =>
        ((r : F)⁻¹ * ((1 - t ^ r) / (1 - q ^ r))) • (psumOrZero F r ⊗ₜ[F] psumOrZero F r)) := by
  simpa [macdonaldCauchy_def] using
    mk_map_lof_weightedCauchy_eq_subst_exp fun r => (1 - t ^ r) / (1 - q ^ r)

section Dual

variable {q t : F} (hq : ∀ r, 0 < r → q ^ r ≠ 1) (ht : ∀ r, 0 < r → t ^ r ≠ 1)

include hq ht

omit [CharZero F] in
/-- **The weights of the `(q, t)`-scalar product and of Macdonald's kernel are inverse**:
`(1 - qʳ)/(1 - tʳ) · (1 - tʳ)/(1 - qʳ) = 1` for `r ≥ 1` when neither `q` nor `t` is a root of
unity. -/
theorem macdonald_weight_mul_weight (r : ℕ) (hr : 0 < r) :
    (1 - q ^ r) / (1 - t ^ r) * ((1 - t ^ r) / (1 - q ^ r)) = 1 :=
  div_mul_div_cancel₀ (sub_ne_zero.mpr (ht r hr).symm) |>.trans
    (div_self (sub_ne_zero.mpr (hq r hr).symm))

/-- **Macdonald's kernel is the unique reproducing element for the `(q, t)`-scalar product**: if
neither `q` nor `t` is a root of unity, an element `z` of `Λⁿ ⊗ Λⁿ` has first factor contracting
against `⟨f, ·⟩_(q,t)` to `f`, for every `f` of degree `n`, exactly when it is the term of degree
`n` of `Π(x, y; q, t)`. -/
theorem forall_lid_rTensor_macdonaldHallInner_eq_iff
    (z : stableSymmetricSubmodule F n ⊗[F] stableSymmetricSubmodule F n) :
    (∀ f, TensorProduct.lid F _
      ((macdonaldHallInner F q t (of _ n f) ∘ₗ lof F ℕ _ n).rTensor _ z) = f) ↔
        z = macdonaldCauchy F q t n := by
  rw [macdonaldCauchy_def, macdonaldHallInner_def]
  exact forall_lid_rTensor_weightedHallInner_eq_iff (macdonald_weight_mul_weight hq ht) z

/-- **Macdonald's kernel reproduces**: if neither `q` nor `t` is a root of unity, contracting the
first factor of the term of degree `n` of `Π(x, y; q, t)` against `⟨f, ·⟩_(q,t)` returns `f`. -/
theorem lid_rTensor_macdonaldHallInner_macdonaldCauchy (f : stableSymmetricSubmodule F n) :
    TensorProduct.lid F _ ((macdonaldHallInner F q t (of _ n f) ∘ₗ lof F ℕ _ n).rTensor _
      (macdonaldCauchy F q t n)) = f :=
  (forall_lid_rTensor_macdonaldHallInner_eq_iff hq ht _).mpr rfl f

/-- **The dual-basis criterion for the `(q, t)`-scalar product**: if neither `q` nor `t` is a root
of unity, families `u` and `v` of symmetric functions of degree `n` indexed by the partitions of `n`
have `∑_λ u_λ ⊗ v_λ` equal to the term of degree `n` of `Π(x, y; q, t)` exactly when
`⟨u_λ, v_μ⟩_(q,t) = δ_(λμ)`. -/
theorem sum_tmul_eq_macdonaldCauchy_iff_macdonaldHallInner
    (u v : n.Partition → stableSymmetricSubmodule F n) :
    ∑ μ, u μ ⊗ₜ[F] v μ = macdonaldCauchy F q t n ↔
      ∀ μ ν, macdonaldHallInner F q t (of _ n (u μ)) (of _ n (v ν)) = if μ = ν then 1 else 0 := by
  rw [macdonaldCauchy_def, macdonaldHallInner_def]
  exact sum_tmul_eq_weightedCauchy_iff_weightedHallInner (macdonald_weight_mul_weight hq ht) u v

/-- **The kernel criterion for adjoint maps and the `(q, t)`-scalar product**: if neither `q` nor
`t` is a root of unity, linear maps `f : Λᵐ → Λⁿ` and `g : Λⁿ → Λᵐ` satisfy
`⟨f x, y⟩_(q,t) = ⟨x, g y⟩_(q,t)` for all `x` and `y` exactly when `f ⊗ id` applied to the term of
degree `m` of `Π(x, y; q, t)` is `id ⊗ g` applied to its term of degree `n`. -/
theorem rTensor_macdonaldCauchy_eq_lTensor_macdonaldCauchy_iff {m : ℕ}
    (f : stableSymmetricSubmodule F m →ₗ[F] stableSymmetricSubmodule F n)
    (g : stableSymmetricSubmodule F n →ₗ[F] stableSymmetricSubmodule F m) :
    f.rTensor _ (macdonaldCauchy F q t m) = g.lTensor _ (macdonaldCauchy F q t n) ↔
      ∀ x y, macdonaldHallInner F q t (of _ n (f x)) (of _ n y) =
        macdonaldHallInner F q t (of _ m x) (of _ m (g y)) := by
  rw [macdonaldCauchy_def, macdonaldCauchy_def, macdonaldHallInner_def]
  exact rTensor_weightedCauchy_eq_lTensor_weightedCauchy_iff (macdonald_weight_mul_weight hq ht) f g

end Dual

end Macdonald

end TauCeti.SymmetricFunction
