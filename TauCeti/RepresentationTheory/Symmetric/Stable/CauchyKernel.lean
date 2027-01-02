/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Stable.WeightedCauchy
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Cauchy.DiagonalSeries
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Cauchy.Kernel
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# The Cauchy kernels in the power sums

Let `R` be a commutative `ℚ`-algebra. In the ring `R⟦x, y⟧` of power series in two countable
families of variables, the Cauchy kernel `K = ∏_(i,j) (1 - x_i y_j)⁻¹` and the dual Cauchy kernel
`K′ = ∏_(i,j) (1 + x_i y_j)` are exponentials of series in the power sums,

`K = exp (∑_(k ≥ 1) p_k(x) p_k(y) / k)`,
`K′ = exp (∑_(k ≥ 1) (-1)^(k - 1) p_k(x) p_k(y) / k)`,

and they have the expansions

`K = ∑_μ z_μ⁻¹ p_μ(x) p_μ(y)`,  `K′ = ∑_μ ε_μ z_μ⁻¹ p_μ(x) p_μ(y)`

over all partitions `μ`, where `z_μ` is the order of the centralizer of a permutation of cycle type
`μ` (`TauCeti.zPart`) and `ε_μ = (-1)^(|μ| - ℓ(μ))` is its sign. The sums converge coefficientwise.
The product formulas are `TauCeti.SymmetricFunction.killCompl_cauchyKernel_mul_prod` and
`TauCeti.SymmetricFunction.killCompl_dualCauchyKernel`, in finite alphabets.

Both kernels are cases of the kernel `∑ₙ κ(Kₙ(d))` of a weight `d : ℕ → R` on the part sizes, for
`Kₙ(d) = ∑_(μ ⊢ n) z_μ⁻¹ ∏ᵢ d(μᵢ) p_μ ⊗ p_μ` the weighted Cauchy element
`TauCeti.SymmetricFunction.weightedCauchy` and `κ(f ⊗ g) = f(x) g(y)` the map
`TauCeti.SymmetricFunction.twoAlphabetMap`: the weight is `1` for `K` and `(-1)^(k + 1)` for `K′`.
The exponential form and the expansion are proved for every weight. The weight
`(1 - tᵏ)/(1 - qᵏ)` gives the kernel of Macdonald's symmetric functions.

## Main results

* `TauCeti.SymmetricFunction.twoAlphabetSum_weightedCauchy_eq_subst_exp`,
  `TauCeti.SymmetricFunction.hasSum_twoAlphabetSum_weightedCauchy`:
  the exponential form and the power-sum expansion of the kernel of a weight.
* `TauCeti.SymmetricFunction.cauchyKernel_eq_subst_exp`,
  `TauCeti.SymmetricFunction.dualCauchyKernel_eq_subst_exp`: **the exponential forms** of `K` and
  `K′`.
* `TauCeti.SymmetricFunction.hasSum_smul_stablePsumPart_mul_stablePsumPart_cauchyKernel`,
  `TauCeti.SymmetricFunction.hasSum_smul_stablePsumPart_mul_stablePsumPart_dualCauchyKernel`:
  **the power-sum expansions** of `K` and `K′`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 4, (4.1) and (4.1′); Chapter VI, Section 2, for the weight `(1 - tᵏ)/(1 - qᵏ)`.
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, Cambridge University Press, 1999:
  Proposition 7.7.4, (7.20) and (7.21).
* The results have counterparts over `ℚ` in the Lean formalization of Stanley's book by C. Defant
  and AxiomProver, <https://github.com/AxiomMath/EnumerativeCombinatorics> at commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0), in the directory
  `EnumerativeCombinatorics/SymmetricFunction/Cauchy/`. Those for a weight correspond to
  `EnumerativeCombinatorics.hasSum_psumPartFun_of_eq_exp` in `ExpFormula.lean`, and those for `K`
  and `K′` to `EnumerativeCombinatorics.cauchyKernel_eq_exp`,
  `EnumerativeCombinatorics.hasSum_psumPartFun_cauchyKernel`,
  `EnumerativeCombinatorics.dualCauchyKernel_eq_exp` and
  `EnumerativeCombinatorics.hasSum_psumPartFun_dualCauchyKernel` in `PowerSum.lean`. The
  formulation of the infinite sums as coefficientwise convergent sums in `MvPowerSeries (ℕ ⊕ ℕ) R`,
  the treatment of both kernels as cases of a general weight, and the comparison of exponentials
  after recording a degree by a further variable (there the degree in `x`, here the total degree)
  follow that formalization. The exponential formula used here is that of the weighted Cauchy
  elements in `Λ_R ⊗ Λ_R`, in place of a sum over permutations.
-/

public section

namespace TauCeti.SymmetricFunction

open TensorProduct
open scoped MvPowerSeries.WithPiTopology

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-! ### The kernel of a weight -/

/-- The kernel of the weight `1` is the Cauchy kernel. -/
@[simp]
theorem twoAlphabetSum_weightedCauchy_one :
    twoAlphabetSum R (weightedCauchy R fun _ => 1) = cauchyKernel R := by
  rw [cauchyKernel_def]
  exact congrArg (twoAlphabetSum R) (funext fun _ => weightedCauchy_one)

/-- The kernel of the weight `(-1)^(k + 1)` is the dual Cauchy kernel. -/
@[simp]
theorem twoAlphabetSum_weightedCauchy_neg_one_pow :
    twoAlphabetSum R (weightedCauchy R fun k => (-1) ^ (k + 1)) = dualCauchyKernel R := by
  rw [dualCauchyKernel_def]
  exact congrArg (twoAlphabetSum R) (funext fun _ => weightedCauchy_neg_one_pow)

/-- **The power-sum expansion of the kernel of a weight**: for `d : ℕ → R`, the kernel `∑ₙ κ(Kₙ(d))`
is `∑_μ z_μ⁻¹ ∏ᵢ d(μᵢ) p_μ(x) p_μ(y)`, the sum over all partitions `μ`. -/
theorem hasSum_twoAlphabetSum_weightedCauchy [TopologicalSpace R]
    (d : ℕ → R) :
    HasSum (fun μ : Σ n : ℕ, n.Partition =>
      (algebraMap ℚ R (zPart μ.2 : ℚ)⁻¹ * (μ.2.parts.map d).prod) •
        (MvPowerSeries.rename Function.Embedding.inl
            (toMvPowerSeries R (DirectSum.of _ μ.1 (stablePsumPart R μ.2))) *
          MvPowerSeries.rename Function.Embedding.inr
            (toMvPowerSeries R (DirectSum.of _ μ.1 (stablePsumPart R μ.2)))))
      (twoAlphabetSum R (weightedCauchy R d)) := by
  have h := hasSum_twoAlphabetSum_of_sum_tmul_eq (z := weightedCauchy R d)
    (u := fun _ μ => (algebraMap ℚ R (zPart μ : ℚ)⁻¹ * (μ.parts.map d).prod) • stablePsumPart R μ)
    (v := fun _ μ => stablePsumPart R μ) fun n => by
      simp only [weightedCauchy_def, smul_tmul']
  simpa only [← DirectSum.lof_eq_of R, map_smul, smul_mul_assoc] using h

/-- **The exponential form of the kernel of a weight**: for `d : ℕ → R`, the kernel `∑ₙ κ(Kₙ(d))`
is `exp (∑_(k ≥ 1) d(k) p_k(x) p_k(y) / k)`. -/
theorem twoAlphabetSum_weightedCauchy_eq_subst_exp (d : ℕ → R) :
    twoAlphabetSum R (weightedCauchy R d) =
      (PowerSeries.exp R).subst (psumDiagonalSeries fun k => algebraMap ℚ R (k : ℚ)⁻¹ * d k) := by
  set g : PowerSeries (SymmetricFunction R ⊗[R] SymmetricFunction R) := PowerSeries.mk fun k =>
    (algebraMap ℚ R (k : ℚ)⁻¹ * d k) • (psumOrZero R k ⊗ₜ[R] psumOrZero R k)
  -- `ψ` applies `κ` to the coefficients and replaces `t` by `t²`
  let ψ := AlgHom.comp
    ((PowerSeries.expand (R := MvPowerSeries (ℕ ⊕ ℕ) R) 2 two_ne_zero).restrictScalars R)
    (PowerSeries.mapAlgHom (twoAlphabetMap R))
  have hψ (f) : ψ f = PowerSeries.expand 2 two_ne_zero (PowerSeries.mk fun n =>
      twoAlphabetMap R (PowerSeries.coeff n f)) := by
    rw [AlgHom.comp_apply, AlgHom.restrictScalars_apply, PowerSeries.mapAlgHom_apply]
    exact congrArg _ (PowerSeries.ext fun n => by simp)
  have hg : PowerSeries.HasSubst g :=
    .of_constantCoeff_zero' (by simp [g, ← PowerSeries.coeff_zero_eq_constantCoeff_apply])
  have hψg : ψ g = MvPowerSeries.homogeneousComponentSeries (ℕ ⊕ ℕ) R
      (psumDiagonalSeries fun k => algebraMap ℚ R (k : ℚ)⁻¹ * d k) := by
    simp only [hψ, homogeneousComponentSeries_psumDiagonalSeries, g, PowerSeries.coeff_mk]
  have hs := hasSubst_psumDiagonalSeries fun k => algebraMap ℚ R (k : ℚ)⁻¹ * d k
  -- the image under `ψ` of the exponential formula in `(Λ ⊗ Λ)⟦t⟧`
  refine MvPowerSeries.homogeneousComponentSeries_injective ?_
  rw [MvPowerSeries.homogeneousComponentSeries_subst hs, ← hψg,
    ← PowerSeries.algHom_subst ψ hg (hψg ▸ hs.homogeneousComponentSeries),
    ← mk_map_lof_weightedCauchy_eq_subst_exp, hψ, homogeneousComponentSeries_twoAlphabetSum]
  simp only [PowerSeries.coeff_mk]

/-! ### The Cauchy kernels -/

variable (R)

/-- **The exponential form of the Cauchy kernel**: over a `ℚ`-algebra,
`K = exp (∑_(k ≥ 1) p_k(x) p_k(y) / k)`. -/
theorem cauchyKernel_eq_subst_exp :
    cauchyKernel R =
      (PowerSeries.exp R).subst (psumDiagonalSeries fun k => algebraMap ℚ R (k : ℚ)⁻¹) := by
  rw [← twoAlphabetSum_weightedCauchy_one, twoAlphabetSum_weightedCauchy_eq_subst_exp]
  simp only [mul_one]

/-- **The exponential form of the dual Cauchy kernel**: over a `ℚ`-algebra,
`K′ = exp (∑_(k ≥ 1) (-1)^(k - 1) p_k(x) p_k(y) / k)`. The sign is written as `(-1)^(k + 1)`. -/
theorem dualCauchyKernel_eq_subst_exp :
    dualCauchyKernel R = (PowerSeries.exp R).subst
      (psumDiagonalSeries fun k => algebraMap ℚ R ((-1) ^ (k + 1) / k)) := by
  rw [← twoAlphabetSum_weightedCauchy_neg_one_pow, twoAlphabetSum_weightedCauchy_eq_subst_exp]
  simp only [div_eq_inv_mul, map_mul, map_pow, map_neg, map_one]

/-- **The power-sum expansion of the Cauchy kernel**: over a `ℚ`-algebra,
`K = ∑_μ z_μ⁻¹ p_μ(x) p_μ(y)`, the sum over all partitions `μ`. -/
theorem hasSum_smul_stablePsumPart_mul_stablePsumPart_cauchyKernel [TopologicalSpace R] :
    HasSum (fun μ : Σ n : ℕ, n.Partition => algebraMap ℚ R (zPart μ.2 : ℚ)⁻¹ •
      (MvPowerSeries.rename Function.Embedding.inl
          (toMvPowerSeries R (DirectSum.of _ μ.1 (stablePsumPart R μ.2))) *
        MvPowerSeries.rename Function.Embedding.inr
          (toMvPowerSeries R (DirectSum.of _ μ.1 (stablePsumPart R μ.2)))))
      (cauchyKernel R) := by
  simpa using hasSum_twoAlphabetSum_weightedCauchy
    (R := R) fun _ => 1

/-- **The power-sum expansion of the dual Cauchy kernel**: over a `ℚ`-algebra,
`K′ = ∑_μ ε_μ z_μ⁻¹ p_μ(x) p_μ(y)`, the sum over all partitions `μ`, with the sign
`ε_μ = (-1)^(|μ| - ℓ(μ))` of a permutation of cycle type `μ`. -/
theorem hasSum_smul_stablePsumPart_mul_stablePsumPart_dualCauchyKernel [TopologicalSpace R] :
    HasSum (fun μ : Σ n : ℕ, n.Partition =>
      ((-1 : R) ^ (μ.1 - μ.2.parts.card) * algebraMap ℚ R (zPart μ.2 : ℚ)⁻¹) •
        (MvPowerSeries.rename Function.Embedding.inl
            (toMvPowerSeries R (DirectSum.of _ μ.1 (stablePsumPart R μ.2))) *
          MvPowerSeries.rename Function.Embedding.inr
            (toMvPowerSeries R (DirectSum.of _ μ.1 (stablePsumPart R μ.2)))))
      (dualCauchyKernel R) := by
  simpa only [twoAlphabetSum_weightedCauchy_neg_one_pow, Nat.Partition.prod_map_neg_one_pow_add_one,
    mul_comm] using
    hasSum_twoAlphabetSum_weightedCauchy
      (R := R) fun k => (-1) ^ (k + 1)

/-! ### Macdonald's Cauchy kernel -/

variable {K : Type*} [Field K] [CharZero K]

variable (K) in
/-- **Macdonald's Cauchy kernel** in two countable alphabets, defined by the exponential
of the weighted power-sum series. At a root of unity `q`, terms with `qʳ = 1` have weight
zero by the division convention. -/
noncomputable def macdonaldCauchyKernel (q t : K) : MvPowerSeries (ℕ ⊕ ℕ) K :=
  (PowerSeries.exp K).subst (psumDiagonalSeries fun r =>
    (r : K)⁻¹ * ((1 - t ^ r) / (1 - q ^ r)))

/-- The exponential defining Macdonald's kernel. -/
theorem macdonaldCauchyKernel_def (q t : K) :
    macdonaldCauchyKernel K q t = (PowerSeries.exp K).subst
      (psumDiagonalSeries fun r => (r : K)⁻¹ * ((1 - t ^ r) / (1 - q ^ r))) :=
  (rfl)

/-- The exponential kernel is the sum of the homogeneous Macdonald Cauchy elements. -/
theorem macdonaldCauchyKernel_eq_twoAlphabetSum (q t : K) :
    macdonaldCauchyKernel K q t = twoAlphabetSum K (macdonaldCauchy K q t) := by
  simp only [macdonaldCauchyKernel_def, funext (macdonaldCauchy_def q t),
    twoAlphabetSum_weightedCauchy_eq_subst_exp, map_inv₀, map_natCast]

/-- At equal parameters away from roots of unity, Macdonald's kernel is the ordinary
Cauchy kernel. -/
theorem macdonaldCauchyKernel_self {q : K} (hq : ∀ r, 0 < r → q ^ r ≠ 1) :
    macdonaldCauchyKernel K q q = cauchyKernel K := by
  rw [macdonaldCauchyKernel_eq_twoAlphabetSum, cauchyKernel_def]
  exact congrArg (twoAlphabetSum K) (funext fun _ ↦ macdonaldCauchy_eq_stableCauchy hq)

end TauCeti.SymmetricFunction
