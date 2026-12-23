/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Cauchy.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.TwoAlphabetMap
import TauCeti.RingTheory.MvPowerSeries.InitialSegment

/-!
# The Cauchy kernels in two infinite alphabets

Let `R` be a commutative ring and let `x₀, x₁, …` and `y₀, y₁, …` be two countable families of
variables. The **Cauchy kernel** and the **dual Cauchy kernel** are the power series

`K = ∏_(i,j) (1 - x_i y_j)⁻¹` and `K′ = ∏_(i,j) (1 + x_i y_j)`

in `R⟦x, y⟧ = MvPowerSeries (ℕ ⊕ ℕ) R`, with `x_i` the variable `Sum.inl i` and `y_j` the variable
`Sum.inr j`. They are the generating series of the Cauchy elements `Cₙ = ∑_(λ ⊢ n) s_λ ⊗ s_λ`
(`TauCeti.stableCauchy`) and of the dual Cauchy elements `C′ₙ = ∑_(λ ⊢ n) s_λ ⊗ s_(λᵗ)`
(`TauCeti.stableDualCauchy`). Here they are defined in this way, as

`K = ∑ₙ κ(Cₙ)` and `K′ = ∑ₙ κ(C′ₙ)`,

where `κ(f ⊗ g) = f(x) g(y)` is the two-alphabet map `TauCeti.SymmetricFunction.twoAlphabetMap`.
The product formulas are theorems. They are stated in finite alphabets: once the variables outside
`x₀, …, x_(d-1)` and `y₀, …, y_(e-1)` are set to zero, `K` is inverse to the polynomial
`∏_(i<d, j<e) (1 - x_i y_j)`, and `K′` is the polynomial `∏_(i<d, j<e) (1 + x_i y_j)`. A monomial
involves only finitely many variables, so these identities, for all `d` and `e`, determine `K` and
`K′`.

The kernels are values of the linear map `TauCeti.SymmetricFunction.twoAlphabetSum`, whose lemmas
describe their coefficients.

## Main definitions

* `TauCeti.SymmetricFunction.cauchyKernel R`: the Cauchy kernel `K`.
* `TauCeti.SymmetricFunction.dualCauchyKernel R`: the dual Cauchy kernel `K′`.

## Main results

* `TauCeti.SymmetricFunction.killCompl_cauchyKernel_mul_prod_one_sub`,
  `TauCeti.SymmetricFunction.killCompl_dualCauchyKernel`: the product formulas for `K` and `K′` in
  two finite alphabets.
* `TauCeti.SymmetricFunction.hasSum_cauchyKernel`,
  `TauCeti.SymmetricFunction.hasSum_dualCauchyKernel`: the sums `∑ₙ κ(Cₙ)` and `∑ₙ κ(C′ₙ)` converge
  coefficientwise to `K` and `K′`.
* `TauCeti.SymmetricFunction.eq_cauchyKernel_iff`,
  `TauCeti.SymmetricFunction.eq_dualCauchyKernel_iff`: the product formulas determine `K` and `K′`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 4: the Cauchy identities (4.3) and (4.3′), which expand the two products in the Schur
  functions.
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, Theorems 7.12.1 and 7.14.3.
* `EnumerativeCombinatorics.cauchyKernel`, `EnumerativeCombinatorics.dualCauchyKernel` and
  their infinite products
  `EnumerativeCombinatorics.hasProd_inv_one_sub_and_hasSum_natMatrixCount_cauchyKernel` and
  `EnumerativeCombinatorics.hasProd_one_add_and_hasSum_zeroOneMatrixCount_dualCauchyKernel`, in
  `EnumerativeCombinatorics/Definitions.lean` and
  `EnumerativeCombinatorics/SymmetricFunction/Cauchy/Kernel.lean` of
  AxiomMath/EnumerativeCombinatorics by Colin Defant (Apache-2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`: the same two power series, defined there by their
  coefficients, which count matrices.
-/

public section

open MvPolynomial TensorProduct

namespace TauCeti

namespace SymmetricFunction

variable (R : Type*) [CommRing R]

/-- **The Cauchy kernel** `K = ∑ₙ κ(Cₙ)`, the power series in two infinite alphabets with
`Cₙ = ∑_(λ ⊢ n) s_λ ⊗ s_λ` and `κ(f ⊗ g) = f(x) g(y)`. It is `∏_(i,j) (1 - x_i y_j)⁻¹`, in the sense
of `TauCeti.SymmetricFunction.eq_cauchyKernel_iff`. -/
noncomputable def cauchyKernel : MvPowerSeries (ℕ ⊕ ℕ) R :=
  twoAlphabetSum R (stableCauchy R)

/-- **The dual Cauchy kernel** `K′ = ∑ₙ κ(C′ₙ)`, the power series in two infinite alphabets with
`C′ₙ = ∑_(λ ⊢ n) s_λ ⊗ s_(λᵗ)` and `κ(f ⊗ g) = f(x) g(y)`. It is `∏_(i,j) (1 + x_i y_j)`, in the
sense of `TauCeti.SymmetricFunction.eq_dualCauchyKernel_iff`. -/
noncomputable def dualCauchyKernel : MvPowerSeries (ℕ ⊕ ℕ) R :=
  twoAlphabetSum R (stableDualCauchy R)

/-- The Cauchy kernel is the sum of the images `κ(Cₙ)` of the Cauchy elements. -/
theorem cauchyKernel_def : cauchyKernel R = twoAlphabetSum R (stableCauchy R) := (rfl)

/-- The dual Cauchy kernel is the sum of the images `κ(C′ₙ)` of the dual Cauchy elements. -/
theorem dualCauchyKernel_def : dualCauchyKernel R = twoAlphabetSum R (stableDualCauchy R) := (rfl)

/-- **The homogeneous component of degree `2n` of the Cauchy kernel is `κ(Cₙ)`.** -/
@[simp]
theorem homogeneousComponent_two_mul_cauchyKernel (n : ℕ) :
    MvPowerSeries.homogeneousComponent (2 * n) (cauchyKernel R) =
      twoAlphabetMap R (TensorProduct.map
        (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
        (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (stableCauchy R n)) :=
  homogeneousComponent_two_mul_twoAlphabetSum _ n

/-- **The Cauchy kernel has no homogeneous component of odd degree.** -/
@[simp]
theorem homogeneousComponent_cauchyKernel_of_odd {k : ℕ} (hk : Odd k) :
    MvPowerSeries.homogeneousComponent k (cauchyKernel R) = 0 :=
  homogeneousComponent_twoAlphabetSum_of_odd _ hk

/-- **The Cauchy kernel is balanced**: a monomial `x^s y^t` of different degrees in `x` and in
`y` has coefficient `0` in `K`. -/
@[simp]
theorem coeff_sumElim_cauchyKernel_of_degree_ne {s t : ℕ →₀ ℕ} (h : s.degree ≠ t.degree) :
    MvPowerSeries.coeff (s.sumElim t) (cauchyKernel R) = 0 :=
  coeff_sumElim_twoAlphabetSum_of_degree_ne _ h

/-- **The homogeneous component of degree `2n` of the dual Cauchy kernel is `κ(C′ₙ)`.** -/
@[simp]
theorem homogeneousComponent_two_mul_dualCauchyKernel (n : ℕ) :
    MvPowerSeries.homogeneousComponent (2 * n) (dualCauchyKernel R) =
      twoAlphabetMap R (TensorProduct.map
        (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
        (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (stableDualCauchy R n)) :=
  homogeneousComponent_two_mul_twoAlphabetSum _ n

/-- **The dual Cauchy kernel has no homogeneous component of odd degree.** -/
@[simp]
theorem homogeneousComponent_dualCauchyKernel_of_odd {k : ℕ} (hk : Odd k) :
    MvPowerSeries.homogeneousComponent k (dualCauchyKernel R) = 0 :=
  homogeneousComponent_twoAlphabetSum_of_odd _ hk

/-- **The dual Cauchy kernel is balanced**: a monomial `x^s y^t` of different degrees in `x` and in
`y` has coefficient `0` in `K′`. -/
@[simp]
theorem coeff_sumElim_dualCauchyKernel_of_degree_ne {s t : ℕ →₀ ℕ} (h : s.degree ≠ t.degree) :
    MvPowerSeries.coeff (s.sumElim t) (dualCauchyKernel R) = 0 :=
  coeff_sumElim_twoAlphabetSum_of_degree_ne _ h

open scoped MvPowerSeries.WithPiTopology in
/-- **The Cauchy kernel is `∑ₙ κ(Cₙ)`**, with coefficientwise convergence for every topology on the
coefficient ring. -/
theorem hasSum_cauchyKernel [TopologicalSpace R] :
    HasSum (fun n => twoAlphabetMap R (TensorProduct.map
      (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
      (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (stableCauchy R n)))
        (cauchyKernel R) :=
  hasSum_twoAlphabetSum _

open scoped MvPowerSeries.WithPiTopology in
/-- **The dual Cauchy kernel is `∑ₙ κ(C′ₙ)`**, with coefficientwise convergence for every topology
on the coefficient ring. -/
theorem hasSum_dualCauchyKernel [TopologicalSpace R] :
    HasSum (fun n => twoAlphabetMap R (TensorProduct.map
      (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
      (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (stableDualCauchy R n)))
        (dualCauchyKernel R) :=
  hasSum_twoAlphabetSum _

/-! ### The kernels in two finite alphabets -/

section FiniteAlphabets

variable {R} {d e : ℕ}

/-- Replacing every variable by its product with `T` turns `x_i y_j` into `x_i y_j T²`. -/
private theorem homogeneousComponentSeries_coe_X_mul_X (a b : Fin d ⊕ Fin e) :
    MvPowerSeries.homogeneousComponentSeries (Fin d ⊕ Fin e) R
        (coeToMvPowerSeries.ringHom (X a * X b)) =
      PowerSeries.expand 2 two_ne_zero (PowerSeries.map coeToMvPowerSeries.ringHom
        (PowerSeries.C (X a * X b) * PowerSeries.X)) := by
  simp only [coeToMvPowerSeries.ringHom_apply, coe_mul, coe_X,
    MvPowerSeries.homogeneousComponentSeries_X_mul_X, map_mul (PowerSeries.map _),
    map_mul (PowerSeries.expand _ _), PowerSeries.map_C, PowerSeries.map_X, PowerSeries.expand_C,
    PowerSeries.expand_X]

variable (R d e)

/-- **The Cauchy kernel is `∏_(i,j) (1 - x_i y_j)⁻¹`**: once the variables outside `x₀, …, x_(d-1)`
and `y₀, …, y_(e-1)` are set to zero, its product with `∏_(i<d, j<e) (1 - x_i y_j)` is `1`. -/
theorem killCompl_cauchyKernel_mul_prod_one_sub :
    MvPowerSeries.killCompl (Fin.valEmbedding.sumMap Fin.valEmbedding) (cauchyKernel R) *
      ((∏ p : Fin d × Fin e, (1 - X (Sum.inl p.1) * X (Sum.inr p.2)) :
        MvPolynomial (Fin d ⊕ Fin e) R) : MvPowerSeries (Fin d ⊕ Fin e) R) = 1 := by
  apply MvPowerSeries.homogeneousComponentSeries_injective
  have hprod : MvPowerSeries.homogeneousComponentSeries (Fin d ⊕ Fin e) R
      (coeToMvPowerSeries.ringHom (∏ p : Fin d × Fin e, (1 - X (Sum.inl p.1) * X (Sum.inr p.2)))) =
      PowerSeries.expand 2 two_ne_zero (PowerSeries.map coeToMvPowerSeries.ringHom
        (∏ p : Fin d × Fin e,
          (1 - PowerSeries.C (X (Sum.inl p.1) * X (Sum.inr p.2)) * PowerSeries.X))) := by
    simp only [map_prod, map_sub, map_one, homogeneousComponentSeries_coe_X_mul_X]
  rw [map_mul, cauchyKernel_def, homogeneousComponentSeries_killCompl_twoAlphabetSum,
    ← coeToMvPowerSeries.ringHom_apply, hprod, ← map_mul, ← map_mul]
  simp only [splitSpecialization_map_lof_stableCauchy, mk_aeval_hsymm_mul_prod_one_sub_C_mul_X,
    map_one]

/-- **The dual Cauchy kernel is `∏_(i,j) (1 + x_i y_j)`**: setting the variables outside
`x₀, …, x_(d-1)` and `y₀, …, y_(e-1)` to zero turns it into `∏_(i<d, j<e) (1 + x_i y_j)`. -/
@[simp]
theorem killCompl_dualCauchyKernel :
    MvPowerSeries.killCompl (Fin.valEmbedding.sumMap Fin.valEmbedding) (dualCauchyKernel R) =
      ((∏ p : Fin d × Fin e, (1 + X (Sum.inl p.1) * X (Sum.inr p.2)) :
        MvPolynomial (Fin d ⊕ Fin e) R) : MvPowerSeries (Fin d ⊕ Fin e) R) := by
  apply MvPowerSeries.homogeneousComponentSeries_injective
  rw [dualCauchyKernel_def, homogeneousComponentSeries_killCompl_twoAlphabetSum,
    ← coeToMvPowerSeries.ringHom_apply]
  simp only [splitSpecialization_map_lof_stableDualCauchy, aeval_esymm_eq_multiset_esymm,
    mk_multiset_esymm_eq_prod_one_add_X, map_prod, map_add, map_one,
    homogeneousComponentSeries_coe_X_mul_X]

end FiniteAlphabets

variable {R}

/-- **The product formula determines the Cauchy kernel**: a power series in two infinite alphabets
is the Cauchy kernel exactly when, in all pairs of finite alphabets `x₀, …, x_(d-1)` and
`y₀, …, y_(e-1)`, it is inverse to `∏_(i<d, j<e) (1 - x_i y_j)`. -/
theorem eq_cauchyKernel_iff {f : MvPowerSeries (ℕ ⊕ ℕ) R} :
    f = cauchyKernel R ↔ ∀ d e : ℕ,
      MvPowerSeries.killCompl (Fin.valEmbedding.sumMap Fin.valEmbedding) f *
        ((∏ p : Fin d × Fin e, (1 - X (Sum.inl p.1) * X (Sum.inr p.2)) :
          MvPolynomial (Fin d ⊕ Fin e) R) : MvPowerSeries (Fin d ⊕ Fin e) R) = 1 := by
  refine ⟨fun h d e => h ▸ killCompl_cauchyKernel_mul_prod_one_sub R d e, fun h =>
    MvPowerSeries.ext_killCompl_sumMap_finValEmbedding fun d => ?_⟩
  exact left_inv_eq_right_inv (h d d)
    ((mul_comm _ _).trans (killCompl_cauchyKernel_mul_prod_one_sub R d d))

/-- **The product formula determines the dual Cauchy kernel**: a power series in two infinite
alphabets is the dual Cauchy kernel exactly when, in all pairs of finite alphabets `x₀, …, x_(d-1)`
and `y₀, …, y_(e-1)`, it becomes `∏_(i<d, j<e) (1 + x_i y_j)`. -/
theorem eq_dualCauchyKernel_iff {f : MvPowerSeries (ℕ ⊕ ℕ) R} :
    f = dualCauchyKernel R ↔ ∀ d e : ℕ,
      MvPowerSeries.killCompl (Fin.valEmbedding.sumMap Fin.valEmbedding) f =
        ((∏ p : Fin d × Fin e, (1 + X (Sum.inl p.1) * X (Sum.inr p.2)) :
          MvPolynomial (Fin d ⊕ Fin e) R) : MvPowerSeries (Fin d ⊕ Fin e) R) := by
  refine ⟨fun h d e => h ▸ killCompl_dualCauchyKernel R d e, fun h =>
    MvPowerSeries.ext_killCompl_sumMap_finValEmbedding fun d => ?_⟩
  rw [h, killCompl_dualCauchyKernel]

end SymmetricFunction

end TauCeti
