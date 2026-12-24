/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.PiTopology
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Cauchy.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.TwoAlphabetMap
import Mathlib.RingTheory.PowerSeries.Expand
import TauCeti.Data.Finsupp.Fin
import TauCeti.Data.Finsupp.Sum
import TauCeti.RingTheory.MvPolynomial.Symmetric.ProductAlphabet
import TauCeti.RingTheory.MvPowerSeries.Basic
import TauCeti.RingTheory.MvPowerSeries.HomogeneousComponentSeries
import TauCeti.RingTheory.MvPowerSeries.InitialSegment

/-!
# The Cauchy kernels in two infinite alphabets

Let `R` be a commutative ring and let `κ : Λ_R ⊗ Λ_R → R⟦x, y⟧`, `f ⊗ g ↦ f(x) g(y)`, be the map
`TauCeti.SymmetricFunction.twoAlphabetMap` to the power series in two countable families of
variables. The Cauchy elements `Cₙ = ∑_(λ ⊢ n) s_λ ⊗ s_λ` and the dual Cauchy elements
`C′ₙ = ∑_(λ ⊢ n) s_λ ⊗ s_(λᵗ)` of all degrees `n` add up to the **Cauchy kernel** and the
**dual Cauchy kernel**

`K = ∑ₙ κ(Cₙ)`,  `K′ = ∑ₙ κ(C′ₙ)`

in `R⟦x, y⟧`. The sums are finite in each coefficient, since `κ(Cₙ)` and `κ(C′ₙ)` are homogeneous of
degree `n` in `x` and of degree `n` in `y`.

The kernels are the products `K = ∏_(i,j) (1 - x_i y_j)⁻¹` and `K′ = ∏_(i,j) (1 + x_i y_j)`. This
is stated in finite alphabets: setting to zero all variables but `x₀, …, x_(d-1)` and
`y₀, …, y_(e-1)` turns `K` into the inverse of the polynomial `∏_(i<d, j<e) (1 - x_i y_j)`, and
`K′` into the polynomial `∏_(i<d, j<e) (1 + x_i y_j)`. As every monomial involves finitely many
variables, these identities determine the two kernels, already for `d = e`.

A monomial in the products `x_i y_j` is a matrix of natural numbers, the exponent of `x_i y_j` being
the entry at `(i, j)`, and it is the monomial `x^a y^b` for `a` the row sums and `b` the column sums
of the matrix. So the coefficient of `x^a y^b` in `K` is the number, cast to `R`, of finitely
supported matrices `A : ℕ × ℕ →₀ ℕ` with row sums `a` and column sums `b`, and in `K′` it is the
number of those with all entries `0` or `1`.

Every expression of the elements `Cₙ` as sums of pure tensors, for instance by dual bases of `Λ_R`
for the Hall inner product, gives an expansion of `K`, and similarly for `C′ₙ` and `K′`. The
expansions here are

`K = ∑_λ s_λ(x) s_λ(y) = ∑_λ h_λ(x) m_λ(y) = ∑_λ m_λ(x) h_λ(y)`,
`K′ = ∑_λ s_λ(x) s_(λᵗ)(y) = ∑_λ e_λ(x) m_λ(y) = ∑_λ m_λ(x) e_λ(y)`,

over all partitions `λ`. They are sums for the topology of coefficientwise convergence on
`R⟦x, y⟧`, for any topology on `R`; each coefficient has finitely many nonzero terms.

## Main definitions

* `TauCeti.SymmetricFunction.cauchyKernel R`: the Cauchy kernel `K`.
* `TauCeti.SymmetricFunction.dualCauchyKernel R`: the dual Cauchy kernel `K′`.

## Main results

* `TauCeti.SymmetricFunction.coeff_sumElim_cauchyKernel`,
  `TauCeti.SymmetricFunction.coeff_sumElim_dualCauchyKernel`: the coefficient of `x^s y^t` in a
  kernel is its coefficient in the term of degree `n = |s|`.
* `TauCeti.SymmetricFunction.coeff_cauchyKernel`,
  `TauCeti.SymmetricFunction.coeff_dualCauchyKernel`: the coefficient of `x^a y^b` in a kernel is
  the number of matrices, of natural numbers for `K` and of entries `0` and `1` for `K′`, with row
  sums `a` and column sums `b`.
* `TauCeti.SymmetricFunction.hasSum_twoAlphabetMap_stableCauchy`,
  `TauCeti.SymmetricFunction.hasSum_twoAlphabetMap_stableDualCauchy`: `K = ∑ₙ κ(Cₙ)` and
  `K′ = ∑ₙ κ(C′ₙ)`.
* `TauCeti.SymmetricFunction.killCompl_cauchyKernel_mul_prod`,
  `TauCeti.SymmetricFunction.killCompl_dualCauchyKernel`: the product formulas in finite alphabets,
  and `TauCeti.SymmetricFunction.eq_cauchyKernel_iff`,
  `TauCeti.SymmetricFunction.eq_dualCauchyKernel_iff`: these formulas characterize the kernels.
* `TauCeti.SymmetricFunction.hasSum_cauchyKernel_of_sum_tmul_eq`,
  `TauCeti.SymmetricFunction.hasSum_dualCauchyKernel_of_sum_tmul_eq`: the expansions of the kernels
  given by expressions of the `Cₙ` and `C′ₙ` as sums of pure tensors. The expansions displayed above
  are the instances, in the same namespace,
  `hasSum_stableSchur_mul_stableSchur_cauchyKernel`,
  `hasSum_stableHsymmPart_mul_stableMsymm_cauchyKernel`,
  `hasSum_stableMsymm_mul_stableHsymmPart_cauchyKernel`,
  `hasSum_stableSchur_mul_stableSchur_conjugate_dualCauchyKernel`,
  `hasSum_stableEsymmPart_mul_stableMsymm_dualCauchyKernel` and
  `hasSum_stableMsymm_mul_stableEsymmPart_dualCauchyKernel`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 4: the Cauchy identities (4.2) and (4.3) and their duals (4.2′) and (4.3′).
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, Cambridge University Press, 1999:
  Propositions 7.4.3 and 7.5.3 for the coefficients as numbers of matrices and for the expansions in
  the bases `m`, `e` and `h`, and Theorems 7.12.1 and 7.14.3 for those in the Schur functions.
* The formulation of the infinite sums as coefficientwise convergent sums in
  `MvPowerSeries (ℕ ⊕ ℕ) R`, for any topology on `R`, follows the Lean formalization of Stanley's
  book by C. Defant and AxiomProver, <https://github.com/AxiomMath/EnumerativeCombinatorics> at
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0), in particular, in the directory
  `EnumerativeCombinatorics/SymmetricFunction`,
  `EnumerativeCombinatorics.hasSum_monomialSymm_mul_hsymmPartFun_cauchyKernel` and
  `EnumerativeCombinatorics.hasSum_monomialSymm_mul_esymmPartFun_dualCauchyKernel` in
  `Cauchy/Kernel.lean`, `EnumerativeCombinatorics.hasSum_schurFun_mul_schurFun` in
  `CauchyIdentity.lean`, and
  `EnumerativeCombinatorics.hasSum_schurFun_mul_schurFun_transpose_dualCauchyKernel` in
  `DualCauchyIdentity.lean`. The proofs here are different: they go through the Cauchy elements.
  The statements of `TauCeti.SymmetricFunction.coeff_cauchyKernel` and
  `TauCeti.SymmetricFunction.coeff_dualCauchyKernel` are the definitions
  `EnumerativeCombinatorics.cauchyKernel` and `EnumerativeCombinatorics.dualCauchyKernel` of that
  formalization, in `EnumerativeCombinatorics/Definitions.lean`; here they are theorems.
-/

public section

open MvPolynomial TensorProduct
open scoped MvPowerSeries.WithPiTopology

namespace TauCeti

namespace SymmetricFunction

/-! ### The series of a family of tensors, one in each degree -/

section DiagonalSeries

variable {R : Type*} [CommRing R]

/-- Implementation of the Cauchy kernels: the sum `∑ₙ κ(zₙ)` for a family `zₙ ∈ Λⁿ ⊗ Λⁿ`. As
`κ(zₙ)` is homogeneous of degree `2 n`, only `n = |v| / 2` contributes to the coefficient at `v`. -/
private noncomputable def diagonalSeries
    (z : ∀ n, stableSymmetricSubmodule R n ⊗[R] stableSymmetricSubmodule R n) :
    MvPowerSeries (ℕ ⊕ ℕ) R :=
  fun v => MvPowerSeries.coeff v (twoAlphabetMap R
    (TensorProduct.map (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) (v.degree / 2))
      (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) (v.degree / 2))
      (z (v.degree / 2))))

private theorem coeff_diagonalSeries
    (z : ∀ n, stableSymmetricSubmodule R n ⊗[R] stableSymmetricSubmodule R n) (v : ℕ ⊕ ℕ →₀ ℕ) :
    MvPowerSeries.coeff v (diagonalSeries z) = MvPowerSeries.coeff v (twoAlphabetMap R
      (TensorProduct.map (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) (v.degree / 2))
        (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) (v.degree / 2))
        (z (v.degree / 2)))) :=
  MvPowerSeries.coeff_apply _ _

private theorem coeff_sumElim_diagonalSeries
    (z : ∀ n, stableSymmetricSubmodule R n ⊗[R] stableSymmetricSubmodule R n) (s t : ℕ →₀ ℕ) :
    MvPowerSeries.coeff (s.sumElim t) (diagonalSeries z) =
      MvPowerSeries.coeff (s.sumElim t) (twoAlphabetMap R
        (TensorProduct.map (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) s.degree)
          (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) s.degree) (z s.degree))) := by
  rw [coeff_diagonalSeries]
  by_cases h : t.degree = s.degree
  · have hdeg : (s.sumElim t).degree / 2 = s.degree := by
      rw [Finsupp.sumElim_eq_add, map_add, Finsupp.degree_mapDomain, Finsupp.degree_mapDomain, h]
      omega
    rw [hdeg]
  · -- if `|s| ≠ |t|`, then no `κ(zₙ)` contains the monomial `x^s y^t`
    have hzero (n : ℕ) : MvPowerSeries.coeff (s.sumElim t) (twoAlphabetMap R
        (TensorProduct.map (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
          (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (z n))) = 0 := by
      by_contra hne
      obtain ⟨hs, ht⟩ := degree_eq_of_coeff_sumElim_twoAlphabetMap_ne_zero (z n) hne
      exact h (ht.trans hs.symm)
    rw [hzero, hzero]

/-- Let `P` be a condition on natural numbers that `0` satisfies. Suppose that in all finite
alphabets `x₀, …, x_(d-1)` and `y₀, …, y_(e-1)` the coefficient of `x^a y^b` in the image of `zₙ`,
for `n = |a|`, is the number of `d × e` matrices with row sums `a`, column sums `b` and all entries
satisfying `P`. Then the coefficient of `x^a y^b` in `∑ₙ κ(zₙ)` is the number of finitely supported
matrices over `ℕ × ℕ` with these row and column sums and all entries satisfying `P`. -/
private theorem coeff_diagonalSeries_eq_natCard
    {z : ∀ n, stableSymmetricSubmodule R n ⊗[R] stableSymmetricSubmodule R n} (P : ℕ → Prop)
    (hP : P 0)
    (h : ∀ {d e : ℕ} (a : Fin d →₀ ℕ) (b : Fin e →₀ ℕ), (splitSpecialization R d e
      (TensorProduct.map (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) a.degree)
        (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) a.degree)
        (z a.degree))).coeff (a.sumElim b) =
      (Nat.card {A : Matrix (Fin d) (Fin e) ℕ // A.HasMarginals a b ∧ ∀ i j, P (A i j)} : R))
    (v : ℕ ⊕ ℕ →₀ ℕ) :
    MvPowerSeries.coeff v (diagonalSeries z) =
      (Nat.card {A : ℕ × ℕ →₀ ℕ //
        (A.mapDomain Prod.fst = (Finsupp.sumFinsuppEquivProdFinsupp v).1 ∧
          A.mapDomain Prod.snd = (Finsupp.sumFinsuppEquivProdFinsupp v).2) ∧
            ∀ p, P (A p)} : R) := by
  -- the exponents `s` and `t` of `v` involve finitely many variables
  obtain ⟨⟨s, t⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective v
  obtain ⟨d, a, rfl⟩ := Finsupp.exists_embDomain_finValEmbedding_eq s
  obtain ⟨e, b, rfl⟩ := Finsupp.exists_embDomain_finValEmbedding_eq t
  -- restricting to these variables does not change the number of matrices
  have hsupp {m : ℕ} (c : Fin m →₀ ℕ) :
      ↑(c.embDomain Fin.valEmbedding).support ⊆ Set.range (Fin.valEmbedding (n := m)) :=
    (Finsupp.mem_range_embDomain_iff _ _).mp (Set.mem_range_self c)
  have hcomp {m : ℕ} (c : Fin m →₀ ℕ) : ⇑(c.embDomain Fin.valEmbedding) ∘ Fin.valEmbedding = c :=
    funext (Finsupp.embDomain_apply_self _ c)
  rw [Equiv.apply_symm_apply, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply,
    Finsupp.natCard_margins_and_forall _ _ _ _ (hsupp a) (hsupp b) P hP, hcomp, hcomp, ← h]
  -- nor does it change the coefficient
  have hab : (a.embDomain Fin.valEmbedding).sumElim (b.embDomain Fin.valEmbedding) =
      (a.sumElim b).embDomain (Fin.valEmbedding.sumMap Fin.valEmbedding) := by
    simp [Finsupp.embDomain_eq_mapDomain]
  have hdeg : (a.embDomain Fin.valEmbedding).degree = a.degree := by
    rw [Finsupp.embDomain_eq_mapDomain, Finsupp.degree_mapDomain]
  rw [coeff_sumElim_diagonalSeries, hdeg, hab, ← MvPowerSeries.coeff_killCompl,
    killCompl_twoAlphabetMap, coeff_coe]

/-- If each `zₙ` is a finite sum of tensors `w n i`, then `∑ₙ κ(zₙ)` is the sum of all the
`κ(w n i)`. -/
private theorem hasSum_diagonalSeries [TopologicalSpace R] {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {z : ∀ n, stableSymmetricSubmodule R n ⊗[R] stableSymmetricSubmodule R n}
    {w : ∀ n, ι n → stableSymmetricSubmodule R n ⊗[R] stableSymmetricSubmodule R n}
    (h : ∀ n, ∑ i, w n i = z n) :
    HasSum (fun p : Σ n, ι n => twoAlphabetMap R
      (TensorProduct.map (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) p.1)
        (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) p.1) (w p.1 p.2)))
      (diagonalSeries z) := by
  refine MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff.mpr fun v => ?_
  -- only the terms of degree `|v| / 2` contribute to the coefficient at `v`
  refine ((sigma_mk_injective (i := v.degree / 2)).hasSum_iff ?_).mp ?_
  · rintro ⟨n, i⟩ hp
    refine MvPowerSeries.IsHomogeneous.coeff_eq_zero (isHomogeneous_twoAlphabetMap (w n i))
      fun hv => hp ?_
    obtain rfl : v.degree / 2 = n := by omega
    exact Set.mem_range_self i
  · rw [coeff_diagonalSeries, ← h, map_sum, map_sum, map_sum]
    exact hasSum_fintype _

private theorem hasSum_twoAlphabetMap_diagonalSeries [TopologicalSpace R]
    (z : ∀ n, stableSymmetricSubmodule R n ⊗[R] stableSymmetricSubmodule R n) :
    HasSum (fun n => twoAlphabetMap R
      (TensorProduct.map (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
        (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (z n)))
      (diagonalSeries z) := by
  rw [← (Equiv.sigmaPUnit ℕ).hasSum_iff]
  exact hasSum_diagonalSeries (ι := fun _ => PUnit.{1}) (w := fun n _ => z n) (by simp)

/-- The homogeneous components of `∑ₙ κ(zₙ)` are the `κ(zₙ)`, in the even degrees `2 n`. -/
private theorem homogeneousComponent_diagonalSeries
    (z : ∀ n, stableSymmetricSubmodule R n ⊗[R] stableSymmetricSubmodule R n) (m : ℕ) :
    MvPowerSeries.homogeneousComponent m (diagonalSeries z) =
      if 2 ∣ m then twoAlphabetMap R
        (TensorProduct.map (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) (m / 2))
          (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) (m / 2)) (z (m / 2)))
      else 0 := by
  ext v
  rw [MvPowerSeries.coeff_homogeneousComponent, coeff_diagonalSeries]
  have hhom (hv : v.degree ≠ m / 2 + m / 2) :=
    MvPowerSeries.IsHomogeneous.coeff_eq_zero (isHomogeneous_twoAlphabetMap (z (m / 2))) hv
  split_ifs with hv hm hm
  · rw [hv]
  · rw [hv, map_zero]
    exact hhom (by omega)
  · exact (hhom (by omega)).symm
  · rw [map_zero]

/-- Let `P n` be the image of `zₙ` in the finite alphabets `x₀, …, x_(d-1)` and `y₀, …, y_(e-1)`.
Replacing each variable by its product with `t` turns the restriction of `∑ₙ κ(zₙ)` to these
alphabets into `∑ₙ P n t²ⁿ`. -/
private theorem homogeneousComponentSeries_killCompl_diagonalSeries {d e : ℕ}
    {z : ∀ n, stableSymmetricSubmodule R n ⊗[R] stableSymmetricSubmodule R n}
    {P : ℕ → MvPolynomial (Fin d ⊕ Fin e) R}
    (h : ∀ n, splitSpecialization R d e
      (TensorProduct.map (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
        (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (z n)) = P n) :
    MvPowerSeries.homogeneousComponentSeries (Fin d ⊕ Fin e) R
        (MvPowerSeries.killCompl (Fin.valEmbedding.sumMap Fin.valEmbedding) (diagonalSeries z)) =
      PowerSeries.expand 2 two_ne_zero
        (PowerSeries.map coeToMvPowerSeries.ringHom (PowerSeries.mk P)) := by
  ext1 m
  rw [MvPowerSeries.coeff_homogeneousComponentSeries,
    ← MvPowerSeries.killCompl_homogeneousComponent, homogeneousComponent_diagonalSeries,
    PowerSeries.coeff_expand]
  split_ifs
  · rw [killCompl_twoAlphabetMap, h, PowerSeries.coeff_map, PowerSeries.coeff_mk,
      coeToMvPowerSeries.ringHom_apply]
  · rw [map_zero]

/-- Replacing each variable by its product with `t` turns `x_i y_j` into `x_i y_j t²`. -/
private theorem homogeneousComponentSeries_coe_X_inl_mul_X_inr {d e : ℕ} (i : Fin d) (j : Fin e) :
    MvPowerSeries.homogeneousComponentSeries (Fin d ⊕ Fin e) R
        (coeToMvPowerSeries.ringHom (X (Sum.inl i) * X (Sum.inr j))) =
      PowerSeries.expand 2 two_ne_zero (PowerSeries.map coeToMvPowerSeries.ringHom
        (PowerSeries.C (X (Sum.inl i) * X (Sum.inr j)) * PowerSeries.X)) := by
  simp only [map_mul, MvPowerSeries.homogeneousComponentSeries_X, PowerSeries.map_C,
    PowerSeries.map_X, coeToMvPowerSeries.ringHom_apply, coe_X, PowerSeries.expand_C,
    PowerSeries.expand_X]
  ring

end DiagonalSeries

/-! ### The Cauchy kernels -/

variable (R : Type*) [CommRing R]

/-- **The Cauchy kernel** `K = ∑ₙ κ(Cₙ) = ∏_(i,j) (1 - x_i y_j)⁻¹` in `R⟦x, y⟧`, for
`Cₙ = ∑_(λ ⊢ n) s_λ ⊗ s_λ` the Cauchy element `TauCeti.stableCauchy R n`. The sum is
`TauCeti.SymmetricFunction.hasSum_twoAlphabetMap_stableCauchy` and the product formula is
`TauCeti.SymmetricFunction.killCompl_cauchyKernel_mul_prod`. -/
noncomputable def cauchyKernel : MvPowerSeries (ℕ ⊕ ℕ) R :=
  diagonalSeries (stableCauchy R)

/-- **The dual Cauchy kernel** `K′ = ∑ₙ κ(C′ₙ) = ∏_(i,j) (1 + x_i y_j)` in `R⟦x, y⟧`, for
`C′ₙ = ∑_(λ ⊢ n) s_λ ⊗ s_(λᵗ)` the dual Cauchy element `TauCeti.stableDualCauchy R n`. The sum is
`TauCeti.SymmetricFunction.hasSum_twoAlphabetMap_stableDualCauchy` and the product formula is
`TauCeti.SymmetricFunction.killCompl_dualCauchyKernel`. -/
noncomputable def dualCauchyKernel : MvPowerSeries (ℕ ⊕ ℕ) R :=
  diagonalSeries (stableDualCauchy R)

/-- **The coefficients of the Cauchy kernel**: the coefficient of `x^s y^t` in `K` is its
coefficient in `κ(Cₙ)` for `n = |s|`. It is `0` when `|s| ≠ |t|`
(`TauCeti.SymmetricFunction.degree_eq_of_coeff_sumElim_twoAlphabetMap_ne_zero`). -/
theorem coeff_sumElim_cauchyKernel (s t : ℕ →₀ ℕ) :
    MvPowerSeries.coeff (s.sumElim t) (cauchyKernel R) =
      MvPowerSeries.coeff (s.sumElim t) (twoAlphabetMap R
        (TensorProduct.map (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) s.degree)
          (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) s.degree)
          (stableCauchy R s.degree))) := by
  rw [cauchyKernel, coeff_sumElim_diagonalSeries]

/-- **The coefficients of the dual Cauchy kernel**: the coefficient of `x^s y^t` in `K′` is its
coefficient in `κ(C′ₙ)` for `n = |s|`. It is `0` when `|s| ≠ |t|`
(`TauCeti.SymmetricFunction.degree_eq_of_coeff_sumElim_twoAlphabetMap_ne_zero`). -/
theorem coeff_sumElim_dualCauchyKernel (s t : ℕ →₀ ℕ) :
    MvPowerSeries.coeff (s.sumElim t) (dualCauchyKernel R) =
      MvPowerSeries.coeff (s.sumElim t) (twoAlphabetMap R
        (TensorProduct.map (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) s.degree)
          (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) s.degree)
          (stableDualCauchy R s.degree))) := by
  rw [dualCauchyKernel, coeff_sumElim_diagonalSeries]

/-- **The coefficients of the Cauchy kernel count matrices**: let `a` and `b` be the exponents of
the variables `x` and `y` in `v`. The coefficient of `x^a y^b` in `K` is the number, cast to `R`, of
finitely supported matrices of natural numbers with row sums `a` and column sums `b`. -/
theorem coeff_cauchyKernel (v : ℕ ⊕ ℕ →₀ ℕ) :
    MvPowerSeries.coeff v (cauchyKernel R) =
      (Nat.card {A : ℕ × ℕ →₀ ℕ //
        A.mapDomain Prod.fst = (Finsupp.sumFinsuppEquivProdFinsupp v).1 ∧
          A.mapDomain Prod.snd = (Finsupp.sumFinsuppEquivProdFinsupp v).2} : R) := by
  rw [cauchyKernel, coeff_diagonalSeries_eq_natCard (fun _ => True) trivial]
  · simp only [implies_true, and_true]
  · intro d e a b
    simp only [implies_true, and_true]
    rw [splitSpecialization_map_lof_stableCauchy, coeff_sumElim_aeval_hsymm_prod, ite_eq_left rfl]

/-- **The coefficients of the dual Cauchy kernel count `0`-`1` matrices**: let `a` and `b` be the
exponents of the variables `x` and `y` in `v`. The coefficient of `x^a y^b` in `K′` is the number,
cast to `R`, of finitely supported matrices with entries `0` and `1`, row sums `a` and column
sums `b`. -/
theorem coeff_dualCauchyKernel (v : ℕ ⊕ ℕ →₀ ℕ) :
    MvPowerSeries.coeff v (dualCauchyKernel R) =
      (Nat.card {A : ℕ × ℕ →₀ ℕ //
        (A.mapDomain Prod.fst = (Finsupp.sumFinsuppEquivProdFinsupp v).1 ∧
          A.mapDomain Prod.snd = (Finsupp.sumFinsuppEquivProdFinsupp v).2) ∧
            ∀ p, A p ≤ 1} : R) := by
  rw [dualCauchyKernel, coeff_diagonalSeries_eq_natCard (· ≤ 1) zero_le_one]
  intro d e a b
  rw [splitSpecialization_map_lof_stableDualCauchy, coeff_sumElim_aeval_esymm_prod, ite_eq_left rfl]

/-! ### The product formulas -/

/-- **The Cauchy kernel is `∏_(i,j) (1 - x_i y_j)⁻¹`**: setting to zero all variables but
`x₀, …, x_(d-1)` and `y₀, …, y_(e-1)` turns `K` into the inverse of `∏_(i<d, j<e) (1 - x_i y_j)`. -/
theorem killCompl_cauchyKernel_mul_prod (d e : ℕ) :
    MvPowerSeries.killCompl (Fin.valEmbedding.sumMap Fin.valEmbedding) (cauchyKernel R) *
      ((∏ i : Fin d, ∏ j : Fin e, (1 - X (Sum.inl i) * X (Sum.inr j)) :
        MvPolynomial (Fin d ⊕ Fin e) R) : MvPowerSeries (Fin d ⊕ Fin e) R) = 1 := by
  -- With the degree recorded by `t`, this is `∑ₙ hₙ(x_i y_j) t²ⁿ · ∏ (1 - x_i y_j t²) = 1`.
  refine MvPowerSeries.homogeneousComponentSeries_injective ?_
  rw [map_mul, cauchyKernel, homogeneousComponentSeries_killCompl_diagonalSeries fun n =>
    splitSpecialization_map_lof_stableCauchy d e]
  have h := congrArg (fun F => PowerSeries.expand 2 two_ne_zero
    (PowerSeries.map coeToMvPowerSeries.ringHom F))
    (mk_aeval_hsymm_mul_prod_one_sub_C_mul_X (R := R) fun p : Fin d × Fin e =>
      (X (Sum.inl p.1) * X (Sum.inr p.2) : MvPolynomial (Fin d ⊕ Fin e) R))
  rw [map_mul, map_mul] at h
  simpa only [map_one, map_prod, map_sub, Fintype.prod_prod_type,
    ← coeToMvPowerSeries.ringHom_apply, homogeneousComponentSeries_coe_X_inl_mul_X_inr] using h

/-- **The dual Cauchy kernel is `∏_(i,j) (1 + x_i y_j)`**: setting to zero all variables but
`x₀, …, x_(d-1)` and `y₀, …, y_(e-1)` turns `K′` into `∏_(i<d, j<e) (1 + x_i y_j)`. -/
@[simp]
theorem killCompl_dualCauchyKernel (d e : ℕ) :
    MvPowerSeries.killCompl (Fin.valEmbedding.sumMap Fin.valEmbedding) (dualCauchyKernel R) =
      ((∏ i : Fin d, ∏ j : Fin e, (1 + X (Sum.inl i) * X (Sum.inr j)) :
        MvPolynomial (Fin d ⊕ Fin e) R) : MvPowerSeries (Fin d ⊕ Fin e) R) := by
  -- With the degree recorded by `t`, this is `∑ₙ eₙ(x_i y_j) t²ⁿ = ∏ (1 + x_i y_j t²)`.
  refine MvPowerSeries.homogeneousComponentSeries_injective ?_
  rw [dualCauchyKernel, homogeneousComponentSeries_killCompl_diagonalSeries fun n =>
    splitSpecialization_map_lof_stableDualCauchy d e]
  simp only [aeval_esymm_eq_multiset_esymm]
  rw [mk_multiset_esymm_eq_prod_one_add_X]
  simp only [map_one, map_prod, map_add, Fintype.prod_prod_type,
    ← coeToMvPowerSeries.ringHom_apply, homogeneousComponentSeries_coe_X_inl_mul_X_inr]

variable {R}

/-- **The product formula characterizes the Cauchy kernel**: `K` is the only power series in `x` and
`y` that, for every `d`, becomes the inverse of `∏_(i,j<d) (1 - x_i y_j)` once all but the first `d`
variables of each alphabet are set to zero. -/
theorem eq_cauchyKernel_iff {F : MvPowerSeries (ℕ ⊕ ℕ) R} :
    F = cauchyKernel R ↔ ∀ d : ℕ,
      MvPowerSeries.killCompl (Fin.valEmbedding.sumMap Fin.valEmbedding) F *
        ((∏ i : Fin d, ∏ j : Fin d, (1 - X (Sum.inl i) * X (Sum.inr j)) :
          MvPolynomial (Fin d ⊕ Fin d) R) : MvPowerSeries (Fin d ⊕ Fin d) R) = 1 := by
  refine ⟨fun h => h ▸ fun d => killCompl_cauchyKernel_mul_prod R d d, fun h =>
    MvPowerSeries.ext_killCompl_sumMap_finValEmbedding fun d => ?_⟩
  exact inv_unique ((mul_comm _ _).trans (h d))
    ((mul_comm _ _).trans (killCompl_cauchyKernel_mul_prod R d d))

/-- **The product formula characterizes the dual Cauchy kernel**: `K′` is the only power series in
`x` and `y` that, for every `d`, becomes `∏_(i,j<d) (1 + x_i y_j)` once all but the first `d`
variables of each alphabet are set to zero. -/
theorem eq_dualCauchyKernel_iff {F : MvPowerSeries (ℕ ⊕ ℕ) R} :
    F = dualCauchyKernel R ↔ ∀ d : ℕ,
      MvPowerSeries.killCompl (Fin.valEmbedding.sumMap Fin.valEmbedding) F =
        ((∏ i : Fin d, ∏ j : Fin d, (1 + X (Sum.inl i) * X (Sum.inr j)) :
          MvPolynomial (Fin d ⊕ Fin d) R) : MvPowerSeries (Fin d ⊕ Fin d) R) :=
  ⟨fun h => h ▸ fun d => killCompl_dualCauchyKernel R d d, fun h =>
    MvPowerSeries.ext_killCompl_sumMap_finValEmbedding fun d =>
      (h d).trans (killCompl_dualCauchyKernel R d d).symm⟩

/-- **The Cauchy kernel is compatible with the change of coefficients.** -/
@[simp]
theorem map_cauchyKernel {S : Type*} [CommRing S] (f : R →+* S) :
    MvPowerSeries.map f (cauchyKernel R) = cauchyKernel S := by
  refine eq_cauchyKernel_iff.mpr fun d => ?_
  have h := congrArg (MvPowerSeries.map f) (killCompl_cauchyKernel_mul_prod R d d)
  rw [map_mul, ← MvPowerSeries.killCompl_map, ← MvPolynomial.coe_map] at h
  simpa only [map_prod, map_sub, map_one, map_mul, map_X] using h

/-- **The dual Cauchy kernel is compatible with the change of coefficients.** -/
@[simp]
theorem map_dualCauchyKernel {S : Type*} [CommRing S] (f : R →+* S) :
    MvPowerSeries.map f (dualCauchyKernel R) = dualCauchyKernel S := by
  refine eq_dualCauchyKernel_iff.mpr fun d => ?_
  rw [MvPowerSeries.killCompl_map, killCompl_dualCauchyKernel, ← MvPolynomial.coe_map]
  simp only [map_prod, map_add, map_one, map_mul, map_X]

/-! ### Expansions -/

section HasSum

variable [TopologicalSpace R]

variable (R) in
/-- **The Cauchy kernel is `∑ₙ κ(Cₙ)`.** -/
theorem hasSum_twoAlphabetMap_stableCauchy :
    HasSum (fun n => twoAlphabetMap R
      (TensorProduct.map (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
        (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (stableCauchy R n)))
      (cauchyKernel R) := by
  rw [cauchyKernel]
  exact hasSum_twoAlphabetMap_diagonalSeries _

variable (R) in
/-- **The dual Cauchy kernel is `∑ₙ κ(C′ₙ)`.** -/
theorem hasSum_twoAlphabetMap_stableDualCauchy :
    HasSum (fun n => twoAlphabetMap R
      (TensorProduct.map (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
        (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (stableDualCauchy R n)))
      (dualCauchyKernel R) := by
  rw [dualCauchyKernel]
  exact hasSum_twoAlphabetMap_diagonalSeries _

/-- **Expansions of the Cauchy kernel**: if `Cₙ = ∑ᵢ uᵢ ⊗ vᵢ` for finite families `u n` and `v n` of
symmetric functions of each degree `n`, then `K` is the sum of all the products `u(x) v(y)`. By the
dual-basis criterion `TauCeti.sum_tmul_eq_stableCauchy_iff`, this applies to dual bases of `Λ_R` for
the Hall inner product. -/
theorem hasSum_cauchyKernel_of_sum_tmul_eq {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {u v : ∀ n, ι n → stableSymmetricSubmodule R n}
    (h : ∀ n, ∑ i, u n i ⊗ₜ[R] v n i = stableCauchy R n) :
    HasSum (fun p : Σ n, ι n =>
      MvPowerSeries.rename Function.Embedding.inl
          (toMvPowerSeries R (DirectSum.of _ p.1 (u p.1 p.2))) *
        MvPowerSeries.rename Function.Embedding.inr
          (toMvPowerSeries R (DirectSum.of _ p.1 (v p.1 p.2))))
      (cauchyKernel R) := by
  rw [cauchyKernel]
  simpa only [TensorProduct.map_tmul, twoAlphabetMap_tmul, DirectSum.lof_eq_of] using
    hasSum_diagonalSeries h

/-- **Expansions of the dual Cauchy kernel**: if `C′ₙ = ∑ᵢ uᵢ ⊗ vᵢ` for finite families `u n` and
`v n` of symmetric functions of each degree `n`, then `K′` is the sum of all the products
`u(x) v(y)`. -/
theorem hasSum_dualCauchyKernel_of_sum_tmul_eq {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {u v : ∀ n, ι n → stableSymmetricSubmodule R n}
    (h : ∀ n, ∑ i, u n i ⊗ₜ[R] v n i = stableDualCauchy R n) :
    HasSum (fun p : Σ n, ι n =>
      MvPowerSeries.rename Function.Embedding.inl
          (toMvPowerSeries R (DirectSum.of _ p.1 (u p.1 p.2))) *
        MvPowerSeries.rename Function.Embedding.inr
          (toMvPowerSeries R (DirectSum.of _ p.1 (v p.1 p.2))))
      (dualCauchyKernel R) := by
  rw [dualCauchyKernel]
  simpa only [TensorProduct.map_tmul, twoAlphabetMap_tmul, DirectSum.lof_eq_of] using
    hasSum_diagonalSeries h

variable (R)

/-- **The Cauchy identity** `K = ∑_λ s_λ(x) s_λ(y)`, the sum over all partitions `λ`. -/
theorem hasSum_stableSchur_mul_stableSchur_cauchyKernel :
    HasSum (fun μ : Σ n : ℕ, n.Partition =>
      MvPowerSeries.rename Function.Embedding.inl
          (toMvPowerSeries R (DirectSum.of _ μ.1 (stableSchur R μ.2))) *
        MvPowerSeries.rename Function.Embedding.inr
          (toMvPowerSeries R (DirectSum.of _ μ.1 (stableSchur R μ.2))))
      (cauchyKernel R) :=
  hasSum_cauchyKernel_of_sum_tmul_eq fun _ => stableCauchy_def.symm

/-- **The `h`-`m` expansion of the Cauchy kernel**, `K = ∑_λ h_λ(x) m_λ(y)`. -/
theorem hasSum_stableHsymmPart_mul_stableMsymm_cauchyKernel :
    HasSum (fun μ : Σ n : ℕ, n.Partition =>
      MvPowerSeries.rename Function.Embedding.inl
          (toMvPowerSeries R (DirectSum.of _ μ.1 (stableHsymmPart R μ.2))) *
        MvPowerSeries.rename Function.Embedding.inr
          (toMvPowerSeries R (DirectSum.of _ μ.1 (stableMsymm R μ.2))))
      (cauchyKernel R) :=
  hasSum_cauchyKernel_of_sum_tmul_eq fun _ =>
    stableCauchy_eq_sum_stableHsymmPart_tmul_stableMsymm.symm

/-- **The `m`-`h` expansion of the Cauchy kernel**, `K = ∑_λ m_λ(x) h_λ(y)`. -/
theorem hasSum_stableMsymm_mul_stableHsymmPart_cauchyKernel :
    HasSum (fun μ : Σ n : ℕ, n.Partition =>
      MvPowerSeries.rename Function.Embedding.inl
          (toMvPowerSeries R (DirectSum.of _ μ.1 (stableMsymm R μ.2))) *
        MvPowerSeries.rename Function.Embedding.inr
          (toMvPowerSeries R (DirectSum.of _ μ.1 (stableHsymmPart R μ.2))))
      (cauchyKernel R) :=
  hasSum_cauchyKernel_of_sum_tmul_eq fun _ =>
    stableCauchy_eq_sum_stableMsymm_tmul_stableHsymmPart.symm

/-- **The dual Cauchy identity** `K′ = ∑_λ s_λ(x) s_(λᵗ)(y)`, the sum over all partitions `λ`. -/
theorem hasSum_stableSchur_mul_stableSchur_conjugate_dualCauchyKernel :
    HasSum (fun μ : Σ n : ℕ, n.Partition =>
      MvPowerSeries.rename Function.Embedding.inl
          (toMvPowerSeries R (DirectSum.of _ μ.1 (stableSchur R μ.2))) *
        MvPowerSeries.rename Function.Embedding.inr
          (toMvPowerSeries R (DirectSum.of _ μ.1 (stableSchur R μ.2.conjugate))))
      (dualCauchyKernel R) :=
  hasSum_dualCauchyKernel_of_sum_tmul_eq (u := fun _ μ => stableSchur R μ)
    (v := fun _ μ => stableSchur R μ.conjugate) fun _ => stableDualCauchy_def.symm

/-- **The `e`-`m` expansion of the dual Cauchy kernel**, `K′ = ∑_λ e_λ(x) m_λ(y)`. -/
theorem hasSum_stableEsymmPart_mul_stableMsymm_dualCauchyKernel :
    HasSum (fun μ : Σ n : ℕ, n.Partition =>
      MvPowerSeries.rename Function.Embedding.inl
          (toMvPowerSeries R (DirectSum.of _ μ.1 (stableEsymmPart R μ.2))) *
        MvPowerSeries.rename Function.Embedding.inr
          (toMvPowerSeries R (DirectSum.of _ μ.1 (stableMsymm R μ.2))))
      (dualCauchyKernel R) :=
  hasSum_dualCauchyKernel_of_sum_tmul_eq fun _ =>
    stableDualCauchy_eq_sum_stableEsymmPart_tmul_stableMsymm.symm

/-- **The `m`-`e` expansion of the dual Cauchy kernel**, `K′ = ∑_λ m_λ(x) e_λ(y)`. -/
theorem hasSum_stableMsymm_mul_stableEsymmPart_dualCauchyKernel :
    HasSum (fun μ : Σ n : ℕ, n.Partition =>
      MvPowerSeries.rename Function.Embedding.inl
          (toMvPowerSeries R (DirectSum.of _ μ.1 (stableMsymm R μ.2))) *
        MvPowerSeries.rename Function.Embedding.inr
          (toMvPowerSeries R (DirectSum.of _ μ.1 (stableEsymmPart R μ.2))))
      (dualCauchyKernel R) :=
  hasSum_dualCauchyKernel_of_sum_tmul_eq fun _ =>
    stableDualCauchy_eq_sum_stableMsymm_tmul_stableEsymmPart.symm

end HasSum

end SymmetricFunction

end TauCeti
