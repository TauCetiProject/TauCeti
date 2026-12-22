/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Partition.Multiplicity
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Monomial
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary.Monomial
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.HallInner
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.JacobiTrudi
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Monomial
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.PowerSum
import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Basis

/-!
# The multiplicative bases and the forgotten basis of the symmetric functions

For a partition `μ` the products `e_μ = ∏ᵢ e_{μᵢ}`, `h_μ = ∏ᵢ h_{μᵢ}` and `p_μ = ∏ᵢ p_{μᵢ}` of the
elementary, complete homogeneous and power-sum symmetric functions over the parts of `μ` are
symmetric functions of degree `|μ|`. This file defines `e_μ` and `h_μ` (`p_μ` is
`TauCeti.stablePsumPart`) and proves that each family, over all partitions of all degrees, is a
basis of the ring `Λ_R` of symmetric functions: the `e_μ` and the `h_μ` over every commutative
ring, the `p_μ` over a `ℚ`-algebra.

The proofs read the free generation of `Λ_R` by the `e_r`, by the `h_r` and, over a `ℚ`-algebra, by
the `p_r` (`TauCeti.SymmetricFunction.esymmAlgEquiv`, `TauCeti.SymmetricFunction.hsymmAlgEquiv`,
`TauCeti.SymmetricFunction.psumAlgEquiv`) through the monomial basis of the polynomial ring
`R[X₀, X₁, …]`. The variable `X_r` stands for a generator of degree `r + 1`, so the monomial
`∏ X_r ^ (s r)` is sent to the product over the partition with `s r` parts equal to `r + 1`, the
correspondence `TauCeti.sigmaPartitionEquivFinsupp`.

In the monomial basis, `e_μ = ∑_ν M_{μν} m_ν` and `h_μ = ∑_ν N_{μν} m_ν`, where `M_{μν}`
(`Nat.Partition.zeroOneMatrixCount`) and `N_{μν}` (`Nat.Partition.natMatrixCount`) count the
`0`-`1` matrices and the matrices of natural numbers with row sums the parts of `μ` and column sums
the parts of `ν`; both hold in every finite alphabet
(`TauCeti.esymmPart_eq_sum_zeroOneMatrixCount_smul_msymm`,
`TauCeti.hsymmPart_eq_sum_natMatrixCount_smul_msymm`).

The involution `ω` sends the bases to each other or to themselves: `ω(e_μ) = h_μ` and
`ω(p_μ) = ε_μ p_μ` with the sign `ε_μ = (-1)^(|μ| - ℓ(μ))`
(`TauCeti.SymmetricFunction.omega_of_stablePsumPart`, `TauCeti.stableOmega_stablePsumPart`). The
image of the monomial basis is the **forgotten basis** `f_μ = ω(m_μ)`. Finally `ω` permutes the
Schur basis, which is orthonormal for the Hall inner product, so `ω` is an isometry of the Hall
inner product.

The `h_μ` and the `e_μ` expand in the Schur functions with Kostka numbers as coefficients:
`h_μ = ∑_λ K_{λμ} s_λ`, read off in every finite alphabet from
`TauCeti.hsymmPart_eq_sum_kostkaNumber_smul_schurPoly`, and `e_μ = ∑_λ K_{λᵗμ} s_λ`, its image
under `ω`. Both hold over every commutative semiring; over a commutative ring they say that the
Schur coordinates of `h_μ` and `e_μ` are these Kostka numbers.

For partitions of the same `n`, the `h_μ` and the monomial symmetric functions `m_ν` are dual for
the Hall inner product, `⟨h_μ, m_ν⟩ = δ_(μν)`: projection to `n` variables is an isometry, and
there this is `TauCeti.hallInner_hsymmPart_msymm`. Applying the isometry `ω` gives
`⟨e_μ, f_ν⟩ = δ_(μν)`.

More generally, pairing with `h_μ` reads off the coordinate at `m_μ`, and for any exponent vector
`a` on an alphabet `Fin d`, pairing with `∏ᵢ h_(aᵢ)` reads off the coefficient of `x^a` in the
specialization to `Fin d`. In particular `⟨∏ᵢ h_(aᵢ), ∏ⱼ h_(bⱼ)⟩` is the number, cast to the
coefficient ring `R`, of matrices of natural numbers with row sums `a` and column sums `b`.

The `ℚ`-algebra hypothesis for the `p_μ` is needed: over `ℤ`, `p₁² - p₂ = 2 e₂`, while `e₂` is not
an integral combination of the `p_μ`.

## Main definitions

* `TauCeti.stableEsymmPart R μ`, `TauCeti.stableHsymmPart R μ`: the symmetric functions `e_μ` and
  `h_μ` of degree `n` of a partition `μ` of `n`.
* `TauCeti.stableForgotten R μ`: the forgotten symmetric function `f_μ = ω(m_μ)`.
* `TauCeti.SymmetricFunction.esymmPartBasis R`, `TauCeti.SymmetricFunction.hsymmPartBasis R`: the
  bases `(e_μ)` and `(h_μ)` of `Λ_R`, indexed by `Σ n : ℕ, n.Partition`.
* `TauCeti.stablePsumPartBasis R n`, `TauCeti.SymmetricFunction.psumPartBasis R`: over a
  `ℚ`-algebra, the bases `(p_μ)` of the symmetric functions of degree `n` and of `Λ_R`.
* `TauCeti.stableForgottenBasis R n`, `TauCeti.SymmetricFunction.forgottenBasis R`: the forgotten
  bases of the symmetric functions of degree `n` and of `Λ_R`.

## Main results

* `TauCeti.SymmetricFunction.of_stableEsymmPart`, `TauCeti.SymmetricFunction.of_stableHsymmPart`:
  `e_μ = ∏ᵢ e_{μᵢ}` and `h_μ = ∏ᵢ h_{μᵢ}` in `Λ_R`.
* `TauCeti.stableEsymmPart_eq_sum_zeroOneMatrixCount_smul_stableMsymm`,
  `TauCeti.stableMsymmBasis_repr_stableEsymmPart`: **`e_μ = ∑_ν M_{μν} m_ν`**, so the monomial
  coordinates of `e_μ` are the numbers of `0`-`1` matrices with margins `μ` and `ν`.
* `TauCeti.stableHsymmPart_eq_sum_natMatrixCount_smul_stableMsymm`,
  `TauCeti.stableMsymmBasis_repr_stableHsymmPart`: **`h_μ = ∑_ν N_{μν} m_ν`**, so the monomial
  coordinates of `h_μ` are the numbers of matrices of natural numbers with margins `μ` and `ν`.
* `TauCeti.stableHsymm_eq_sum_stableMsymm`: `h_n = ∑_ν m_ν`.
* `TauCeti.aeval_monomial_sigmaPartitionEquivFinsupp`: sending `X_r` to `g (r + 1)` evaluates the
  monomial of the multiplicity vector of `μ` to the product of `g` over the parts of `μ`.
* `TauCeti.SymmetricFunction.esymmAlgHom_monomial_sigmaPartitionEquivFinsupp`,
  `TauCeti.SymmetricFunction.hsymmAlgHom_monomial_sigmaPartitionEquivFinsupp`,
  `TauCeti.SymmetricFunction.psumAlgHom_monomial_sigmaPartitionEquivFinsupp`: the free generations
  send the monomial of the multiplicity vector of `μ` to `e_μ`, `h_μ` and `p_μ`.
* `TauCeti.SymmetricFunction.esymmPartBasis_apply`,
  `TauCeti.SymmetricFunction.hsymmPartBasis_apply`, `TauCeti.SymmetricFunction.psumPartBasis_apply`:
  the vectors of the multiplicative bases; `TauCeti.SymmetricFunction.hsymmPartBasis_eq_prod`:
  `h_μ = ∏ᵢ h_(aᵢ)` for the exponent vector `a` of the row lengths of `μ`.
* `TauCeti.SymmetricFunction.omega_of_stableEsymmPart`,
  `TauCeti.SymmetricFunction.omega_of_stableHsymmPart`, `TauCeti.stableOmega_stableEsymmPart`,
  `TauCeti.stableOmega_stableHsymmPart`: `ω(e_μ) = h_μ` and `ω(h_μ) = e_μ`, in `Λ_R` and in degree
  `n`; `TauCeti.SymmetricFunction.esymmPartBasis_map_omega`: `ω` carries the basis `(e_μ)` to the
  basis `(h_μ)`.
* `TauCeti.SymmetricFunction.hallInner_omega_omega`, `TauCeti.stableHallInner_stableOmega`: `ω` is
  an isometry of the Hall inner product.
* `TauCeti.SymmetricFunction.hallInner_omega_left`: `⟨ω f, g⟩ = ⟨f, ω g⟩`.
* `TauCeti.SymmetricFunction.hallInner_map`: changing the coefficients commutes with the Hall inner
  product.
* `TauCeti.stableHsymmPart_eq_sum_kostkaNumber_smul_stableSchur`,
  `TauCeti.stableEsymmPart_eq_sum_kostkaNumber_conjugate_smul_stableSchur`: `h_μ = ∑_λ K_{λμ} s_λ`
  and `e_μ = ∑_λ K_{λᵗμ} s_λ`; `TauCeti.stableSchurBasis_repr_stableHsymmPart`,
  `TauCeti.stableSchurBasis_repr_stableEsymmPart`: the same as Schur coordinates.
* `TauCeti.stableSymmetricMap_stableEsymmPart`, `TauCeti.stableSymmetricMap_stableHsymmPart`:
  changing the coefficients fixes `e_μ` and `h_μ`.
* `TauCeti.stableHallInner_stableHsymmPart_stableMsymm`,
  `TauCeti.stableHallInner_stableEsymmPart_stableForgotten`: `⟨h_μ, m_ν⟩ = δ_(μν)` and
  `⟨e_μ, f_ν⟩ = δ_(μν)`.
* `TauCeti.stableHallInner_stableHsymmPart_left`: `⟨h_μ, f⟩` is the coordinate of `f` at the
  monomial symmetric function `m_μ`.
* `TauCeti.SymmetricFunction.hallInner_of_stableMsymm_prod_map_of_stableHsymm`:
  `⟨m_μ, ∏_(i ∈ s) h_i⟩` is `1` when the parts of `μ` are `s`, and `0` otherwise, also across
  degrees.
* `TauCeti.SymmetricFunction.hallInner_of_stableHsymm_of_stableHsymm`,
  `TauCeti.SymmetricFunction.hallInner_of_stableEsymm_of_stableEsymm`,
  `TauCeti.SymmetricFunction.hallInner_of_stableEsymm_of_stableHsymm`,
  `TauCeti.SymmetricFunction.hallInner_of_stableHsymm_of_stableEsymm`:
  `⟨h_m, h_n⟩ = ⟨e_m, e_n⟩ = δ_(mn)`, and `⟨e_m, h_n⟩ = ⟨h_m, e_n⟩` is `1` for `m = n ≤ 1` and `0`
  otherwise.
* `TauCeti.SymmetricFunction.prod_of_stableHsymm`: for an exponent vector `a` on `Fin d`,
  `∏ᵢ h_(aᵢ) = h_μ` with `μ` the partition of the exponents of `a`.
* `TauCeti.SymmetricFunction.hallInner_prod_of_stableHsymm`: `⟨∏ᵢ h_(aᵢ), x⟩` is the coefficient
  of `x^a` in the specialization of `x` to `Fin d`.
* `TauCeti.SymmetricFunction.hallInner_prod_of_stableHsymm_prod_of_stableHsymm`:
  `⟨∏ᵢ h_(aᵢ), ∏ⱼ h_(bⱼ)⟩` is the number, cast to `R`, of matrices of natural numbers with row sums
  `a` and column sums `b`, for any finite types of rows and columns.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 2: the bases `(e_λ)`, `(h_λ)` and, over `ℚ`, `(p_λ)`, the action of `ω` on them and the
  forgotten symmetric functions; Section 4: the duality (4.5) of the `h_λ` and the `m_λ`, and `ω`
  is an isometry of the Hall inner product; Section 6: the transition matrices `M(e, m)` and
  `M(h, m)` count matrices with prescribed margins, `h_μ = ∑_λ K_{λμ} s_λ` and
  `e_μ = ∑_λ K_{λᵗμ} s_λ`.
-/

public section

namespace TauCeti

open MvPolynomial DirectSum

section CommSemiring

variable (R : Type*) [CommSemiring R] {n : ℕ}

/-- **The elementary product symmetric function** `e_μ = e_(μ₁) e_(μ₂) ⋯` of a partition `μ` of
`n`: the compatible family of the products `MvPolynomial.esymmPart` of elementary symmetric
polynomials. -/
noncomputable def stableEsymmPart (μ : n.Partition) : stableSymmetricSubmodule R n :=
  ⟨fun d => ⟨esymmPart (Fin d) R μ, esymmPart_mem_symmetricHomogeneousSubmodule μ⟩,
    mem_stableSymmetricSubmodule.mpr fun d => by
      simp only [esymmPart, map_multiset_prod, Multiset.map_map]
      exact congrArg _ (Multiset.map_congr rfl fun i _ => aeval_snoc_zero_esymm R d i)⟩

/-- The elementary product symmetric function `e_μ`, read in `d` variables, is the product of the
elementary symmetric polynomials of the parts of `μ`. -/
@[simp]
theorem coe_stableSymmetricProj_stableEsymmPart (μ : n.Partition) (d : ℕ) :
    (stableSymmetricProj R n d (stableEsymmPart R μ) : MvPolynomial (Fin d) R) =
      esymmPart (Fin d) R μ := by
  rw [stableEsymmPart, stableSymmetricProj_mk]

/-- The elementary product of the one-row partition `(n)` is the elementary symmetric function
`e_n`. -/
@[simp]
theorem stableEsymmPart_indiscrete (n : ℕ) :
    stableEsymmPart R (Nat.Partition.indiscrete n) = stableEsymm R n :=
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by simp

/-- **The complete homogeneous product symmetric function** `h_μ = h_(μ₁) h_(μ₂) ⋯` of a partition
`μ` of `n`: the compatible family of the products `MvPolynomial.hsymmPart` of complete homogeneous
symmetric polynomials. -/
noncomputable def stableHsymmPart (μ : n.Partition) : stableSymmetricSubmodule R n :=
  ⟨fun d => ⟨hsymmPart (Fin d) R μ, hsymmPart_mem_symmetricHomogeneousSubmodule μ⟩,
    mem_stableSymmetricSubmodule.mpr fun d => by
      simp only [hsymmPart, map_multiset_prod, Multiset.map_map]
      exact congrArg _ (Multiset.map_congr rfl fun i _ => aeval_snoc_zero_hsymm d i)⟩

/-- The complete homogeneous product symmetric function `h_μ`, read in `d` variables, is the
product of the complete homogeneous symmetric polynomials of the parts of `μ`. -/
@[simp]
theorem coe_stableSymmetricProj_stableHsymmPart (μ : n.Partition) (d : ℕ) :
    (stableSymmetricProj R n d (stableHsymmPart R μ) : MvPolynomial (Fin d) R) =
      hsymmPart (Fin d) R μ := by
  rw [stableHsymmPart, stableSymmetricProj_mk]

/-- The complete homogeneous product of the one-row partition `(n)` is the complete homogeneous
symmetric function `h_n`. -/
@[simp]
theorem stableHsymmPart_indiscrete (n : ℕ) :
    stableHsymmPart R (Nat.Partition.indiscrete n) = stableHsymm R n :=
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by simp

/-- **Changing the coefficients fixes the elementary product symmetric functions.** -/
@[simp]
theorem stableSymmetricMap_stableEsymmPart {S : Type*} [CommSemiring S] (f : R →+* S)
    (μ : n.Partition) : stableSymmetricMap f n (stableEsymmPart R μ) = stableEsymmPart S μ :=
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by
    simp [esymmPart, map_multiset_prod, Multiset.map_map, map_esymm]

/-- **Changing the coefficients fixes the complete homogeneous product symmetric functions.** -/
@[simp]
theorem stableSymmetricMap_stableHsymmPart {S : Type*} [CommSemiring S] (f : R →+* S)
    (μ : n.Partition) : stableSymmetricMap f n (stableHsymmPart R μ) = stableHsymmPart S μ :=
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by
    simp [hsymmPart, map_multiset_prod, Multiset.map_map, map_hsymm]

/-- **Evaluating the monomial of a multiplicity vector**: sending each variable `X_r` to
`g (r + 1)`, the monomial `∏ X_r ^ (s r)` of the multiplicity vector `s` of a partition `μ`
evaluates to the product of the values of `g` at the parts of `μ`. -/
theorem aeval_monomial_sigmaPartitionEquivFinsupp {A : Type*} [CommSemiring A] [Algebra R A]
    (g : ℕ → A) (μ : Σ n : ℕ, n.Partition) :
    aeval (fun r => g (r + 1)) (monomial (sigmaPartitionEquivFinsupp μ) (1 : R)) =
      (μ.2.parts.map g).prod := by
  rw [aeval_monomial, map_one, one_mul, prod_sigmaPartitionEquivFinsupp]

/-- **The monomial expansion of `e_μ`**: `e_μ = ∑_ν M_{μν} m_ν` among the symmetric functions of
degree `n`, the coefficients being the numbers of `0`-`1` matrices with row sums the parts of `μ`
and column sums the parts of `ν`. -/
theorem stableEsymmPart_eq_sum_zeroOneMatrixCount_smul_stableMsymm (μ : n.Partition) :
    stableEsymmPart R μ = ∑ ν : n.Partition, (μ.zeroOneMatrixCount ν : R) • stableMsymm R ν :=
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by
    simp [esymmPart_eq_sum_zeroOneMatrixCount_smul_msymm (Fin d) R μ]

/-- **The monomial expansion of `h_μ`**: `h_μ = ∑_ν N_{μν} m_ν` among the symmetric functions of
degree `n`, the coefficients being the numbers of matrices of natural numbers with row sums the
parts of `μ` and column sums the parts of `ν`. -/
theorem stableHsymmPart_eq_sum_natMatrixCount_smul_stableMsymm (μ : n.Partition) :
    stableHsymmPart R μ = ∑ ν : n.Partition, (μ.natMatrixCount ν : R) • stableMsymm R ν :=
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by
    simp [hsymmPart_eq_sum_natMatrixCount_smul_msymm (Fin d) R μ]

variable (n) in
/-- **The complete homogeneous symmetric function is the sum of the monomial symmetric
functions**: `h_n = ∑_{ν ⊢ n} m_ν`. -/
theorem stableHsymm_eq_sum_stableMsymm : stableHsymm R n = ∑ ν : n.Partition, stableMsymm R ν :=
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by simp [hsymm_eq_sum_msymm]

namespace SymmetricFunction

/-- **The elementary product symmetric function is the product of the elementary symmetric
functions of its parts**: `e_μ = e_(μ₁) e_(μ₂) ⋯` in the ring of symmetric functions. -/
theorem of_stableEsymmPart (μ : n.Partition) :
    of _ n (stableEsymmPart R μ) = (μ.parts.map fun i => of _ i (stableEsymm R i)).prod := by
  refine ext_specialization fun d => ?_
  simp [map_multiset_prod, Multiset.map_map, esymmPart]

/-- **The complete homogeneous product symmetric function is the product of the complete
homogeneous symmetric functions of its parts**: `h_μ = h_(μ₁) h_(μ₂) ⋯` in the ring of symmetric
functions. -/
theorem of_stableHsymmPart (μ : n.Partition) :
    of _ n (stableHsymmPart R μ) = (μ.parts.map fun i => of _ i (stableHsymm R i)).prod := by
  refine ext_specialization fun d => ?_
  simp [map_multiset_prod, Multiset.map_map, hsymmPart]

/-- **A product of complete homogeneous symmetric functions over an exponent vector is `h_μ`**:
for `a` on the alphabet `Fin d` of degree `n`, `∏ᵢ h_(aᵢ) = h_μ` for the partition `μ` of the
exponents of `a`, since `h₀ = 1`. -/
theorem prod_of_stableHsymm {d : ℕ} (a : Fin d →₀ ℕ) (ha : a.degree = n) :
    ∏ i, of _ (a i) (stableHsymm R (a i)) =
      (of _ n (stableHsymmPart R (weightPartition a ha)) : SymmetricFunction R) := by
  rw [of_stableHsymmPart, prod_map_weightPartition_parts
    (φ := fun k => of _ k (stableHsymm R k)) (by rw [stableHsymm_zero, of_stableSymmetricOne]) _ _
    (Finset.subset_univ _)]

/-- **The monomials in the elementary symmetric functions are the elementary products**: the
monomial `∏ X_r ^ (s r)` is sent to `e_μ` for the partition `μ` with `s r` parts equal to
`r + 1`. -/
theorem esymmAlgHom_monomial_sigmaPartitionEquivFinsupp (μ : Σ n : ℕ, n.Partition) :
    esymmAlgHom R (monomial (sigmaPartitionEquivFinsupp μ) 1) =
      of _ μ.1 (stableEsymmPart R μ.2) := by
  refine ext_specialization fun d => ?_
  rw [specialization_esymmAlgHom, specialization_of, coe_stableSymmetricProj_stableEsymmPart]
  exact aeval_monomial_sigmaPartitionEquivFinsupp R (esymm (Fin d) R) μ

/-- **The monomials in the complete homogeneous symmetric functions are the complete homogeneous
products**: the monomial `∏ X_r ^ (s r)` is sent to `h_μ` for the partition `μ` with `s r` parts
equal to `r + 1`. -/
theorem hsymmAlgHom_monomial_sigmaPartitionEquivFinsupp (μ : Σ n : ℕ, n.Partition) :
    hsymmAlgHom R (monomial (sigmaPartitionEquivFinsupp μ) 1) =
      of _ μ.1 (stableHsymmPart R μ.2) := by
  refine ext_specialization fun d => ?_
  rw [specialization_hsymmAlgHom, specialization_of, coe_stableSymmetricProj_stableHsymmPart]
  exact aeval_monomial_sigmaPartitionEquivFinsupp R (hsymm (Fin d) R) μ

/-- **The monomials in the power sums are the power-sum products**: the monomial `∏ X_r ^ (s r)` is
sent to `p_μ` for the partition `μ` with `s r` parts equal to `r + 1`. -/
theorem psumAlgHom_monomial_sigmaPartitionEquivFinsupp (μ : Σ n : ℕ, n.Partition) :
    psumAlgHom R (monomial (sigmaPartitionEquivFinsupp μ) 1) =
      of _ μ.1 (stablePsumPart R μ.2) := by
  refine ext_specialization fun d => ?_
  rw [specialization_psumAlgHom, specialization_of, coe_stableSymmetricProj_stablePsumPart]
  exact aeval_monomial_sigmaPartitionEquivFinsupp R (psum (Fin d) R) μ

end SymmetricFunction

end CommSemiring

section CommRing

variable (R : Type*) [CommRing R] {n : ℕ}

variable {R} in
/-- **Pairing with `h_μ` reads off the monomial coordinate at `μ`**: `⟨h_μ, f⟩` is the coordinate
of `f` at the monomial symmetric function `m_μ`. This is the stable form of
`TauCeti.hallInner_hsymmPart_left`, read in the alphabet `Fin n`. -/
theorem stableHallInner_stableHsymmPart_left (μ : n.Partition) (f : stableSymmetricSubmodule R n) :
    stableHallInner R n (stableHsymmPart R μ) f = (stableMsymmBasis R n).repr f μ := by
  have hμ : μ.parts.card ≤ Fintype.card (Fin n) := by simpa using μ.card_parts_le
  have h : stableSymmetricProj R n n (stableHsymmPart R μ) =
      ⟨hsymmPart (Fin n) R μ, hsymmPart_mem_symmetricHomogeneousSubmodule μ⟩ :=
    Subtype.ext (coe_stableSymmetricProj_stableHsymmPart R μ n)
  rw [← hallInner_stableSymmetricProj le_rfl, h, hallInner_hsymmPart_left μ hμ,
    coeff_stableSymmetricProj f _ (degree_partWeight μ hμ), weightPartition_partWeight]

/-- **The monomial coordinates of `e_μ` are the numbers `M_{μν}`**: the coordinate of `e_μ` at
`m_ν` is the number of `0`-`1` matrices with row sums the parts of `μ` and column sums the parts of
`ν`. -/
@[simp]
theorem stableMsymmBasis_repr_stableEsymmPart (μ ν : n.Partition) :
    (stableMsymmBasis R n).repr (stableEsymmPart R μ) ν = μ.zeroOneMatrixCount ν := by
  simp [stableEsymmPart_eq_sum_zeroOneMatrixCount_smul_stableMsymm, Finsupp.single_apply]

/-- **The monomial coordinates of `h_μ` are the numbers `N_{μν}`**: the coordinate of `h_μ` at
`m_ν` is the number of matrices of natural numbers with row sums the parts of `μ` and column sums
the parts of `ν`. -/
@[simp]
theorem stableMsymmBasis_repr_stableHsymmPart (μ ν : n.Partition) :
    (stableMsymmBasis R n).repr (stableHsymmPart R μ) ν = μ.natMatrixCount ν := by
  simp [stableHsymmPart_eq_sum_natMatrixCount_smul_stableMsymm, Finsupp.single_apply]

namespace SymmetricFunction

/-- **The elementary basis of the ring of symmetric functions**: the elementary products `e_μ`,
over all partitions `μ` of all degrees, form an `R`-basis of `Λ_R` over every commutative ring. It
is the monomial basis of `R[X₀, X₁, …]` carried along the free generation by the `e_r`; its vectors
are read off by `TauCeti.SymmetricFunction.esymmPartBasis_apply`. -/
noncomputable def esymmPartBasis : Module.Basis (Σ n : ℕ, n.Partition) R (SymmetricFunction R) :=
  ((basisMonomials ℕ R).map (esymmAlgEquiv R).toLinearEquiv).reindex
    sigmaPartitionEquivFinsupp.symm

/-- **The vectors of the elementary basis of `Λ_R` are the elementary products.** -/
@[simp]
theorem esymmPartBasis_apply (μ : Σ n : ℕ, n.Partition) :
    esymmPartBasis R μ = of _ μ.1 (stableEsymmPart R μ.2) := by
  simp [esymmPartBasis, esymmAlgHom_monomial_sigmaPartitionEquivFinsupp]

/-- **The complete homogeneous basis of the ring of symmetric functions**: the complete homogeneous
products `h_μ`, over all partitions `μ` of all degrees, form an `R`-basis of `Λ_R` over every
commutative ring. It is the monomial basis of `R[X₀, X₁, …]` carried along the free generation by
the `h_r`; its vectors are read off by `TauCeti.SymmetricFunction.hsymmPartBasis_apply`. -/
noncomputable def hsymmPartBasis : Module.Basis (Σ n : ℕ, n.Partition) R (SymmetricFunction R) :=
  ((basisMonomials ℕ R).map (hsymmAlgEquiv R).toLinearEquiv).reindex
    sigmaPartitionEquivFinsupp.symm

/-- **The vectors of the complete homogeneous basis of `Λ_R` are the complete homogeneous
products.** -/
@[simp]
theorem hsymmPartBasis_apply (μ : Σ n : ℕ, n.Partition) :
    hsymmPartBasis R μ = of _ μ.1 (stableHsymmPart R μ.2) := by
  simp [hsymmPartBasis, hsymmAlgHom_monomial_sigmaPartitionEquivFinsupp]

/-- **The complete homogeneous basis vector `h_μ` is a product of complete homogeneous symmetric
functions**: `h_μ = ∏ᵢ h_(aᵢ)` for the exponent vector `a` of the row lengths of `μ`. -/
theorem hsymmPartBasis_eq_prod (μ : Σ n : ℕ, n.Partition) :
    hsymmPartBasis R μ = ∏ i, of _ (rowLenWeight μ.1 (YoungDiagram.ofPartition μ.2) i)
      (stableHsymm R (rowLenWeight μ.1 (YoungDiagram.ofPartition μ.2) i)) := by
  rw [hsymmPartBasis_apply,
    prod_of_stableHsymm R _ (degree_rowLenWeight_ofPartition μ.2 μ.2.card_parts_le),
    weightPartition_rowLenWeight μ.2 μ.2.card_parts_le]

variable {R}

/-- **Pairing with `∏ᵢ h_(aᵢ)` reads off a coefficient**: for an exponent vector `a` on the
alphabet `Fin d`, `⟨∏ᵢ h_(aᵢ), x⟩` is the coefficient of `x^a` in the specialization of `x` to
`Fin d`. -/
theorem hallInner_prod_of_stableHsymm {d : ℕ} (a : Fin d →₀ ℕ) (x : SymmetricFunction R) :
    hallInner R (∏ i, (of _ (a i) (stableHsymm R (a i)) : SymmetricFunction R)) x =
      (specialization R d x).coeff a := by
  rw [prod_of_stableHsymm R a rfl, hallInner_of_left, stableHallInner_stableHsymmPart_left,
    coeff_specialization, monomialBasis_repr_apply]

/-- **The Hall inner product of two products of complete homogeneous symmetric functions counts
matrices**: `⟨∏ᵢ h_(aᵢ), ∏ⱼ h_(bⱼ)⟩` is the number, cast to the coefficient ring `R`, of matrices of
natural numbers whose `i`-th row sums to `aᵢ` and whose `j`-th column sums to `bⱼ`. It is `0` when
the totals of `a` and `b` differ. -/
theorem hallInner_prod_of_stableHsymm_prod_of_stableHsymm {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (a : ι → ℕ) (b : κ → ℕ) :
    hallInner R (∏ i, (of _ (a i) (stableHsymm R (a i)) : SymmetricFunction R))
        (∏ j, (of _ (b j) (stableHsymm R (b j)) : SymmetricFunction R)) =
      ((marginMatrices a b).card : R) := by
  -- Label the columns by `Fin e`, and read `b` as an exponent vector `t` on that alphabet.
  let e := (Fintype.equivFin κ).symm
  obtain ⟨t, ht⟩ : ∃ t : Fin (Fintype.card κ) →₀ ℕ, ⇑t = b ∘ e :=
    ⟨Finsupp.equivFunOnFinite.symm _, Finsupp.coe_equivFunOnFinite_symm _⟩
  have hb : ∏ j, (of _ (b j) (stableHsymm R (b j)) : SymmetricFunction R) =
      ∏ k, of _ (t k) (stableHsymm R (t k)) := by
    rw [← Equiv.prod_comp e, ht]
    simp only [Function.comp_apply]
  rw [hb, hallInner_comm, hallInner_prod_of_stableHsymm, map_prod]
  simp only [specialization_of, coe_stableSymmetricProj_stableHsymm]
  rw [coeff_prod_hsymm, ht, ← card_marginMatrices_comp_equiv (Equiv.refl ι) e, Equiv.coe_refl,
    Function.comp_id]

/-- **`ω(e_μ) = h_μ`.** -/
@[simp]
theorem omega_of_stableEsymmPart (μ : n.Partition) :
    omega R (of _ n (stableEsymmPart R μ)) = of _ n (stableHsymmPart R μ) := by
  rw [of_stableEsymmPart, of_stableHsymmPart, map_multiset_prod, Multiset.map_map]
  simp

/-- **`ω(h_μ) = e_μ`.** -/
@[simp]
theorem omega_of_stableHsymmPart (μ : n.Partition) :
    omega R (of _ n (stableHsymmPart R μ)) = of _ n (stableEsymmPart R μ) := by
  rw [← omega_of_stableEsymmPart, omega_omega]

/-- **`ω` carries the elementary basis to the complete homogeneous basis.** -/
theorem esymmPartBasis_map_omega :
    (esymmPartBasis R).map (omega R).toLinearEquiv = hsymmPartBasis R :=
  Module.Basis.eq_of_apply_eq fun μ => by simp

/-- **`ω` is an isometry of the Hall inner product.** It permutes the Schur basis, which is
orthonormal, by partition conjugation. -/
@[simp]
theorem hallInner_omega_omega (x y : SymmetricFunction R) :
    hallInner R (omega R x) (omega R y) = hallInner R x y := by
  have h : (hallInner R).compl₁₂ (omega R).toLinearMap (omega R).toLinearMap = hallInner R := by
    have hω (μ : Σ n : ℕ, n.Partition) :
        omega R (schurBasis R μ) = schurBasis R ⟨μ.1, μ.2.conjugate⟩ := by
      rw [schurBasis_apply, schurBasis_apply, omega_of_stableSchur]
    have hinj : Function.Injective fun μ : Σ n : ℕ, n.Partition =>
        (⟨μ.1, μ.2.conjugate⟩ : Σ n : ℕ, n.Partition) :=
      Function.LeftInverse.injective (g := fun μ => ⟨μ.1, μ.2.conjugate⟩) fun μ => by
        simp [_root_.Nat.Partition.conjugate_conjugate]
    refine (schurBasis R).ext fun μ => (schurBasis R).ext fun ν => ?_
    simp only [LinearMap.compl₁₂_apply, AlgEquiv.toLinearMap_apply, hω, hallInner_schurBasis,
      hinj.eq_iff]
  exact LinearMap.congr_fun₂ h x y

/-- **`ω` is self-adjoint for the Hall inner product**: `⟨ω x, y⟩ = ⟨x, ω y⟩`, since `ω` is an
isometric involution. -/
theorem hallInner_omega_left (x y : SymmetricFunction R) :
    hallInner R (omega R x) y = hallInner R x (omega R y) := by
  rw [← hallInner_omega_omega, omega_omega]

/-- **Changing the coefficients commutes with the Hall inner product**:
`⟨f_* x, f_* y⟩ = f ⟨x, y⟩` for a ring homomorphism `f : R →+* S`. -/
@[simp]
theorem hallInner_map {S : Type*} [CommRing S] (f : R →+* S) (x y : SymmetricFunction R) :
    hallInner S (map f x) (map f y) = f (hallInner R x y) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of n g => simp [hallInner_of_left, stableHallInner_apply, map_sum]
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']

end SymmetricFunction

/-- **`ω(e_μ) = h_μ`** among the symmetric functions of degree `n`. -/
@[simp]
theorem stableOmega_stableEsymmPart (μ : n.Partition) :
    stableOmega R n (stableEsymmPart R μ) = stableHsymmPart R μ := by
  have h := SymmetricFunction.omega_of_stableEsymmPart (R := R) μ
  rw [SymmetricFunction.omega_of] at h
  exact DirectSum.of_injective n h

/-- **`ω(h_μ) = e_μ`** among the symmetric functions of degree `n`. -/
@[simp]
theorem stableOmega_stableHsymmPart (μ : n.Partition) :
    stableOmega R n (stableHsymmPart R μ) = stableEsymmPart R μ := by
  rw [← stableOmega_stableEsymmPart, stableOmega_stableOmega]

/-- **The involution `ω` in degree `n` is an isometry of the Hall inner product.** -/
@[simp]
theorem stableHallInner_stableOmega (f g : stableSymmetricSubmodule R n) :
    stableHallInner R n (stableOmega R n f) (stableOmega R n g) = stableHallInner R n f g := by
  rw [← SymmetricFunction.hallInner_of_of, ← SymmetricFunction.omega_of,
    ← SymmetricFunction.omega_of, SymmetricFunction.hallInner_omega_omega,
    SymmetricFunction.hallInner_of_of]

/-- **The forgotten symmetric function** `f_μ = ω(m_μ)` of a partition `μ` of `n`, the image of the
monomial symmetric function under the involution `ω`. -/
noncomputable def stableForgotten (μ : n.Partition) : stableSymmetricSubmodule R n :=
  stableOmega R n (stableMsymm R μ)

/-- `ω` sends the monomial symmetric function `m_μ` to the forgotten symmetric function `f_μ`. -/
@[simp]
theorem stableOmega_stableMsymm (μ : n.Partition) :
    stableOmega R n (stableMsymm R μ) = stableForgotten R μ :=
  (rfl)

/-- `ω` sends the forgotten symmetric function `f_μ` back to the monomial symmetric function
`m_μ`. -/
@[simp]
theorem stableOmega_stableForgotten (μ : n.Partition) :
    stableOmega R n (stableForgotten R μ) = stableMsymm R μ := by
  rw [← stableOmega_stableMsymm, stableOmega_stableOmega]

variable (n) in
/-- **The forgotten basis of the symmetric functions of degree `n`**: the forgotten symmetric
functions `f_μ` of the partitions `μ` of `n`, the image of the monomial basis under `ω`. -/
noncomputable def stableForgottenBasis :
    Module.Basis n.Partition R (stableSymmetricSubmodule R n) :=
  (stableMsymmBasis R n).map (stableOmega R n)

/-- **The vectors of the forgotten basis are the forgotten symmetric functions.** -/
@[simp]
theorem stableForgottenBasis_apply (μ : n.Partition) :
    stableForgottenBasis R n μ = stableForgotten R μ := by
  rw [stableForgottenBasis, Module.Basis.map_apply, stableMsymmBasis_apply, stableForgotten]

/-- **The complete homogeneous products and the monomial symmetric functions are dual for the Hall
inner product**: `⟨h_μ, m_ν⟩ = δ_(μν)` for partitions `μ` and `ν` of `n`. -/
@[simp]
theorem stableHallInner_stableHsymmPart_stableMsymm (μ ν : n.Partition) :
    stableHallInner R n (stableHsymmPart R μ) (stableMsymm R ν) = if μ = ν then 1 else 0 := by
  rw [stableHallInner_stableHsymmPart_left, ← stableMsymmBasis_apply, Module.Basis.repr_self,
    Finsupp.coe_single, Pi.single_apply]

/-- **The elementary products and the forgotten symmetric functions are dual for the Hall inner
product**: `⟨e_μ, f_ν⟩ = δ_(μν)` for partitions `μ` and `ν` of `n`, the image under the isometry
`ω` of `⟨h_μ, m_ν⟩ = δ_(μν)`. -/
@[simp]
theorem stableHallInner_stableEsymmPart_stableForgotten (μ ν : n.Partition) :
    stableHallInner R n (stableEsymmPart R μ) (stableForgotten R ν) = if μ = ν then 1 else 0 := by
  rw [← stableOmega_stableHsymmPart, ← stableOmega_stableMsymm, stableHallInner_stableOmega,
    stableHallInner_stableHsymmPart_stableMsymm]

namespace SymmetricFunction

/-- **The forgotten basis of the ring of symmetric functions**: the forgotten symmetric functions
`f_μ = ω(m_μ)`, over all partitions `μ` of all degrees, the image of the monomial basis under `ω`;
its vectors are read off by `TauCeti.SymmetricFunction.forgottenBasis_apply`. -/
noncomputable def forgottenBasis : Module.Basis (Σ n : ℕ, n.Partition) R (SymmetricFunction R) :=
  (monomialBasis R).map (omega R).toLinearEquiv

variable {R}

/-- `ω(m_μ) = f_μ` in `Λ_R`. -/
@[simp]
theorem omega_of_stableMsymm (μ : n.Partition) :
    omega R (of _ n (stableMsymm R μ)) = of _ n (stableForgotten R μ) := by
  rw [omega_of, stableOmega_stableMsymm]

/-- `ω(f_μ) = m_μ` in `Λ_R`. -/
@[simp]
theorem omega_of_stableForgotten (μ : n.Partition) :
    omega R (of _ n (stableForgotten R μ)) = of _ n (stableMsymm R μ) := by
  rw [omega_of, stableOmega_stableForgotten]

/-- **The vectors of the forgotten basis of `Λ_R` are the forgotten symmetric functions.** -/
@[simp]
theorem forgottenBasis_apply (μ : Σ n : ℕ, n.Partition) :
    forgottenBasis R μ = of _ μ.1 (stableForgotten R μ.2) := by
  rw [forgottenBasis, Module.Basis.map_apply, monomialBasis_apply]
  exact omega_of_stableMsymm _

/-- **Pairing a monomial symmetric function with a product of complete homogeneous ones**: for a
partition `μ` and a multiset `s` of positive integers, `⟨m_μ, ∏_(i ∈ s) h_i⟩` is `1` when the parts
of `μ` are `s`, and `0` otherwise. This is the duality `⟨h_ρ, m_μ⟩ = δ_(ρμ)` with `ρ` the partition
with parts `s`, which may partition a different number than `μ`. -/
theorem hallInner_of_stableMsymm_prod_map_of_stableHsymm (μ : n.Partition) {s : Multiset ℕ}
    (hs : ∀ i ∈ s, 0 < i) :
    hallInner R (of _ n (stableMsymm R μ)) (s.map fun i => of _ i (stableHsymm R i)).prod =
      if μ.parts = s then 1 else 0 := by
  obtain ⟨d, ρ, rfl⟩ : ∃ (d : ℕ) (ρ : d.Partition), ρ.parts = s := ⟨_, ⟨s, hs _, rfl⟩, rfl⟩
  rw [← of_stableHsymmPart]
  by_cases hn : n = d
  · subst hn
    rw [hallInner_of_of, stableHallInner_comm, stableHallInner_stableHsymmPart_stableMsymm]
    exact if_congr ⟨fun h => h ▸ rfl, fun h => Nat.Partition.ext h.symm⟩ rfl rfl
  · rw [hallInner_of_of_of_ne hn,
      ite_eq_right fun h => absurd (by rw [← μ.parts_sum, h, ρ.parts_sum]) hn]

/-- **The complete homogeneous symmetric functions are orthonormal**: `⟨h_m, h_n⟩ = δ_(mn)`, since
`h_n` is the Schur function `s_(n)`. -/
@[simp]
theorem hallInner_of_stableHsymm_of_stableHsymm (m n : ℕ) :
    hallInner R (of _ m (stableHsymm R m)) (of _ n (stableHsymm R n)) =
      if m = n then 1 else 0 := by
  split_ifs with h
  · subst h
    simp [← stableSchur_indiscrete]
  · exact hallInner_of_of_of_ne h _ _

/-- **The elementary symmetric functions are orthonormal**: `⟨e_m, e_n⟩ = δ_(mn)`, since `e_n` is
the Schur function `s_(1ⁿ)`. -/
@[simp]
theorem hallInner_of_stableEsymm_of_stableEsymm (m n : ℕ) :
    hallInner R (of _ m (stableEsymm R m)) (of _ n (stableEsymm R n)) =
      if m = n then 1 else 0 := by
  split_ifs with h
  · subst h
    simp [← stableSchur_ones]
  · exact hallInner_of_of_of_ne h _ _

/-- **Pairing elementary with complete homogeneous symmetric functions**: `⟨e_m, h_n⟩` is `1` when
`m = n ≤ 1`, and `0` otherwise, since `s_(1ⁿ) = s_(n)` exactly when `n ≤ 1`. -/
@[simp]
theorem hallInner_of_stableEsymm_of_stableHsymm (m n : ℕ) :
    hallInner R (of _ m (stableEsymm R m)) (of _ n (stableHsymm R n)) =
      if m = n ∧ m ≤ 1 then 1 else 0 := by
  by_cases h : m = n
  · subst h
    rw [hallInner_of_of, ← stableSchur_ones, ← stableSchur_indiscrete, stableHallInner_stableSchur]
    refine if_congr ?_ rfl rfl
    rw [← Nat.Partition.card_parts_le_one_iff, Nat.Partition.ones_parts, Multiset.card_replicate,
      and_iff_right rfl]
  · rw [hallInner_of_of_of_ne h, ite_eq_right fun h' => absurd h'.1 h]

/-- **Pairing complete homogeneous with elementary symmetric functions**: `⟨h_m, e_n⟩` is `1` when
`m = n ≤ 1`, and `0` otherwise. -/
@[simp]
theorem hallInner_of_stableHsymm_of_stableEsymm (m n : ℕ) :
    hallInner R (of _ m (stableHsymm R m)) (of _ n (stableEsymm R n)) =
      if m = n ∧ m ≤ 1 then 1 else 0 := by
  rw [hallInner_comm, hallInner_of_stableEsymm_of_stableHsymm]
  exact if_congr ⟨fun h => ⟨h.1.symm, h.1 ▸ h.2⟩, fun h => ⟨h.1.symm, h.1 ▸ h.2⟩⟩ rfl rfl

end SymmetricFunction

end CommRing

/-! ### The Schur expansions of `h_μ` and `e_μ` -/

section Kostka

variable (R : Type*) [CommSemiring R] {n : ℕ}

/-- **`h_μ = ∑_λ K_{λμ} s_λ`**: the complete homogeneous product symmetric function of a partition
`μ` of `n` expands in the Schur functions of degree `n`, with the Kostka numbers `K_{λμ}` as
coefficients. -/
theorem stableHsymmPart_eq_sum_kostkaNumber_smul_stableSchur (μ : n.Partition) :
    stableHsymmPart R μ = ∑ ν : n.Partition, (kostkaNumber ν μ : R) • stableSchur R ν :=
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by
    simp [hsymmPart_eq_sum_kostkaNumber_smul_schurPoly]

/-- **`e_μ = ∑_λ K_{λᵗμ} s_λ`**: the elementary product symmetric function of a partition `μ` of
`n` expands in the Schur functions of degree `n`, the coefficient of `s_λ` being the Kostka number
`K_{λᵗμ}` of the conjugate partition `λᵗ`. -/
theorem stableEsymmPart_eq_sum_kostkaNumber_conjugate_smul_stableSchur (μ : n.Partition) :
    stableEsymmPart R μ =
      ∑ ν : n.Partition, (kostkaNumber ν.conjugate μ : R) • stableSchur R ν := by
  -- Over `ℤ`, apply `ω` to `h_μ = ∑_λ K_{λμ} s_λ` and reindex the sum by conjugation.
  have hℤ : stableEsymmPart ℤ μ =
      ∑ ν : n.Partition, (kostkaNumber ν.conjugate μ : ℤ) • stableSchur ℤ ν := by
    rw [← stableOmega_stableHsymmPart, stableHsymmPart_eq_sum_kostkaNumber_smul_stableSchur,
      map_sum]
    exact Fintype.sum_bijective _ (Function.Involutive.bijective
      _root_.Nat.Partition.conjugate_conjugate) _ _ fun ν => by
        simp [_root_.Nat.Partition.conjugate_conjugate]
  -- The coefficients are natural numbers, so the identity descends to `ℕ`, where it is
  -- transported to `R` by the change of coefficients.
  have hℕ : stableEsymmPart ℕ μ =
      ∑ ν : n.Partition, kostkaNumber ν.conjugate μ • stableSchur ℕ ν :=
    stableSymmetricMap_injective (Nat.castRingHom ℤ) Nat.cast_injective (by simpa using hℤ)
  simpa using congrArg (stableSymmetricMap (Nat.castRingHom R) n) hℕ

end Kostka

section KostkaCommRing

variable (R : Type*) [CommRing R] {n : ℕ}

/-- **The Schur coordinates of `h_μ` are the Kostka numbers**: the coordinate of `h_μ` at `s_λ` is
`K_{λμ}`. -/
@[simp]
theorem stableSchurBasis_repr_stableHsymmPart (μ ν : n.Partition) :
    (stableSchurBasis R n).repr (stableHsymmPart R μ) ν = kostkaNumber ν μ := by
  simp [stableHsymmPart_eq_sum_kostkaNumber_smul_stableSchur, Finsupp.single_apply]

/-- **The Schur coordinates of `e_μ` are Kostka numbers**: the coordinate of `e_μ` at `s_λ` is
`K_{λᵗμ}`. -/
@[simp]
theorem stableSchurBasis_repr_stableEsymmPart (μ ν : n.Partition) :
    (stableSchurBasis R n).repr (stableEsymmPart R μ) ν = kostkaNumber ν.conjugate μ := by
  simp [stableEsymmPart_eq_sum_kostkaNumber_conjugate_smul_stableSchur, Finsupp.single_apply]

end KostkaCommRing

section Rat

variable (R : Type*) [CommRing R] [Algebra ℚ R]

variable (n) in
/-- **The power-sum basis of the symmetric functions of degree `n` over a `ℚ`-algebra**: the
power-sum products `p_μ`, for all partitions `μ` of `n`, are an `R`-basis. The basis vectors are
read off by `TauCeti.stablePsumPartBasis_apply`. -/
noncomputable def stablePsumPartBasis :
    Module.Basis n.Partition R (stableSymmetricSubmodule R n) :=
  (psumPartBasis (Fin n) R (by simp)).map (stableSymmetricProjEquiv R le_rfl).symm

variable {R} in
/-- **The vectors of the power-sum basis in degree `n` are the power-sum products.** -/
@[simp]
theorem stablePsumPartBasis_apply (μ : n.Partition) :
    stablePsumPartBasis R n μ = stablePsumPart R μ := by
  refine (stableSymmetricProjEquiv R le_rfl).injective (Subtype.ext ?_)
  simp [stablePsumPartBasis]

variable {R} in
/-- **The power-sum coordinates of a power-sum product**: `p_μ` is the basis vector of index
`μ`. -/
@[simp]
theorem stablePsumPartBasis_repr_stablePsumPart (μ : n.Partition) :
    (stablePsumPartBasis R n).repr (stablePsumPart R μ) = Finsupp.single μ 1 := by
  rw [← stablePsumPartBasis_apply, Module.Basis.repr_self]

namespace SymmetricFunction

/-- **The power-sum basis of the ring of symmetric functions over a `ℚ`-algebra**: the power-sum
products `p_μ`, over all partitions `μ` of all degrees, form an `R`-basis of `Λ_R`. It is the
monomial basis of `R[X₀, X₁, …]` carried along the power-sum presentation; its vectors are read off
by `TauCeti.SymmetricFunction.psumPartBasis_apply`. -/
noncomputable def psumPartBasis : Module.Basis (Σ n : ℕ, n.Partition) R (SymmetricFunction R) :=
  ((basisMonomials ℕ R).map (psumAlgEquiv R).toLinearEquiv).reindex
    sigmaPartitionEquivFinsupp.symm

/-- **The vectors of the power-sum basis of `Λ_R` are the power-sum products.** -/
@[simp]
theorem psumPartBasis_apply (μ : Σ n : ℕ, n.Partition) :
    psumPartBasis R μ = of _ μ.1 (stablePsumPart R μ.2) := by
  simp [psumPartBasis, psumAlgHom_monomial_sigmaPartitionEquivFinsupp]

end SymmetricFunction

end Rat

end TauCeti
