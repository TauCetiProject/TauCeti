/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.MonomialProduct
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Map

/-!
# The monomial symmetric functions and the monomial basis

The monomial symmetric polynomials `m_μ = MvPolynomial.msymm (Fin d) R μ` are stable under setting
the last variable to zero (`TauCeti.aeval_snoc_zero_msymm`), so each partition `μ` of `n` gives a
symmetric function of degree `n`, the **monomial symmetric function** `TauCeti.stableMsymm R μ`.
Over a commutative ring these form a basis of the symmetric functions of degree `n`, and over all
`n` a basis of the ring `Λ_R` of symmetric functions.

The coordinates in this basis are coefficients. A symmetric function `f` of degree `n` specializes
in `d` variables to `∑_μ c_μ m_μ`, and `m_μ` is the sum of the monomials whose nonzero exponents
are the parts of `μ`; so the coefficient of the monomial `x^e` in that specialization is the
coordinate of `f` at the partition of the exponents of `e`
(`TauCeti.coeff_stableSymmetricProj`). In particular the coordinate at `μ` is the coefficient of
`x₀^{μ₀} x₁^{μ₁} ⋯` in any alphabet with at least as many letters as `μ` has parts
(`TauCeti.stableMsymmBasis_repr_apply`). Unlike the Schur coordinates, no bound by the degree is
needed.

In fewer variables than parts `m_μ` specializes to zero, and over a nontrivial ring only then
(`TauCeti.stableSymmetricProj_stableMsymm_eq_zero_iff`). The monomial symmetric functions are
fixed by every change of coefficients, which therefore acts on the monomial coordinates by the
ring homomorphism itself.

The product of two monomial symmetric functions is `m_μ m_ν = ∑_κ a^κ_{μν} m_κ`, with the
structure constants `Nat.Partition.msymmMulCoeff μ ν κ` counting the ways of splitting the exponents
`(κ₀, κ₁, …)` into an exponent vector of shape `μ` and one of shape `ν`. It is the product rule
`MvPolynomial.msymm_mul_msymm` in every finite alphabet at once
(`TauCeti.stableSymmetricMul_stableMsymm_stableMsymm`); so the structure constants are the
monomial coordinates of `m_μ m_ν`.

## Main definitions

* `TauCeti.stableMsymm R μ`: the monomial symmetric function `m_μ` of a partition `μ`.
* `TauCeti.stableMsymmBasis R n`: over a commutative ring, the monomial basis of the symmetric
  functions of degree `n`.
* `TauCeti.SymmetricFunction.monomialBasis R`: over a commutative ring, the monomial basis of
  `Λ_R`, indexed by `Σ n, n.Partition`.

## Main results

* `TauCeti.stableSymmetricProj_stableMsymm_eq_zero_iff`: `m_μ` vanishes in `d` variables exactly
  when `μ` has more than `d` parts.
* `TauCeti.coeff_stableSymmetricProj`, `TauCeti.stableMsymmBasis_repr_apply`: the monomial
  coordinates are the coefficients of the specializations.
* `TauCeti.SymmetricFunction.coeff_specialization`,
  `TauCeti.SymmetricFunction.monomialBasis_repr_eq_coeff_specialization`: the same in `Λ_R`.
* `TauCeti.stableMsymmBasis_repr_stableSymmetricMap`: the monomial coordinates are natural in the
  coefficient ring; with `TauCeti.SymmetricFunction.map_apply` the same holds in `Λ_R`.
* `TauCeti.stableSymmetricMul_stableMsymm_stableMsymm`,
  `TauCeti.SymmetricFunction.of_stableMsymm_mul_of_stableMsymm`: **the product rule**
  `m_μ m_ν = ∑_κ a^κ_{μν} m_κ`, in degree `m + n` and in `Λ_R`.
* `TauCeti.stableMsymmBasis_repr_stableSymmetricMul_stableMsymm`,
  `TauCeti.SymmetricFunction.monomialBasis_repr_of_stableMsymm_mul_of_stableMsymm`: the monomial
  coordinates of `m_μ m_ν` are the structure constants `a^κ_{μν}`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 2: the monomial symmetric functions `m_λ` and the fact that they form a `ℤ`-basis of
  `Λⁿ` and of `Λ`, (2.1)–(2.2).
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.3, for the product of two monomial
  symmetric functions.
-/

public section

namespace TauCeti

open MvPolynomial

section CommSemiring

variable {R : Type*} [CommSemiring R] {m n : ℕ}

variable (R) in
/-- **The monomial symmetric function** `m_μ` of a partition `μ` of `n`: the compatible family of
the monomial symmetric polynomials of `μ` in all finite alphabets. -/
noncomputable def stableMsymm (μ : n.Partition) : stableSymmetricSubmodule R n :=
  ⟨fun d => ⟨msymm (Fin d) R μ, msymm_mem_symmetricHomogeneousSubmodule μ⟩,
    mem_stableSymmetricSubmodule.mpr fun d => aeval_snoc_zero_msymm R d μ⟩

/-- The projection of a monomial symmetric function to `d` variables is the monomial symmetric
polynomial in `d` variables. -/
@[simp]
theorem coe_stableSymmetricProj_stableMsymm (d : ℕ) (μ : n.Partition) :
    (stableSymmetricProj R n d (stableMsymm R μ) : MvPolynomial (Fin d) R) =
      msymm (Fin d) R μ := by
  rw [stableMsymm, stableSymmetricProj_mk]

/-- **A monomial symmetric function vanishes in `d` variables exactly when its partition has more
than `d` parts**, over a nontrivial coefficient semiring. -/
@[simp]
theorem stableSymmetricProj_stableMsymm_eq_zero_iff [Nontrivial R] (d : ℕ) (μ : n.Partition) :
    stableSymmetricProj R n d (stableMsymm R μ) = 0 ↔ d < μ.parts.card := by
  rw [← Submodule.coe_eq_zero, coe_stableSymmetricProj_stableMsymm, msymm_eq_zero_iff,
    Fintype.card_fin]

/-- **The unit of the symmetric functions is the monomial symmetric function of the empty
partition.** -/
@[simp]
theorem stableMsymm_indiscrete_zero :
    stableMsymm R (Nat.Partition.indiscrete 0) = stableSymmetricOne R :=
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by simp

/-- **Changing the coefficients fixes the monomial symmetric functions.** -/
@[simp]
theorem stableSymmetricMap_stableMsymm {S : Type*} [CommSemiring S] (f : R →+* S)
    (μ : n.Partition) : stableSymmetricMap f n (stableMsymm R μ) = stableMsymm S μ :=
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by simp

/-- **The product rule for the monomial symmetric functions** in degree `m + n`:
`m_μ m_ν = ∑_κ a^κ_{μν} m_κ`, the sum running over the partitions `κ` of `m + n`, with the
structure constants `Nat.Partition.msymmMulCoeff`. -/
theorem stableSymmetricMul_stableMsymm_stableMsymm (μ : m.Partition) (ν : n.Partition) :
    stableSymmetricMul R m n (stableMsymm R μ) (stableMsymm R ν) =
      ∑ κ : (m + n).Partition, (μ.msymmMulCoeff ν κ : R) • stableMsymm R κ := by
  refine stableSymmetricSubmodule_ext fun d => Subtype.ext ?_
  rw [coe_stableSymmetricProj_stableSymmetricMul, coe_stableSymmetricProj_stableMsymm,
    coe_stableSymmetricProj_stableMsymm, msymm_mul_msymm, map_sum, Submodule.coe_sum]
  simp only [map_smul, Submodule.coe_smul, coe_stableSymmetricProj_stableMsymm]

namespace SymmetricFunction

/-- **The product rule for the monomial symmetric functions** in `Λ_R`:
`m_μ m_ν = ∑_κ a^κ_{μν} m_κ`, the sum running over the partitions `κ` of `m + n`, with the
structure constants `Nat.Partition.msymmMulCoeff`. -/
theorem of_stableMsymm_mul_of_stableMsymm (μ : m.Partition) (ν : n.Partition) :
    (DirectSum.of _ m (stableMsymm R μ) * DirectSum.of _ n (stableMsymm R ν) :
        SymmetricFunction R) =
      ∑ κ : (m + n).Partition,
        (μ.msymmMulCoeff ν κ : R) • DirectSum.of _ (m + n) (stableMsymm R κ) := by
  rw [DirectSum.of_mul_of, gMul_mul_stableSymmetricSubmodule,
    stableSymmetricMul_stableMsymm_stableMsymm]
  simp_rw [← DirectSum.lof_eq_of R]
  rw [map_sum]
  simp only [map_smul]

end SymmetricFunction

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R] {n : ℕ}

variable (R n) in
/-- **The monomial basis of the symmetric functions of degree `n`**: the monomial symmetric
functions `m_μ`, for all partitions `μ` of `n`, are an `R`-basis. The basis vectors are read off by
`TauCeti.stableMsymmBasis_apply`, and the coordinates by `TauCeti.stableMsymmBasis_repr_apply`. -/
noncomputable def stableMsymmBasis :
    Module.Basis n.Partition R (stableSymmetricSubmodule R n) :=
  ((msymmBasis (Fin n) R n).reindex
      (partitionEquivSchurIndex (Fin n) n (by simp)).symm).map
    (stableSymmetricProjEquiv R le_rfl).symm

/-- **The vectors of the monomial basis are the monomial symmetric functions.** -/
@[simp]
theorem stableMsymmBasis_apply (μ : n.Partition) : stableMsymmBasis R n μ = stableMsymm R μ := by
  refine (stableSymmetricProjEquiv R le_rfl).injective (Subtype.ext ?_)
  simp [stableMsymmBasis]

/-- **The monomial coordinates of a monomial symmetric function**: `m_μ` is the basis vector of
index `μ`. -/
@[simp]
theorem stableMsymmBasis_repr_stableMsymm (μ : n.Partition) :
    (stableMsymmBasis R n).repr (stableMsymm R μ) = Finsupp.single μ 1 := by
  rw [← stableMsymmBasis_apply, Module.Basis.repr_self]

/-- The monomial coordinates of the unit of the symmetric functions: `1 = m_∅` is the basis vector
of the empty partition. -/
@[simp]
theorem stableMsymmBasis_repr_stableSymmetricOne :
    (stableMsymmBasis R 0).repr (stableSymmetricOne R) =
      Finsupp.single (Nat.Partition.indiscrete 0) 1 := by
  rw [← stableMsymm_indiscrete_zero, stableMsymmBasis_repr_stableMsymm]

/-- **The coefficients of a specialization are monomial coordinates**: in any alphabet `Fin d`,
the coefficient of `x^e` in the specialization of a symmetric function of degree `n` is its
coordinate in the monomial basis at the partition of the exponents of `e`. -/
theorem coeff_stableSymmetricProj {d : ℕ} (f : stableSymmetricSubmodule R n) (e : Fin d →₀ ℕ)
    (he : e.degree = n) :
    (stableSymmetricProj R n d f : MvPolynomial (Fin d) R).coeff e =
      (stableMsymmBasis R n).repr f (weightPartition e he) := by
  conv_lhs => rw [← (stableMsymmBasis R n).sum_repr f]
  simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul, stableMsymmBasis_apply,
    coe_stableSymmetricProj_stableMsymm, coeff_sum, AddMonoidAlgebra.coeff_smul_apply,
    coeff_msymm R _ he, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- **The monomial coordinates are coefficients**: the coordinate at `μ` of a symmetric function of
degree `n` is the coefficient of `x₀^{μ₀} x₁^{μ₁} ⋯` in its specialization to any alphabet with at
least as many letters as `μ` has parts. -/
theorem stableMsymmBasis_repr_apply {d : ℕ} (f : stableSymmetricSubmodule R n) (μ : n.Partition)
    (hd : μ.parts.card ≤ d) :
    (stableMsymmBasis R n).repr f μ =
      (stableSymmetricProj R n d f : MvPolynomial (Fin d) R).coeff
        (rowLenWeight d (YoungDiagram.ofPartition μ)) := by
  rw [coeff_stableSymmetricProj f _ (degree_rowLenWeight_ofPartition μ hd),
    weightPartition_rowLenWeight μ hd]

/-- **Changing the coefficients acts on the monomial coordinates by the ring homomorphism.** -/
@[simp]
theorem stableMsymmBasis_repr_stableSymmetricMap {S : Type*} [CommRing S] (f : R →+* S)
    (x : stableSymmetricSubmodule R n) (μ : n.Partition) :
    (stableMsymmBasis S n).repr (stableSymmetricMap f n x) μ =
      f ((stableMsymmBasis R n).repr x μ) := by
  rw [stableMsymmBasis_repr_apply _ μ μ.card_parts_le,
    stableMsymmBasis_repr_apply _ μ μ.card_parts_le, coe_stableSymmetricProj_stableSymmetricMap,
    coeff_map]

/-- **The monomial coordinates of a product of two monomial symmetric functions are the structure
constants**: the coordinate of `m_μ m_ν` at a partition `κ` of `m + n` is `a^κ_{μν}`. -/
@[simp]
theorem stableMsymmBasis_repr_stableSymmetricMul_stableMsymm {m : ℕ} (μ : m.Partition)
    (ν : n.Partition) (κ : (m + n).Partition) :
    (stableMsymmBasis R (m + n)).repr
        (stableSymmetricMul R m n (stableMsymm R μ) (stableMsymm R ν)) κ =
      μ.msymmMulCoeff ν κ := by
  rw [stableSymmetricMul_stableMsymm_stableMsymm, map_sum, Finset.sum_apply',
    Finset.sum_eq_single κ]
  · simp
  · exact fun ξ _ hne => by simp [hne]
  · exact fun hmem => absurd (Finset.mem_univ _) hmem

namespace SymmetricFunction

variable (R) in
/-- **The monomial basis of the ring of symmetric functions**: the monomial symmetric functions
`m_μ`, over all partitions `μ` of all degrees `n`, indexed by `Σ n, n.Partition`. It collects the
monomial bases `TauCeti.stableMsymmBasis R n` of the homogeneous components; its vectors are read
off by `TauCeti.SymmetricFunction.monomialBasis_apply`. -/
noncomputable def monomialBasis : Module.Basis (Σ n : ℕ, n.Partition) R (SymmetricFunction R) :=
  DFinsupp.basis fun n => stableMsymmBasis R n

/-- **The vectors of the monomial basis of `Λ_R` are the monomial symmetric functions.** -/
@[simp]
theorem monomialBasis_apply (μ : Σ n : ℕ, n.Partition) :
    monomialBasis R μ = DirectSum.of _ μ.1 (stableMsymm R μ.2) := by
  rw [monomialBasis, DFinsupp.basis_apply, stableMsymmBasis_apply]
  -- `DirectSum.of` is `DFinsupp.single`, bundled as an additive monoid homomorphism.
  rfl

/-- **The monomial coordinates of a symmetric function are the monomial coordinates of its
homogeneous components.** -/
@[simp]
theorem monomialBasis_repr_apply (x : SymmetricFunction R) (μ : Σ n : ℕ, n.Partition) :
    (monomialBasis R).repr x μ = (stableMsymmBasis R μ.1).repr (x μ.1) μ.2 :=
  DFinsupp.basis_repr _ x μ

/-- **The coefficients of a specialization of a symmetric function are monomial coordinates**: the
coefficient of `x^e` in its specialization to `Fin d` is its coordinate at the partition of the
exponents of `e`, in the degree of `e`. -/
theorem coeff_specialization {d : ℕ} (x : SymmetricFunction R) (e : Fin d →₀ ℕ) :
    (specialization R d x).coeff e =
      (monomialBasis R).repr x ⟨e.degree, weightPartition e rfl⟩ := by
  have h := coeff_homogeneousComponent (n := e.degree) (φ := specialization R d x) e
  rw [ite_eq_left rfl] at h
  rw [← h, homogeneousComponent_specialization, coeff_stableSymmetricProj _ e rfl,
    monomialBasis_repr_apply]

/-- **The monomial coordinates of a symmetric function are coefficients**: the coordinate at a
partition `μ` of `n` is the coefficient of `x₀^{μ₀} x₁^{μ₁} ⋯` in its specialization to any
alphabet with at least as many letters as `μ` has parts. -/
theorem monomialBasis_repr_eq_coeff_specialization {d : ℕ} (x : SymmetricFunction R)
    (μ : Σ n : ℕ, n.Partition) (hd : μ.2.parts.card ≤ d) :
    (monomialBasis R).repr x μ =
      (specialization R d x).coeff (rowLenWeight d (YoungDiagram.ofPartition μ.2)) := by
  rw [monomialBasis_repr_apply, stableMsymmBasis_repr_apply _ _ hd,
    ← homogeneousComponent_specialization, coeff_homogeneousComponent,
    ite_eq_left (degree_rowLenWeight_ofPartition μ.2 hd)]

/-- **The monomial coordinates of a product of two monomial symmetric functions in `Λ_R` are the
structure constants**: the coordinate of `m_μ m_ν` at a partition `κ` of any degree is
`a^κ_{μν}`, which vanishes unless that degree is `m + n`. -/
theorem monomialBasis_repr_of_stableMsymm_mul_of_stableMsymm {m : ℕ} (μ : m.Partition)
    (ν : n.Partition) (κ : Σ k : ℕ, k.Partition) :
    (monomialBasis R).repr
        (DirectSum.of _ m (stableMsymm R μ) * DirectSum.of _ n (stableMsymm R ν)) κ =
      μ.msymmMulCoeff ν κ.2 := by
  obtain ⟨k, κ⟩ := κ
  rw [DirectSum.of_mul_of, monomialBasis_repr_apply]
  dsimp only
  by_cases hk : m + n = k
  · subst hk
    rw [DirectSum.of_eq_same, gMul_mul_stableSymmetricSubmodule,
      stableMsymmBasis_repr_stableSymmetricMul_stableMsymm]
  · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hk), map_zero, Finsupp.zero_apply,
      Nat.Partition.msymmMulCoeff_eq_zero_of_ne μ ν κ (Ne.symm hk), Nat.cast_zero]

end SymmetricFunction

end CommRing

end TauCeti
