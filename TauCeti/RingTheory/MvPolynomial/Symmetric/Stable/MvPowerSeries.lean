/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.MvPowerSeries
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Monomial
public import TauCeti.RingTheory.MvPowerSeries.Symmetric
import TauCeti.Data.Finsupp.Fin

/-!
# The symmetric functions as symmetric power series

A symmetric function over a commutative semiring `R` is a compatible family of symmetric polynomials
of bounded degree, one in each finite alphabet `Fin d`. Reading all of them at once gives a power
series in the countably many variables `x₀, x₁, …`: its coefficient at an exponent vector
`s : ℕ →₀ ℕ` is the coefficient of the same monomial in the specialization to any alphabet `Fin d`
containing the support of `s`. The compatibility of the specializations is what makes this
independent of `d`. This is the classical description of `Λ_R` as the ring of symmetric power series
of bounded degree.

The map is the algebra homomorphism `TauCeti.SymmetricFunction.toMvPowerSeries R`, the restriction
to `Λ_R` of the power series map `TauCeti.QuasisymmetricFunction.toMvPowerSeries R` of the ring of
quasisymmetric functions. It is characterized by
`TauCeti.SymmetricFunction.killCompl_toMvPowerSeries`: setting the variables `x_d, x_(d+1), …` to
zero turns it into the specialization to `d` variables.

The map is injective, and its image is the set of power series that are symmetric
(`MvPowerSeries.IsSymmetric`: invariant under every permutation of the variables) and of bounded
degree (all coefficients vanish above some total degree). A symmetric power series of bounded degree
is the finite combination of the monomial symmetric functions `m_μ` with its own coefficients at the
sorted monomials, since `m_μ` becomes the sum of the monomials whose nonzero exponents are the parts
of `μ` (`TauCeti.SymmetricFunction.coeff_toMvPowerSeries_of_stableMsymm`). Over a commutative ring
the coefficients of the power series of `x` are therefore the coordinates of `x` in the monomial
basis (`TauCeti.SymmetricFunction.coeff_toMvPowerSeries`).

The comparison of the specializations along the inclusions `Fin d → Fin e` is
`TauCeti.SymmetricFunction.killCompl_specialization`, and their symmetry is
`TauCeti.SymmetricFunction.isSymmetric_specialization`.

Bounded degree cannot be dropped: over a nontrivial `R`, `∏ᵢ (1 + xᵢ)` is symmetric, but has a
nonzero homogeneous component `e_n` in every degree `n`, so it is not the power series of a
symmetric function.

## Main definitions

* `TauCeti.SymmetricFunction.toMvPowerSeries R`: the algebra homomorphism `Λ_R →ₐ[R] R⟦x₀, x₁, …⟧`.

## Main results

* `TauCeti.SymmetricFunction.killCompl_toMvPowerSeries`,
  `TauCeti.SymmetricFunction.coeff_embDomain_toMvPowerSeries`: the power series restricts to every
  specialization, so its coefficient at a monomial in `x₀, …, x_(d-1)` is the coefficient in the
  specialization to `d` variables.
* `TauCeti.SymmetricFunction.toMvPowerSeries_toQuasisymmetricFunction`: a symmetric function
  and the quasisymmetric function it defines have the same power series.
* `TauCeti.SymmetricFunction.toMvPowerSeries_injective`: the map is injective.
* `TauCeti.SymmetricFunction.isSymmetric_toMvPowerSeries`,
  `TauCeti.SymmetricFunction.homogeneousComponent_toMvPowerSeries`: the image is symmetric, and the
  map preserves homogeneous components.
* `TauCeti.SymmetricFunction.isHomogeneous_toMvPowerSeries_of`: the power series of a symmetric
  function of degree `n` is homogeneous of degree `n`.
* `TauCeti.SymmetricFunction.mem_range_toMvPowerSeries_iff`: **the image is the set of symmetric
  power series of bounded degree.**
* `TauCeti.SymmetricFunction.coeff_toMvPowerSeries`: over a commutative ring, the coefficients are
  the monomial coordinates.
* `TauCeti.SymmetricFunction.toMvPowerSeries_map`: the map is natural in the coefficients.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 2: `Λ` as the inverse limit, in the category of graded rings, of the rings of symmetric
  polynomials in finitely many variables, whose elements are formal power series of bounded
  degree in infinitely many variables.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, arXiv:1409.8356, Section 2.1:
  `Λ` as the symmetric power series of bounded degree.
-/

public section

namespace TauCeti

open MvPolynomial

namespace SymmetricFunction

section CommSemiring

variable {R : Type*} [CommSemiring R]

variable (R) in
/-- **The power series of a symmetric function**: the algebra homomorphism from the ring `Λ_R` of
symmetric functions to the power series in the variables `x₀, x₁, …` whose coefficient at a
monomial is the coefficient of the same monomial in the specialization to any finite alphabet
containing its variables (`TauCeti.SymmetricFunction.coeff_embDomain_toMvPowerSeries`). It is the
power series of the symmetric function viewed as a quasisymmetric function
(`TauCeti.SymmetricFunction.toMvPowerSeries_toQuasisymmetricFunction`). -/
noncomputable def toMvPowerSeries : SymmetricFunction R →ₐ[R] MvPowerSeries ℕ R :=
  (QuasisymmetricFunction.toMvPowerSeries R).comp (toQuasisymmetricFunction R)

/-- **The inclusion `ι` of the symmetric into the quasisymmetric functions commutes with the power
series**: a symmetric function and the quasisymmetric function it defines have the same power
series. -/
@[simp]
theorem toMvPowerSeries_toQuasisymmetricFunction
    (x : SymmetricFunction R) :
    QuasisymmetricFunction.toMvPowerSeries R (toQuasisymmetricFunction R x) =
      toMvPowerSeries R x := by
  rw [toMvPowerSeries, AlgHom.comp_apply]

/-- **The power series of a symmetric function restricts to its specializations**: setting the
variables `x_d, x_(d+1), …` to zero gives the specialization to `d` variables. Together with
`MvPowerSeries.ext_killCompl_finValEmbedding` this characterizes the power series. -/
@[simp]
theorem killCompl_toMvPowerSeries (d : ℕ) (x : SymmetricFunction R) :
    MvPowerSeries.killCompl Fin.valEmbedding (toMvPowerSeries R x) =
      (specialization R d x : MvPowerSeries (Fin d) R) := by
  rw [← toMvPowerSeries_toQuasisymmetricFunction,
    QuasisymmetricFunction.killCompl_toMvPowerSeries, specialization_toQuasisymmetricFunction]

/-- **The coefficients of the power series of a symmetric function**: the coefficient at a
monomial in the variables `x₀, …, x_(d-1)` is its coefficient in the specialization to `d`
variables. -/
@[simp]
theorem coeff_embDomain_toMvPowerSeries {d : ℕ} (x : SymmetricFunction R) (t : Fin d →₀ ℕ) :
    MvPowerSeries.coeff (t.embDomain Fin.valEmbedding) (toMvPowerSeries R x) =
      (specialization R d x).coeff t := by
  rw [← toMvPowerSeries_toQuasisymmetricFunction,
    QuasisymmetricFunction.coeff_embDomain_toMvPowerSeries, specialization_toQuasisymmetricFunction]

/-- **A symmetric function is determined by its power series.** -/
theorem toMvPowerSeries_injective : Function.Injective (toMvPowerSeries R) := by
  rw [toMvPowerSeries, AlgHom.coe_comp]
  exact QuasisymmetricFunction.toMvPowerSeries_injective.comp toQuasisymmetricFunction_injective

/-! ### The image -/

/-- **The power series of a symmetric function is symmetric**: it is invariant under every
permutation of the variables `x₀, x₁, …`. -/
theorem isSymmetric_toMvPowerSeries (x : SymmetricFunction R) :
    (toMvPowerSeries R x).IsSymmetric := by
  rw [MvPowerSeries.isSymmetric_iff_coeff_mapDomain]
  intro e s
  obtain ⟨d, hd⟩ := Finset.exists_nat_subset_range (s.support ∪ (s.mapDomain e).support)
  obtain ⟨t₁, ht₁⟩ := Finsupp.exists_embDomain_finValEmbedding_eq_of_support_subset_range
    (Finset.union_subset_left hd)
  obtain ⟨t₂, ht₂⟩ := Finsupp.exists_embDomain_finValEmbedding_eq_of_support_subset_range
    (Finset.union_subset_right hd)
  have h := sigma_mk_weightPartition_mapDomain e.injective s
  rw [← ht₂, sigma_mk_weightPartition_embDomain, ← ht₁, sigma_mk_weightPartition_embDomain] at h
  obtain ⟨τ, hτ⟩ := exists_perm_mapDomain_eq_of_sigma_eq h
  have hsymm := coeff_rename_mapDomain (⇑τ) τ.injective (specialization R d x) t₂
  rw [isSymmetric_specialization d x τ, hτ] at hsymm
  rw [← ht₂, ← ht₁, coeff_embDomain_toMvPowerSeries, coeff_embDomain_toMvPowerSeries, hsymm]

/-- **The power series of a symmetric function has the same homogeneous components**: its
component of degree `n` is the power series of the component of `x` of degree `n`. -/
theorem homogeneousComponent_toMvPowerSeries (n : ℕ) (x : SymmetricFunction R) :
    MvPowerSeries.homogeneousComponent n (toMvPowerSeries R x) =
      toMvPowerSeries R (DirectSum.of _ n (x n)) := by
  simp only [← toMvPowerSeries_toQuasisymmetricFunction,
    QuasisymmetricFunction.homogeneousComponent_toMvPowerSeries, toQuasisymmetricFunction_apply,
    toQuasisymmetricFunction_of]

/-- **The power series of a symmetric function of degree `n` is homogeneous of degree `n`.** -/
theorem isHomogeneous_toMvPowerSeries_of {n : ℕ} (f : stableSymmetricSubmodule R n) :
    (toMvPowerSeries R (DirectSum.of _ n f)).IsHomogeneous n :=
  MvPowerSeries.isHomogeneous_iff_eq_homogeneousComponent.mpr <| by
    rw [homogeneousComponent_toMvPowerSeries, DirectSum.of_eq_same]

/-- **The coefficients of the power series of a symmetric function by degree**: the coefficient at
`s` is that of the power series of the homogeneous component of degree `|s|`. -/
theorem coeff_toMvPowerSeries_eq_of_degree (x : SymmetricFunction R) (s : ℕ →₀ ℕ) :
    MvPowerSeries.coeff s (toMvPowerSeries R x) =
      MvPowerSeries.coeff s (toMvPowerSeries R (DirectSum.of _ s.degree (x s.degree))) := by
  rw [← toMvPowerSeries_toQuasisymmetricFunction,
    QuasisymmetricFunction.coeff_toMvPowerSeries_eq_of_degree, toQuasisymmetricFunction_apply,
    ← toQuasisymmetricFunction_of, toMvPowerSeries_toQuasisymmetricFunction]

/-- **The power series of a monomial symmetric function** `m_ν` is the sum of the monomials whose
nonzero exponents are the parts of `ν`: its coefficient at `s` is `1` when the partition of the
exponents of `s` is `ν`, and `0` otherwise. -/
@[simp]
theorem coeff_toMvPowerSeries_of_stableMsymm {n : ℕ} (ν : n.Partition) (s : ℕ →₀ ℕ) :
    MvPowerSeries.coeff s (toMvPowerSeries R (DirectSum.of _ n (stableMsymm R ν))) =
      if (⟨s.degree, weightPartition s rfl⟩ : Σ n : ℕ, n.Partition) = ⟨n, ν⟩ then 1 else 0 := by
  obtain ⟨d, t, rfl⟩ := Finsupp.exists_embDomain_finValEmbedding_eq s
  rw [sigma_mk_weightPartition_embDomain, coeff_embDomain_toMvPowerSeries, specialization_of,
    coe_stableSymmetricProj_stableMsymm]
  by_cases h : t.degree = n
  · subst h
    rw [coeff_msymm R ν rfl]
    simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
  · rw [coeff_msymm_eq_zero_of_degree_ne R ν h,
      ite_eq_right fun h' => absurd (congrArg Sigma.fst h') h]

/-- An exponent vector whose nonzero exponents are the parts of a partition: the row lengths of
its Young diagram. -/
private noncomputable def partitionExponents (μ : Σ n : ℕ, n.Partition) : ℕ →₀ ℕ :=
  (rowLenWeight μ.1 (YoungDiagram.ofPartition μ.2)).mapDomain Fin.val

private theorem sigma_mk_weightPartition_partitionExponents (μ : Σ n : ℕ, n.Partition) :
    (⟨(partitionExponents μ).degree, weightPartition (partitionExponents μ) rfl⟩ :
      Σ n : ℕ, n.Partition) = μ := by
  obtain ⟨n, ν⟩ := μ
  rw [partitionExponents, sigma_mk_weightPartition_mapDomain Fin.val_injective,
    sigma_mk_weightPartition_eq _ (degree_rowLenWeight_ofPartition ν ν.card_parts_le),
    weightPartition_rowLenWeight ν ν.card_parts_le]

/-- **The symmetric functions are the symmetric power series of bounded degree**: a power series in
the variables `ℕ` is the power series of a symmetric function exactly when it is invariant under
every permutation of the variables and its coefficients vanish above some total degree. -/
theorem mem_range_toMvPowerSeries_iff {f : MvPowerSeries ℕ R} :
    f ∈ (toMvPowerSeries R).range ↔
      f.IsSymmetric ∧ ∃ N : ℕ, ∀ s : ℕ →₀ ℕ, N < s.degree → MvPowerSeries.coeff s f = 0 := by
  constructor
  · intro h
    obtain ⟨x, rfl⟩ := (AlgHom.mem_range _).mp h
    refine ⟨isSymmetric_toMvPowerSeries x, ?_⟩
    rw [← toMvPowerSeries_toQuasisymmetricFunction]
    exact QuasisymmetricFunction.exists_forall_coeff_toMvPowerSeries_eq_zero _
  rintro ⟨hf, N, hN⟩
  rw [MvPowerSeries.isSymmetric_iff_coeff_mapDomain] at hf
  -- `f` is the combination of the `m_μ` with `|μ| ≤ N`, weighted by its sorted coefficients.
  refine (AlgHom.mem_range _).mpr ⟨∑ μ ∈ (Finset.range (N + 1)).sigma fun _ => Finset.univ,
    MvPowerSeries.coeff (partitionExponents μ) f • DirectSum.of _ μ.1 (stableMsymm R μ.2), ?_⟩
  ext s
  rw [map_sum, map_sum]
  refine (Finset.sum_congr rfl fun μ _ => by
    rw [map_smul, MvPowerSeries.coeff_smul, coeff_toMvPowerSeries_of_stableMsymm]).trans ?_
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_sigma, Finset.mem_range,
    Finset.mem_univ, and_true]
  split_ifs with hs
  · obtain ⟨e, he⟩ := exists_perm_mapDomain_eq_of_sigma_eq
      (sigma_mk_weightPartition_partitionExponents ⟨s.degree, weightPartition s rfl⟩)
    conv_rhs => rw [← he]
    rw [hf]
  · exact (hN s (by omega)).symm

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- **The coefficients of the power series of a symmetric function are its monomial coordinates**:
the coefficient at `s` is the coordinate at the partition of the nonzero exponents of `s`. -/
theorem coeff_toMvPowerSeries (x : SymmetricFunction R) (s : ℕ →₀ ℕ) :
    MvPowerSeries.coeff s (toMvPowerSeries R x) =
      (monomialBasis R).repr x ⟨s.degree, weightPartition s rfl⟩ := by
  obtain ⟨d, t, rfl⟩ := Finsupp.exists_embDomain_finValEmbedding_eq s
  rw [sigma_mk_weightPartition_embDomain, coeff_embDomain_toMvPowerSeries, coeff_specialization]

end CommRing

/-- **The power series of a symmetric function is natural in the coefficients**: changing the
coefficients of a symmetric function changes the coefficients of its power series. -/
@[simp]
theorem toMvPowerSeries_map {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (x : SymmetricFunction R) :
    toMvPowerSeries S (map f x) = MvPowerSeries.map f (toMvPowerSeries R x) := by
  ext s
  obtain ⟨d, t, rfl⟩ := Finsupp.exists_embDomain_finValEmbedding_eq s
  rw [MvPowerSeries.coeff_map, coeff_embDomain_toMvPowerSeries, coeff_embDomain_toMvPowerSeries,
    specialization_map, coeff_map]

end SymmetricFunction

end TauCeti
