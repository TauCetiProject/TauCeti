/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Monomial
public import TauCeti.RingTheory.MvPowerSeries.Rename
public import TauCeti.RingTheory.MvPowerSeries.Symmetric

/-!
# The symmetric functions as symmetric power series

A symmetric function over a commutative semiring `R` is a compatible family of symmetric
polynomials, one in each finite alphabet `Fin d`. Reading all of them at once gives a power series
in the countably many variables `x₀, x₁, …`: its coefficient at an exponent vector `s : ℕ →₀ ℕ` is
the coefficient of the same monomial in the specialization to any alphabet `Fin d` containing the
support of `s`. The compatibility of the specializations is what makes this independent of `d`.
This is the classical description of `Λ_R` as the ring of symmetric power series of bounded degree.

The map is the algebra homomorphism `TauCeti.SymmetricFunction.toMvPowerSeries R`. It is
characterized by `TauCeti.SymmetricFunction.killCompl_toMvPowerSeries`: setting the variables
`x_d, x_(d+1), …` to zero turns it into the specialization to `d` variables. Since a power series in
the variables `ℕ` is determined by these restrictions
(`MvPowerSeries.ext_killCompl_finValEmbedding`), the algebra laws of the power series map are those
of the specializations.

The map is injective, since the specializations detect equality. Its image is the set of power
series that are symmetric (`MvPowerSeries.IsSymmetric`: invariant under every permutation of the
variables) and of bounded degree (all coefficients vanish above some total degree). A symmetric
power series of bounded degree is the finite combination of the monomial symmetric functions `m_μ`
with its own coefficients at the sorted monomials, since `m_μ` becomes the sum of the monomials
whose nonzero exponents are the parts of `μ`
(`TauCeti.SymmetricFunction.coeff_toMvPowerSeries_of_stableMsymm`). Over a commutative ring the
coefficients of the power series of `x` are therefore the coordinates of `x` in the monomial basis
(`TauCeti.SymmetricFunction.coeff_toMvPowerSeries`).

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
* `TauCeti.SymmetricFunction.toMvPowerSeries_injective`: the map is injective.
* `TauCeti.SymmetricFunction.isSymmetric_toMvPowerSeries`,
  `TauCeti.SymmetricFunction.homogeneousComponent_toMvPowerSeries`: the image is symmetric, and the
  map preserves homogeneous components.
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

/-- The coefficient of a monomial in a specialization depends only on the monomial, read in the
variables `ℕ`, and not on the alphabet. -/
private theorem coeff_specialization_eq_of_embDomain_eq {d e : ℕ} (x : SymmetricFunction R)
    {s : Fin d →₀ ℕ} {t : Fin e →₀ ℕ}
    (h : s.embDomain Fin.valEmbedding = t.embDomain Fin.valEmbedding) :
    (specialization R d x).coeff s = (specialization R e x).coeff t := by
  rw [← killCompl_specialization (le_max_left d e) x,
    ← killCompl_specialization (le_max_right d e) x, coeff_killCompl, coeff_killCompl]
  congr 1
  refine Finsupp.embDomain_injective (Fin.valEmbedding (n := max d e)) ?_
  have hval {k : ℕ} (hk : k ≤ max d e) :
      ⇑(Fin.valEmbedding (n := max d e)) ∘ Fin.castLE hk = Fin.valEmbedding :=
    funext fun i => Fin.val_castLE hk i
  simp only [Finsupp.embDomain_eq_mapDomain, ← Finsupp.mapDomain_comp, hval] at h ⊢
  exact h

/-- Implementation of `TauCeti.SymmetricFunction.toMvPowerSeries`: the coefficient at `s` is read in
the specialization to the smallest initial segment of `ℕ` containing the support of `s`. -/
private noncomputable def toMvPowerSeriesFun (x : SymmetricFunction R) : MvPowerSeries ℕ R :=
  fun s => (specialization R (s.support.sup (· + 1)) x).coeff
    (s.comapDomain Fin.valEmbedding Fin.valEmbedding.injective.injOn)

/-- A power series is a function on exponent vectors, and its coefficient at `s` is its value at
`s`, so the coefficients of `toMvPowerSeriesFun x` are its defining values. -/
private theorem coeff_toMvPowerSeriesFun (x : SymmetricFunction R) (s : ℕ →₀ ℕ) :
    MvPowerSeries.coeff s (toMvPowerSeriesFun x) =
      (specialization R (s.support.sup (· + 1)) x).coeff
        (s.comapDomain Fin.valEmbedding Fin.valEmbedding.injective.injOn) :=
  rfl

private theorem coeff_embDomain_toMvPowerSeriesFun {d : ℕ} (x : SymmetricFunction R)
    (t : Fin d →₀ ℕ) :
    MvPowerSeries.coeff (t.embDomain Fin.valEmbedding) (toMvPowerSeriesFun x) =
      (specialization R d x).coeff t := by
  rw [coeff_toMvPowerSeriesFun]
  refine coeff_specialization_eq_of_embDomain_eq x (Finsupp.embDomain_comapDomain ?_)
  intro i hi
  exact ⟨⟨i, Nat.lt_of_succ_le (Finset.le_sup (f := (· + 1)) hi)⟩, rfl⟩

private theorem killCompl_toMvPowerSeriesFun (d : ℕ) (x : SymmetricFunction R) :
    MvPowerSeries.killCompl Fin.valEmbedding (toMvPowerSeriesFun x) =
      (specialization R d x : MvPowerSeries (Fin d) R) := by
  ext t
  rw [MvPowerSeries.coeff_killCompl, coeff_embDomain_toMvPowerSeriesFun, MvPolynomial.coeff_coe]

variable (R) in
/-- **The power series of a symmetric function**: the algebra homomorphism from the ring `Λ_R` of
symmetric functions to the power series in the variables `x₀, x₁, …` whose coefficient at a
monomial is the coefficient of the same monomial in the specialization to any finite alphabet
containing its variables (`TauCeti.SymmetricFunction.coeff_embDomain_toMvPowerSeries`). -/
noncomputable def toMvPowerSeries : SymmetricFunction R →ₐ[R] MvPowerSeries ℕ R where
  toFun := toMvPowerSeriesFun
  map_one' := MvPowerSeries.ext_killCompl_finValEmbedding fun d => by
    rw [killCompl_toMvPowerSeriesFun, map_one, map_one, MvPolynomial.coe_one]
  map_mul' x y := MvPowerSeries.ext_killCompl_finValEmbedding fun d => by
    rw [map_mul, killCompl_toMvPowerSeriesFun, killCompl_toMvPowerSeriesFun,
      killCompl_toMvPowerSeriesFun, map_mul, MvPolynomial.coe_mul]
  map_zero' := MvPowerSeries.ext_killCompl_finValEmbedding fun d => by
    rw [killCompl_toMvPowerSeriesFun, map_zero, map_zero, MvPolynomial.coe_zero]
  map_add' x y := MvPowerSeries.ext_killCompl_finValEmbedding fun d => by
    rw [map_add, killCompl_toMvPowerSeriesFun, killCompl_toMvPowerSeriesFun,
      killCompl_toMvPowerSeriesFun, map_add, MvPolynomial.coe_add]
  commutes' r := MvPowerSeries.ext_killCompl_finValEmbedding fun d => by
    rw [killCompl_toMvPowerSeriesFun, AlgHom.commutes, AlgHom.commutes, MvPolynomial.algebraMap_eq,
      MvPolynomial.coe_C, MvPowerSeries.c_eq_algebraMap]

/-- **The power series of a symmetric function restricts to its specializations**: setting the
variables `x_d, x_(d+1), …` to zero gives the specialization to `d` variables. Together with
`MvPowerSeries.ext_killCompl_finValEmbedding` this characterizes the power series. -/
@[simp]
theorem killCompl_toMvPowerSeries (d : ℕ) (x : SymmetricFunction R) :
    MvPowerSeries.killCompl Fin.valEmbedding (toMvPowerSeries R x) =
      (specialization R d x : MvPowerSeries (Fin d) R) :=
  killCompl_toMvPowerSeriesFun d x

/-- **The coefficients of the power series of a symmetric function**: the coefficient at a
monomial in the variables `x₀, …, x_(d-1)` is its coefficient in the specialization to `d`
variables. -/
@[simp]
theorem coeff_embDomain_toMvPowerSeries {d : ℕ} (x : SymmetricFunction R) (t : Fin d →₀ ℕ) :
    MvPowerSeries.coeff (t.embDomain Fin.valEmbedding) (toMvPowerSeries R x) =
      (specialization R d x).coeff t :=
  coeff_embDomain_toMvPowerSeriesFun x t

/-- **A symmetric function is determined by its power series.** -/
theorem toMvPowerSeries_injective : Function.Injective (toMvPowerSeries R) := fun x y h =>
  ext_specialization fun d => MvPolynomial.coe_injective _ _ <| by
    rw [← killCompl_toMvPowerSeries, h, killCompl_toMvPowerSeries]

/-- Every exponent vector supported in `{0, …, d - 1}` is read off an exponent vector on
`Fin d`. -/
private theorem exists_embDomain_eq (s : ℕ →₀ ℕ) {d : ℕ} (hd : s.support ⊆ Finset.range d) :
    ∃ t : Fin d →₀ ℕ, t.embDomain Fin.valEmbedding = s :=
  ⟨_, Finsupp.embDomain_comapDomain fun i hi => ⟨⟨i, Finset.mem_range.mp (hd hi)⟩, rfl⟩⟩

/-! ### The partition of the exponents as an index of the monomial basis

The monomial basis of `Λ_R` is indexed by `Σ n, n.Partition`, and the monomial `s` contributes to
the basis vector `⟨s.degree, weightPartition s rfl⟩`. The following lemmas move this index along
the dependent equality of degrees. -/

private theorem sigma_mk_weightPartition_eq {α : Type*} [DecidableEq α] (s : α →₀ ℕ) {n : ℕ}
    (h : s.degree = n) :
    (⟨s.degree, weightPartition s rfl⟩ : Σ n : ℕ, n.Partition) = ⟨n, weightPartition s h⟩ := by
  subst h
  rfl

private theorem sigma_mk_weightPartition_mapDomain {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (s : α →₀ ℕ) :
    (⟨(s.mapDomain f).degree, weightPartition (s.mapDomain f) rfl⟩ : Σ n : ℕ, n.Partition) =
      ⟨s.degree, weightPartition s rfl⟩ := by
  rw [sigma_mk_weightPartition_eq _ (Finsupp.degree_mapDomain f s), weightPartition_mapDomain hf]

private theorem sigma_mk_weightPartition_embDomain {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) (s : α →₀ ℕ) :
    (⟨(s.embDomain f).degree, weightPartition (s.embDomain f) rfl⟩ : Σ n : ℕ, n.Partition) =
      ⟨s.degree, weightPartition s rfl⟩ := by
  have h := sigma_mk_weightPartition_mapDomain f.injective s
  rw [← Finsupp.embDomain_eq_mapDomain] at h
  exact h

private theorem exists_perm_mapDomain_eq_of_sigma_eq {α : Type*} [DecidableEq α]
    {s₁ s₂ : α →₀ ℕ}
    (h : (⟨s₁.degree, weightPartition s₁ rfl⟩ : Σ n : ℕ, n.Partition) =
      ⟨s₂.degree, weightPartition s₂ rfl⟩) :
    ∃ e : Equiv.Perm α, s₁.mapDomain e = s₂ := by
  have hdeg : s₁.degree = s₂.degree := congrArg Sigma.fst h
  rw [sigma_mk_weightPartition_eq s₁ hdeg] at h
  exact exists_perm_mapDomain_eq_of_weightPartition_eq hdeg rfl (sigma_mk_injective h)

/-! ### The image -/

/-- **The power series of a symmetric function is symmetric**: its coefficients at two monomials
that differ by a permutation of the variables are the coefficients, in one finite alphabet, of two
monomials that differ by a permutation of that alphabet. -/
theorem isSymmetric_toMvPowerSeries (x : SymmetricFunction R) :
    (toMvPowerSeries R x).IsSymmetric := by
  rw [MvPowerSeries.isSymmetric_iff_coeff_mapDomain]
  intro e s
  obtain ⟨d, hd⟩ := Finset.exists_nat_subset_range (s.support ∪ (s.mapDomain e).support)
  obtain ⟨t₁, ht₁⟩ := exists_embDomain_eq s (Finset.union_subset_left hd)
  obtain ⟨t₂, ht₂⟩ := exists_embDomain_eq (s.mapDomain e) (Finset.union_subset_right hd)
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
  ext s
  obtain ⟨d, hd⟩ := Finset.exists_nat_subset_range s.support
  obtain ⟨t, rfl⟩ := exists_embDomain_eq s hd
  rw [MvPowerSeries.coeff_homogeneousComponent, coeff_embDomain_toMvPowerSeries,
    coeff_embDomain_toMvPowerSeries, specialization_of, ← homogeneousComponent_specialization,
    coeff_homogeneousComponent, Finsupp.embDomain_eq_mapDomain, Finsupp.degree_mapDomain]

/-- The power series of a symmetric function has bounded degree. -/
private theorem exists_degree_bound_toMvPowerSeries (x : SymmetricFunction R) :
    ∃ N : ℕ, ∀ s : ℕ →₀ ℕ, N < s.degree → MvPowerSeries.coeff s (toMvPowerSeries R x) = 0 := by
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0, fun s _ => by rw [map_zero, map_zero]⟩
  | of n f =>
    refine ⟨n, fun s hs => ?_⟩
    have h := congrArg (MvPowerSeries.coeff s)
      (homogeneousComponent_toMvPowerSeries s.degree (DirectSum.of _ n f))
    simpa only [MvPowerSeries.coeff_homogeneousComponent, ↓reduceIte,
      DirectSum.of_eq_of_ne _ _ _ hs.ne', map_zero] using h
  | add x y hx hy =>
    obtain ⟨N₁, h₁⟩ := hx
    obtain ⟨N₂, h₂⟩ := hy
    refine ⟨max N₁ N₂, fun s hs => ?_⟩
    rw [map_add, map_add, h₁ s (lt_of_le_of_lt (le_max_left _ _) hs),
      h₂ s (lt_of_le_of_lt (le_max_right _ _) hs), add_zero]

/-- **The power series of a monomial symmetric function** `m_μ` is the sum of the monomials whose
nonzero exponents are the parts of `μ`: its coefficient at `s` is `1` when the partition of the
exponents of `s` is `μ`, and `0` otherwise. -/
@[simp]
theorem coeff_toMvPowerSeries_of_stableMsymm {n : ℕ} (ν : n.Partition) (s : ℕ →₀ ℕ) :
    MvPowerSeries.coeff s (toMvPowerSeries R (DirectSum.of _ n (stableMsymm R ν))) =
      if (⟨s.degree, weightPartition s rfl⟩ : Σ n : ℕ, n.Partition) = ⟨n, ν⟩ then 1 else 0 := by
  obtain ⟨d, hd⟩ := Finset.exists_nat_subset_range s.support
  obtain ⟨t, rfl⟩ := exists_embDomain_eq s hd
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
  · rintro ⟨x, rfl⟩
    exact ⟨isSymmetric_toMvPowerSeries x, exists_degree_bound_toMvPowerSeries x⟩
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
  obtain ⟨d, hd⟩ := Finset.exists_nat_subset_range s.support
  obtain ⟨t, rfl⟩ := exists_embDomain_eq s hd
  rw [sigma_mk_weightPartition_embDomain, coeff_embDomain_toMvPowerSeries, coeff_specialization]

end CommRing

/-- **The power series of a symmetric function is natural in the coefficients**: changing the
coefficients of a symmetric function changes the coefficients of its power series. -/
@[simp]
theorem toMvPowerSeries_map {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (x : SymmetricFunction R) :
    toMvPowerSeries S (map f x) = MvPowerSeries.map f (toMvPowerSeries R x) := by
  ext s
  obtain ⟨d, hd⟩ := Finset.exists_nat_subset_range s.support
  obtain ⟨t, rfl⟩ := exists_embDomain_eq s hd
  rw [MvPowerSeries.coeff_map, coeff_embDomain_toMvPowerSeries, coeff_embDomain_toMvPowerSeries,
    specialization_map, coeff_map]

end SymmetricFunction

end TauCeti
