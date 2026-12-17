/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Algebra
public import TauCeti.RingTheory.MvPowerSeries.Quasisymmetric
import TauCeti.Data.Finsupp.Fin
import TauCeti.RingTheory.MvPowerSeries.Basic
import TauCeti.RingTheory.MvPowerSeries.InitialSegment
import TauCeti.RingTheory.MvPowerSeries.Rename

/-!
# The quasisymmetric functions as quasisymmetric power series

A quasisymmetric function over a commutative semiring `R` is a compatible family of quasisymmetric
polynomials, one in each finite alphabet `Fin d`. Reading all of them at once gives a power series
in the countably many variables `x₀, x₁, …`: its coefficient at an exponent vector `s : ℕ →₀ ℕ` is
the coefficient of the same monomial in the specialization to any alphabet `Fin d` containing the
support of `s`. This is the classical description of `QSym_R` as the ring of quasisymmetric power
series of bounded degree.

The map is the algebra homomorphism `TauCeti.QuasisymmetricFunction.toMvPowerSeries R`, the lift
(`MvPowerSeries.liftFin`) of the specializations. It is characterized by
`TauCeti.QuasisymmetricFunction.killCompl_toMvPowerSeries`: setting the variables
`x_d, x_(d+1), …` to zero turns it into the specialization to `d` variables. It is injective, since
the specializations detect equality, and its image is the set of power series that are
quasisymmetric (`MvPowerSeries.IsQuasisymmetric`) and of bounded degree (all coefficients vanish
above some total degree). The power series of the monomial quasisymmetric function `M_α` is the sum
of the monomials of composition `α`, so a quasisymmetric power series of bounded degree is the
finite combination of the `M_α` with its own coefficients at the monomials
`x₀^(a_0) ⋯ x_(k-1)^(a_(k-1))`.

The corresponding map for the symmetric functions, `TauCeti.SymmetricFunction.toMvPowerSeries`, is
the composite with the inclusion `ι : Λ_R → QSym_R`.

Bounded degree cannot be dropped: over a nontrivial `R`, `∏ᵢ (1 + xᵢ)` is quasisymmetric, but has a
nonzero homogeneous component in every degree.

## Main definitions

* `TauCeti.QuasisymmetricFunction.toMvPowerSeries R`: the algebra homomorphism
  `QSym_R →ₐ[R] R⟦x₀, x₁, …⟧`.

## Main results

* `TauCeti.QuasisymmetricFunction.killCompl_toMvPowerSeries`,
  `TauCeti.QuasisymmetricFunction.coeff_embDomain_toMvPowerSeries`: the power series restricts to
  every specialization.
* `TauCeti.QuasisymmetricFunction.toMvPowerSeries_injective`: the map is injective.
* `TauCeti.QuasisymmetricFunction.isQuasisymmetric_toMvPowerSeries`,
  `TauCeti.QuasisymmetricFunction.homogeneousComponent_toMvPowerSeries`: the image is
  quasisymmetric, and the map preserves homogeneous components.
* `TauCeti.QuasisymmetricFunction.coeff_toMvPowerSeries_of_stableMonomialQuasisymmetric`: the
  power series of `M_α` is the sum of the monomials of composition `α`.
* `TauCeti.QuasisymmetricFunction.mem_range_toMvPowerSeries_iff`: **the image is the set of
  quasisymmetric power series of bounded degree.**

## References

* I. M. Gessel, *Multipartite P-partitions and inner products of skew Schur functions*,
  Contemporary Mathematics 34 (1984), where quasisymmetric functions are power series.
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.19.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, arXiv:1409.8356, Section 5.1:
  `QSym` as the quasisymmetric power series of bounded degree.
-/

public section

namespace TauCeti

open MvPolynomial

namespace QuasisymmetricFunction

variable {R : Type*} [CommSemiring R] {n : ℕ}

variable (R) in
/-- **The power series of a quasisymmetric function**: the algebra homomorphism from the ring
`QSym_R` of quasisymmetric functions to the power series in the variables `x₀, x₁, …` whose
coefficient at a monomial is the coefficient of the same monomial in the specialization to any
finite alphabet containing its variables
(`TauCeti.QuasisymmetricFunction.coeff_embDomain_toMvPowerSeries`). -/
noncomputable def toMvPowerSeries : QuasisymmetricFunction R →ₐ[R] MvPowerSeries ℕ R :=
  MvPowerSeries.liftFin (fun d => (coeToMvPowerSeries.algHom R).comp (specialization R d))
    fun d e h => AlgHom.ext fun x => by
      simp only [AlgHom.comp_apply, coeToMvPowerSeries.algHom_self_apply,
        MvPowerSeries.killCompl_coe, Fin.coe_castLEEmb, killCompl_specialization h]

/-- **The power series of a quasisymmetric function restricts to its specializations**: setting the
variables `x_d, x_(d+1), …` to zero gives the specialization to `d` variables. Together with
`MvPowerSeries.ext_killCompl_finValEmbedding` this characterizes the power series. -/
@[simp]
theorem killCompl_toMvPowerSeries (d : ℕ) (x : QuasisymmetricFunction R) :
    MvPowerSeries.killCompl Fin.valEmbedding (toMvPowerSeries R x) =
      (specialization R d x : MvPowerSeries (Fin d) R) := by
  rw [toMvPowerSeries, MvPowerSeries.killCompl_liftFin, AlgHom.comp_apply,
    coeToMvPowerSeries.algHom_self_apply]

/-- **The coefficients of the power series of a quasisymmetric function**: the coefficient at a
monomial in the variables `x₀, …, x_(d-1)` is its coefficient in the specialization to `d`
variables. -/
@[simp]
theorem coeff_embDomain_toMvPowerSeries {d : ℕ} (x : QuasisymmetricFunction R) (t : Fin d →₀ ℕ) :
    MvPowerSeries.coeff (t.embDomain Fin.valEmbedding) (toMvPowerSeries R x) =
      (specialization R d x).coeff t := by
  rw [← MvPowerSeries.coeff_killCompl, killCompl_toMvPowerSeries, coeff_coe]

/-- **A quasisymmetric function is determined by its power series.** -/
theorem toMvPowerSeries_injective : Function.Injective (toMvPowerSeries R) := fun x y h =>
  ext_specialization fun d => coe_injective _ _ <| by
    rw [← killCompl_toMvPowerSeries, h, killCompl_toMvPowerSeries]

/-! ### The image -/

/-- **The power series of a quasisymmetric function is quasisymmetric.** -/
theorem isQuasisymmetric_toMvPowerSeries (x : QuasisymmetricFunction R) :
    (toMvPowerSeries R x).IsQuasisymmetric :=
  MvPowerSeries.isQuasisymmetric_iff_forall_killCompl_finValEmbedding.mpr fun d => by
    rw [killCompl_toMvPowerSeries, MvPowerSeries.isQuasisymmetric_coe]
    exact isQuasisymmetric_specialization d x

/-- **The power series of a quasisymmetric function has the same homogeneous components**: its
component of degree `n` is the power series of the component of `x` of degree `n`. -/
theorem homogeneousComponent_toMvPowerSeries (n : ℕ) (x : QuasisymmetricFunction R) :
    MvPowerSeries.homogeneousComponent n (toMvPowerSeries R x) =
      toMvPowerSeries R (DirectSum.of _ n (x n)) := by
  ext s
  obtain ⟨d, t, rfl⟩ := Finsupp.exists_embDomain_finValEmbedding_eq s
  rw [MvPowerSeries.coeff_homogeneousComponent, coeff_embDomain_toMvPowerSeries,
    coeff_embDomain_toMvPowerSeries, specialization_of, ← homogeneousComponent_specialization,
    coeff_homogeneousComponent, Finsupp.embDomain_eq_mapDomain, Finsupp.degree_mapDomain]

/-- **The coefficients of the power series of a quasisymmetric function by degree**: the coefficient
at `s` is that of the power series of the homogeneous component of degree `|s|`. -/
theorem coeff_toMvPowerSeries_eq_of_degree (x : QuasisymmetricFunction R) (s : ℕ →₀ ℕ) :
    MvPowerSeries.coeff s (toMvPowerSeries R x) =
      MvPowerSeries.coeff s (toMvPowerSeries R (DirectSum.of _ s.degree (x s.degree))) := by
  rw [← homogeneousComponent_toMvPowerSeries, MvPowerSeries.coeff_homogeneousComponent,
    ite_eq_left rfl]

/-- The power series of a quasisymmetric function has bounded degree. -/
private theorem exists_degree_bound_toMvPowerSeries (x : QuasisymmetricFunction R) :
    ∃ N : ℕ, ∀ s : ℕ →₀ ℕ, N < s.degree → MvPowerSeries.coeff s (toMvPowerSeries R x) = 0 := by
  classical
  refine ⟨(DFinsupp.support x).sup id, fun s hs => ?_⟩
  have hx : x s.degree = 0 := DFinsupp.notMem_support_iff.mp fun hmem =>
    hs.not_ge (Finset.le_sup (f := id) hmem)
  rw [coeff_toMvPowerSeries_eq_of_degree, hx, map_zero, map_zero, map_zero]

/-- **The power series of a monomial quasisymmetric function** `M_α` is the sum of the monomials of
composition `α`: its coefficient at `s` is `1` when the nonzero exponents of `s`, in the order of
the variables, are the parts of `α`, and `0` otherwise. -/
@[simp]
theorem coeff_toMvPowerSeries_of_stableMonomialQuasisymmetric (α : Composition n) (s : ℕ →₀ ℕ) :
    MvPowerSeries.coeff s (toMvPowerSeries R
        (DirectSum.of _ n (stableMonomialQuasisymmetric R α))) =
      if (⟨s.degree, Composition.ofFinsupp s rfl⟩ : Σ n : ℕ, Composition n) = ⟨n, α⟩
        then 1 else 0 := by
  obtain ⟨d, t, rfl⟩ := Finsupp.exists_embDomain_finValEmbedding_eq s
  rw [coeff_embDomain_toMvPowerSeries, specialization_of,
    stableQuasisymmetricProj_stableMonomialQuasisymmetric]
  by_cases h : (t.embDomain Fin.valEmbedding).degree = n
  · subst h
    rw [coeff_monomialQuasisymmetric_eq_ite_ofFinsupp α t
      (by rw [Finsupp.embDomain_eq_mapDomain, Finsupp.degree_mapDomain])]
    simp only [Finsupp.embDomain_eq_mapDomain, Sigma.mk.inj_iff, heq_eq_eq, true_and, eq_comm,
      Composition.ofFinsupp_mapDomain (f := Fin.valEmbedding) Fin.val_strictMono]
  · rw [ite_eq_right fun h' => h (congrArg Sigma.fst h'),
      (isHomogeneous_monomialQuasisymmetric α).coeff_eq_zero]
    rwa [Finsupp.embDomain_eq_mapDomain, Finsupp.degree_mapDomain] at h

/-- **The quasisymmetric functions are the quasisymmetric power series of bounded degree**: a power
series in the variables `ℕ` is the power series of a quasisymmetric function exactly when it is
quasisymmetric and its coefficients vanish above some total degree. -/
theorem mem_range_toMvPowerSeries_iff {f : MvPowerSeries ℕ R} :
    f ∈ (toMvPowerSeries R).range ↔
      f.IsQuasisymmetric ∧
        ∃ N : ℕ, ∀ s : ℕ →₀ ℕ, N < s.degree → MvPowerSeries.coeff s f = 0 := by
  constructor
  · intro h
    obtain ⟨x, rfl⟩ := (AlgHom.mem_range _).mp h
    exact ⟨isQuasisymmetric_toMvPowerSeries x, exists_degree_bound_toMvPowerSeries x⟩
  rintro ⟨hf, N, hN⟩
  -- `f` is the combination of the `M_α` with `|α| ≤ N`, weighted by its coefficients at the
  -- monomials of the compositions `α` in the first variables.
  refine (AlgHom.mem_range _).mpr ⟨∑ α ∈ (Finset.range (N + 1)).sigma fun _ => Finset.univ,
    MvPowerSeries.coeff (∑ i, Finsupp.single (Fin.valOrderEmb _ i) (α.2.blocksFun i)) f •
      DirectSum.of _ α.1 (stableMonomialQuasisymmetric R α.2), ?_⟩
  ext s
  simp only [map_sum, map_smul, smul_eq_mul, mul_ite, mul_one, mul_zero,
    coeff_toMvPowerSeries_of_stableMonomialQuasisymmetric, Finset.sum_ite_eq, Finset.mem_sigma,
    Finset.mem_range, Finset.mem_univ, and_true]
  split_ifs with hs
  · exact (hf.coeff_eq_coeff_sum_single_ofFinsupp rfl (Fin.valOrderEmb _)).symm
  · exact (hN s (by omega)).symm

end QuasisymmetricFunction

end TauCeti
