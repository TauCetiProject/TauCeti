/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Completion
public import TauCeti.RingTheory.GradedAlgebra.DirectSum
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.MvPowerSeries

/-!
# The completion of the ring of symmetric functions

The ring `Λ_R = ⨁ₙ Λⁿ` of symmetric functions over a commutative semiring `R` only contains finite
sums of homogeneous symmetric functions. Generating series such as `Ω = Σₙ hₙ` or `Σₙ eₙ` need
infinitely many degrees at once. They live in the **completion** `Λ̂_R`, the formal sums `Σₙ fₙ`
with `fₙ` a symmetric function of degree `n`, multiplied by convolution:
`(f g)ₙ = Σ_(i + j = n) fᵢ gⱼ`, each product computed in `Λ_R`. This is the completion of the
graded algebra `Λ_R` along its grading by the summands `Λⁿ`, so it is defined as
`TauCeti.gradedCompletion` of the summand grading `DirectSum.summand`: the power series over
`Λ_R` whose coefficient of index `n` lies in `Λⁿ`, with the Cauchy product. Its algebra structure
is that of a subalgebra. The generic comparison map `TauCeti.toGradedCompletion` embeds `Λ_R` in
`Λ̂_R` (`TauCeti.toGradedCompletion_injective`), with image the sums with finitely many nonzero
terms (`TauCeti.mem_range_toGradedCompletion_iff`).

As `Λ_R` is the ring of symmetric power series of bounded degree in the variables `x₀, x₁, …`,
the completion is the ring of all symmetric power series. The formal sum `Σₙ fₙ` goes to the power
series whose homogeneous component of degree `n` is the power series of `fₙ`
(`TauCeti.CompletedSymmetricFunction.homogeneousComponent_toMvPowerSeries`). This algebra
homomorphism extends that of `Λ_R`, is injective, and its image is the subalgebra of all power
series that are invariant under every permutation of the variables, with no bound on the degree
(`TauCeti.CompletedSymmetricFunction.range_toMvPowerSeries`).

Over a commutative ring, an element of `Λ̂_R` is a unit exactly when its component of degree `0` is
a unit of `Λ_R` (`TauCeti.CompletedSymmetricFunction.isUnit_iff_isUnit_coeff_zero`). For instance,
over a nontrivial `R`, `1 - h₁ = 1 - x₀ - x₁ - ⋯` is not a unit of `Λ_R`, since its inverse power
series `Σₙ h₁ⁿ` has unbounded degree, but it is a unit of `Λ̂_R`.

## Main definitions

* `TauCeti.CompletedSymmetricFunction R`: the completion `Λ̂_R`, the formal sums of symmetric
  functions of each degree. It is a commutative `R`-algebra, and a commutative ring when `R` is
  one.
* `TauCeti.CompletedSymmetricFunction.toMvPowerSeries R`: the algebra homomorphism
  `Λ̂_R →ₐ[R] R⟦x₀, x₁, …⟧`.

## Main results

* `TauCeti.CompletedSymmetricFunction.toMvPowerSeries_injective`,
  `TauCeti.CompletedSymmetricFunction.range_toMvPowerSeries`: `Λ̂_R` is isomorphic to the algebra of
  symmetric power series in the variables `ℕ`.
* `TauCeti.CompletedSymmetricFunction.toMvPowerSeries_toGradedCompletion`: the power series map of
  `Λ̂_R` extends that of `Λ_R`.
* `TauCeti.CompletedSymmetricFunction.isUnit_iff_isUnit_coeff_zero`: the unit criterion.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 2: the graded ring `Λ` and its generating functions, infinite sums of homogeneous
  symmetric functions.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, arXiv:1409.8356, Section 2.1: `Λ`
  as the symmetric power series of bounded degree, inside the ring of all symmetric power series.
-/

public section

open DirectSum Finset

namespace TauCeti

section CommSemiring

variable (R : Type*) [CommSemiring R]

/-- **The completion of the ring of symmetric functions** `Λ̂_R`: the formal sums `Σₙ fₙ` in which
`fₙ` is a symmetric function of degree `n`, multiplied by convolution. It is the completion
`TauCeti.gradedCompletion` of `Λ_R` along its grading by the summands `Λⁿ`: the power series over
`Λ_R` whose coefficient of index `n` lies in `Λⁿ`, with the Cauchy product. It is the ring of all
symmetric power series in the variables `ℕ`
(`TauCeti.CompletedSymmetricFunction.range_toMvPowerSeries`). -/
abbrev CompletedSymmetricFunction : Type _ :=
  gradedCompletion (summand R fun n => stableSymmetricSubmodule R n)

namespace CompletedSymmetricFunction

variable {R}

/-! ### The power series of an element of the completion -/

/-- The power series of the component of degree `n` of an element of the completion has no
coefficient outside degree `n`. -/
private theorem coeff_toMvPowerSeries_coeff_of_degree_ne (f : CompletedSymmetricFunction R)
    {n : ℕ} {s : ℕ →₀ ℕ} (hs : s.degree ≠ n) : MvPowerSeries.coeff s
      (SymmetricFunction.toMvPowerSeries R (PowerSeries.coeff n (f : PowerSeries _))) = 0 := by
  obtain ⟨y, hy⟩ := mem_summand.mp ((mem_gradedCompletion_iff _).mp f.property n)
  rw [← hy, SymmetricFunction.coeff_toMvPowerSeries_eq_of_degree, of_eq_of_ne _ _ _ hs,
    map_zero, map_zero, map_zero]

/-- Implementation of `TauCeti.CompletedSymmetricFunction.toMvPowerSeries`: the coefficient at `s`
is that of the power series of the component of degree `|s|`. -/
private noncomputable def toMvPowerSeriesFun (f : CompletedSymmetricFunction R) :
    MvPowerSeries ℕ R :=
  fun s => MvPowerSeries.coeff s
    (SymmetricFunction.toMvPowerSeries R (PowerSeries.coeff s.degree (f : PowerSeries _)))

/-- A power series is a function on exponent vectors, and its coefficient at `s` is its value at
`s`, so the coefficients of `toMvPowerSeriesFun f` are its defining values. -/
private theorem coeff_toMvPowerSeriesFun (f : CompletedSymmetricFunction R) (s : ℕ →₀ ℕ) :
    MvPowerSeries.coeff s (toMvPowerSeriesFun f) = MvPowerSeries.coeff s
      (SymmetricFunction.toMvPowerSeries R (PowerSeries.coeff s.degree (f : PowerSeries _))) :=
  rfl

/-- The formal sum of the homogeneous components of a symmetric function has the same power
series. -/
private theorem toMvPowerSeriesFun_toGradedCompletion (x : SymmetricFunction R) :
    toMvPowerSeriesFun (toGradedCompletion _ x) = SymmetricFunction.toMvPowerSeries R x := by
  ext s
  rw [coeff_toMvPowerSeriesFun, coe_toGradedCompletion_apply, coeff_gradedComponentSeries,
    coe_decompose_summand, ← SymmetricFunction.coeff_toMvPowerSeries_eq_of_degree]

/-- The power series map turns the convolution into the product of power series: in the
coefficient at `s` of the product, only the components of degrees `|a|` and `|b|` contribute to the
term of each splitting `s = a + b`. -/
private theorem toMvPowerSeriesFun_mul (f g : CompletedSymmetricFunction R) :
    toMvPowerSeriesFun (f * g) = toMvPowerSeriesFun f * toMvPowerSeriesFun g := by
  classical
  ext s
  simp only [coeff_toMvPowerSeriesFun, Subalgebra.coe_mul, PowerSeries.coeff_mul, map_sum,
    map_mul, MvPowerSeries.coeff_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hdeg := congrArg Finsupp.degree (mem_antidiagonal.mp hq)
  rw [map_add] at hdeg
  refine Finset.sum_eq_single_of_mem (q.1.degree, q.2.degree) (mem_antidiagonal.mpr hdeg)
    fun p hp hne => ?_
  have hp1 : q.1.degree ≠ p.1 := fun h => hne <| by
    rw [mem_antidiagonal] at hp
    exact Prod.ext h.symm (by dsimp only; omega)
  rw [coeff_toMvPowerSeries_coeff_of_degree_ne f hp1, zero_mul]

variable (R) in
/-- **The power series of an element of the completion**: the algebra homomorphism from `Λ̂_R` to
the power series in the variables `x₀, x₁, …` whose homogeneous component of degree `n` is the
power series of the component of degree `n`
(`TauCeti.CompletedSymmetricFunction.homogeneousComponent_toMvPowerSeries`). -/
noncomputable def toMvPowerSeries : CompletedSymmetricFunction R →ₐ[R] MvPowerSeries ℕ R where
  toFun := toMvPowerSeriesFun
  map_one' := by
    rw [← map_one (toGradedCompletion (summand R fun n => stableSymmetricSubmodule R n)),
      toMvPowerSeriesFun_toGradedCompletion, map_one]
  map_mul' := toMvPowerSeriesFun_mul
  map_zero' := by
    ext s
    rw [coeff_toMvPowerSeriesFun, ZeroMemClass.coe_zero, map_zero, map_zero, map_zero]
  map_add' f g := by
    ext s
    simp only [coeff_toMvPowerSeriesFun, Subalgebra.coe_add, map_add]
  commutes' r := by
    rw [← AlgHom.commutes (toGradedCompletion (summand R fun n => stableSymmetricSubmodule R n)),
      toMvPowerSeriesFun_toGradedCompletion, AlgHom.commutes]

/-- **The coefficients of the power series of an element of the completion**: the coefficient at
`s` is that of the power series of the component of degree `|s|`. -/
theorem coeff_toMvPowerSeries (f : CompletedSymmetricFunction R) (s : ℕ →₀ ℕ) :
    MvPowerSeries.coeff s (toMvPowerSeries R f) = MvPowerSeries.coeff s
      (SymmetricFunction.toMvPowerSeries R (PowerSeries.coeff s.degree (f : PowerSeries _))) :=
  coeff_toMvPowerSeriesFun f s

/-- **The homogeneous components of the power series of an element of the completion** are the
power series of its components. -/
@[simp]
theorem homogeneousComponent_toMvPowerSeries (n : ℕ) (f : CompletedSymmetricFunction R) :
    MvPowerSeries.homogeneousComponent n (toMvPowerSeries R f) =
      SymmetricFunction.toMvPowerSeries R (PowerSeries.coeff n (f : PowerSeries _)) := by
  ext s
  rw [MvPowerSeries.coeff_homogeneousComponent, coeff_toMvPowerSeries]
  split_ifs with h
  · rw [h]
  · exact (coeff_toMvPowerSeries_coeff_of_degree_ne f h).symm

/-- **An element of the completion is determined by its power series.** -/
theorem toMvPowerSeries_injective : Function.Injective (toMvPowerSeries R) := fun f g h =>
  Subtype.ext <| PowerSeries.ext fun n => SymmetricFunction.toMvPowerSeries_injective <| by
    rw [← homogeneousComponent_toMvPowerSeries, h, homogeneousComponent_toMvPowerSeries]

/-- **The power series map of the completion extends that of `Λ_R`.** -/
@[simp]
theorem toMvPowerSeries_toGradedCompletion (x : SymmetricFunction R) :
    toMvPowerSeries R (toGradedCompletion _ x) = SymmetricFunction.toMvPowerSeries R x :=
  toMvPowerSeriesFun_toGradedCompletion x

/-- **The power series of an element of the completion is symmetric**: it is invariant under every
permutation of the variables `x₀, x₁, …`. -/
theorem isSymmetric_toMvPowerSeries (f : CompletedSymmetricFunction R) :
    (toMvPowerSeries R f).IsSymmetric := by
  rw [MvPowerSeries.isSymmetric_iff_coeff_mapDomain]
  intro e s
  rw [coeff_toMvPowerSeries, coeff_toMvPowerSeries, Finsupp.degree_mapDomain]
  exact MvPowerSeries.isSymmetric_iff_coeff_mapDomain.mp
    (SymmetricFunction.isSymmetric_toMvPowerSeries _) e s

/-- **The completion is the algebra of symmetric power series**: the image of the power series map
is the subalgebra of the power series in the variables `ℕ` that are invariant under every
permutation of the variables. Unlike for `Λ_R`, there is no bound on the degree. -/
theorem range_toMvPowerSeries :
    (toMvPowerSeries R).range = MvPowerSeries.symmetricSubalgebra ℕ R := by
  refine le_antisymm (fun F hF => ?_) fun F hF => ?_
  · obtain ⟨f, rfl⟩ := (AlgHom.mem_range _).mp hF
    exact (MvPowerSeries.mem_symmetricSubalgebra _).mpr (isSymmetric_toMvPowerSeries f)
  -- Each homogeneous component of `F` is symmetric of bounded degree, so it comes from `Λ_R`.
  have h (n : ℕ) : MvPowerSeries.homogeneousComponent n F ∈
      (SymmetricFunction.toMvPowerSeries R).range :=
    SymmetricFunction.mem_range_toMvPowerSeries_iff.mpr
      ⟨((MvPowerSeries.mem_symmetricSubalgebra F).mp hF).homogeneousComponent n, n,
        fun s hs => by rw [MvPowerSeries.coeff_homogeneousComponent, ite_eq_right hs.ne']⟩
  choose x hx using fun n => (AlgHom.mem_range _).mp (h n)
  refine (AlgHom.mem_range _).mpr ⟨⟨PowerSeries.mk fun n => of _ n (x n n),
    (mem_gradedCompletion_iff _).mpr fun n => by
      rw [PowerSeries.coeff_mk]
      exact of_mem_summand n _⟩, MvPowerSeries.ext fun s => ?_⟩
  rw [coeff_toMvPowerSeries, PowerSeries.coeff_mk,
    ← SymmetricFunction.homogeneousComponent_toMvPowerSeries, hx,
    MvPowerSeries.coeff_homogeneousComponent, MvPowerSeries.coeff_homogeneousComponent,
    ite_eq_left rfl, ite_eq_left rfl]

end CompletedSymmetricFunction

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

namespace CompletedSymmetricFunction

/-- **The unit criterion through the power series**: an element of the completion is a unit
exactly when the constant term of its power series is a unit. -/
theorem isUnit_iff_isUnit_constantCoeff {f : CompletedSymmetricFunction R} :
    IsUnit f ↔ IsUnit (MvPowerSeries.constantCoeff (toMvPowerSeries R f)) := by
  refine ⟨fun h => (h.map (toMvPowerSeries R)).map MvPowerSeries.constantCoeff, fun h => ?_⟩
  obtain ⟨u, hu⟩ := MvPowerSeries.isUnit_iff_constantCoeff.mpr h
  -- The inverse power series is symmetric, so it comes from the completion.
  have hinv : (↑u⁻¹ : MvPowerSeries ℕ R) ∈ (toMvPowerSeries R).range := by
    rw [range_toMvPowerSeries, MvPowerSeries.mem_symmetricSubalgebra]
    have hf := isSymmetric_toMvPowerSeries f
    rw [← hu] at hf
    exact hf.of_mul_eq_one u.mul_inv
  obtain ⟨g, hg⟩ := (AlgHom.mem_range _).mp hinv
  refine IsUnit.of_mul_eq_one g (toMvPowerSeries_injective ?_)
  rw [map_mul, hg, ← hu, u.mul_inv, map_one]

/-- **The unit criterion**: an element of the completion is a unit exactly when its component of
degree `0` is a unit of `Λ_R`. -/
theorem isUnit_iff_isUnit_coeff_zero {f : CompletedSymmetricFunction R} :
    IsUnit f ↔ IsUnit (PowerSeries.coeff 0 (f : PowerSeries (SymmetricFunction R))) := by
  have h : SymmetricFunction.toMvPowerSeries R (PowerSeries.coeff 0 (f : PowerSeries _)) =
      MvPowerSeries.C (MvPowerSeries.constantCoeff (toMvPowerSeries R f)) := by
    rw [← homogeneousComponent_toMvPowerSeries, MvPowerSeries.homogeneousComponent_zero]
  rw [isUnit_iff_isUnit_constantCoeff]
  refine ⟨fun hc => ?_, fun hu => ?_⟩
  · have hof : PowerSeries.coeff 0 (f : PowerSeries (SymmetricFunction R)) =
        algebraMap R _ (MvPowerSeries.constantCoeff (toMvPowerSeries R f)) :=
      SymmetricFunction.toMvPowerSeries_injective <| by
        rw [h, AlgHom.commutes, MvPowerSeries.c_eq_algebraMap]
    rw [hof]
    exact hc.map _
  · simpa only [h, MvPowerSeries.constantCoeff_C] using
      (hu.map (SymmetricFunction.toMvPowerSeries R)).map MvPowerSeries.constantCoeff

end CompletedSymmetricFunction

end CommRing

end TauCeti
