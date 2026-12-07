/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.MvPowerSeries

/-!
# The completion of the ring of symmetric functions

The ring `Λ_R = ⨁ₙ Λⁿ` of symmetric functions over a commutative semiring `R` only contains finite
sums of homogeneous symmetric functions. Generating series such as `Ω = Σₙ hₙ` or `Σₙ eₙ` need
infinitely many degrees at once. They live in the **completion** `Λ̂_R`, the families `(fₙ)ₙ` with
`fₙ` a symmetric function of degree `n`, multiplied by convolution:
`(f g)ₙ = Σ_(i + j = n) fᵢ gⱼ`, each product computed by the graded multiplication of `Λ_R`
(`TauCeti.CompletedSymmetricFunction.mul_apply`).

As `Λ_R` is the ring of symmetric power series of bounded degree in the variables `x₀, x₁, …`,
the completion is the ring of all symmetric power series. The family `(fₙ)` goes to the power
series whose homogeneous component of degree `n` is the power series of `fₙ`
(`TauCeti.CompletedSymmetricFunction.homogeneousComponent_toMvPowerSeries`). This map is
additive, injective, and turns the convolution into the product of power series. The ring axioms
of `Λ̂_R` are pulled back along it from `MvPowerSeries ℕ R`. Its image is the subalgebra of all
power series that are invariant under every permutation of the variables, with no bound on the
degree (`TauCeti.CompletedSymmetricFunction.range_toMvPowerSeries`).

The ring `Λ_R` embeds in `Λ̂_R` as the families with only finitely many nonzero terms
(`TauCeti.CompletedSymmetricFunction.mem_range_ofSymmetricFunction_iff`). Over a commutative ring,
an element of `Λ̂_R` is a unit exactly when its component of degree `0` is a unit of `Λ_R`
(`TauCeti.CompletedSymmetricFunction.isUnit_iff_isUnit_of_apply_zero`). For instance, over a
nontrivial `R`, `1 - h₁ = 1 - x₀ - x₁ - ⋯` is not a unit of `Λ_R`, since its inverse power series
`Σₙ h₁ⁿ` has unbounded degree, but it is a unit of `Λ̂_R`.

## Main definitions

* `TauCeti.CompletedSymmetricFunction R`: the completion `Λ̂_R`, the families of symmetric functions
  of each degree. It is a commutative `R`-algebra, and a commutative ring when `R` is one.
* `TauCeti.CompletedSymmetricFunction.toMvPowerSeries R`: the algebra homomorphism
  `Λ̂_R →ₐ[R] R⟦x₀, x₁, …⟧`.
* `TauCeti.CompletedSymmetricFunction.ofSymmetricFunction R`: the algebra homomorphism
  `Λ_R →ₐ[R] Λ̂_R`.

## Main results

* `TauCeti.CompletedSymmetricFunction.mul_apply`: the product is the convolution of the graded
  products.
* `TauCeti.CompletedSymmetricFunction.toMvPowerSeries_injective`,
  `TauCeti.CompletedSymmetricFunction.range_toMvPowerSeries`: `Λ̂_R` is isomorphic to the algebra of
  symmetric power series in the variables `ℕ`.
* `TauCeti.CompletedSymmetricFunction.toMvPowerSeries_ofSymmetricFunction`: the power series map of
  `Λ̂_R` extends that of `Λ_R`.
* `TauCeti.CompletedSymmetricFunction.ofSymmetricFunction_injective`,
  `TauCeti.CompletedSymmetricFunction.mem_range_ofSymmetricFunction_iff`: `Λ_R` is the subalgebra of
  the families of finite support.
* `TauCeti.CompletedSymmetricFunction.isUnit_iff_isUnit_of_apply_zero`: the unit criterion.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 2: the graded ring `Λ` and its generating functions, infinite sums of homogeneous
  symmetric functions.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, arXiv:1409.8356, Section 2.1: `Λ`
  as the symmetric power series of bounded degree, inside the ring of all symmetric power series.
-/

public section

namespace TauCeti

open DirectSum Finset

section CommSemiring

variable (R : Type*) [CommSemiring R]

/-- **The completion of the ring of symmetric functions** `Λ̂_R`: the families `(fₙ)ₙ` in which
`fₙ` is a symmetric function of degree `n`. Its product is the convolution of the graded
products (`TauCeti.CompletedSymmetricFunction.mul_apply`), and it is the ring of all symmetric
power series in the variables `ℕ` (`TauCeti.CompletedSymmetricFunction.range_toMvPowerSeries`).
Its body is exposed, as for `Matrix`, so that an element is applied to a degree `n` to give its
component of degree `n`. -/
@[expose]
def CompletedSymmetricFunction : Type _ :=
  ∀ n : ℕ, stableSymmetricSubmodule R n

namespace CompletedSymmetricFunction

noncomputable instance : AddCommMonoid (CompletedSymmetricFunction R) :=
  inferInstanceAs (AddCommMonoid (∀ n : ℕ, stableSymmetricSubmodule R n))

noncomputable instance : Module R (CompletedSymmetricFunction R) :=
  inferInstanceAs (Module R (∀ n : ℕ, stableSymmetricSubmodule R n))

variable {R}

/-- The element of `Λ̂_R` with the given component in each degree. -/
def mk (f : ∀ n : ℕ, stableSymmetricSubmodule R n) : CompletedSymmetricFunction R :=
  f

@[simp]
theorem mk_apply (f : ∀ n : ℕ, stableSymmetricSubmodule R n) (n : ℕ) : mk f n = f n :=
  (rfl)

/-- Two elements of `Λ̂_R` are equal when their components of every degree are. -/
@[ext]
theorem ext {f g : CompletedSymmetricFunction R} (h : ∀ n, f n = g n) : f = g :=
  funext h

@[simp]
theorem zero_apply (n : ℕ) : (0 : CompletedSymmetricFunction R) n = 0 :=
  (rfl)

@[simp]
theorem add_apply (f g : CompletedSymmetricFunction R) (n : ℕ) : (f + g) n = f n + g n :=
  (rfl)

@[simp]
theorem smul_apply (r : R) (f : CompletedSymmetricFunction R) (n : ℕ) : (r • f) n = r • f n :=
  (rfl)

/-! ### The power series of an element of the completion -/

/-- The power series of a symmetric function has the same coefficient at `s` as its homogeneous
component of degree `|s|`. -/
private theorem coeff_toMvPowerSeries_eq_of_degree (x : SymmetricFunction R) (s : ℕ →₀ ℕ) :
    MvPowerSeries.coeff s (SymmetricFunction.toMvPowerSeries R x) =
      MvPowerSeries.coeff s
        (SymmetricFunction.toMvPowerSeries R (of _ s.degree (x s.degree))) := by
  rw [← SymmetricFunction.homogeneousComponent_toMvPowerSeries,
    MvPowerSeries.coeff_homogeneousComponent, ite_eq_left rfl]

/-- Implementation of `TauCeti.CompletedSymmetricFunction.toMvPowerSeries`, as a linear map: the
coefficient at `s` is that of the component of degree `|s|`. -/
private noncomputable def toMvPowerSeriesLinear :
    CompletedSymmetricFunction R →ₗ[R] MvPowerSeries ℕ R :=
  LinearMap.pi fun s => MvPowerSeries.coeff s ∘ₗ
    (SymmetricFunction.toMvPowerSeries R).toLinearMap ∘ₗ lof R ℕ _ s.degree ∘ₗ
      LinearMap.proj (R := R) (φ := fun n => stableSymmetricSubmodule R n) s.degree

private theorem coeff_toMvPowerSeriesLinear (f : CompletedSymmetricFunction R) (s : ℕ →₀ ℕ) :
    MvPowerSeries.coeff s (toMvPowerSeriesLinear f) =
      MvPowerSeries.coeff s (SymmetricFunction.toMvPowerSeries R (of _ s.degree (f s.degree))) :=
  (rfl)

/-- The family of homogeneous components of a symmetric function has the same power series. -/
private theorem toMvPowerSeriesLinear_mk_apply (x : SymmetricFunction R) :
    toMvPowerSeriesLinear (mk fun n => x n) = SymmetricFunction.toMvPowerSeries R x := by
  ext s
  rw [coeff_toMvPowerSeriesLinear, mk_apply, ← coeff_toMvPowerSeries_eq_of_degree]

/-- The truncation `Σ_(n < N) fₙ` of an element of the completion, in `Λ_R`. -/
private noncomputable def trunc (N : ℕ) (f : CompletedSymmetricFunction R) : SymmetricFunction R :=
  ∑ n ∈ range N, of _ n (f n)

private theorem trunc_apply {N n : ℕ} (hn : n < N) (f : CompletedSymmetricFunction R) :
    trunc N f n = f n := by
  rw [trunc, DirectSum.sum_apply, Finset.sum_eq_single_of_mem n (mem_range.mpr hn)
    fun m _ hm => of_eq_of_ne _ _ _ (Ne.symm hm), of_eq_same]

/-- Below degree `N`, the truncation of `f` has the coefficients of the power series of `f`. -/
private theorem coeff_toMvPowerSeries_trunc {N : ℕ} (f : CompletedSymmetricFunction R)
    {s : ℕ →₀ ℕ} (hs : s.degree < N) :
    MvPowerSeries.coeff s (SymmetricFunction.toMvPowerSeries R (trunc N f)) =
      MvPowerSeries.coeff s (toMvPowerSeriesLinear f) := by
  rw [coeff_toMvPowerSeries_eq_of_degree, trunc_apply hs, coeff_toMvPowerSeriesLinear]

/-- The homogeneous component of degree `n` of the power series of `f` is the power series of the
component of degree `n` of `f`. -/
private theorem homogeneousComponent_toMvPowerSeriesLinear (n : ℕ)
    (f : CompletedSymmetricFunction R) :
    MvPowerSeries.homogeneousComponent n (toMvPowerSeriesLinear f) =
      SymmetricFunction.toMvPowerSeries R (of _ n (f n)) := by
  ext s
  rw [MvPowerSeries.coeff_homogeneousComponent, coeff_toMvPowerSeriesLinear]
  split_ifs with h
  · rw [h]
  · rw [coeff_toMvPowerSeries_eq_of_degree, of_eq_of_ne _ _ _ h, map_zero, map_zero, map_zero]

private theorem toMvPowerSeriesLinear_injective :
    Function.Injective (toMvPowerSeriesLinear (R := R)) := fun f g h =>
  ext fun n => of_injective n <| SymmetricFunction.toMvPowerSeries_injective <| by
    rw [← homogeneousComponent_toMvPowerSeriesLinear, h, homogeneousComponent_toMvPowerSeriesLinear]

/-! ### The ring structure -/

/-- The product of `Λ̂_R`: the convolution `(f g)ₙ = Σ_(i + j = n) fᵢ gⱼ` of the graded
products of `Λ_R` (`TauCeti.CompletedSymmetricFunction.mul_apply`). -/
noncomputable instance : Mul (CompletedSymmetricFunction R) :=
  ⟨fun f g => mk fun n =>
    (∑ p ∈ antidiagonal n, of _ p.1 (f p.1) * of _ p.2 (g p.2) : SymmetricFunction R) n⟩

/-- **The product of `Λ̂_R` is the convolution of the graded products**:
`(f g)ₙ = Σ_(i + j = n) fᵢ gⱼ`. -/
theorem mul_apply (f g : CompletedSymmetricFunction R) (n : ℕ) :
    (f * g) n = (∑ p ∈ antidiagonal n, of _ p.1 (f p.1) * of _ p.2 (g p.2) :
      SymmetricFunction R) n :=
  (rfl)

/-- The component of degree `n` of a product is that of the product in `Λ_R` of the truncations
below degree `n + 1`. -/
private theorem mul_apply_eq_trunc (f g : CompletedSymmetricFunction R) (n : ℕ) :
    (f * g) n = (trunc (n + 1) f * trunc (n + 1) g) n := by
  rw [mul_apply, trunc, trunc, Finset.sum_mul_sum, ← Finset.sum_product',
    DirectSum.sum_apply, DirectSum.sum_apply]
  refine Finset.sum_subset (fun p hp => ?_) fun p _ hp => ?_
  · rw [mem_antidiagonal] at hp
    simp only [mem_product, mem_range]
    omega
  · rw [mem_antidiagonal] at hp
    rw [of_mul_of, of_eq_of_ne _ _ _ (Ne.symm hp)]

/-- The power series map turns the convolution into the product of power series. -/
private theorem toMvPowerSeriesLinear_mul (f g : CompletedSymmetricFunction R) :
    toMvPowerSeriesLinear (f * g) = toMvPowerSeriesLinear f * toMvPowerSeriesLinear g := by
  classical
  ext s
  rw [coeff_toMvPowerSeriesLinear, mul_apply_eq_trunc, ← coeff_toMvPowerSeries_eq_of_degree,
    map_mul, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hdeg := congrArg Finsupp.degree (mem_antidiagonal.mp hp)
  rw [map_add] at hdeg
  rw [coeff_toMvPowerSeries_trunc f (by omega), coeff_toMvPowerSeries_trunc g (by omega)]

/-- The unit of `Λ̂_R`: the family of homogeneous components of the unit of `Λ_R`. -/
noncomputable instance : One (CompletedSymmetricFunction R) :=
  ⟨mk fun n => (1 : SymmetricFunction R) n⟩

@[simp]
theorem one_apply (n : ℕ) : (1 : CompletedSymmetricFunction R) n = (1 : SymmetricFunction R) n :=
  (rfl)

private theorem toMvPowerSeriesLinear_one :
    toMvPowerSeriesLinear (1 : CompletedSymmetricFunction R) = 1 := by
  rw [← map_one (SymmetricFunction.toMvPowerSeries R), ← toMvPowerSeriesLinear_mk_apply]
  rfl

/-- The ring structure of `Λ̂_R`. Its laws are those of power series, pulled back along the
injective map to `MvPowerSeries ℕ R`, which is additive and multiplicative. -/
noncomputable instance instCommSemiring : CommSemiring (CompletedSymmetricFunction R) where
  __ := (inferInstance : AddCommMonoid (CompletedSymmetricFunction R))
  left_distrib f g h := by
    apply toMvPowerSeriesLinear_injective
    simp only [toMvPowerSeriesLinear_mul, map_add, mul_add]
  right_distrib f g h := by
    apply toMvPowerSeriesLinear_injective
    simp only [toMvPowerSeriesLinear_mul, map_add, add_mul]
  zero_mul f := by
    apply toMvPowerSeriesLinear_injective
    simp only [toMvPowerSeriesLinear_mul, map_zero, zero_mul]
  mul_zero f := by
    apply toMvPowerSeriesLinear_injective
    simp only [toMvPowerSeriesLinear_mul, map_zero, mul_zero]
  mul_assoc f g h := by
    apply toMvPowerSeriesLinear_injective
    simp only [toMvPowerSeriesLinear_mul, mul_assoc]
  one_mul f := by
    apply toMvPowerSeriesLinear_injective
    simp only [toMvPowerSeriesLinear_mul, toMvPowerSeriesLinear_one, one_mul]
  mul_one f := by
    apply toMvPowerSeriesLinear_injective
    simp only [toMvPowerSeriesLinear_mul, toMvPowerSeriesLinear_one, mul_one]
  mul_comm f g := by
    apply toMvPowerSeriesLinear_injective
    simp only [toMvPowerSeriesLinear_mul, mul_comm]

/-- The `R`-algebra structure of `Λ̂_R`, whose scalar multiplication is that of each component. -/
noncomputable instance instAlgebra : Algebra R (CompletedSymmetricFunction R) :=
  .ofModule (fun r f g => by
      apply toMvPowerSeriesLinear_injective
      simp only [toMvPowerSeriesLinear_mul, map_smul, smul_mul_assoc])
    fun r f g => by
      apply toMvPowerSeriesLinear_injective
      simp only [toMvPowerSeriesLinear_mul, map_smul, mul_smul_comm]

/-! ### The completion as the ring of symmetric power series -/

variable (R) in
/-- **The power series of an element of the completion**: the algebra homomorphism from `Λ̂_R` to
the power series in the variables `x₀, x₁, …` whose homogeneous component of degree `n` is the
power series of the component of degree `n`
(`TauCeti.CompletedSymmetricFunction.homogeneousComponent_toMvPowerSeries`). -/
noncomputable def toMvPowerSeries : CompletedSymmetricFunction R →ₐ[R] MvPowerSeries ℕ R :=
  AlgHom.ofLinearMap toMvPowerSeriesLinear toMvPowerSeriesLinear_one toMvPowerSeriesLinear_mul

/-- **The coefficients of the power series of an element of the completion**: the coefficient at
`s` is that of the power series of the component of degree `|s|`. -/
theorem coeff_toMvPowerSeries (f : CompletedSymmetricFunction R) (s : ℕ →₀ ℕ) :
    MvPowerSeries.coeff s (toMvPowerSeries R f) =
      MvPowerSeries.coeff s (SymmetricFunction.toMvPowerSeries R (of _ s.degree (f s.degree))) :=
  coeff_toMvPowerSeriesLinear f s

/-- **The homogeneous components of the power series of an element of the completion** are the
power series of its components. -/
@[simp]
theorem homogeneousComponent_toMvPowerSeries (n : ℕ) (f : CompletedSymmetricFunction R) :
    MvPowerSeries.homogeneousComponent n (toMvPowerSeries R f) =
      SymmetricFunction.toMvPowerSeries R (of _ n (f n)) :=
  homogeneousComponent_toMvPowerSeriesLinear n f

/-- **An element of the completion is determined by its power series.** -/
theorem toMvPowerSeries_injective : Function.Injective (toMvPowerSeries R) :=
  toMvPowerSeriesLinear_injective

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
  refine (AlgHom.mem_range _).mpr ⟨mk fun n => x n n, MvPowerSeries.ext fun s => ?_⟩
  rw [coeff_toMvPowerSeries, mk_apply, ← SymmetricFunction.homogeneousComponent_toMvPowerSeries,
    hx, MvPowerSeries.coeff_homogeneousComponent, MvPowerSeries.coeff_homogeneousComponent,
    ite_eq_left rfl, ite_eq_left rfl]

/-! ### The symmetric functions inside the completion -/

variable (R) in
/-- **The symmetric functions inside the completion**: the algebra homomorphism sending a symmetric
function to the family of its homogeneous components. It is injective
(`TauCeti.CompletedSymmetricFunction.ofSymmetricFunction_injective`), with image the families
of finite support (`TauCeti.CompletedSymmetricFunction.mem_range_ofSymmetricFunction_iff`). -/
noncomputable def ofSymmetricFunction : SymmetricFunction R →ₐ[R] CompletedSymmetricFunction R where
  toFun x := mk fun n => x n
  map_one' := (rfl)
  map_mul' x y := by
    apply toMvPowerSeriesLinear_injective
    simp only [toMvPowerSeriesLinear_mul, toMvPowerSeriesLinear_mk_apply, map_mul]
  map_zero' := (rfl)
  map_add' x y := ext fun n => by simp only [mk_apply, DirectSum.add_apply, add_apply]
  commutes' r := by
    apply toMvPowerSeriesLinear_injective
    rw [toMvPowerSeriesLinear_mk_apply, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one (A := CompletedSymmetricFunction R), map_smul,
      toMvPowerSeriesLinear_one, Algebra.algebraMap_eq_smul_one]

/-- The components of a symmetric function in the completion are its homogeneous components. -/
@[simp]
theorem ofSymmetricFunction_apply (x : SymmetricFunction R) (n : ℕ) :
    ofSymmetricFunction R x n = x n :=
  (rfl)

/-- **The power series map of the completion extends that of `Λ_R`.** -/
@[simp]
theorem toMvPowerSeries_ofSymmetricFunction (x : SymmetricFunction R) :
    toMvPowerSeries R (ofSymmetricFunction R x) = SymmetricFunction.toMvPowerSeries R x :=
  toMvPowerSeriesLinear_mk_apply x

/-- **The symmetric functions embed in the completion.** -/
theorem ofSymmetricFunction_injective : Function.Injective (ofSymmetricFunction R) :=
  fun x y h => DFinsupp.ext fun n => by
    rw [← ofSymmetricFunction_apply, h, ofSymmetricFunction_apply]

/-- **The symmetric functions are the families of finite support**: an element of the completion
comes from `Λ_R` exactly when only finitely many of its components are nonzero. -/
theorem mem_range_ofSymmetricFunction_iff {f : CompletedSymmetricFunction R} :
    f ∈ (ofSymmetricFunction R).range ↔ {n | f n ≠ 0}.Finite := by
  classical
  refine ⟨fun hf => ?_, fun hf => (AlgHom.mem_range _).mpr ⟨∑ n ∈ hf.toFinset, of _ n (f n),
    ext fun m => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := (AlgHom.mem_range _).mp hf
    refine x.support.finite_toSet.subset fun n hn => ?_
    simpa [DFinsupp.mem_support_iff] using hn
  · rw [ofSymmetricFunction_apply, DirectSum.sum_apply]
    by_cases hm : f m = 0
    · rw [hm]
      exact Finset.sum_eq_zero fun n hn => of_eq_of_ne _ _ _ fun h => by
        subst h
        exact (Set.Finite.mem_toFinset hf).mp hn hm
    · rw [Finset.sum_eq_single_of_mem m ((Set.Finite.mem_toFinset hf).mpr hm)
        fun n _ hn => of_eq_of_ne _ _ _ (Ne.symm hn), of_eq_same]

end CompletedSymmetricFunction

end CommSemiring

section CommRing

variable (R : Type*) [CommRing R]

namespace CompletedSymmetricFunction

noncomputable instance : AddCommGroup (CompletedSymmetricFunction R) :=
  inferInstanceAs (AddCommGroup (∀ n : ℕ, stableSymmetricSubmodule R n))

variable {R}

@[simp]
theorem neg_apply (f : CompletedSymmetricFunction R) (n : ℕ) : (-f) n = -f n :=
  (rfl)

@[simp]
theorem sub_apply (f g : CompletedSymmetricFunction R) (n : ℕ) : (f - g) n = f n - g n :=
  (rfl)

variable (R) in
/-- The ring structure of `Λ̂_R` over a commutative ring. -/
noncomputable instance instCommRing : CommRing (CompletedSymmetricFunction R) where
  __ := instCommSemiring
  __ := (inferInstance : AddCommGroup (CompletedSymmetricFunction R))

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
theorem isUnit_iff_isUnit_of_apply_zero {f : CompletedSymmetricFunction R} :
    IsUnit f ↔ IsUnit (of _ 0 (f 0) : SymmetricFunction R) := by
  have h : SymmetricFunction.toMvPowerSeries R (of _ 0 (f 0)) =
      MvPowerSeries.C (MvPowerSeries.constantCoeff (toMvPowerSeries R f)) := by
    rw [← homogeneousComponent_toMvPowerSeries, MvPowerSeries.homogeneousComponent_zero]
  rw [isUnit_iff_isUnit_constantCoeff]
  refine ⟨fun hc => ?_, fun hu => ?_⟩
  · have hof : (of _ 0 (f 0) : SymmetricFunction R) =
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
