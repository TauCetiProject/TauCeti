/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.GradedAlgebra.RingHom
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.RingTheory.PowerSeries.Jet.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.RingTheory.PowerSeries.Exp.Subst
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# The completion of a nonnegatively graded algebra along its grading

Let `A = ⨁ₙ Aₙ` be an `ℕ`-graded algebra over a commutative semiring `R`, given internally by
`𝒜 : ℕ → Submodule R A` with `GradedAlgebra 𝒜`.  Its **completion along the grading** is the
algebra of formal series `∑ₙ aₙ` with `aₙ ∈ Aₙ`, multiplied by the Cauchy product.  It is the
completion of `A` for the descending filtration `⨁_{m ≥ n} Aₘ`, for instance the length-adic
completion of a path algebra with respect to its path-length grading.

This file realizes that completion as the subalgebra `TauCeti.gradedCompletion 𝒜` of the formal
power series `PowerSeries A` whose coefficient of index `n` lies in `Aₙ`: the Cauchy product of
power series is exactly the multiplication of such formal sums, so no separate ring structure has
to be built.  The subalgebra itself only uses that the grading is multiplicative
(`SetLike.GradedMonoid 𝒜`), not the decomposition of `A`.  The comparison map from `A` sends an
element to the power series of its homogeneous components; it is injective, and its image consists
of the series with finitely many nonzero coefficients. An element `g = Σₙ gₙ` of the completion
has the truncations `g₀ + ⋯ + g_(N-1)` in `A`, and, when `A` is a commutative ring, `N`-jets, the
`N`-jets of the underlying power series. The jets are ring homomorphisms that remember exactly the
terms of degree less than `N`, and determine `g`: an identity in the completion may be checked on
`N`-jets for every `N`, where the image of the truncation of `g` has the same jet as `g`.

Over commutative rings the completion is closed under substitution into power series with
coefficients in `R`: for `g` in the completion with nilpotent constant coefficient, the coefficient
of index `n` of `f (g) = ∑ₖ fₖ gᵏ` is a finite sum of the coefficients of index `n` of the powers
`gᵏ`, each of degree `n`. Over a `ℚ`-algebra this gives the exponential `exp g = Σₖ gᵏ / k!` of
such a `g`, which satisfies `exp (f + g) = exp f * exp g` and is computed degree by degree when `g`
has no term of degree `0`. Then the `N`-jet of `exp g` is that of the truncated series
`Σ_(k < N) gᵏ / k!`, so `exp` commutes with every algebra homomorphism of completions whose
`N`-jets only depend on `N`-jets.

## Main definitions

* `TauCeti.gradedCompletion`: the completion of `A` along `𝒜`, as a subalgebra of `PowerSeries A`.
* `TauCeti.gradedComponentSeries`: the power series of homogeneous components of an element of
  `A`, an algebra homomorphism `A →ₐ[R] PowerSeries A`.
* `TauCeti.toGradedCompletion`: the comparison map `A →ₐ[R] gradedCompletion 𝒜`.
* `GradedRingHom.mapGradedCompletion`: the ring homomorphism of completions induced by a graded
  ring homomorphism, applied to each coefficient.
* `TauCeti.gradedCompletion.trunc`: the truncation `g₀ + ⋯ + g_(N-1)` of an element of the
  completion, an `R`-linear map to `A`.
* `TauCeti.gradedCompletion.jet`: for a commutative ring `A`, the `N`-jet of an element of the
  completion, its class modulo `X ^ N`.
* `TauCeti.gradedCompletion.exp`: over a `ℚ`-algebra, the exponential of an element of the
  completion with nilpotent constant coefficient.

## Main results

* `TauCeti.mem_gradedCompletion_iff`: a power series lies in the completion exactly when its
  `n`-th coefficient is homogeneous of degree `n`.
* `TauCeti.gradedCompletion.isUnit_iff`, `TauCeti.gradedCompletion.isUnit_iff_isUnit_coeff_zero`:
  over a commutative ring, an element of the completion is a unit exactly when its term of degree
  `0` has an inverse of degree `0`; for a graded algebra, exactly when that term is a unit.
* `TauCeti.coeff_gradedComponentSeries`: the `n`-th coefficient of the series of components is
  the degree-`n` component.
* `TauCeti.gradedComponentSeries_injective` and `TauCeti.toGradedCompletion_injective`: the
  comparison map is injective.
* `TauCeti.mem_range_gradedComponentSeries_iff` and `TauCeti.mem_range_toGradedCompletion_iff`:
  **the image of `A` in its completion consists of the series with finitely many nonzero
  coefficients.**
* `TauCeti.coeff_toGradedCompletion`: the terms of the image of `a` in the completion are the
  homogeneous components of `a`.
* `TauCeti.gradedCompletion.coe_decompose_trunc`, `TauCeti.coeff_toGradedCompletion_trunc`: the
  truncation `g₀ + ⋯ + g_(N-1)` has the terms of `g` of degree less than `N` and no others.
* `TauCeti.gradedCompletion.jet_eq_jet_iff`, `TauCeti.gradedCompletion.eq_of_forall_jet_eq`: the
  `N`-jet remembers exactly the terms of degree less than `N`, and an element of the completion is
  determined by its jets.
* `TauCeti.gradedCompletion.jet_toGradedCompletion_trunc`: the image of the truncation
  `g₀ + ⋯ + g_(N-1)` has the same `N`-jet as `g`.
* `TauCeti.subst_mem_gradedCompletion`: the completion is closed under substitution.
* `TauCeti.gradedCompletion.exp_add`, `TauCeti.gradedCompletion.coeff_exp`: the functional
  equation of the exponential, and its computation degree by degree.
* `TauCeti.gradedCompletion.jet_exp`: the `N`-jet of `exp g` is that of `Σ_(k < N) gᵏ / k!`.
* `TauCeti.gradedCompletion.map_exp_of_jet_congr`: an algebra homomorphism of completions whose
  `N`-jets only depend on `N`-jets commutes with the exponential.
* `GradedRingHom.mapGradedCompletion_exp`: the induced map of completions commutes with the
  exponential.
* `GradedRingHom.mapGradedCompletion_toGradedCompletion`: the induced map of completions extends
  the graded ring homomorphism.

## References

* B. Keller, *Deformed Calabi--Yau completions*, Section 6, for the completion of a graded path
  algebra with respect to path length.
* The truncations and jets were first formalized in
  [Tau Ceti PR #59279](https://github.com/TauCetiProject/TauCeti/pull/59279).
-/

public section

namespace TauCeti

open _root_.DirectSum PowerSeries

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (𝒜 : ℕ → Submodule R A)

/-! ### The completion -/

section GradedMonoid

variable [SetLike.GradedMonoid 𝒜]

/-- **The completion of a nonnegatively graded algebra along its grading**: the subalgebra of
formal power series over `A` whose coefficient of index `n` is homogeneous of degree `n`.  Its
elements are the formal sums `∑ₙ aₙ` with `aₙ ∈ 𝒜 n`, multiplied by the Cauchy product. -/
def gradedCompletion : Subalgebra R (PowerSeries A) where
  carrier := {f | ∀ n, coeff n f ∈ 𝒜 n}
  mul_mem' {f g} hf hg n := by
    rw [coeff_mul]
    refine Submodule.sum_mem _ fun ij hij => ?_
    rw [← Finset.mem_antidiagonal.mp hij]
    exact SetLike.mul_mem_graded (hf ij.1) (hg ij.2)
  add_mem' {f g} hf hg n := by
    rw [map_add]
    exact add_mem (hf n) (hg n)
  algebraMap_mem' r n := by
    rw [PowerSeries.algebraMap_apply, coeff_C]
    split_ifs with h
    · exact h ▸ SetLike.algebraMap_mem_graded 𝒜 r
    · exact zero_mem _

/-- A power series lies in the completion exactly when its `n`-th coefficient is homogeneous of
degree `n`. -/
@[simp]
theorem mem_gradedCompletion_iff {f : PowerSeries A} :
    f ∈ gradedCompletion 𝒜 ↔ ∀ n, coeff n f ∈ 𝒜 n :=
  Iff.rfl

variable {𝒜} in
/-- The monomial `a X ^ n` lies in the completion exactly when `a` is homogeneous of degree `n`.
It has high priority so that `simp` tries it before the coefficientwise
`mem_gradedCompletion_iff`. -/
@[simp high]
theorem monomial_mem_gradedCompletion_iff {n : ℕ} {a : A} :
    monomial n a ∈ gradedCompletion 𝒜 ↔ a ∈ 𝒜 n := by
  classical
  refine ⟨fun h => by simpa using (mem_gradedCompletion_iff 𝒜).1 h n,
    fun h => (mem_gradedCompletion_iff 𝒜).2 fun k => ?_⟩
  rw [coeff_monomial]
  split_ifs with hk
  · exact hk ▸ h
  · exact zero_mem _

/-- The truncation `g₀ + ⋯ + g_(N-1)` of an element `g = Σₙ gₙ` of the completion to its terms of
degree less than `N`, an element of `A`, as an `R`-linear map. -/
noncomputable def gradedCompletion.trunc (N : ℕ) : gradedCompletion 𝒜 →ₗ[R] A :=
  ∑ n ∈ Finset.range N, (coeff n).restrictScalars R ∘ₗ (gradedCompletion 𝒜).val.toLinearMap

variable {𝒜} in
/-- The truncation `g₀ + ⋯ + g_(N-1)` is the sum of the terms of `g` of degree less than `N`. -/
theorem gradedCompletion.trunc_apply (N : ℕ) (g : gradedCompletion 𝒜) :
    gradedCompletion.trunc 𝒜 N g = ∑ n ∈ Finset.range N, coeff n (g : PowerSeries A) := by
  simp [gradedCompletion.trunc]

end GradedMonoid

/-! ### The series of homogeneous components -/

variable [GradedAlgebra 𝒜]

/-- The power series of homogeneous components of a homogeneous element of degree `i` is the
monomial of that element in index `i`. -/
private theorem mk_decompose_of_mem {i : ℕ} {a : A} (ha : a ∈ 𝒜 i) :
    (PowerSeries.mk fun n => (decompose 𝒜 a n : A)) = monomial i a := by
  ext n
  rw [coeff_mk, coeff_monomial]
  split_ifs with h
  · exact h ▸ decompose_of_mem_same 𝒜 ha
  · exact decompose_of_mem_ne 𝒜 ha (Ne.symm h)

/-- The power series of homogeneous components of an element of a nonnegatively graded algebra:
the coefficient of index `n` is the degree-`n` component.  It is an algebra homomorphism, because
the degree-`n` component of a product is the Cauchy product of the components of the factors. -/
def gradedComponentSeries : A →ₐ[R] PowerSeries A where
  toFun a := PowerSeries.mk fun n => (decompose 𝒜 a n : A)
  map_one' := by
    rw [mk_decompose_of_mem 𝒜 (SetLike.one_mem_graded 𝒜), monomial_zero_eq_C_apply, map_one]
  map_mul' a b := by
    ext n
    rw [coeff_mk, coeff_mul, decompose_mul, DirectSum.coe_mul_apply_eq_sum_antidiagonal]
    simp only [coeff_mk]
  map_zero' := by
    ext n
    simp
  map_add' a b := by
    ext n
    simp
  commutes' r := by
    rw [mk_decompose_of_mem 𝒜 (SetLike.algebraMap_mem_graded 𝒜 r), monomial_zero_eq_C_apply,
      PowerSeries.algebraMap_apply]

/-- The `n`-th coefficient of the series of homogeneous components is the degree-`n`
component. -/
@[simp]
theorem coeff_gradedComponentSeries (a : A) (n : ℕ) :
    coeff n (gradedComponentSeries 𝒜 a) = (decompose 𝒜 a n : A) :=
  coeff_mk n fun n => (decompose 𝒜 a n : A)

/-- The series of components of a homogeneous element of degree `n` is the monomial of that
element in index `n`. -/
theorem gradedComponentSeries_of_mem {n : ℕ} {a : A} (ha : a ∈ 𝒜 n) :
    gradedComponentSeries 𝒜 a = monomial n a :=
  mk_decompose_of_mem 𝒜 ha

/-- An element is determined by the series of its homogeneous components. -/
theorem gradedComponentSeries_injective : Function.Injective (gradedComponentSeries 𝒜) := by
  intro a b hab
  refine (decompose 𝒜).injective (DirectSum.ext fun n => Subtype.ext ?_)
  simpa only [coeff_gradedComponentSeries] using congrArg (coeff n) hab

/-- **The series of homogeneous components of elements of `A` are exactly the series with
homogeneous coefficients and finitely many nonzero coefficients.** -/
theorem mem_range_gradedComponentSeries_iff {f : PowerSeries A} :
    f ∈ (gradedComponentSeries 𝒜).range ↔
      (∀ n, coeff n f ∈ 𝒜 n) ∧ (Function.support fun n => coeff n f).Finite := by
  classical
  rw [AlgHom.mem_range]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨fun n => by simp, (decompose 𝒜 a).support.finite_toSet.subset fun n hn => ?_⟩
    simpa using hn
  · rintro ⟨hf, hfin⟩
    refine ⟨∑ n ∈ hfin.toFinset, coeff n f, ?_⟩
    rw [map_sum, Finset.sum_congr rfl fun n _ => gradedComponentSeries_of_mem 𝒜 (hf n)]
    ext m
    simp [coeff_monomial, eq_comm]

/-! ### The comparison map -/

/-- The series of homogeneous components lies in the completion. -/
theorem gradedComponentSeries_mem_gradedCompletion (a : A) :
    gradedComponentSeries 𝒜 a ∈ gradedCompletion 𝒜 :=
  (mem_gradedCompletion_iff 𝒜).2 fun n => by simp

/-- **The comparison map from a nonnegatively graded algebra to its completion**, sending an
element to the series of its homogeneous components. -/
noncomputable def toGradedCompletion : A →ₐ[R] gradedCompletion 𝒜 :=
  (gradedComponentSeries 𝒜).codRestrict (gradedCompletion 𝒜)
    (gradedComponentSeries_mem_gradedCompletion 𝒜)

/-- The comparison map, viewed as a power series, is the series of homogeneous components. -/
@[simp]
theorem coe_toGradedCompletion_apply (a : A) :
    (toGradedCompletion 𝒜 a : PowerSeries A) = gradedComponentSeries 𝒜 a :=
  (rfl)

/-- The comparison map is injective: a graded algebra embeds in its completion. -/
theorem toGradedCompletion_injective : Function.Injective (toGradedCompletion 𝒜) :=
  (AlgHom.injective_codRestrict _ _ _).2 (gradedComponentSeries_injective 𝒜)

/-- **The image of the comparison map consists of the series with finitely many nonzero
coefficients.** -/
theorem mem_range_toGradedCompletion_iff {f : gradedCompletion 𝒜} :
    f ∈ (toGradedCompletion 𝒜).range ↔
      (Function.support fun n => coeff n (f : PowerSeries A)).Finite := by
  refine Iff.trans ?_ <| (mem_range_gradedComponentSeries_iff 𝒜).trans <|
    and_iff_right ((mem_gradedCompletion_iff 𝒜).1 f.property)
  simp only [AlgHom.mem_range, Subtype.ext_iff, coe_toGradedCompletion_apply]

/-- The term of degree `n` of the image of `a` in the completion is the component of degree `n` of
`a`. -/
theorem coeff_toGradedCompletion (a : A) (n : ℕ) :
    coeff n (toGradedCompletion 𝒜 a : PowerSeries A) = (decompose 𝒜 a n : A) := by
  rw [coe_toGradedCompletion_apply, coeff_gradedComponentSeries]

variable {𝒜} in
/-- The image in the completion of an element homogeneous of degree `i` has no term of degree
`n ≠ i`. -/
theorem coeff_toGradedCompletion_of_mem_ne {a : A} {i n : ℕ} (ha : a ∈ 𝒜 i) (h : i ≠ n) :
    coeff n (toGradedCompletion 𝒜 a : PowerSeries A) = 0 := by
  rw [coeff_toGradedCompletion, decompose_of_mem_ne 𝒜 ha h]

/-! ### Truncations -/

variable {𝒜} in
/-- The component of degree `m` of the truncation `g₀ + ⋯ + g_(N-1)` is the term `g_m` of `g` when
`m < N`, and vanishes otherwise. -/
@[simp]
theorem gradedCompletion.coe_decompose_trunc (N m : ℕ) (g : gradedCompletion 𝒜) :
    (decompose 𝒜 (gradedCompletion.trunc 𝒜 N g) m : A) =
      if m < N then coeff m (g : PowerSeries A) else 0 := by
  have hg := (mem_gradedCompletion_iff 𝒜).1 g.property
  rw [gradedCompletion.trunc_apply, coe_decompose_sum]
  split_ifs with hm
  · rw [Finset.sum_eq_single_of_mem m (Finset.mem_range.2 hm) fun n _ hn =>
      decompose_of_mem_ne 𝒜 (hg n) hn, decompose_of_mem_same 𝒜 (hg m)]
  · exact Finset.sum_eq_zero fun n hn =>
      decompose_of_mem_ne 𝒜 (hg n) fun h => hm (h ▸ Finset.mem_range.1 hn)

/-- The terms of the image of the truncation `g₀ + ⋯ + g_(N-1)` are those of `g` in the degrees
less than `N`, and vanish in the degrees at least `N`. -/
theorem coeff_toGradedCompletion_trunc (N m : ℕ) (g : gradedCompletion 𝒜) :
    coeff m (toGradedCompletion 𝒜 (gradedCompletion.trunc 𝒜 N g) : PowerSeries A) =
      if m < N then coeff m (g : PowerSeries A) else 0 := by
  rw [coeff_toGradedCompletion, gradedCompletion.coe_decompose_trunc]

end TauCeti

/-! ### Jets -/

namespace TauCeti

open _root_.DirectSum PowerSeries

variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A] (𝒜 : ℕ → Submodule R A)

section GradedMonoid

variable [SetLike.GradedMonoid 𝒜]

/-- The `N`-jet of an element of the completion: the `N`-jet `PowerSeries.jet` of the underlying
power series, its class modulo `X ^ N`. It remembers exactly the terms of degree less than `N`
(`TauCeti.gradedCompletion.jet_eq_jet_iff`), and an element is determined by its jets
(`TauCeti.gradedCompletion.eq_of_forall_jet_eq`). -/
noncomputable def gradedCompletion.jet (N : ℕ) :
    gradedCompletion 𝒜 →+* AdjoinRoot (Polynomial.X ^ N : Polynomial A) :=
  (PowerSeries.jet A N : PowerSeries A →+* _).comp (gradedCompletion 𝒜).val.toRingHom

namespace gradedCompletion

variable {𝒜}

/-- The `N`-jet of `g` is the `N`-jet of the underlying power series. -/
theorem jet_apply (N : ℕ) (g : gradedCompletion 𝒜) :
    jet 𝒜 N g = PowerSeries.jet A N (g : PowerSeries A) :=
  (rfl)

/-- Two elements of the completion have the same `N`-jet exactly when their terms of degree less
than `N` agree. -/
theorem jet_eq_jet_iff {N : ℕ} {f g : gradedCompletion 𝒜} :
    jet 𝒜 N f = jet 𝒜 N g ↔ ∀ n < N, coeff n (f : PowerSeries A) = coeff n (g : PowerSeries A) := by
  rw [jet_apply, jet_apply, PowerSeries.jet_eq_jet_iff]

/-- An element of the completion is determined by its jets. -/
theorem eq_of_forall_jet_eq {f g : gradedCompletion 𝒜} (h : ∀ N, jet 𝒜 N f = jet 𝒜 N g) :
    f = g :=
  Subtype.ext <| PowerSeries.eq_of_forall_jet_eq fun N => by
    rw [← jet_apply, ← jet_apply, h N]

end gradedCompletion

end GradedMonoid

namespace gradedCompletion

variable {𝒜} [GradedAlgebra 𝒜]

/-- The images of `a` and `b` in the completion have the same `N`-jet exactly when their
components of degree less than `N` agree. -/
theorem jet_toGradedCompletion_eq_iff {N : ℕ} {a b : A} :
    jet 𝒜 N (toGradedCompletion 𝒜 a) = jet 𝒜 N (toGradedCompletion 𝒜 b) ↔
      ∀ m < N, decompose 𝒜 a m = decompose 𝒜 b m := by
  simp only [jet_eq_jet_iff, coeff_toGradedCompletion, SetLike.coe_eq_coe]

/-- The image of the truncation `g₀ + ⋯ + g_(N-1)` has the same `N`-jet as `g`. -/
@[simp]
theorem jet_toGradedCompletion_trunc (N : ℕ) (g : gradedCompletion 𝒜) :
    jet 𝒜 N (toGradedCompletion 𝒜 (trunc 𝒜 N g)) = jet 𝒜 N g :=
  jet_eq_jet_iff.2 fun m hm => (coeff_toGradedCompletion_trunc 𝒜 N m g).trans (ite_eq_left hm)

end gradedCompletion

end TauCeti

/-! ### Units -/

namespace TauCeti.gradedCompletion

open _root_.DirectSum PowerSeries

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {𝒜 : ℕ → Submodule R A}

/-- **The unit criterion**: an element of the completion is a unit exactly when its term of degree
`0` has an inverse which is homogeneous of degree `0`. -/
theorem isUnit_iff [SetLike.GradedMonoid 𝒜] {f : gradedCompletion 𝒜} :
    IsUnit f ↔ ∃ b ∈ 𝒜 0, coeff 0 (f : A⟦X⟧) * b = 1 := by
  refine ⟨fun h => ?_, fun ⟨b, hb, hfb⟩ => ?_⟩
  · obtain ⟨g, hg⟩ := h.exists_right_inv
    refine ⟨coeff 0 (g : A⟦X⟧), (mem_gradedCompletion_iff 𝒜).1 g.property 0, ?_⟩
    simpa using congr(constantCoeff ($hg : A⟦X⟧))
  · let u : Aˣ := Units.mkOfMulEqOne _ b hfb
    have hinv : invOfUnit (f : A⟦X⟧) u ∈ gradedCompletion 𝒜 := by
      refine (mem_gradedCompletion_iff 𝒜).2 fun n => ?_
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        rw [coeff_invOfUnit]
        split_ifs with hn
        · exact hn ▸ hb
        · rw [neg_mul, ← zero_add n]
          refine neg_mem (SetLike.mul_mem_graded hb (Submodule.sum_mem _ fun ij hij => ?_))
          rw [zero_add] at hij ⊢
          split_ifs with hlt
          · rw [← Finset.mem_antidiagonal.mp hij]
            exact SetLike.mul_mem_graded ((mem_gradedCompletion_iff 𝒜).1 f.property _) (ih _ hlt)
          · exact zero_mem _
    exact IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (mul_invOfUnit _ u
      (coeff_zero_eq_constantCoeff_apply _).symm))

/-- **The unit criterion for a graded algebra**: an element of the completion is a unit exactly
when its term of degree `0` is a unit of `A`, since the inverse of a homogeneous unit of degree `0`
is homogeneous of degree `0`. -/
theorem isUnit_iff_isUnit_coeff_zero [GradedAlgebra 𝒜] {f : gradedCompletion 𝒜} :
    IsUnit f ↔ IsUnit (coeff 0 (f : A⟦X⟧)) := by
  refine isUnit_iff.trans ⟨fun ⟨b, _, hb⟩ => IsUnit.of_mul_eq_one b hb, fun h => ?_⟩
  obtain ⟨b, hb⟩ := h.exists_right_inv
  refine ⟨decompose 𝒜 b 0, SetLike.coe_mem _, ?_⟩
  have h0 := coe_decompose_mul_add_of_left_mem 𝒜 (j := 0) (b := b)
    ((mem_gradedCompletion_iff 𝒜).1 f.property 0)
  rw [← h0, hb, add_zero, decompose_of_mem_same 𝒜 (SetLike.one_mem_graded 𝒜)]

end TauCeti.gradedCompletion

/-! ### Substitution -/

namespace TauCeti

open PowerSeries

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {𝒜 : ℕ → Submodule R A}
  [SetLike.GradedMonoid 𝒜]

/-- **The completion is closed under substitution**: if `g` lies in the completion and its constant
coefficient is nilpotent, then `f (g) = ∑ₖ fₖ gᵏ` lies in the completion for every power series `f`
with coefficients in `R`. Its coefficient of index `n` is the finite sum of the `fₖ` times the
coefficients of index `n` of the powers `gᵏ`, which lie in `𝒜 n`. -/
theorem subst_mem_gradedCompletion (f : R⟦X⟧) {g : PowerSeries A} (hg : g ∈ gradedCompletion 𝒜)
    (hg₀ : HasSubst g) : f.subst g ∈ gradedCompletion 𝒜 :=
  (mem_gradedCompletion_iff 𝒜).2 fun n => by
    rw [coeff_subst' hg₀]
    exact finsum_induction (· ∈ 𝒜 n) (zero_mem _) (fun _ _ => add_mem) fun k =>
      Submodule.smul_mem _ _ ((mem_gradedCompletion_iff 𝒜).1 (pow_mem hg k) n)

/-! ### The exponential -/

variable [Algebra ℚ R]

/-- **The exponential** `exp g = Σₖ gᵏ / k!` of an element `g` of the completion with nilpotent
constant coefficient, over a `ℚ`-algebra: `PowerSeries.exp R` with `g` substituted
(`TauCeti.gradedCompletion.coe_exp`). When `g` has no term of degree `0`, its term of degree `n`
is the finite sum `Σ_(k ≤ n) (gᵏ)ₙ / k!` (`TauCeti.gradedCompletion.coeff_exp`). -/
noncomputable def gradedCompletion.exp (g : gradedCompletion 𝒜) (hg : HasSubst (g : A⟦X⟧)) :
    gradedCompletion 𝒜 :=
  ⟨(PowerSeries.exp R).subst (g : A⟦X⟧), subst_mem_gradedCompletion _ g.property hg⟩

namespace gradedCompletion

/-- As a power series, `exp g` is the exponential series with `g` substituted. -/
theorem coe_exp (g : gradedCompletion 𝒜) (hg : HasSubst (g : A⟦X⟧)) :
    (exp g hg : A⟦X⟧) = (PowerSeries.exp R).subst (g : A⟦X⟧) :=
  (rfl)

/-- **The exponential is computed degree by degree**: if `g` has no term of degree `0`, the term
of degree `n` of `exp g` is `Σ_(k ≤ n) (gᵏ)ₙ / k!`. -/
theorem coeff_exp (g : gradedCompletion 𝒜) (hg : HasSubst (g : A⟦X⟧))
    (hg₀ : coeff 0 (g : A⟦X⟧) = 0) (n : ℕ) :
    coeff n (exp g hg : A⟦X⟧) =
      ∑ k ∈ Finset.range (n + 1), algebraMap ℚ R (1 / k.factorial) • coeff n ((g : A⟦X⟧) ^ k) := by
  rw [coe_exp, coeff_subst_eq_sum_range _ (by rwa [← coeff_zero_eq_constantCoeff_apply])]
  simp only [PowerSeries.coeff_exp]

/-- The exponential of an element without term of degree `0` has term `1` in degree `0`. -/
@[simp]
theorem coeff_zero_exp (g : gradedCompletion 𝒜) (hg : HasSubst (g : A⟦X⟧))
    (hg₀ : coeff 0 (g : A⟦X⟧) = 0) : coeff 0 (exp g hg : A⟦X⟧) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply, coe_exp,
    constantCoeff_subst_exp (A := R) (by rwa [← coeff_zero_eq_constantCoeff_apply])]

/-- **`exp 0 = 1`.** -/
@[simp]
theorem exp_zero : exp (0 : gradedCompletion 𝒜) HasSubst.zero' = 1 :=
  Subtype.ext <| by simp [coe_exp, PowerSeries.subst_zero_eq_C_constantCoeff]

/-- **The functional equation of the exponential**: `exp (f + g) = exp f * exp g`. -/
theorem exp_add (f g : gradedCompletion 𝒜) (hf : HasSubst (f : A⟦X⟧))
    (hg : HasSubst (g : A⟦X⟧)) : exp (f + g) (hf.add hg) = exp f hf * exp g hg :=
  Subtype.ext <| by
    let : Algebra ℚ A := ((algebraMap R A).comp (algebraMap ℚ R)).toAlgebra
    rw [Subalgebra.coe_mul, coe_exp, coe_exp, coe_exp, Subalgebra.coe_add,
      subst_exp_algebraMap (hf.add hg), subst_exp_algebraMap hf, subst_exp_algebraMap hg,
      subst_exp_add hf hg]

/-- **`exp g · exp (-g) = 1`.** -/
theorem exp_mul_exp_neg (g : gradedCompletion 𝒜) (hg : HasSubst (g : A⟦X⟧)) :
    exp g hg * exp (-g) (by simpa [HasSubst] using hg) = 1 := by
  rw [← exp_add, ← exp_zero]
  congr 1
  exact add_neg_cancel g

/-- **The exponential is a unit.** -/
theorem isUnit_exp (g : gradedCompletion 𝒜) (hg : HasSubst (g : A⟦X⟧)) : IsUnit (exp g hg) :=
  .of_mul_eq_one _ (exp_mul_exp_neg g hg)

/-- **The jets of the exponential**: if `g` has no term of degree `0`, then `exp g` has the same
`N`-jet as the truncated exponential series `Σ_(k < N) gᵏ / k!`. -/
theorem jet_exp (g : gradedCompletion 𝒜) (hg : HasSubst (g : A⟦X⟧))
    (hg₀ : coeff 0 (g : A⟦X⟧) = 0) (N : ℕ) :
    jet 𝒜 N (exp g hg) =
      jet 𝒜 N (∑ k ∈ Finset.range N, algebraMap ℚ R (1 / k.factorial) • g ^ k) :=
  jet_eq_jet_iff.2 fun n hn => by
    rw [coe_exp, coeff_subst_eq_sum_range_of_lt _ (by rwa [← coeff_zero_eq_constantCoeff_apply]) hn]
    simp [PowerSeries.coeff_exp]

variable {B : Type*} [CommRing B] [Algebra R B] {ℬ : ℕ → Submodule R B} [SetLike.GradedMonoid ℬ]

/-- **Algebra homomorphisms of completions that respect jets commute with the exponential**: if
the `N`-jet of `φ f` only depends on the `N`-jet of `f` for every `N`, then `φ (exp g) = exp (φ g)`
for every `g` without term of degree `0`. -/
theorem map_exp_of_jet_congr {φ : gradedCompletion 𝒜 →ₐ[R] gradedCompletion ℬ}
    (hφ : ∀ N f f', jet 𝒜 N f = jet 𝒜 N f' → jet ℬ N (φ f) = jet ℬ N (φ f'))
    (g : gradedCompletion 𝒜) (hg : HasSubst (g : A⟦X⟧)) (hg₀ : coeff 0 (g : A⟦X⟧) = 0)
    (hφg : HasSubst (φ g : B⟦X⟧)) : φ (exp g hg) = exp (φ g) hφg := by
  -- `g` and `0` have the same `1`-jet, so `φ g` has no term of degree `0` either.
  have hφg₀ : coeff 0 (φ g : B⟦X⟧) = 0 := by
    have h := hφ 1 g 0 (jet_eq_jet_iff.2 fun n hn => by
      rw [Nat.lt_one_iff.1 hn, hg₀, ZeroMemClass.coe_zero, map_zero])
    rw [map_zero, jet_eq_jet_iff] at h
    simpa using h 0 one_pos
  -- The `N`-jets of both sides are those of `Σ_(k < N) (φ g)ᵏ / k!`.
  refine eq_of_forall_jet_eq fun N => ?_
  rw [hφ N _ _ (jet_exp g hg hg₀ N), jet_exp _ hφg hφg₀ N]
  simp only [map_sum, map_smul, map_pow]

end gradedCompletion

end TauCeti

/-! ### Functoriality -/

namespace GradedRingHom

open TauCeti PowerSeries

variable {R S T A B C : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
  [Semiring A] [Semiring B] [Semiring C] [Algebra R A] [Algebra S B] [Algebra T C]
  {𝒜 : ℕ → Submodule R A} {ℬ : ℕ → Submodule S B} {𝒞 : ℕ → Submodule T C}

section GradedMonoid

variable [SetLike.GradedMonoid 𝒜] [SetLike.GradedMonoid ℬ] [SetLike.GradedMonoid 𝒞]

/-- **The map of completions induced by a graded ring homomorphism** `f : 𝒜 →+*ᵍ ℬ`: it applies
`f` to each term of a formal sum `∑ₙ aₙ`, which keeps the term of index `n` in degree `n`. As a map
of power series it is `PowerSeries.map f`. -/
noncomputable def mapGradedCompletion (f : 𝒜 →+*ᵍ ℬ) :
    gradedCompletion 𝒜 →+* gradedCompletion ℬ :=
  (PowerSeries.map (f : A →+* B)).restrict (gradedCompletion 𝒜) (gradedCompletion ℬ)
    fun g hg => (mem_gradedCompletion_iff ℬ).2 fun n => by
      rw [coeff_map]
      exact Graded.map_mem f ((mem_gradedCompletion_iff 𝒜).1 hg n)

/-- As a power series, the image of a formal sum applies `f` to each coefficient. -/
@[simp]
theorem coe_mapGradedCompletion_apply (f : 𝒜 →+*ᵍ ℬ) (g : gradedCompletion 𝒜) :
    (f.mapGradedCompletion g : PowerSeries B) = PowerSeries.map (f : A →+* B) g :=
  (rfl)

/-- The identity graded ring homomorphism induces the identity of the completion. -/
@[simp]
theorem mapGradedCompletion_id :
    (GradedRingHom.id 𝒜).mapGradedCompletion = RingHom.id (gradedCompletion 𝒜) :=
  RingHom.ext fun g => Subtype.ext <| PowerSeries.ext fun n => by
    simp only [coe_mapGradedCompletion_apply, coeff_map, toRingHom_eq_toRingHom, toRingHom_id,
      RingHom.id_apply]

/-- **The induced maps of completions are functorial.** -/
theorem mapGradedCompletion_comp (g : ℬ →+*ᵍ 𝒞) (f : 𝒜 →+*ᵍ ℬ) :
    (g.comp f).mapGradedCompletion = g.mapGradedCompletion.comp f.mapGradedCompletion :=
  RingHom.ext fun x => Subtype.ext <| PowerSeries.ext fun n => by
    simp only [coe_mapGradedCompletion_apply, coeff_map, toRingHom_eq_toRingHom, coe_toRingHom,
      coe_comp, Function.comp_apply, RingHom.coe_comp]

end GradedMonoid

/-- **The map of completions extends the graded ring homomorphism**: on the series of homogeneous
components of `a`, it gives the series of homogeneous components of `f a`, because `f` sends the
component of `a` of degree `n` to the component of `f a` of degree `n`. -/
@[simp]
theorem mapGradedCompletion_toGradedCompletion [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
    (f : 𝒜 →+*ᵍ ℬ) (a : A) :
    f.mapGradedCompletion (toGradedCompletion 𝒜 a) = toGradedCompletion ℬ (f a) :=
  Subtype.ext <| PowerSeries.ext fun n => by
    simpa only [coe_mapGradedCompletion_apply, coe_toGradedCompletion_apply, coeff_map,
      coeff_gradedComponentSeries, toRingHom_eq_toRingHom, coe_toRingHom] using
      map_directSumDecompose 𝒜 ℬ f

section Exp

variable {R S A B : Type*} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [Algebra R A]
  [Algebra S B] {𝒜 : ℕ → Submodule R A} {ℬ : ℕ → Submodule S B}
  [SetLike.GradedMonoid 𝒜] [SetLike.GradedMonoid ℬ]

/-- The map of completions keeps an element substitutable. -/
theorem hasSubst_mapGradedCompletion (f : 𝒜 →+*ᵍ ℬ) {g : gradedCompletion 𝒜}
    (hg : HasSubst (g : A⟦X⟧)) : HasSubst (f.mapGradedCompletion g : B⟦X⟧) := by
  rw [coe_mapGradedCompletion_apply]
  exact hg.map (f : A →+* B)

variable [Algebra ℚ R] [Algebra ℚ S]

/-- **The map of completions commutes with the exponential.** -/
@[simp]
theorem mapGradedCompletion_exp (f : 𝒜 →+*ᵍ ℬ) (g : gradedCompletion 𝒜)
    (hg : HasSubst (g : A⟦X⟧)) :
    f.mapGradedCompletion (gradedCompletion.exp g hg) =
      gradedCompletion.exp (f.mapGradedCompletion g) (hasSubst_mapGradedCompletion f hg) :=
  Subtype.ext <| by
    let : Algebra ℚ B := ((algebraMap S B).comp (algebraMap ℚ S)).toAlgebra
    rw [coe_mapGradedCompletion_apply, gradedCompletion.coe_exp, gradedCompletion.coe_exp,
      coe_mapGradedCompletion_apply, ← subst_map_algebraMap hg,
      ← subst_map_algebraMap (a := map (f : A →+* B) (g : A⟦X⟧)) (hg.map (f : A →+* B))]
    refine (PowerSeries.map_subst hg _).trans ?_
    rw [← RingHom.comp_apply, ← map_comp, map_exp, map_exp]
    -- `map_subst` writes the map of `g` as `MvPowerSeries.map`, which is `PowerSeries.map`.
    rfl

end Exp

end GradedRingHom
