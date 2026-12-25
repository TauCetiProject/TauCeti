/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Bialgebra
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.MvPowerSeries
public import TauCeti.RingTheory.MvPowerSeries.HomogeneousComponentSeries
import TauCeti.Data.Finsupp.Sum
import TauCeti.RingTheory.MvPolynomial.Basic
import TauCeti.RingTheory.MvPowerSeries.Rename

/-!
# Pairs of symmetric functions as power series in two infinite alphabets

Write `Λ_R` for the ring of symmetric functions over a commutative semiring `R`, `Λⁿ` for its
elements of degree `n`, and `R⟦x, y⟧` for the power series in two countable families of variables
`x₀, x₁, …` and `y₀, y₁, …`, that is `MvPowerSeries (ℕ ⊕ ℕ) R` with `x_i` the variable `Sum.inl i`
and `y_j` the variable `Sum.inr j`.
A tensor `f ⊗ g` of symmetric functions defines the power series `f(x) g(y)`, the product of the
power series of `f` in the first alphabet and that of `g` in the second. This file constructs the
resulting algebra homomorphism

`κ : Λ_R ⊗ Λ_R → R⟦x, y⟧`, `f ⊗ g ↦ f(x) g(y)`,

and proves that it is injective over every commutative ring, so that identities in `Λ_R ⊗ Λ_R` may
be checked, and are usually written, as identities between power series in two alphabets. For
instance, the Cauchy elements `∑_(λ ⊢ n) s_λ ⊗ s_λ` of `TauCeti.stableCauchy` have as images the
series `∑_(λ ⊢ n) s_λ(x) s_λ(y)`, whose sum over `n` is the Cauchy kernel `∏_(i,j) (1 - x_i y_j)⁻¹`,
defined in `TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Cauchy.Kernel`.
Such a sum `∑ₙ κ(zₙ)`, for a family of tensors `zₙ` of symmetric functions of degree `n`, has at
most one term in each degree. It is the power series `TauCeti.SymmetricFunction.twoAlphabetSum R z`.

Setting the variables outside two finite alphabets `x₀, …, x_(d-1)` and `y₀, …, y_(e-1)` to zero
turns `κ` into the specialization `TauCeti.SymmetricFunction.splitSpecialization R d e` of
`Λ_R ⊗ Λ_R` to polynomials in these two alphabets.

## Main definitions

* `TauCeti.SymmetricFunction.twoAlphabetMap R`: the algebra homomorphism `κ`.
* `TauCeti.SymmetricFunction.twoAlphabetSum R`: the linear map sending a family of tensors
  `zₙ ∈ Λⁿ ⊗ Λⁿ` to the power series `∑ₙ κ(zₙ)`.

## Main results

* `TauCeti.SymmetricFunction.killCompl_twoAlphabetMap`: restricted to two finite alphabets, `κ` is
  the split specialization.
* `TauCeti.SymmetricFunction.twoAlphabetMap_injective`: `κ` is injective over a commutative ring.
* `TauCeti.SymmetricFunction.coeff_sumElim_twoAlphabetMap`: over a commutative ring, the
  coefficients of `κ(z)` are the coordinates of `z` in the basis `m_μ ⊗ m_ν`.
* `TauCeti.SymmetricFunction.isWeightedHomogeneous_inl_twoAlphabetMap`,
  `TauCeti.SymmetricFunction.isWeightedHomogeneous_inr_twoAlphabetMap`,
  `TauCeti.SymmetricFunction.isHomogeneous_twoAlphabetMap`: on symmetric functions of degrees `m`
  and `n`, the values of `κ` are homogeneous of degree `m` in `x`, of degree `n` in `y`, and of
  total degree `m + n`.
* `TauCeti.SymmetricFunction.homogeneousComponent_two_mul_twoAlphabetSum`,
  `TauCeti.SymmetricFunction.homogeneousComponent_twoAlphabetSum_of_odd`: the homogeneous
  components of `∑ₙ κ(zₙ)` are `κ(zₙ)` in degree `2n`, and `0` in odd degrees.
* `TauCeti.SymmetricFunction.hasSum_twoAlphabetSum`: the sum `∑ₙ κ(zₙ)` converges coefficientwise.
* `TauCeti.SymmetricFunction.hasSum_twoAlphabetSum_of_sum_tmul_eq`: its expansions from expressions
  of the `zₙ` as sums of pure tensors.
* `TauCeti.SymmetricFunction.homogeneousComponentSeries_twoAlphabetSum`: the sum `∑ₙ κ(zₙ)` with the
  degree recorded by a new variable.
* `TauCeti.SymmetricFunction.homogeneousComponentSeries_killCompl_twoAlphabetSum`: the restriction
  of `∑ₙ κ(zₙ)` to two finite alphabets, with the degree recorded by a new variable.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 4, for the Cauchy identities as identities between power series in two sequences of
  variables `x` and `y`, and Section 5, Example 25, for the reading of `f ⊗ g` as `f(x) g(y)`.
-/

public section

open MvPolynomial TensorProduct

namespace TauCeti

namespace SymmetricFunction

section CommSemiring

variable (R : Type*) [CommSemiring R]

/-- **The two-alphabet map** `κ : Λ_R ⊗ Λ_R → R⟦x, y⟧`, `f ⊗ g ↦ f(x) g(y)`: the first tensor factor
is read as a power series in the variables `x_i = X (Sum.inl i)` and the second as a power series in
the variables `y_j = X (Sum.inr j)`. -/
noncomputable def twoAlphabetMap :
    SymmetricFunction R ⊗[R] SymmetricFunction R →ₐ[R] MvPowerSeries (ℕ ⊕ ℕ) R :=
  Algebra.TensorProduct.productMap
    ((MvPowerSeries.rename Function.Embedding.inl).comp (toMvPowerSeries R))
    ((MvPowerSeries.rename Function.Embedding.inr).comp (toMvPowerSeries R))

/-- The two-alphabet map sends a pure tensor `f ⊗ g` to `f(x) g(y)`. -/
@[simp]
theorem twoAlphabetMap_tmul (f g : SymmetricFunction R) :
    twoAlphabetMap R (f ⊗ₜ g) =
      MvPowerSeries.rename Function.Embedding.inl (toMvPowerSeries R f) *
        MvPowerSeries.rename Function.Embedding.inr (toMvPowerSeries R g) := by
  simp [twoAlphabetMap]

variable {R}

/-- The coefficient of `x^s y^t` in `f(x) g(y)` is the coefficient of `x^s` in `f(x)` times that of
`y^t` in `g(y)`. -/
theorem coeff_sumElim_twoAlphabetMap_tmul (f g : SymmetricFunction R) (s t : ℕ →₀ ℕ) :
    MvPowerSeries.coeff (s.sumElim t) (twoAlphabetMap R (f ⊗ₜ g)) =
      MvPowerSeries.coeff s (toMvPowerSeries R f) *
        MvPowerSeries.coeff t (toMvPowerSeries R g) := by
  rw [twoAlphabetMap_tmul, ← MvPowerSeries.coeff_embDomain_add_embDomain_rename_mul_rename _ _
    (e₁ := Function.Embedding.inl) (e₂ := Function.Embedding.inr) (by simp)]
  simp [← Finsupp.sumElim_add]

/-- **The two-alphabet map restricts to the split specializations**: setting to zero the variables
of `κ(z)` outside `x₀, …, x_(d-1)` and `y₀, …, y_(e-1)` gives the specialization of `z` to these two
finite alphabets. -/
@[simp]
theorem killCompl_twoAlphabetMap (d e : ℕ) (z : SymmetricFunction R ⊗[R] SymmetricFunction R) :
    MvPowerSeries.killCompl (Fin.valEmbedding.sumMap Fin.valEmbedding) (twoAlphabetMap R z) =
      (splitSpecialization R d e z : MvPowerSeries (Fin d ⊕ Fin e) R) := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => simp only [map_add, hz, hz', coe_add]
  | tmul f g =>
    ext v
    obtain ⟨⟨s, t⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective v
    rw [Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, MvPowerSeries.coeff_killCompl,
      Finsupp.embDomain_sumMap_sumElim, coeff_sumElim_twoAlphabetMap_tmul, coeff_coe,
      splitSpecialization_tmul, coeff_sumElim_rename_inl_mul_rename_inr,
      coeff_embDomain_toMvPowerSeries, coeff_embDomain_toMvPowerSeries]

/-! ### Homogeneity -/

/-- **The two-alphabet map respects the bidegree**: on tensors of symmetric functions of degrees `m`
and `n`, the only monomials `x^s y^t` with a nonzero coefficient are those with `|s| = m` and
`|t| = n`. -/
theorem degree_eq_of_coeff_sumElim_twoAlphabetMap_ne_zero {m n : ℕ}
    (z : stableSymmetricSubmodule R m ⊗[R] stableSymmetricSubmodule R n) {s t : ℕ →₀ ℕ}
    (h : MvPowerSeries.coeff (s.sumElim t) (twoAlphabetMap R
      (TensorProduct.map (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) m)
        (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n) z)) ≠ 0) :
    s.degree = m ∧ t.degree = n := by
  contrapose! h
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => simp only [map_add, hz, hz', add_zero]
  | tmul f g =>
    rw [TensorProduct.map_tmul, coeff_sumElim_twoAlphabetMap_tmul, DirectSum.lof_eq_of,
      DirectSum.lof_eq_of]
    by_cases hs : s.degree = m
    · rw [MvPowerSeries.IsHomogeneous.coeff_eq_zero (isHomogeneous_toMvPowerSeries_of g) (h hs),
        mul_zero]
    · rw [MvPowerSeries.IsHomogeneous.coeff_eq_zero (isHomogeneous_toMvPowerSeries_of f) hs,
        zero_mul]

/-- On tensors of symmetric functions of degrees `m` and `n`, the values of the two-alphabet map are
homogeneous of degree `a * m + b * n` when every `x_i` has weight `a` and every `y_j` has
weight `b`. -/
private theorem isWeightedHomogeneous_twoAlphabetMap {w : ℕ ⊕ ℕ → ℕ} {a b : ℕ}
    (ha : ∀ i, w (Sum.inl i) = a) (hb : ∀ j, w (Sum.inr j) = b) {m n k : ℕ}
    (hk : a * m + b * n = k)
    (z : stableSymmetricSubmodule R m ⊗[R] stableSymmetricSubmodule R n) :
    (twoAlphabetMap R (TensorProduct.map
      (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) m)
      (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n) z)).IsWeightedHomogeneous
        w k := by
  intro v hv
  obtain ⟨⟨s, t⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective v
  rw [Finsupp.sumFinsuppEquivProdFinsupp_symm_apply] at hv ⊢
  obtain ⟨rfl, rfl⟩ := degree_eq_of_coeff_sumElim_twoAlphabetMap_ne_zero z hv
  rw [← hk, Finsupp.weight_apply, Finsupp.sum_sumElim]
  simp [ha, hb, Finsupp.sum, Finsupp.degree_apply, Finset.mul_sum, mul_comm]

/-- **The two-alphabet map is homogeneous in `x`**: on tensors of symmetric functions of degrees `m`
and `n`, its values are homogeneous of degree `m` in the variables `x_i`. -/
theorem isWeightedHomogeneous_inl_twoAlphabetMap {m n : ℕ}
    (z : stableSymmetricSubmodule R m ⊗[R] stableSymmetricSubmodule R n) :
    (twoAlphabetMap R (TensorProduct.map
      (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) m)
      (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n) z)).IsWeightedHomogeneous
        (Sum.elim 1 0) m :=
  isWeightedHomogeneous_twoAlphabetMap (a := 1) (b := 0) (by simp) (by simp) (by simp) z

/-- **The two-alphabet map is homogeneous in `y`**: on tensors of symmetric functions of degrees `m`
and `n`, its values are homogeneous of degree `n` in the variables `y_j`. -/
theorem isWeightedHomogeneous_inr_twoAlphabetMap {m n : ℕ}
    (z : stableSymmetricSubmodule R m ⊗[R] stableSymmetricSubmodule R n) :
    (twoAlphabetMap R (TensorProduct.map
      (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) m)
      (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n) z)).IsWeightedHomogeneous
        (Sum.elim 0 1) n :=
  isWeightedHomogeneous_twoAlphabetMap (a := 0) (b := 1) (by simp) (by simp) (by simp) z

/-- **The two-alphabet map adds degrees**: on tensors of symmetric functions of degrees `m` and `n`,
its values are homogeneous of total degree `m + n`. -/
theorem isHomogeneous_twoAlphabetMap {m n : ℕ}
    (z : stableSymmetricSubmodule R m ⊗[R] stableSymmetricSubmodule R n) :
    (twoAlphabetMap R (TensorProduct.map
      (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) m)
      (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n) z)).IsHomogeneous (m + n) :=
  isWeightedHomogeneous_twoAlphabetMap (a := 1) (b := 1) (by simp) (by simp) (by simp) z

/-! ### Sums over all degrees -/

variable (R) in
/-- **The sum `∑ₙ κ(zₙ)`** of the power series in two alphabets defined by a family of tensors
`zₙ ∈ Λⁿ ⊗ Λⁿ`, one for each `n`. Since `κ(zₙ)` is homogeneous of degree `2n`, the coefficient of
a monomial of degree `k` is its coefficient in the single term `κ(z_(k / 2))`; the sum converges
coefficientwise (`TauCeti.SymmetricFunction.hasSum_twoAlphabetSum`). -/
noncomputable def twoAlphabetSum :
    (∀ n, stableSymmetricSubmodule R n ⊗[R] stableSymmetricSubmodule R n) →ₗ[R]
      MvPowerSeries (ℕ ⊕ ℕ) R :=
  LinearMap.pi fun v => MvPowerSeries.coeff v ∘ₗ (twoAlphabetMap R).toLinearMap ∘ₗ
    TensorProduct.map (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) (v.degree / 2))
      (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) (v.degree / 2)) ∘ₗ
    LinearMap.proj (v.degree / 2)

/-- The coefficient of a monomial of total degree `k` in `∑ₙ κ(zₙ)` is its coefficient in the term
`κ(zₙ)` with `n = k / 2`, rounded down. -/
theorem coeff_twoAlphabetSum
    (z : ∀ n, stableSymmetricSubmodule R n ⊗[R] stableSymmetricSubmodule R n) (v : ℕ ⊕ ℕ →₀ ℕ) :
    MvPowerSeries.coeff v (twoAlphabetSum R z) =
      MvPowerSeries.coeff v (twoAlphabetMap R (TensorProduct.map
        (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) (v.degree / 2))
        (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) (v.degree / 2))
          (z (v.degree / 2)))) :=
  -- a power series is by definition the function of its coefficients, and this is the function that
  -- defines `twoAlphabetSum`
  (rfl)

/-- **The homogeneous component of degree `2n` of `∑ₙ κ(zₙ)` is `κ(zₙ)`.** -/
@[simp]
theorem homogeneousComponent_two_mul_twoAlphabetSum
    (z : ∀ n, stableSymmetricSubmodule R n ⊗[R] stableSymmetricSubmodule R n) (n : ℕ) :
    MvPowerSeries.homogeneousComponent (2 * n) (twoAlphabetSum R z) =
      twoAlphabetMap R (TensorProduct.map
        (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
        (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (z n)) := by
  ext v
  rw [MvPowerSeries.coeff_homogeneousComponent, coeff_twoAlphabetSum]
  split_ifs with hv
  · rw [hv, Nat.mul_div_cancel_left n two_pos]
  · exact (MvPowerSeries.IsHomogeneous.coeff_eq_zero (isHomogeneous_twoAlphabetMap (z n))
      (by omega)).symm

/-- **The sum `∑ₙ κ(zₙ)` has no homogeneous component of odd degree.** -/
@[simp]
theorem homogeneousComponent_twoAlphabetSum_of_odd
    (z : ∀ n, stableSymmetricSubmodule R n ⊗[R] stableSymmetricSubmodule R n) {k : ℕ}
    (hk : Odd k) : MvPowerSeries.homogeneousComponent k (twoAlphabetSum R z) = 0 := by
  ext v
  rw [MvPowerSeries.coeff_homogeneousComponent, coeff_twoAlphabetSum, map_zero, ite_eq_right_iff]
  exact fun hv => MvPowerSeries.IsHomogeneous.coeff_eq_zero
    (isHomogeneous_twoAlphabetMap (z (v.degree / 2))) (by grind)

/-- **The sum `∑ₙ κ(zₙ)` is balanced**: a monomial `x^s y^t` of different degrees in `x` and in `y`
has coefficient `0`. -/
@[simp]
theorem coeff_sumElim_twoAlphabetSum_of_degree_ne
    (z : ∀ n, stableSymmetricSubmodule R n ⊗[R] stableSymmetricSubmodule R n) {s t : ℕ →₀ ℕ}
    (h : s.degree ≠ t.degree) :
    MvPowerSeries.coeff (s.sumElim t) (twoAlphabetSum R z) = 0 := by
  rw [coeff_twoAlphabetSum]
  contrapose! h
  obtain ⟨hs, ht⟩ := degree_eq_of_coeff_sumElim_twoAlphabetMap_ne_zero _ h
  exact hs.trans ht.symm

/-- **The coefficient of `x^s y^t` in `∑ₙ κ(zₙ)`** is its coefficient in the term `κ(zₙ)` with
`n = |s|`, the degree in `x`. -/
theorem coeff_sumElim_twoAlphabetSum
    (z : ∀ n, stableSymmetricSubmodule R n ⊗[R] stableSymmetricSubmodule R n) (s t : ℕ →₀ ℕ) :
    MvPowerSeries.coeff (s.sumElim t) (twoAlphabetSum R z) =
      MvPowerSeries.coeff (s.sumElim t) (twoAlphabetMap R (TensorProduct.map
        (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) s.degree)
        (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) s.degree) (z s.degree))) := by
  by_cases h : s.degree = t.degree
  · have hn : (s.sumElim t).degree / 2 = s.degree := by
      simp [Finsupp.sumElim_eq_add, Finsupp.degree_mapDomain, ← h, ← two_mul]
    rw [coeff_twoAlphabetSum, hn]
  · rw [coeff_sumElim_twoAlphabetSum_of_degree_ne z h]
    contrapose! h
    exact (degree_eq_of_coeff_sumElim_twoAlphabetMap_ne_zero _ h.symm).2.symm

open scoped MvPowerSeries.WithPiTopology in
/-- **The sum `∑ₙ κ(zₙ)` converges coefficientwise to `twoAlphabetSum R z`**, for every topology on
the coefficient ring: each coefficient of the sum has at most one nonzero term. -/
theorem hasSum_twoAlphabetSum [TopologicalSpace R]
    (z : ∀ n, stableSymmetricSubmodule R n ⊗[R] stableSymmetricSubmodule R n) :
    HasSum (fun n => twoAlphabetMap R (TensorProduct.map
      (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
      (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (z n)))
        (twoAlphabetSum R z) := by
  refine MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff.mpr fun v => ?_
  obtain ⟨⟨s, t⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective v
  rw [Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, coeff_sumElim_twoAlphabetSum]
  refine hasSum_single s.degree fun n hn => ?_
  contrapose! hn
  exact (degree_eq_of_coeff_sumElim_twoAlphabetMap_ne_zero (z n) hn).1.symm

open scoped MvPowerSeries.WithPiTopology in
/-- If each `zₙ` is a finite sum of tensors `w n i`, then `∑ₙ κ(zₙ)` is the sum of all the
`κ(w n i)`. -/
private theorem hasSum_twoAlphabetSum_of_sum_eq [TopologicalSpace R] {ι : ℕ → Type*}
    [∀ n, Fintype (ι n)]
    {z : ∀ n, stableSymmetricSubmodule R n ⊗[R] stableSymmetricSubmodule R n}
    {w : ∀ n, ι n → stableSymmetricSubmodule R n ⊗[R] stableSymmetricSubmodule R n}
    (h : ∀ n, ∑ i, w n i = z n) :
    HasSum (fun p : Σ n, ι n => twoAlphabetMap R
      (TensorProduct.map (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) p.1)
        (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) p.1) (w p.1 p.2)))
      (twoAlphabetSum R z) := by
  refine MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff.mpr fun v => ?_
  -- only the terms of degree `|v| / 2` contribute to the coefficient at `v`
  refine ((sigma_mk_injective (i := v.degree / 2)).hasSum_iff ?_).mp ?_
  · rintro ⟨n, i⟩ hp
    refine MvPowerSeries.IsHomogeneous.coeff_eq_zero (isHomogeneous_twoAlphabetMap (w n i))
      fun hv => hp ?_
    obtain rfl : v.degree / 2 = n := by omega
    exact Set.mem_range_self i
  · rw [coeff_twoAlphabetSum, ← h, map_sum, map_sum, map_sum]
    exact hasSum_fintype _

open scoped MvPowerSeries.WithPiTopology in
/-- **Expansions of `∑ₙ κ(zₙ)`**: if `zₙ = ∑ᵢ uᵢ ⊗ vᵢ` for finite families `u n` and `v n` of
symmetric functions of each degree `n`, then `∑ₙ κ(zₙ)` is the sum of all the products
`u(x) v(y)`. -/
theorem hasSum_twoAlphabetSum_of_sum_tmul_eq [TopologicalSpace R] {ι : ℕ → Type*}
    [∀ n, Fintype (ι n)] {z : ∀ n, stableSymmetricSubmodule R n ⊗[R] stableSymmetricSubmodule R n}
    {u v : ∀ n, ι n → stableSymmetricSubmodule R n} (h : ∀ n, ∑ i, u n i ⊗ₜ[R] v n i = z n) :
    HasSum (fun p : Σ n, ι n =>
      MvPowerSeries.rename Function.Embedding.inl
          (toMvPowerSeries R (DirectSum.of _ p.1 (u p.1 p.2))) *
        MvPowerSeries.rename Function.Embedding.inr
          (toMvPowerSeries R (DirectSum.of _ p.1 (v p.1 p.2))))
      (twoAlphabetSum R z) := by
  simpa only [TensorProduct.map_tmul, twoAlphabetMap_tmul, DirectSum.lof_eq_of] using
    hasSum_twoAlphabetSum_of_sum_eq h

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- **The two-alphabet map is injective**: an element of `Λ_R ⊗ Λ_R` is determined by its power
series in two infinite alphabets. -/
theorem twoAlphabetMap_injective : Function.Injective (twoAlphabetMap R) := fun z z' h =>
  ext_splitSpecialization R fun d => coe_injective _ _ <| by
    rw [← killCompl_twoAlphabetMap, h, killCompl_twoAlphabetMap]

/-- **The coefficients of the two-alphabet map are monomial coordinates**: the coefficient of
`x^s y^t` in `κ(z)` is the coordinate of `z` in the basis `m_μ ⊗ m_ν` of `Λ_R ⊗ Λ_R`, for `μ` and
`ν` the partitions formed by the nonzero exponents of `s` and of `t`. -/
theorem coeff_sumElim_twoAlphabetMap (z : SymmetricFunction R ⊗[R] SymmetricFunction R)
    (s t : ℕ →₀ ℕ) :
    MvPowerSeries.coeff (s.sumElim t) (twoAlphabetMap R z) =
      ((monomialBasis R).tensorProduct (monomialBasis R)).repr z
        (⟨s.degree, weightPartition s rfl⟩, ⟨t.degree, weightPartition t rfl⟩) := by
  induction z using TensorProduct.inductionOn with
  | tmul f g =>
    rw [coeff_sumElim_twoAlphabetMap_tmul, coeff_toMvPowerSeries, coeff_toMvPowerSeries,
      Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm]
  | add z z' hz hz' => rw [map_add, map_add, map_add, add_apply, hz, hz']

/-- **The sum `∑ₙ κ(zₙ)` with the degree recorded by a new variable**: replacing each variable by
its product with a new variable `T` turns `∑ₙ κ(zₙ)` into `∑ₙ κ(zₙ) T²ⁿ`. -/
theorem homogeneousComponentSeries_twoAlphabetSum
    (z : ∀ n, stableSymmetricSubmodule R n ⊗[R] stableSymmetricSubmodule R n) :
    MvPowerSeries.homogeneousComponentSeries (ℕ ⊕ ℕ) R (twoAlphabetSum R z) =
      PowerSeries.expand 2 two_ne_zero (PowerSeries.mk fun n => twoAlphabetMap R
        (TensorProduct.map (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
          (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (z n))) := by
  ext1 k
  rw [MvPowerSeries.coeff_homogeneousComponentSeries]
  obtain ⟨n, rfl | rfl⟩ := k.even_or_odd'
  · rw [homogeneousComponent_two_mul_twoAlphabetSum, PowerSeries.coeff_expand_mul,
      PowerSeries.coeff_mk]
  · rw [homogeneousComponent_twoAlphabetSum_of_odd z (odd_two_mul_add_one n),
      PowerSeries.coeff_expand_of_not_dvd 2 two_ne_zero _ (by omega)]

/-- **The sum `∑ₙ κ(zₙ)` in two finite alphabets**: set to zero the variables outside
`x₀, …, x_(d-1)` and `y₀, …, y_(e-1)`, and replace each remaining variable by its product with a new
variable `T`. The result is `∑ₙ Pₙ T²ⁿ`, for `Pₙ` the specialization of `zₙ` to these two
alphabets. -/
theorem homogeneousComponentSeries_killCompl_twoAlphabetSum
    (z : ∀ n, stableSymmetricSubmodule R n ⊗[R] stableSymmetricSubmodule R n) (d e : ℕ) :
    MvPowerSeries.homogeneousComponentSeries (Fin d ⊕ Fin e) R
        (MvPowerSeries.killCompl (Fin.valEmbedding.sumMap Fin.valEmbedding)
          (twoAlphabetSum R z)) =
      PowerSeries.expand 2 two_ne_zero (PowerSeries.map coeToMvPowerSeries.ringHom
        (PowerSeries.mk fun n => splitSpecialization R d e (TensorProduct.map
          (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
          (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (z n)))) := by
  ext1 k
  rw [MvPowerSeries.coeff_homogeneousComponentSeries,
    ← MvPowerSeries.killCompl_homogeneousComponent]
  obtain ⟨n, rfl | rfl⟩ := k.even_or_odd'
  · rw [homogeneousComponent_two_mul_twoAlphabetSum, killCompl_twoAlphabetMap,
      PowerSeries.coeff_expand_mul, PowerSeries.coeff_map, PowerSeries.coeff_mk,
      coeToMvPowerSeries.ringHom_apply]
  · rw [homogeneousComponent_twoAlphabetSum_of_odd z (odd_two_mul_add_one n), map_zero,
      PowerSeries.coeff_expand_of_not_dvd 2 two_ne_zero _ (by omega)]

end CommRing

end SymmetricFunction

end TauCeti
