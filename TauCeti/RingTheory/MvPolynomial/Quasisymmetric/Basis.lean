/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Free
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Monomial
-- `CommSemiring.strongRankCondition_of_nontrivial`, for the dimension over a commutative semiring
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import TauCeti.Combinatorics.Enumerative.Composition

/-!
# The monomial basis of the quasisymmetric homogeneous polynomials

Let `σ` be a finite linearly ordered alphabet and `R` a commutative semiring. This file proves that
the monomial quasisymmetric polynomials `M_α` form an `R`-basis of the quasisymmetric polynomials
in `σ` that are homogeneous of degree `n`, indexed by the compositions `α` of `n` with at most
`Fintype.card σ` parts (`TauCeti.monomialQuasisymmetricBasis`). The coordinate of a polynomial `p`
at `α = (a_0, …, a_(k-1))` is the coefficient in `p` of `∏ᵢ x_(φ i)^(aᵢ)`, for any order embedding
`φ : Fin k ↪o σ` (`TauCeti.monomialQuasisymmetricBasis_repr_apply`).

The compositions with more parts than `σ` has letters are left out because their `M_α` vanish
(`TauCeti.monomialQuasisymmetric_eq_zero_of_card_lt`). In an alphabet with at least `n` letters
every composition of `n` takes part, and the dimension is the number `2 ^ (n - 1)` of compositions
of `n` (`TauCeti.finrank_quasisymmetricHomogeneousSubmodule_of_le`); in fewer letters it is
smaller.

## The route

A quasisymmetric polynomial has the same coefficient at the monomials `∏ᵢ x_(φ i)^(aᵢ)` of the
same composition `(a_0, …, a_(k-1))` along all strictly increasing `φ`, and every monomial is of
this shape for the composition of its exponents (`Composition.sum_single_ofFinsupp_blocksFun`).
So a quasisymmetric homogeneous polynomial of degree `n` is determined by its coefficients at one
monomial of each composition of `n`, which we take in the first letters of `σ`. These coefficients
may be prescribed arbitrarily, since the coefficient of `M_α` at the monomial of a composition `β`
is `1` if `α = β` and `0` otherwise (`TauCeti.coeff_sum_single_monomialQuasisymmetric`). The basis
is these coordinates.

The construction follows the monomial basis `TauCeti.msymmBasis` of the symmetric homogeneous
polynomials in `TauCeti/RingTheory/MvPolynomial/Symmetric/Schur/Basis.lean`, with its coordinate
and basis-vector lemmas, its `Module.Free` and `Module.Finite` instances and its dimension formula.

## Main definitions

* `TauCeti.monomialQuasisymmetricBasis σ R n`: **the monomial basis** of the quasisymmetric
  homogeneous polynomials of degree `n`.

## Main results

* `TauCeti.coe_monomialQuasisymmetricBasis`: the basis vectors are the `M_α`.
* `TauCeti.monomialQuasisymmetricBasis_repr_apply`: the coordinate at `α` is the coefficient of
  any monomial `∏ᵢ x_(φ i)^(aᵢ)` of `α` along an order embedding `φ`.
* `TauCeti.monomialQuasisymmetricBasis_repr_apply_orderEmbOfCardLe`: the coordinate at `α` is the
  coefficient of the monomial of `α` in the first letters of `σ`; the `simp` normal form.
* The quasisymmetric homogeneous polynomials of degree `n` are a free and finite module.
* `TauCeti.finrank_quasisymmetricHomogeneousSubmodule`: the dimension in degree `n` is the number
  of compositions of `n` with at most `Fintype.card σ` parts.
* `TauCeti.finrank_quasisymmetricHomogeneousSubmodule_of_le`,
  `TauCeti.finrank_quasisymmetricHomogeneousSubmodule_lt`: it is `2 ^ (n - 1)` in at least `n`
  letters and less in fewer.

## References

* I. M. Gessel, *Multipartite P-partitions and inner products of skew Schur functions*,
  Contemporary Mathematics 34 (1984).
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.19.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, §5.1.
-/

public section

namespace TauCeti

open Finsupp MvPolynomial

variable {σ R : Type*} [Fintype σ] [LinearOrder σ] [CommSemiring R] {n : ℕ}

/-- **A monomial quasisymmetric polynomial is quasisymmetric and homogeneous** of degree the
natural number its composition composes. -/
theorem monomialQuasisymmetric_mem_quasisymmetricHomogeneousSubmodule (α : Composition n) :
    monomialQuasisymmetric σ R α ∈ quasisymmetricHomogeneousSubmodule σ R n :=
  mem_quasisymmetricHomogeneousSubmodule.mpr
    ⟨isQuasisymmetric_monomialQuasisymmetric α, isHomogeneous_monomialQuasisymmetric α⟩

/-! ### Coordinates at the monomials of compositions -/

variable (σ) in
/-- The first `k` letters of `σ`, for a composition with `k ≤ Fintype.card σ` parts. -/
private noncomputable def firstLetters (α : {α : Composition n // α.length ≤ Fintype.card σ}) :
    Fin α.val.length ↪o σ :=
  Finset.univ.orderEmbOfCardLe (α.property.trans_eq Finset.card_univ.symm)

/-- A quasisymmetric polynomial has the same coefficient at a monomial `t` of degree `n` as at the
monomial of the composition of `t` in the first letters. -/
private theorem coeff_eq_coeff_firstLetters {p : MvPolynomial σ R} (hp : p.IsQuasisymmetric)
    {t : σ →₀ ℕ} (ht : t.degree = n) :
    p.coeff t = p.coeff (∑ i, single (firstLetters σ ⟨Composition.ofFinsupp t ht,
      (Composition.ofFinsupp_length t ht).trans_le (Finset.card_le_univ _)⟩ i)
        ((Composition.ofFinsupp t ht).blocksFun i)) := by
  rw [← congrArg p.coeff (Composition.sum_single_ofFinsupp_blocksFun t ht)]
  exact isQuasisymmetric_iff.mp hp _ _ (Composition.ofFinsupp t ht).one_le_blocksFun _ _

variable (σ R n) in
/-- The coordinates of a quasisymmetric homogeneous polynomial: its coefficients at the monomials
of the compositions of `n` in the first letters of `σ`. -/
private noncomputable def firstLettersCoeff :
    quasisymmetricHomogeneousSubmodule σ R n →ₗ[R]
      ({α : Composition n // α.length ≤ Fintype.card σ} →₀ R) :=
  (Finsupp.linearEquivFunOnFinite R R _).symm.toLinearMap ∘ₗ
    LinearMap.pi fun α => (lcoeff (R := R) (∑ i, single (firstLetters σ α i)
      (α.val.blocksFun i))).comp (quasisymmetricHomogeneousSubmodule σ R n).subtype

private theorem firstLettersCoeff_apply (p : quasisymmetricHomogeneousSubmodule σ R n)
    (α : {α : Composition n // α.length ≤ Fintype.card σ}) :
    firstLettersCoeff σ R n p α =
      (p : MvPolynomial σ R).coeff (∑ i, single (firstLetters σ α i) (α.val.blocksFun i)) := by
  simp [firstLettersCoeff]

/-- A quasisymmetric homogeneous polynomial is determined by its coordinates: away from degree `n`
homogeneity kills a coefficient, and in degree `n` quasisymmetry moves it to the first letters. -/
private theorem firstLettersCoeff_injective : Function.Injective (firstLettersCoeff σ R n) := by
  intro p q hpq
  obtain ⟨hpQ, hpH⟩ := mem_quasisymmetricHomogeneousSubmodule.mp p.property
  obtain ⟨hqQ, hqH⟩ := mem_quasisymmetricHomogeneousSubmodule.mp q.property
  refine Subtype.ext (MvPolynomial.ext _ _ fun t => ?_)
  by_cases ht : t.degree = n
  · have h := DFunLike.congr_fun hpq ⟨Composition.ofFinsupp t ht,
      (Composition.ofFinsupp_length t ht).trans_le (Finset.card_le_univ _)⟩
    rw [firstLettersCoeff_apply, firstLettersCoeff_apply] at h
    rw [coeff_eq_coeff_firstLetters hpQ ht, coeff_eq_coeff_firstLetters hqQ ht, h]
  · rw [hpH.coeff_eq_zero ht, hqH.coeff_eq_zero ht]

/-- The coordinates may be prescribed arbitrarily: the combination of the `M_α` with the prescribed
coefficients realizes them. -/
private theorem firstLettersCoeff_surjective : Function.Surjective (firstLettersCoeff σ R n) := by
  classical
  intro f
  refine ⟨⟨∑ α, f α • monomialQuasisymmetric σ R α.val, Submodule.sum_mem _ fun α _ =>
    Submodule.smul_mem _ _ (monomialQuasisymmetric_mem_quasisymmetricHomogeneousSubmodule α.val)⟩,
      Finsupp.ext fun β => ?_⟩
  simp [firstLettersCoeff_apply,
    coeff_sum_single_monomialQuasisymmetric _ _ (firstLetters σ β).strictMono, Subtype.val_inj]

/-! ### The monomial basis -/

variable (σ R n) in
/-- **The monomial basis** of the quasisymmetric polynomials of degree `n`, indexed by the
compositions of `n` with at most `Fintype.card σ` parts. Its basis vectors are the monomial
quasisymmetric polynomials `M_α` (`TauCeti.coe_monomialQuasisymmetricBasis`), and its coordinates
are coefficients (`TauCeti.monomialQuasisymmetricBasis_repr_apply`). -/
noncomputable def monomialQuasisymmetricBasis :
    Module.Basis {α : Composition n // α.length ≤ Fintype.card σ} R
      (quasisymmetricHomogeneousSubmodule σ R n) :=
  .ofRepr (LinearEquiv.ofBijective _ ⟨firstLettersCoeff_injective (σ := σ) (R := R) (n := n),
    firstLettersCoeff_surjective⟩)

/-- **The coordinates in the monomial basis are coefficients**: the coordinate of `p` at a
composition `α = (a_0, …, a_(k-1))` is the coefficient in `p` of `∏ᵢ x_(φ i)^(aᵢ)`, for any order
embedding `φ : Fin k ↪o σ`. -/
theorem monomialQuasisymmetricBasis_repr_apply (p : quasisymmetricHomogeneousSubmodule σ R n)
    (α : {α : Composition n // α.length ≤ Fintype.card σ}) (φ : Fin α.val.length ↪o σ) :
    (monomialQuasisymmetricBasis σ R n).repr p α =
      (p : MvPolynomial σ R).coeff (∑ i, single (φ i) (α.val.blocksFun i)) := by
  -- The coordinate map of `TauCeti.monomialQuasisymmetricBasis` is the map it was built from.
  have h : (monomialQuasisymmetricBasis σ R n).repr p = firstLettersCoeff σ R n p :=
    LinearEquiv.ofBijective_apply (f := firstLettersCoeff σ R n)
      (hf := ⟨firstLettersCoeff_injective, firstLettersCoeff_surjective⟩) p
  rw [h, firstLettersCoeff_apply]
  exact isQuasisymmetric_iff.mp (mem_quasisymmetricHomogeneousSubmodule.mp p.property).1 _ _
    α.val.one_le_blocksFun _ _

/-- **The coordinates in the monomial basis are coefficients at the first letters**: the
coordinate of `p` at a composition `α = (a_0, …, a_(k-1))` is the coefficient in `p` of
`∏ᵢ x_(φ i)^(aᵢ)` for `φ` the first `k` letters of `σ`. This is the normal form of a coordinate;
`TauCeti.monomialQuasisymmetricBasis_repr_apply` allows any order embedding `φ`. -/
@[simp]
theorem monomialQuasisymmetricBasis_repr_apply_orderEmbOfCardLe
    (p : quasisymmetricHomogeneousSubmodule σ R n)
    (α : {α : Composition n // α.length ≤ Fintype.card σ}) :
    (monomialQuasisymmetricBasis σ R n).repr p α =
      (p : MvPolynomial σ R).coeff (∑ i, single (Finset.univ.orderEmbOfCardLe
        (α.property.trans_eq Finset.card_univ.symm) i) (α.val.blocksFun i)) :=
  monomialQuasisymmetricBasis_repr_apply p α _

/-- **The vectors of the monomial basis are the monomial quasisymmetric polynomials.** -/
@[simp]
theorem coe_monomialQuasisymmetricBasis (α : {α : Composition n // α.length ≤ Fintype.card σ}) :
    ((monomialQuasisymmetricBasis σ R n α : quasisymmetricHomogeneousSubmodule σ R n) :
      MvPolynomial σ R) = monomialQuasisymmetric σ R α.val := by
  classical
  have h : (monomialQuasisymmetricBasis σ R n).repr (monomialQuasisymmetricBasis σ R n α) =
      (monomialQuasisymmetricBasis σ R n).repr
        ⟨monomialQuasisymmetric σ R α.val,
          monomialQuasisymmetric_mem_quasisymmetricHomogeneousSubmodule α.val⟩ := by
    refine (Module.Basis.repr_self _ α).trans (Finsupp.ext fun β => ?_).symm
    rw [monomialQuasisymmetricBasis_repr_apply _ β (firstLetters σ β),
      coeff_sum_single_monomialQuasisymmetric _ _ (firstLetters σ β).strictMono,
      Finsupp.single_apply]
    exact if_congr Subtype.ext_iff.symm rfl rfl
  exact congrArg Subtype.val ((monomialQuasisymmetricBasis σ R n).repr.injective h)

/-! ### The dimension -/

omit [Fintype σ] in
/-- The quasisymmetric polynomials of degree `n` in a finite alphabet form a free module, with the
monomial basis `TauCeti.monomialQuasisymmetricBasis`. -/
instance [Finite σ] : Module.Free R (quasisymmetricHomogeneousSubmodule σ R n) :=
  have := Fintype.ofFinite σ
  .of_basis (monomialQuasisymmetricBasis σ R n)

omit [Fintype σ] in
/-- The quasisymmetric polynomials of degree `n` in a finite alphabet form a finite module, spanned
by the monomial basis `TauCeti.monomialQuasisymmetricBasis`. -/
instance [Finite σ] : Module.Finite R (quasisymmetricHomogeneousSubmodule σ R n) :=
  have := Fintype.ofFinite σ
  .of_basis (monomialQuasisymmetricBasis σ R n)

variable (σ R n) in
/-- **The dimension of the quasisymmetric polynomials of degree `n`** in the alphabet `σ` is the
number of compositions of `n` with at most `Fintype.card σ` parts. -/
theorem finrank_quasisymmetricHomogeneousSubmodule [Nontrivial R] :
    Module.finrank R (quasisymmetricHomogeneousSubmodule σ R n) =
      Fintype.card {α : Composition n // α.length ≤ Fintype.card σ} :=
  Module.finrank_eq_card_basis (monomialQuasisymmetricBasis σ R n)

/-- **In at least `n` letters the dimension in degree `n` is `2 ^ (n - 1)`**, the number of
compositions of `n`. -/
theorem finrank_quasisymmetricHomogeneousSubmodule_of_le [Nontrivial R]
    (h : n ≤ Fintype.card σ) :
    Module.finrank R (quasisymmetricHomogeneousSubmodule σ R n) = 2 ^ (n - 1) := by
  rw [finrank_quasisymmetricHomogeneousSubmodule, ← composition_card]
  exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun α => α.length_le.trans h)

/-- **In fewer than `n` letters the dimension in degree `n` is less than `2 ^ (n - 1)`**, the
composition `(1, …, 1)` having more parts than the alphabet has letters. -/
theorem finrank_quasisymmetricHomogeneousSubmodule_lt [Nontrivial R] (h : Fintype.card σ < n) :
    Module.finrank R (quasisymmetricHomogeneousSubmodule σ R n) < 2 ^ (n - 1) := by
  rw [finrank_quasisymmetricHomogeneousSubmodule, ← composition_card]
  exact Fintype.card_subtype_lt (x := Composition.ones n) (by simpa using h)

end TauCeti
