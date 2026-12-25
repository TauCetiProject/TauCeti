/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Generators
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Sum
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.ZMod
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.MvPolynomial.Eval
import TauCeti.Data.Fintype.Fiber.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Generic

/-!
# The universal polynomials of λ-rings

A special λ-ring is a pre-λ ring whose operations on products and on iterated operations are
given by universal integral polynomials, those computed by the splitting principle from sums of
line elements. If `x` and `y` were sums of lines with roots `xᵢ` and `yⱼ`, so that
`λᵏ x = eₖ(xᵢ)` and `λᵏ y = eₖ(yⱼ)`, then

```text
λⁿ (x y)   = eₙ(xᵢ yⱼ)                       = Pₙ(λ¹ x, …, λⁿ x; λ¹ y, …, λⁿ y),
λⁿ (λᵐ x)  = eₙ(x_{i₁} ⋯ x_{iₘ} : i₁ < ⋯ < iₘ) = P_{n,m}(λ¹ x, …, λⁿᵐ x).
```

This file constructs the *universal product polynomial* `Pₙ` and the *universal iteration
polynomial* `P_{n,m}`, as integer polynomials in the elementary symmetric functions of the
original alphabets, and proves their defining identities: for every commutative ring `S` and all
finite multisets `s`, `t` of elements of `S`, of any sizes,

```text
Pₙ(e₁(s), e₂(s), …; e₁(t), e₂(t), …) = eₙ(s t),
P_{n,m}(e₁(s), e₂(s), …)             = eₙ(products of the m-element submultisets of s).
```

It also constructs the *universal Adams polynomial* `Nₙ`, Newton's expression of the power sum
`pₙ(s) = ∑_{x ∈ s} xⁿ` through `e₁(s), e₂(s), …`; it computes the Adams operation `ψⁿ x` of a
pre-λ ring from `λ¹ x, …, λⁿ x`. Substituting `P_{r+1}` for each variable `X r` of `Nₙ` gives
`Nₙ(a) Nₙ(b)`, substituting `Nₙ(P_{1,r+1}, P_{2,r+1}, …)` for each `X r` of `Nₘ` gives `Nₙₘ`, and
`N_p ≡ a₁ᵖ` modulo a prime `p`: these are the universal forms of the multiplicativity and
composition of the Adams operations of a special λ-ring and of the congruence `ψᵖ x ≡ xᵖ`. All
three are checked on finite multisets, as `pₙ(s t) = pₙ(s) pₙ(t)`, `pₘ(sⁿ) = pₙₘ(s)` and
`p_p(s) ≡ e₁(s)ᵖ` modulo `p`, which suffices because an integer polynomial in the elementary
symmetric functions of one or two alphabets is determined by its values on finite multisets
(`TauCeti.eq_of_forall_aeval_multiset_esymm`, `TauCeti.eq_of_forall_aeval_multiset_esymm_sumElim`).

Since the identities hold for alphabets of every size, the polynomials are stable under adjoining
unused variables, and since they hold in every commutative ring, they commute with every ring
homomorphism; in particular their reductions modulo any integer are defined without inverting
anything. The polynomials are unique with these properties, and `Pₙ` is symmetric in its two
alphabets.

The existence of such polynomials is the fundamental theorem of symmetric functions: the
alphabet-indexed families of the right-hand sides are compatible symmetric functions, so lie in
the polynomial ring on the elementary symmetric functions
(`TauCeti.SymmetricFunction.esymmAlgEquiv`). For the product polynomial the first alphabet enters
only through the coefficients `eₖ(s)` of `∏_{x ∈ s} (1 + x u) = ∑ₖ eₖ(s) uᵏ`, so the fundamental
theorem is applied once, over the ring of polynomials in those coefficients: `eₙ(s t)` is the
coefficient of `uⁿ` in `∏_{y ∈ t} ∑ₖ eₖ(s) (y u)ᵏ`.

## Indexing

The variable `X r` stands for the elementary symmetric function `e_(r + 1)`, as in
`TauCeti.SymmetricFunction.esymmAlgHom`; equivalently, for the operation `λ^(r + 1)`. The product
polynomial has variables `X (Sum.inl r)` for the first alphabet and `X (Sum.inr r)` for the
second.

## Main definitions

* `TauCeti.lambdaProductPoly n`: the universal product polynomial `Pₙ`.
* `TauCeti.lambdaIterationPoly n m`: the universal iteration polynomial `P_{n,m}`.
* `TauCeti.lambdaAdamsPoly n`: the universal Adams polynomial `Nₙ`.

## Main results

* `TauCeti.eq_of_forall_aeval_multiset_esymm`, `TauCeti.eq_of_forall_aeval_multiset_esymm_sumElim`:
  integer polynomials in the elementary symmetric functions of one or two alphabets are determined
  by their values on finite multisets.
* `TauCeti.aeval_lambdaProductPoly`, `TauCeti.aeval_lambdaIterationPoly`,
  `TauCeti.aeval_lambdaAdamsPoly`: the defining identities.
* `TauCeti.lambdaAdamsPoly_eq_sum`: Newton's recurrence for `Nₙ`.
* `TauCeti.aeval_lambdaProductPoly_lambdaAdamsPoly`,
  `TauCeti.aeval_aeval_lambdaIterationPoly_lambdaAdamsPoly`,
  `TauCeti.natCast_dvd_lambdaAdamsPoly_sub_X_pow`: multiplicativity, composition and the
  congruence at a prime, in universal form.
* `TauCeti.eq_lambdaProductPoly`, `TauCeti.eq_lambdaIterationPoly`: uniqueness.
* `TauCeti.rename_swap_lambdaProductPoly`: `Pₙ(a; b) = Pₙ(b; a)`.
* `TauCeti.lambdaProductPoly_two`: `P₂ = a₁² b₂ + a₂ b₁² - 2 a₂ b₂`.
* `TauCeti.aeval_lambdaProductPoly_coeff_esymm`: `Pₙ(a₁, a₂, …; e₁(t), e₂(t), …)` is the coefficient
  of `uⁿ` in `∏_{y ∈ t} (1 + a₁ y u + a₂ y² u² + ⋯)`, for arbitrary `a₁, a₂, …`.
* `TauCeti.isWeightedHomogeneous_lambdaProductPoly_left`,
  `TauCeti.isWeightedHomogeneous_lambdaProductPoly_right`,
  `TauCeti.isWeightedHomogeneous_lambdaIterationPoly`,
  `TauCeti.isWeightedHomogeneous_lambdaAdamsPoly`: `Pₙ` has degree `n` in each alphabet, `P_{n,m}`
  has degree `n * m`, and `Nₙ` has degree `n`.
* `TauCeti.lambdaIterationPoly_two_two`: `P_{2,2} = a₁ a₃ - a₄`.
* `TauCeti.lambdaProductPoly_one`, `TauCeti.lambdaIterationPoly_one_left`,
  `TauCeti.lambdaIterationPoly_one_right`: the identities in degree one.
* `TauCeti.lambdaIterationPoly_zero_left`, `TauCeti.lambdaIterationPoly_zero_right`: the iteration
  polynomials in degree zero.

## References

* C. A. Weibel, *The K-book*, §II.4, 4.3–4.3.2.
* M. F. Atiyah, D. O. Tall, *Group representations, λ-rings and the J-homomorphism*,
  Topology 8 (1969), §I.1.
-/

public section

open MvPolynomial

namespace TauCeti

/-! ### Identities between integer polynomials in elementary symmetric functions -/

/-- **An integer polynomial in the elementary symmetric functions is determined by its values**: two
polynomials in the variables `X r`, standing for `e_(r + 1)`, that agree at the elementary
symmetric functions of every finite multiset in every commutative ring are equal. -/
theorem eq_of_forall_aeval_multiset_esymm {p q : MvPolynomial ℕ ℤ}
    (h : ∀ (S : Type) [CommRing S] (s : Multiset S),
      aeval (fun r => s.esymm (r + 1)) p = aeval (fun r => s.esymm (r + 1)) q) :
    p = q := by
  refine SymmetricFunction.eq_of_forall_aeval_esymm fun d => ?_
  have h' := h _ (Finset.univ.val.map (X : Fin d → MvPolynomial (Fin d) ℤ))
  -- `h` evaluates through `Ring.toIntAlgebra`, `MvPolynomial.esymm` through the `MvPolynomial`
  -- algebra structure: compare both as evaluations along `Int.castRingHom`
  rw [aeval_eq_eval₂_intCastRingHom, aeval_eq_eval₂_intCastRingHom] at h'
  rw [aeval_eq_eval₂_intCastRingHom, aeval_eq_eval₂_intCastRingHom]
  simpa only [esymm_eq_multiset_esymm] using h'

/-- **An integer polynomial in the elementary symmetric functions of two alphabets is determined by
its values**: two polynomials in the variables `X (Sum.inl r)` and `X (Sum.inr r)`, standing for
`e_(r + 1)` of a first and a second alphabet, that agree at the elementary symmetric functions of
every pair of finite multisets in every commutative ring are equal. -/
theorem eq_of_forall_aeval_multiset_esymm_sumElim {p q : MvPolynomial (ℕ ⊕ ℕ) ℤ}
    (h : ∀ (S : Type) [CommRing S] (s t : Multiset S),
      aeval (Sum.elim (fun r => s.esymm (r + 1)) (fun r => t.esymm (r + 1))) p =
        aeval (Sum.elim (fun r => s.esymm (r + 1)) (fun r => t.esymm (r + 1))) q) :
    p = q := by
  -- Both polynomials only involve variables of index `< N` for some `N`, so they are renamings of
  -- polynomials in `Fin N ⊕ Fin N`. On these, evaluation at the elementary symmetric polynomials of
  -- two alphabets of `N` letters is injective.
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ v ∈ p.vars ∪ q.vars, Sum.elim id id v < N :=
    ⟨_, fun v hv => Nat.lt_succ_of_le (Finset.le_sup (f := Sum.elim id id) hv)⟩
  have hι : Function.Injective (Sum.map (Fin.val : Fin N → ℕ) (Fin.val : Fin N → ℕ)) :=
    Fin.val_injective.sumMap Fin.val_injective
  have hrange (r : MvPolynomial (ℕ ⊕ ℕ) ℤ) (hr : ∀ v ∈ r.vars, Sum.elim id id v < N) :
      (r.vars : Set (ℕ ⊕ ℕ)) ⊆ Set.range (Sum.map (Fin.val : Fin N → ℕ) (Fin.val : Fin N → ℕ)) := by
    rintro (a | a) hv
    · exact ⟨Sum.inl ⟨a, hr _ hv⟩, rfl⟩
    · exact ⟨Sum.inr ⟨a, hr _ hv⟩, rfl⟩
  obtain ⟨p', rfl⟩ := exists_rename_eq_of_vars_subset_range p _ hι
    (hrange p fun v hv => hN v (Finset.mem_union_left _ hv))
  obtain ⟨q', rfl⟩ := exists_rename_eq_of_vars_subset_range q _ hι
    (hrange q fun v hv => hN v (Finset.mem_union_right _ hv))
  congr 1
  let x : Multiset (MvPolynomial (Fin N ⊕ Fin N) ℤ) := Finset.univ.val.map fun i => X (Sum.inl i)
  let y : Multiset (MvPolynomial (Fin N ⊕ Fin N) ℤ) := Finset.univ.val.map fun i => X (Sum.inr i)
  have hp := h _ x y
  have hfam : (Sum.elim (fun i : Fin N => rename Sum.inl (esymm (Fin N) ℤ (i + 1)))
      fun j : Fin N => rename Sum.inr (esymm (Fin N) ℤ (j + 1))) =
      Sum.elim (fun r => x.esymm (r + 1)) (fun r => y.esymm (r + 1)) ∘
        Sum.map (Fin.val : Fin N → ℕ) (Fin.val : Fin N → ℕ) := by
    ext (i | j) <;>
      simp [x, y, esymm_eq_multiset_esymm, ← Multiset.esymm_map, Function.comp_def]
  refine algebraicIndependent_iff_injective_aeval.mp
    (algebraicIndependent_esymm_sum_type ℤ (σ := Fin N) (τ := Fin N) (m := N) (n := N)
      (by simp) (by simp)) ?_
  -- `h` evaluates through `Ring.toIntAlgebra`, the algebraic independence through the
  -- `MvPolynomial` algebra structure: compare both as evaluations along `Int.castRingHom`
  rw [aeval_rename, aeval_rename, aeval_eq_eval₂_intCastRingHom,
    aeval_eq_eval₂_intCastRingHom] at hp
  rw [aeval_eq_eval₂_intCastRingHom, aeval_eq_eval₂_intCastRingHom, hfam, hp]

/-! ### The iteration polynomial -/

section Iteration

/-- The values `eₙ(products of the m-element submultisets of x₁, …, x_d)`, as a compatible family
of symmetric polynomials of degree `n * m`. -/
private noncomputable def iterationFamily (n m d : ℕ) : MvPolynomial (Fin d) ℤ :=
  (((Finset.univ.val.map (X : Fin d → MvPolynomial (Fin d) ℤ)).powersetCard m).map
    Multiset.prod).esymm n

private theorem iterationFamily_mem (n m d : ℕ) :
    iterationFamily n m d ∈ symmetricHomogeneousSubmodule (Fin d) ℤ (n * m) := by
  refine mem_symmetricHomogeneousSubmodule.mpr
    ⟨fun e => ?_, IsHomogeneous.multiset_esymm _ (fun x hx => ?_) n⟩
  · rw [iterationFamily, Multiset.map_esymm_map_prod_powersetCard, map_rename_univ_val_map_X]
  · obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨hvu, hcard⟩ := Multiset.mem_powersetCard.mp hv
    simpa [hcard] using IsHomogeneous.multiset_prod v (k := 1) fun x hx => by
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le hvu hx)
      exact isHomogeneous_X ℤ i

private theorem aeval_snoc_zero_iterationFamily (n m d : ℕ) :
    aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) ℤ) 0) (iterationFamily n m (d + 1)) =
      iterationFamily n m d := by
  rw [iterationFamily, Multiset.map_esymm_map_prod_powersetCard,
    map_aeval_snoc_zero_univ_val_map_X, Multiset.esymm_map_prod_powersetCard_cons_zero,
    iterationFamily]

/-- The symmetric function `eₙ(products of the m-element submultisets of the alphabet)`, of degree
`n * m`. -/
private noncomputable def iterationFunction (n m : ℕ) : SymmetricFunction ℤ :=
  DirectSum.of _ (n * m) ⟨fun d => ⟨iterationFamily n m d, iterationFamily_mem n m d⟩,
    mem_stableSymmetricSubmodule.mpr (aeval_snoc_zero_iterationFamily n m)⟩

private theorem specialization_iterationFunction (n m d : ℕ) :
    SymmetricFunction.specialization ℤ d (iterationFunction n m) = iterationFamily n m d := by
  rw [iterationFunction, SymmetricFunction.specialization_of, stableSymmetricProj_mk]

/-- **The universal iteration polynomial** `P_{n,m}`: the integer polynomial, in the variables
`X r` standing for `e_(r + 1)`, with
`P_{n,m}(e₁(s), e₂(s), …) = eₙ(products of the m-element submultisets of s)` for every finite
multiset `s` in every commutative ring (`TauCeti.aeval_lambdaIterationPoly`). In a special λ-ring
it expresses `λⁿ (λᵐ x)` through `λ¹ x, …, λⁿᵐ x`. -/
noncomputable def lambdaIterationPoly (n m : ℕ) : MvPolynomial ℕ ℤ :=
  (SymmetricFunction.esymmAlgEquiv ℤ).symm (iterationFunction n m)

/-- **The defining identity of the universal iteration polynomial**: for every finite multiset
`s` of elements of a commutative ring,
`P_{n,m}(e₁(s), e₂(s), …) = eₙ(products of the m-element submultisets of s)`. -/
@[simp]
theorem aeval_lambdaIterationPoly {S : Type*} [CommRing S] (n m : ℕ) (s : Multiset S) :
    aeval (fun r => s.esymm (r + 1)) (lambdaIterationPoly n m) =
      ((s.powersetCard m).map Multiset.prod).esymm n := by
  obtain ⟨f, hf⟩ := Multiset.exists_map_univ_eq (X := Fin s.card) s (Fintype.card_fin _).symm
  rw [← hf, aeval_def, lambdaIterationPoly, SymmetricFunction.eval₂_esymmAlgEquiv_symm,
    specialization_iterationFunction, iterationFamily, ← coe_eval₂Hom,
    Multiset.map_esymm_map_prod_powersetCard, Multiset.map_map]
  simp [Function.comp_def]

/-- **The universal iteration polynomial `P_{n,m}` has degree `n * m`**: it is weighted homogeneous
of weight `n * m` when `X r`, standing for `e_(r + 1)`, has weight `r + 1`. -/
theorem isWeightedHomogeneous_lambdaIterationPoly (n m : ℕ) :
    IsWeightedHomogeneous (· + 1) (lambdaIterationPoly n m) (n * m) :=
  SymmetricFunction.isWeightedHomogeneous_esymmAlgEquiv_symm_of _ _

/-- **Uniqueness of the universal iteration polynomial**: a polynomial with the defining identity
of `TauCeti.lambdaIterationPoly` in every commutative ring is that polynomial. -/
theorem eq_lambdaIterationPoly {n m : ℕ} {p : MvPolynomial ℕ ℤ}
    (h : ∀ (S : Type) [CommRing S] (s : Multiset S),
      aeval (fun r => s.esymm (r + 1)) p = ((s.powersetCard m).map Multiset.prod).esymm n) :
    p = lambdaIterationPoly n m :=
  eq_of_forall_aeval_multiset_esymm fun S _ s =>
    (h S s).trans (aeval_lambdaIterationPoly n m s).symm

/-- `P_{0,m} = 1`. -/
@[simp]
theorem lambdaIterationPoly_zero_left (m : ℕ) : lambdaIterationPoly 0 m = 1 :=
  (eq_lambdaIterationPoly fun _ _ _ => by simp).symm

/-- `P_{n,0}` is `1` for `n ≤ 1` and `0` for `n ≥ 2`: it is the value of `eₙ` at the one-element
multiset `{1}`. -/
@[simp]
theorem lambdaIterationPoly_zero_right (n : ℕ) :
    lambdaIterationPoly n 0 = if n ≤ 1 then 1 else 0 := by
  refine (eq_lambdaIterationPoly fun _ _ _ => ?_).symm
  rcases n with _ | _ | n
  · simp
  · simp [Multiset.esymm_one]
  · simp [Multiset.esymm_of_card_lt]

/-- `P_{1,m} = a_m` for `m ≠ 0`: `λ¹ (λᵐ x) = λᵐ x`. -/
@[simp]
theorem lambdaIterationPoly_one_left {m : ℕ} (hm : m ≠ 0) :
    lambdaIterationPoly 1 m = X (m - 1) := by
  refine (eq_lambdaIterationPoly fun _ _ s => ?_).symm
  rw [aeval_X, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm), Multiset.esymm_one,
    Multiset.esymm]

/-- `P_{n,1} = aₙ` for `n ≠ 0`: `λⁿ (λ¹ x) = λⁿ x`. -/
@[simp]
theorem lambdaIterationPoly_one_right {n : ℕ} (hn : n ≠ 0) :
    lambdaIterationPoly n 1 = X (n - 1) := by
  refine (eq_lambdaIterationPoly fun _ _ s => ?_).symm
  rw [aeval_X, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn), Multiset.powersetCard_one,
    Multiset.map_map]
  simp

/-- `P_{2,2} = a₁ a₃ - a₄`, which expresses `λ² (λ² x)`. At the exterior powers `(4, 6, 4, 1)` of
a rank-four bundle it gives `15`, the rank of the exterior square of its rank-six exterior
square. -/
theorem lambdaIterationPoly_two_two : lambdaIterationPoly 2 2 = X 0 * X 2 - X 3 := by
  refine (eq_lambdaIterationPoly fun _ _ s => ?_).symm
  simp only [map_sub, map_mul, aeval_X]
  induction s using Multiset.induction_on with
  | empty => simp [Multiset.esymm, Multiset.powersetCard_zero_right]
  | cons a s ih =>
    have h₁ : ((s.powersetCard 1).map (Multiset.cons a)).map Multiset.prod = s.map (a • ·) := by
      rw [Multiset.powersetCard_one, Multiset.map_map, Multiset.map_map]
      simp [Function.comp_def]
    have h₂ : ((s.powersetCard 2).map Multiset.prod).esymm 1 = s.esymm 2 := by
      rw [Multiset.esymm_one, Multiset.esymm]
    rw [Multiset.powersetCard_cons, Multiset.map_add, h₁, Multiset.esymm_add,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Multiset.esymm_cons,
      Multiset.esymm_zero, h₂, Nat.reduceAdd, Nat.reduceSub] at ih ⊢
    rw [← Multiset.pow_smul_esymm, ← Multiset.pow_smul_esymm, smul_eq_mul, smul_eq_mul]
    linear_combination ih

end Iteration

/-! ### The product polynomial -/

section Product

/-- The generating series `1 + ∑ₖ aₖ uᵏ` of the coefficients `aₖ = X (k - 1)`, which stand for the
elementary symmetric functions `eₖ` of the first alphabet. -/
private noncomputable abbrev coeffSeries : PowerSeries (MvPolynomial ℕ ℤ) :=
  PowerSeries.genericSeries ℕ ℤ id

/-- The coefficient of `uⁿ` in `∏ᵢ ∑ₖ aₖ (xᵢ u)ᵏ`, as a compatible family of symmetric polynomials
of degree `n` over the ring of polynomials in the coefficients `aₖ`. -/
private noncomputable def productFamily (n d : ℕ) : MvPolynomial (Fin d) (MvPolynomial ℕ ℤ) :=
  PowerSeries.coeff n ((Finset.univ.val.map (X : Fin d → MvPolynomial (Fin d) _)).map
    fun y => PowerSeries.rescale y (coeffSeries.map C)).prod

/-- A ring homomorphism agreeing with `φ` on the constants maps the coefficient series with
constant coefficients to the coefficient series mapped by `φ`. -/
private theorem map_map_C_coeffSeries {σ A G : Type*} [CommRing A]
    [FunLike G (MvPolynomial σ (MvPolynomial ℕ ℤ)) A]
    [RingHomClass G (MvPolynomial σ (MvPolynomial ℕ ℤ)) A] {φ : MvPolynomial ℕ ℤ →+* A} (ψ : G)
    (h : ∀ a, ψ (C a) = φ a) :
    (coeffSeries.map C).map (ψ : MvPolynomial σ (MvPolynomial ℕ ℤ) →+* A) = coeffSeries.map φ := by
  ext k
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map, RingHom.coe_coe, h]

private theorem productFamily_mem (n d : ℕ) :
    productFamily n d ∈ symmetricHomogeneousSubmodule (Fin d) (MvPolynomial ℕ ℤ) n := by
  refine mem_symmetricHomogeneousSubmodule.mpr ⟨fun e => ?_, ?_⟩
  · rw [productFamily, PowerSeries.map_coeff_multiset_prod_rescale,
      map_map_C_coeffSeries (rename e) (rename_C e), map_rename_univ_val_map_X]
  · rw [productFamily, Multiset.map_map, ← Finset.prod_eq_multiset_prod, PowerSeries.coeff_prod]
    refine IsHomogeneous.sum _ _ _ fun l hl => ?_
    rw [← (Finset.mem_finsuppAntidiag.mp hl).1]
    refine IsHomogeneous.prod _ _ _ fun j _ => ?_
    simpa [PowerSeries.coeff_rescale] using (isHomogeneous_X_pow j (l j)).mul (isHomogeneous_C _ _)

private theorem aeval_snoc_zero_productFamily (n d : ℕ) :
    aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) (MvPolynomial ℕ ℤ)) 0)
      (productFamily n (d + 1)) = productFamily n d := by
  rw [productFamily, PowerSeries.map_coeff_multiset_prod_rescale,
    map_map_C_coeffSeries (φ := C) (aeval _) (aeval_C _), map_aeval_snoc_zero_univ_val_map_X,
    Multiset.map_cons,
    Multiset.prod_cons, PowerSeries.rescale_zero_apply,
    PowerSeries.constantCoeff_map, PowerSeries.constantCoeff_genericSeries, map_one, map_one,
    one_mul, productFamily]

/-- The symmetric function `coeff n ∏ᵢ ∑ₖ aₖ (xᵢ u)ᵏ` over the ring of polynomials in the
coefficients `aₖ`, of degree `n`. -/
private noncomputable def productFunction (n : ℕ) : SymmetricFunction (MvPolynomial ℕ ℤ) :=
  DirectSum.of _ n ⟨fun d => ⟨productFamily n d, productFamily_mem n d⟩,
    mem_stableSymmetricSubmodule.mpr (aeval_snoc_zero_productFamily n)⟩

private theorem specialization_productFunction (n d : ℕ) :
    SymmetricFunction.specialization (MvPolynomial ℕ ℤ) d (productFunction n) =
      productFamily n d := by
  rw [productFunction, SymmetricFunction.specialization_of, stableSymmetricProj_mk]

/-- Evaluating `productFamily`, with the coefficients `aₖ` specialized to those of a series `f` with
constant coefficient `1` and the variables to a finite family `g`, gives the coefficient of `uⁿ` in
`∏ᵢ f(gᵢ u)`. -/
private theorem eval₂_productFamily {S : Type*} [CommRing S] (n : ℕ) {d : ℕ} {f : PowerSeries S}
    (hf : PowerSeries.constantCoeff f = 1) (g : Fin d → S) :
    eval₂ (aeval (R := ℤ) fun r => PowerSeries.coeff (r + 1) f).toRingHom g (productFamily n d) =
      PowerSeries.coeff n
        ((Finset.univ.val.map g).map fun y => PowerSeries.rescale y f).prod := by
  have hseries : coeffSeries.map
      (aeval (R := ℤ) fun r => PowerSeries.coeff (r + 1) f).toRingHom = f :=
    PowerSeries.map_genericSeries (aeval (R := ℤ) _) id hf fun r => aeval_X _ r
  rw [← coe_eval₂Hom, productFamily, PowerSeries.map_coeff_multiset_prod_rescale,
    map_map_C_coeffSeries (eval₂Hom _ g) (eval₂Hom_C _ g), hseries]
  simp [Function.comp_def]

/-- Evaluating at `g` after substituting the variables of the first alphabet for the coefficients
and those of the second alphabet for the variables is evaluating along `g` on each alphabet. -/
private theorem aeval_eval₂_rename_inl {S : Type*} [CommRing S] (g : ℕ ⊕ ℕ → S)
    (p : MvPolynomial ℕ (MvPolynomial ℕ ℤ)) :
    aeval g (eval₂ (rename (R := ℤ) Sum.inl).toRingHom (fun r => X (Sum.inr r)) p) =
      eval₂ (aeval (R := ℤ) (g ∘ Sum.inl)).toRingHom (g ∘ Sum.inr) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [aeval_rename]
  | add p q hp hq => rw [eval₂_add, map_add, hp, hq, eval₂_add]
  | mul_X p i hp => rw [eval₂_mul, eval₂_X, map_mul, hp, aeval_X, eval₂_mul, eval₂_X]; rfl

/-- **The universal product polynomial** `Pₙ`: the integer polynomial, in the variables
`X (Sum.inl r)` and `X (Sum.inr r)` standing for `e_(r + 1)` of a first and a second alphabet,
with `Pₙ(e₁(s), e₂(s), …; e₁(t), e₂(t), …) = eₙ(s t)` for all finite multisets `s`, `t` in every
commutative ring (`TauCeti.aeval_lambdaProductPoly`). In a special λ-ring it expresses
`λⁿ (x y)` through `λ¹ x, …, λⁿ x` and `λ¹ y, …, λⁿ y`. -/
noncomputable def lambdaProductPoly (n : ℕ) : MvPolynomial (ℕ ⊕ ℕ) ℤ :=
  eval₂ (rename (R := ℤ) Sum.inl).toRingHom (fun r => X (Sum.inr r))
    ((SymmetricFunction.esymmAlgEquiv _).symm (productFunction n))

/-- **The universal product polynomial at a series and an alphabet**: for a power series
`f = 1 + a₁ u + a₂ u² + ⋯` over a commutative ring and a finite multiset `t`,
`Pₙ(a₁, a₂, …; e₁(t), e₂(t), …)` is the coefficient of `uⁿ` in `∏_{y ∈ t} f(y u)`. -/
theorem aeval_lambdaProductPoly_coeff_esymm {S : Type*} [CommRing S] (n : ℕ) {f : PowerSeries S}
    (hf : PowerSeries.constantCoeff f = 1) (t : Multiset S) :
    aeval (Sum.elim (fun r => PowerSeries.coeff (r + 1) f) (fun r => t.esymm (r + 1)))
      (lambdaProductPoly n) =
      PowerSeries.coeff n (t.map fun y => PowerSeries.rescale y f).prod := by
  obtain ⟨g, hg⟩ := Multiset.exists_map_univ_eq (X := Fin t.card) t (Fintype.card_fin _).symm
  rw [← hg, lambdaProductPoly, aeval_eval₂_rename_inl, Sum.elim_comp_inl, Sum.elim_comp_inr,
    SymmetricFunction.eval₂_esymmAlgEquiv_symm, specialization_productFunction,
    eval₂_productFamily n hf]

/-- **The defining identity of the universal product polynomial**: for all finite multisets `s`
and `t` of elements of a commutative ring, `Pₙ(e₁(s), e₂(s), …; e₁(t), e₂(t), …) = eₙ(s t)`. -/
@[simp]
theorem aeval_lambdaProductPoly {S : Type*} [CommRing S] (n : ℕ) (s t : Multiset S) :
    aeval (Sum.elim (fun r => s.esymm (r + 1)) (fun r => t.esymm (r + 1))) (lambdaProductPoly n) =
      ((s ×ˢ t).map fun x => x.1 * x.2).esymm n := by
  simpa [Multiset.esymm_map_mul_product] using
    aeval_lambdaProductPoly_coeff_esymm n (f := PowerSeries.mk fun k => s.esymm k) (by simp) t

/-- **Uniqueness of the universal product polynomial**: a polynomial with the defining identity of
`TauCeti.lambdaProductPoly` in every commutative ring is that polynomial. -/
theorem eq_lambdaProductPoly {n : ℕ} {p : MvPolynomial (ℕ ⊕ ℕ) ℤ}
    (h : ∀ (S : Type) [CommRing S] (s t : Multiset S),
      aeval (Sum.elim (fun r => s.esymm (r + 1)) (fun r => t.esymm (r + 1))) p =
        ((s ×ˢ t).map fun x => x.1 * x.2).esymm n) :
    p = lambdaProductPoly n :=
  eq_of_forall_aeval_multiset_esymm_sumElim fun S _ s t =>
    (h S s t).trans (aeval_lambdaProductPoly n s t).symm

/-- **The universal product polynomial is symmetric** in its two alphabets:
`Pₙ(b; a) = Pₙ(a; b)`. -/
theorem rename_swap_lambdaProductPoly (n : ℕ) :
    rename Sum.swap (lambdaProductPoly n) = lambdaProductPoly n :=
  eq_lambdaProductPoly fun _ _ s t => by
    rw [aeval_rename, Sum.elim_swap, aeval_lambdaProductPoly, ← Multiset.map_swap_product,
      Multiset.map_map]
    simp [mul_comm]

/-- `P₀ = 1`. -/
@[simp]
theorem lambdaProductPoly_zero : lambdaProductPoly 0 = 1 :=
  (eq_lambdaProductPoly fun _ _ _ _ => by simp).symm

/-- `P₁ = a₁ b₁`: `λ¹ (x y) = λ¹ x λ¹ y`. -/
@[simp]
theorem lambdaProductPoly_one : lambdaProductPoly 1 = X (Sum.inl 0) * X (Sum.inr 0) :=
  (eq_lambdaProductPoly fun _ _ s t => by simp [Multiset.esymm_one_map_mul_product]).symm

/-- `P₂ = a₁² b₂ + a₂ b₁² - 2 a₂ b₂`, which expresses `λ² (x y)`. For two classes with exterior
powers `(2, 1)`, such as two rank-two bundles, it gives `6`, the rank of the exterior square of
their rank-four tensor product. -/
theorem lambdaProductPoly_two : lambdaProductPoly 2 =
    X (Sum.inl 0) ^ 2 * X (Sum.inr 1) + X (Sum.inl 1) * X (Sum.inr 0) ^ 2 -
      2 * X (Sum.inl 1) * X (Sum.inr 1) := by
  refine (eq_lambdaProductPoly fun _ _ s t => ?_).symm
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, aeval_X, Sum.elim_inl, Sum.elim_inr]
  induction t using Multiset.induction_on with
  | empty => simp [Multiset.esymm, Multiset.powersetCard_zero_right]
  | cons b t ih =>
    have h₁ := Multiset.esymm_one_map_mul_product s t
    rw [Multiset.product_cons, Multiset.map_add, Multiset.map_map, Multiset.esymm_add,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have h₂ : (s.map fun x => x * b) = s.map (b • ·) := by simp [mul_comm]
    simp only [Function.comp_def, h₂, Finset.sum_range_succ, Finset.sum_range_zero,
      Multiset.esymm_cons, Multiset.esymm_zero, h₁, Nat.reduceAdd, Nat.reduceSub] at ih ⊢
    rw [← Multiset.pow_smul_esymm, ← Multiset.pow_smul_esymm, smul_eq_mul, smul_eq_mul]
    linear_combination ih

/-- **The universal product polynomial `Pₙ` has degree `n` in the second alphabet**: it is weighted
homogeneous of weight `n` when `X (Sum.inr r)`, standing for `e_(r + 1)`, has weight `r + 1` and the
variables of the first alphabet have weight `0`. -/
theorem isWeightedHomogeneous_lambdaProductPoly_right (n : ℕ) :
    IsWeightedHomogeneous (Sum.elim (fun _ => 0) (· + 1)) (lambdaProductPoly n) n := by
  have := WeightedHomogeneousSubmodule.gradedMonoid (R := ℤ)
    (w := (Sum.elim (fun _ => 0) (· + 1) : ℕ ⊕ ℕ → ℕ))
  refine IsWeightedHomogeneous.eval₂_mem
    (𝒜 := weightedHomogeneousSubmodule ℤ (Sum.elim (fun _ => 0) (· + 1) : ℕ ⊕ ℕ → ℕ))
    (SymmetricFunction.isWeightedHomogeneous_esymmAlgEquiv_symm_of _ _) (fun p => ?_) fun r => ?_
  · exact IsWeightedHomogeneous.rename (w := fun _ => 0) (fun d _ => by simp [Finsupp.weight_apply])
      _ fun _ => rfl
  · exact isWeightedHomogeneous_X ℤ _ _

/-- **The universal product polynomial `Pₙ` has degree `n` in the first alphabet**: it is weighted
homogeneous of weight `n` when `X (Sum.inl r)`, standing for `e_(r + 1)`, has weight `r + 1` and the
variables of the second alphabet have weight `0`. -/
theorem isWeightedHomogeneous_lambdaProductPoly_left (n : ℕ) :
    IsWeightedHomogeneous (Sum.elim (· + 1) fun _ => 0) (lambdaProductPoly n) n := by
  rw [← rename_swap_lambdaProductPoly]
  exact (isWeightedHomogeneous_lambdaProductPoly_right n).rename _ (by simp)

end Product

/-! ### The Adams polynomial -/

section Adams

/-- **The universal Adams polynomial** `Nₙ`: the integer polynomial, in the variables `X r`
standing for `e_(r + 1)`, with `Nₙ(e₁(s), e₂(s), …) = ∑_{x ∈ s} xⁿ` for every finite multiset `s`
in every commutative ring and `n ≠ 0` (`TauCeti.aeval_lambdaAdamsPoly`), and with `N₀ = 0`. It
expresses the power sums through the elementary symmetric functions, and the Adams operation
`ψⁿ x` of a pre-λ ring through `λ¹ x, …, λⁿ x`. -/
noncomputable def lambdaAdamsPoly (n : ℕ) : MvPolynomial ℕ ℤ :=
  (SymmetricFunction.esymmAlgEquiv ℤ).symm (SymmetricFunction.psumOrZero ℤ n)

/-- `N₀ = 0`, matching the zero map `ψ⁰` of a pre-λ ring. -/
@[simp]
theorem lambdaAdamsPoly_zero : lambdaAdamsPoly 0 = 0 := by
  simp [lambdaAdamsPoly]

/-- **The universal Adams polynomial expresses the power sum through the elementary symmetric
functions**: substituting `e_(r + 1)` for `X r` in `Nₙ` gives `pₙ` in `Λ_ℤ`, for `n ≠ 0`. -/
theorem esymmAlgHom_lambdaAdamsPoly {n : ℕ} (hn : n ≠ 0) :
    SymmetricFunction.esymmAlgHom ℤ (lambdaAdamsPoly n) = DirectSum.of _ n (stablePsum ℤ hn) := by
  rw [← SymmetricFunction.esymmAlgEquiv_apply, lambdaAdamsPoly, AlgEquiv.apply_symm_apply,
    SymmetricFunction.psumOrZero_of_ne_zero ℤ hn]

/-- **The universal Adams polynomial `Nₙ` has degree `n`**: it is weighted homogeneous of weight `n`
when `X r`, standing for `e_(r + 1)`, has weight `r + 1`. -/
theorem isWeightedHomogeneous_lambdaAdamsPoly (n : ℕ) :
    IsWeightedHomogeneous (· + 1) (lambdaAdamsPoly n) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using isWeightedHomogeneous_zero ℤ _ 0
  rw [lambdaAdamsPoly, SymmetricFunction.psumOrZero_of_ne_zero ℤ hn]
  exact SymmetricFunction.isWeightedHomogeneous_esymmAlgEquiv_symm_of _ _

/-- **The defining identity of the universal Adams polynomial**: for every finite multiset `s` of
elements of a commutative ring and `n ≠ 0`, `Nₙ(e₁(s), e₂(s), …) = ∑_{x ∈ s} xⁿ`. -/
@[simp]
theorem aeval_lambdaAdamsPoly {S : Type*} [CommRing S] {n : ℕ} (hn : n ≠ 0) (s : Multiset S) :
    aeval (fun r => s.esymm (r + 1)) (lambdaAdamsPoly n) = (s.map (· ^ n)).sum := by
  obtain ⟨f, hf⟩ := Multiset.exists_map_univ_eq (X := Fin s.card) s (Fintype.card_fin _).symm
  rw [← hf, aeval_def, lambdaAdamsPoly, SymmetricFunction.psumOrZero_of_ne_zero ℤ hn,
    SymmetricFunction.eval₂_esymmAlgEquiv_symm]
  rw [SymmetricFunction.specialization_of, coe_stableSymmetricProj_stablePsum, Multiset.map_map,
    Finset.sum_map_val]
  simp [psum]

/-- **Newton's recurrence** for the universal Adams polynomials:
`Nₙ = ∑_{0 < i < n} (-1)^(i + 1) aᵢ N_(n - i) + (-1)^(n + 1) n aₙ`, where `aᵢ = X (i - 1)` stands
for `eᵢ`. -/
theorem lambdaAdamsPoly_eq_sum (n : ℕ) :
    lambdaAdamsPoly n = ∑ i ∈ Finset.Ico 1 n,
      (-1 : MvPolynomial ℕ ℤ) ^ (i + 1) * X (i - 1) * lambdaAdamsPoly (n - i) +
        (-1 : MvPolynomial ℕ ℤ) ^ (n + 1) * (n : MvPolynomial ℕ ℤ) * X (n - 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  refine eq_of_forall_aeval_multiset_esymm fun S _ s => ?_
  have hsum : ∑ i ∈ Finset.Ico 1 n, aeval (fun r => s.esymm (r + 1))
      ((-1 : MvPolynomial ℕ ℤ) ^ (i + 1) * X (i - 1) * lambdaAdamsPoly (n - i)) =
      -∑ i ∈ Finset.Ico 1 n, (-1) ^ i * s.esymm i * (s.map (· ^ (n - i))).sum := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hi1, hin⟩ := Finset.mem_Ico.mp hi
    simp only [map_mul, map_pow, map_neg, map_one, aeval_X, Nat.sub_add_cancel hi1,
      aeval_lambdaAdamsPoly (Nat.sub_ne_zero_of_lt hin), pow_succ]
    ring
  -- Newton's identity `n eₙ = (-1)^(n + 1) ∑_{i < n} (-1)ⁱ eᵢ p_(n - i)`, with the term `i = 0`
  -- split off
  have hnewton := s.mul_esymm_eq_sum n
  rw [Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_ite_of_true fun i hi => Finset.mem_range.mp hi, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.pos_of_ne_zero hn)] at hnewton
  simp only [lt_irrefl, ↓reduceIte, add_zero, pow_zero, Multiset.esymm_zero, one_mul,
    Nat.sub_zero, zero_add] at hnewton
  have hsq : ((-1 : S) ^ (n + 1)) ^ 2 = 1 := by
    rw [← pow_mul, pow_mul', neg_one_sq, one_pow]
  rw [map_add, map_sum, hsum, aeval_lambdaAdamsPoly hn]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, aeval_X,
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)]
  linear_combination (-(-1 : S) ^ (n + 1)) * hnewton -
    ((s.map (· ^ n)).sum + ∑ i ∈ Finset.Ico 1 n, (-1) ^ i * s.esymm i *
      (s.map (· ^ (n - i))).sum) * hsq

/-- `N₁ = a₁`: `ψ¹ x = x`. -/
@[simp]
theorem lambdaAdamsPoly_one : lambdaAdamsPoly 1 = X 0 := by
  simpa using lambdaAdamsPoly_eq_sum 1

/-- **The universal Adams polynomials are multiplicative**: substituting the universal product
polynomial `P_{r+1}` for each variable `X r` of `Nₙ` gives `Nₙ(a) Nₙ(b)`. In a special λ-ring this
is `ψⁿ (x y) = ψⁿ x ψⁿ y`. -/
theorem aeval_lambdaProductPoly_lambdaAdamsPoly (n : ℕ) :
    aeval (fun r => lambdaProductPoly (r + 1)) (lambdaAdamsPoly n) =
      rename Sum.inl (lambdaAdamsPoly n) * rename Sum.inr (lambdaAdamsPoly n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  refine eq_of_forall_aeval_multiset_esymm_sumElim fun S _ s t => ?_
  rw [comp_aeval_apply, map_mul, aeval_rename, aeval_rename, Sum.elim_comp_inl,
    Sum.elim_comp_inr]
  simp only [aeval_lambdaProductPoly, aeval_lambdaAdamsPoly hn, Multiset.map_map,
    Function.comp_def, mul_pow]
  induction t using Multiset.induction_on with
  | empty => simp
  | cons b t ih => simp [Multiset.sum_map_mul_right, ih, mul_add]

/-- **Composition of the universal Adams polynomials**: substituting for each variable `X r` of
`Nₘ` the polynomial `Nₙ(P_{1,r+1}, P_{2,r+1}, …)` in the universal iteration polynomials gives
`Nₙₘ`. In a special λ-ring this is `ψⁿ (ψᵐ x) = ψⁿᵐ x`. -/
theorem aeval_aeval_lambdaIterationPoly_lambdaAdamsPoly (n m : ℕ) :
    aeval (fun r => aeval (fun k => lambdaIterationPoly (k + 1) (r + 1)) (lambdaAdamsPoly n))
      (lambdaAdamsPoly m) = lambdaAdamsPoly (n * m) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · -- `Nₘ` vanishes at the elementary symmetric functions of the empty multiset, which are `0`
    have h := aeval_lambdaAdamsPoly hm (0 : Multiset ℤ)
    simp only [Multiset.esymm, Multiset.powersetCard_zero_right, Multiset.map_zero,
      Multiset.sum_zero] at h
    simpa [aeval_zero] using h
  refine eq_of_forall_aeval_multiset_esymm fun S _ s => ?_
  -- the inner substitution evaluates to the elementary symmetric functions of the `n`th powers
  have hinner (r : ℕ) : aeval (fun r => s.esymm (r + 1))
      (aeval (fun k => lambdaIterationPoly (k + 1) (r + 1)) (lambdaAdamsPoly n)) =
      (s.map (· ^ n)).esymm (r + 1) := by
    rw [comp_aeval_apply]
    simp only [aeval_lambdaIterationPoly]
    rw [aeval_lambdaAdamsPoly hn, Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map,
      Multiset.map_map]
    simp [Multiset.prod_map_pow]
  rw [comp_aeval_apply]
  simp only [hinner]
  rw [aeval_lambdaAdamsPoly hm, aeval_lambdaAdamsPoly (mul_ne_zero hn hm), Multiset.map_map]
  simp [pow_mul]

/-- **The universal Adams polynomial at a prime lifts the Frobenius**: `N_p ≡ a₁ᵖ` modulo `p`.
In a pre-λ ring this is `ψᵖ x ≡ xᵖ` modulo `p`. -/
theorem natCast_dvd_lambdaAdamsPoly_sub_X_pow {p : ℕ} (hp : p.Prime) :
    (p : MvPolynomial ℕ ℤ) ∣ lambdaAdamsPoly p - X 0 ^ p := by
  have := Fact.mk hp
  -- modulo `p`, both sides take the value `∑ xᵢᵖ = (∑ xᵢ)ᵖ` at the elementary symmetric polynomials
  have hmap : map (Int.castRingHom (ZMod p)) (lambdaAdamsPoly p - X 0 ^ p) = 0 := by
    refine SymmetricFunction.eq_of_forall_aeval_esymm fun d => ?_
    have h := aeval_lambdaAdamsPoly hp.ne_zero
      (Finset.univ.val.map (X : Fin d → MvPolynomial (Fin d) (ZMod p)))
    rw [aeval_eq_eval₂_intCastRingHom] at h
    rw [map_zero, map_sub, map_sub, map_pow, map_X, map_pow, aeval_X, ← algebraMap_int_eq,
      aeval_map_algebraMap, aeval_eq_eval₂_intCastRingHom]
    simp only [esymm_eq_multiset_esymm] at h ⊢
    rw [h, zero_add, Multiset.esymm_one, Multiset.map_map, Finset.sum_map_val, Finset.sum_map_val]
    rw [sum_pow_char, Function.comp_def, sub_self]
  have hker := RingHom.mem_ker.mpr hmap
  rw [ker_map, ZMod.ker_intCastRingHom, Ideal.map_span, Set.image_singleton] at hker
  simpa using Ideal.mem_span_singleton.mp hker

end Adams

end TauCeti
