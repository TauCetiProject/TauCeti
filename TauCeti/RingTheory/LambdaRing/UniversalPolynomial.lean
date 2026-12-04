/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Generators
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Sum
import Mathlib.Tactic.LinearCombination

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

## Main results

* `TauCeti.aeval_lambdaProductPoly`, `TauCeti.aeval_lambdaIterationPoly`: the defining identities.
* `TauCeti.eq_lambdaProductPoly`, `TauCeti.eq_lambdaIterationPoly`: uniqueness.
* `TauCeti.rename_swap_lambdaProductPoly`: `Pₙ(a; b) = Pₙ(b; a)`.
* `TauCeti.lambdaProductPoly_two`: `P₂ = a₁² b₂ + a₂ b₁² - 2 a₂ b₂`.
* `TauCeti.lambdaIterationPoly_two_two`: `P_{2,2} = a₁ a₃ - a₄`.
* `TauCeti.lambdaProductPoly_one`, `TauCeti.lambdaIterationPoly_one_left`,
  `TauCeti.lambdaIterationPoly_one_right`: the identities in degree one.

## References

* C. A. Weibel, *The K-book*, §II.4, 4.3–4.3.2.
* M. F. Atiyah, D. O. Tall, *Group representations, λ-rings and the J-homomorphism*,
  Topology 8 (1969), §I.1.
-/

public section

open MvPolynomial

namespace TauCeti

/-- Every finite multiset is the multiset of values of a family indexed by some `Fin d`. -/
private theorem exists_eq_univ_val_map {S : Type*} (s : Multiset S) :
    ∃ (d : ℕ) (f : Fin d → S), s = Finset.univ.val.map f := by
  induction s using Quot.ind with
  | mk l => exact ⟨l.length, l.get, by simp⟩

/-- Evaluating an integer polynomial does not depend on the `ℤ`-algebra structure of the target:
it is evaluation along `Int.castRingHom`. -/
private theorem aeval_eq_eval₂_castRingHom {A τ : Type*} [CommRing A] [Algebra ℤ A] (f : τ → A)
    (p : MvPolynomial τ ℤ) : aeval f p = eval₂ (Int.castRingHom A) f p := by
  rw [aeval_def, RingHom.ext_int (algebraMap ℤ A) (Int.castRingHom A)]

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
  obtain ⟨d, f, rfl⟩ := exists_eq_univ_val_map s
  rw [aeval_def, lambdaIterationPoly, SymmetricFunction.eval₂_esymmAlgEquiv_symm,
    specialization_iterationFunction, iterationFamily, ← coe_eval₂Hom,
    Multiset.map_esymm_map_prod_powersetCard, Multiset.map_map]
  simp [Function.comp_def]

/-- **Uniqueness of the universal iteration polynomial**: a polynomial with the defining identity
of `TauCeti.lambdaIterationPoly` in every commutative ring is that polynomial. -/
theorem eq_lambdaIterationPoly {n m : ℕ} {p : MvPolynomial ℕ ℤ}
    (h : ∀ (S : Type) [CommRing S] (s : Multiset S),
      aeval (fun r => s.esymm (r + 1)) p = ((s.powersetCard m).map Multiset.prod).esymm n) :
    p = lambdaIterationPoly n m := by
  refine SymmetricFunction.esymmAlgHom_injective ℤ <|
    SymmetricFunction.ext_specialization fun d => ?_
  have hp := h _ (Finset.univ.val.map (X : Fin d → MvPolynomial (Fin d) ℤ))
  have hP := aeval_lambdaIterationPoly n m
    (Finset.univ.val.map (X : Fin d → MvPolynomial (Fin d) ℤ))
  -- `h` evaluates through `Ring.toIntAlgebra`, the specializations through the `MvPolynomial`
  -- algebra structure: compare both as evaluations along `Int.castRingHom`
  rw [aeval_eq_eval₂_castRingHom] at hp hP
  rw [SymmetricFunction.specialization_esymmAlgHom, SymmetricFunction.specialization_esymmAlgHom,
    aeval_eq_eval₂_castRingHom, aeval_eq_eval₂_castRingHom]
  simp only [esymm_eq_multiset_esymm]
  rw [hp, hP]

/-- `P_{0,m} = 1`. -/
@[simp]
theorem lambdaIterationPoly_zero_left (m : ℕ) : lambdaIterationPoly 0 m = 1 :=
  (eq_lambdaIterationPoly fun _ _ _ => by simp).symm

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
    have h₁ : ((s.powersetCard 1).map (Multiset.cons a)).map Multiset.prod = s.map (· * a) := by
      rw [Multiset.powersetCard_one, Multiset.map_map, Multiset.map_map]
      simp [Function.comp_def, mul_comm]
    have h₂ : ((s.powersetCard 2).map Multiset.prod).esymm 1 = s.esymm 2 := by
      rw [Multiset.esymm_one, Multiset.esymm]
    rw [Multiset.powersetCard_cons, Multiset.map_add, h₁, Multiset.esymm_add,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Multiset.esymm_map_mul_right,
      Multiset.esymm_cons, Multiset.esymm_zero, h₂, Nat.reduceAdd, Nat.reduceSub] at ih ⊢
    linear_combination ih

end Iteration

/-! ### The product polynomial -/

section Product

/-- The generating series `1 + ∑ₖ aₖ uᵏ` of the coefficients `aₖ = X (k - 1)`, which stand for the
elementary symmetric functions `eₖ` of the first alphabet. -/
private noncomputable def coeffSeries : PowerSeries (MvPolynomial ℕ ℤ) :=
  PowerSeries.mk fun k => if k = 0 then 1 else X (k - 1)

/-- Specializing the coefficients of `coeffSeries` to the elementary symmetric functions of `s`
gives their generating series. -/
private theorem map_coeffSeries {S : Type*} [CommRing S] (s : Multiset S) :
    coeffSeries.map (aeval (R := ℤ) fun r => s.esymm (r + 1)).toRingHom =
      PowerSeries.mk fun k => s.esymm k := by
  ext (_ | k) <;> simp [coeffSeries]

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
    show PowerSeries.constantCoeff (coeffSeries.map C) = 1 by
      simp [coeffSeries, ← PowerSeries.coeff_zero_eq_constantCoeff_apply], map_one, one_mul,
    productFamily]

/-- The symmetric function `coeff n ∏ᵢ ∑ₖ aₖ (xᵢ u)ᵏ` over the ring of polynomials in the
coefficients `aₖ`, of degree `n`. -/
private noncomputable def productFunction (n : ℕ) : SymmetricFunction (MvPolynomial ℕ ℤ) :=
  DirectSum.of _ n ⟨fun d => ⟨productFamily n d, productFamily_mem n d⟩,
    mem_stableSymmetricSubmodule.mpr (aeval_snoc_zero_productFamily n)⟩

private theorem specialization_productFunction (n d : ℕ) :
    SymmetricFunction.specialization (MvPolynomial ℕ ℤ) d (productFunction n) =
      productFamily n d := by
  rw [productFunction, SymmetricFunction.specialization_of, stableSymmetricProj_mk]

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

/-- **The defining identity of the universal product polynomial**: for all finite multisets `s`
and `t` of elements of a commutative ring, `Pₙ(e₁(s), e₂(s), …; e₁(t), e₂(t), …) = eₙ(s t)`. -/
@[simp]
theorem aeval_lambdaProductPoly {S : Type*} [CommRing S] (n : ℕ) (s t : Multiset S) :
    aeval (Sum.elim (fun r => s.esymm (r + 1)) (fun r => t.esymm (r + 1))) (lambdaProductPoly n) =
      ((s ×ˢ t).map fun x => x.1 * x.2).esymm n := by
  obtain ⟨d, f, rfl⟩ := exists_eq_univ_val_map t
  rw [lambdaProductPoly, aeval_eval₂_rename_inl, Sum.elim_comp_inl, Sum.elim_comp_inr,
    SymmetricFunction.eval₂_esymmAlgEquiv_symm, specialization_productFunction, productFamily,
    ← coe_eval₂Hom, PowerSeries.map_coeff_multiset_prod_rescale,
    map_map_C_coeffSeries (eval₂Hom _ f) (eval₂Hom_C _ f), map_coeffSeries,
    Multiset.esymm_map_mul_product, Multiset.map_map]
  simp [Function.comp_def]

/-- **Uniqueness of the universal product polynomial**: a polynomial with the defining identity of
`TauCeti.lambdaProductPoly` in every commutative ring is that polynomial. -/
theorem eq_lambdaProductPoly {n : ℕ} {p : MvPolynomial (ℕ ⊕ ℕ) ℤ}
    (h : ∀ (S : Type) [CommRing S] (s t : Multiset S),
      aeval (Sum.elim (fun r => s.esymm (r + 1)) (fun r => t.esymm (r + 1))) p =
        ((s ×ˢ t).map fun x => x.1 * x.2).esymm n) :
    p = lambdaProductPoly n := by
  -- Both polynomials only involve variables of index `< N` for some `N`, so they are renamings of
  -- polynomials in `Fin N ⊕ Fin N`. On these, evaluation at the elementary symmetric polynomials of
  -- two alphabets of `N` letters is injective.
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ v ∈ p.vars ∪ (lambdaProductPoly n).vars, Sum.elim id id v < N :=
    ⟨_, fun v hv => Nat.lt_succ_of_le (Finset.le_sup (f := Sum.elim id id) hv)⟩
  have hι : Function.Injective (Sum.map (Fin.val : Fin N → ℕ) (Fin.val : Fin N → ℕ)) :=
    Fin.val_injective.sumMap Fin.val_injective
  have hrange (q : MvPolynomial (ℕ ⊕ ℕ) ℤ) (hq : ∀ v ∈ q.vars, Sum.elim id id v < N) :
      (q.vars : Set (ℕ ⊕ ℕ)) ⊆ Set.range (Sum.map (Fin.val : Fin N → ℕ) (Fin.val : Fin N → ℕ)) := by
    rintro (a | a) hv
    · exact ⟨Sum.inl ⟨a, hq _ hv⟩, rfl⟩
    · exact ⟨Sum.inr ⟨a, hq _ hv⟩, rfl⟩
  obtain ⟨p', rfl⟩ := exists_rename_eq_of_vars_subset_range p _ hι
    (hrange p fun v hv => hN v (Finset.mem_union_left _ hv))
  obtain ⟨q', hq'⟩ := exists_rename_eq_of_vars_subset_range (lambdaProductPoly n) _ hι
    (hrange _ fun v hv => hN v (Finset.mem_union_right _ hv))
  rw [← hq']
  congr 1
  let x : Multiset (MvPolynomial (Fin N ⊕ Fin N) ℤ) := Finset.univ.val.map fun i => X (Sum.inl i)
  let y : Multiset (MvPolynomial (Fin N ⊕ Fin N) ℤ) := Finset.univ.val.map fun i => X (Sum.inr i)
  have hp := h _ x y
  have hP := aeval_lambdaProductPoly n x y
  rw [← hq'] at hP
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
  rw [aeval_rename, aeval_eq_eval₂_castRingHom] at hp hP
  rw [aeval_eq_eval₂_castRingHom, aeval_eq_eval₂_castRingHom, hfam, hp, hP]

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
    simp only [Function.comp_def, Finset.sum_range_succ, Finset.sum_range_zero,
      Multiset.esymm_map_mul_right, Multiset.esymm_cons, Multiset.esymm_zero, h₁, Nat.reduceAdd,
      Nat.reduceSub] at ih ⊢
    linear_combination ih

end Product

end TauCeti
