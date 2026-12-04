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

/-! ### Polynomials representing compatible families -/

section Family

variable {C : Type*} [CommRing C] {n : ℕ} (q : ∀ d, MvPolynomial (Fin d) C)
  (hq : ∀ d, q d ∈ symmetricHomogeneousSubmodule (Fin d) C n)
  (hc : ∀ d, aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) C) 0) (q (d + 1)) = q d)

/-- The polynomial in the elementary symmetric functions representing a compatible family of
symmetric polynomials of degree `n`. -/
private noncomputable def polyOfFamily : MvPolynomial ℕ C :=
  (SymmetricFunction.esymmAlgEquiv C).symm (DirectSum.of _ n
    ⟨fun d => ⟨q d, hq d⟩, mem_stableSymmetricSubmodule.mpr hc⟩)

/-- Evaluated at the values `f` of the variables, `polyOfFamily` of the elementary symmetric
functions of `f` is the member of the family in `d` variables evaluated at `f`. -/
private theorem eval₂_polyOfFamily {S : Type*} [CommRing S] (φ : C →+* S) {d : ℕ}
    (f : Fin d → S) :
    eval₂ φ (fun r => (Finset.univ.val.map f).esymm (r + 1)) (polyOfFamily q hq hc) =
      eval₂ φ f (q d) := by
  have h : aeval (fun r => esymm (Fin d) C (r + 1)) (polyOfFamily q hq hc) = q d := by
    rw [← SymmetricFunction.specialization_esymmAlgHom, ← SymmetricFunction.esymmAlgEquiv_apply,
      polyOfFamily, AlgEquiv.apply_symm_apply, SymmetricFunction.specialization_of,
      stableSymmetricProj_mk]
  rw [← h, aeval_def, ← coe_eval₂Hom φ f, eval₂_comp_left, algebraMap_eq, eval₂Hom_comp_C]
  congr 1
  funext r
  rw [Function.comp_apply, esymm_eq_multiset_esymm, ← Multiset.esymm_map, Multiset.map_map]
  simp [Function.comp_def]

end Family

/-- Setting the last of `d + 1` variables to zero turns the multiset of all variables into the
multiset of the first `d` variables and a zero. -/
private theorem map_aeval_snoc_zero_X {C : Type*} [CommRing C] {d : ℕ} :
    (Finset.univ.val.map (X : Fin (d + 1) → MvPolynomial (Fin (d + 1)) C)).map
        (aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) C) 0)) =
      0 ::ₘ Finset.univ.val.map X := by
  rw [Multiset.map_map, show (aeval (Fin.snoc X 0) : _ → MvPolynomial (Fin d) C) ∘ X =
    Fin.snoc X 0 from funext fun i => aeval_X _ i]
  simp only [Fin.univ_val_map, List.ofFn_succ', Fin.snoc_castSucc, Fin.snoc_last,
    List.concat_eq_append, ← Multiset.coe_add, Multiset.coe_singleton]
  rw [Multiset.add_comm, Multiset.singleton_add]

/-- A multiset of values of a permuted family of variables is the multiset of all variables. -/
private theorem univ_val_map_rename_X {C : Type*} [CommRing C] {d : ℕ} (e : Equiv.Perm (Fin d)) :
    (Finset.univ.val.map (X : Fin d → MvPolynomial (Fin d) C)).map (rename e) =
      Finset.univ.val.map X := by
  have h : rename e ∘ X = (X : Fin d → MvPolynomial (Fin d) C) ∘ e :=
    funext fun i => rename_X e i
  rw [Multiset.map_map, h, ← Multiset.map_map, Multiset.map_univ_val_equiv]

/-! ### The iteration polynomial -/

section Iteration

/-- The value `eₙ(products of the m-element submultisets of s)` commutes with ring
homomorphisms. -/
private theorem map_esymm_powersetCard_prod {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (n m : ℕ) (s : Multiset A) :
    g (((s.powersetCard m).map Multiset.prod).esymm n) =
      (((s.map g).powersetCard m).map Multiset.prod).esymm n := by
  rw [← Multiset.esymm_map, Multiset.powersetCard_map, Multiset.map_map, Multiset.map_map]
  simp [map_multiset_prod]

/-- Adjoining a zero does not change `eₙ(products of the m-element submultisets of s)`. -/
private theorem esymm_powersetCard_cons_zero {A : Type*} [CommRing A] (n m : ℕ) (s : Multiset A) :
    (((0 ::ₘ s).powersetCard m).map Multiset.prod).esymm n =
      ((s.powersetCard m).map Multiset.prod).esymm n := by
  cases m with
  | zero => simp
  | succ m =>
    have h : ((s.powersetCard m).map (Multiset.cons 0)).map Multiset.prod =
        Multiset.replicate (Multiset.card (s.powersetCard m)) 0 := by
      rw [Multiset.map_map]
      refine Multiset.eq_replicate.mpr ⟨by simp, fun b hb => ?_⟩
      obtain ⟨v, -, rfl⟩ := Multiset.mem_map.mp hb
      simp
    rw [Multiset.powersetCard_cons, Multiset.map_add, h, Multiset.esymm_add,
      Finset.sum_eq_single (n, 0)]
    · simp
    · rintro ⟨i, _ | j⟩ hij hne
      · simp_all
      · simp
    · simp

/-- The values `eₙ(products of the m-element submultisets of x₁, …, x_d)`, as a compatible family
of symmetric polynomials of degree `n * m`. -/
private noncomputable def iterationFamily (n m d : ℕ) : MvPolynomial (Fin d) ℤ :=
  (((Finset.univ.val.map (X : Fin d → MvPolynomial (Fin d) ℤ)).powersetCard m).map
    Multiset.prod).esymm n

private theorem iterationFamily_mem (n m d : ℕ) :
    iterationFamily n m d ∈ symmetricHomogeneousSubmodule (Fin d) ℤ (n * m) := by
  refine mem_symmetricHomogeneousSubmodule.mpr
    ⟨fun e => ?_, IsHomogeneous.multiset_esymm _ (fun x hx => ?_) n⟩
  · rw [iterationFamily, ← AlgHom.coe_toRingHom, map_esymm_powersetCard_prod,
      AlgHom.coe_toRingHom, univ_val_map_rename_X]
  · obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨hvu, hcard⟩ := Multiset.mem_powersetCard.mp hv
    simpa [hcard] using IsHomogeneous.multiset_prod v (k := 1) fun x hx => by
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le hvu hx)
      exact isHomogeneous_X ℤ i

private theorem aeval_snoc_zero_iterationFamily (n m d : ℕ) :
    aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) ℤ) 0) (iterationFamily n m (d + 1)) =
      iterationFamily n m d := by
  rw [iterationFamily, ← AlgHom.coe_toRingHom, map_esymm_powersetCard_prod, AlgHom.coe_toRingHom,
    map_aeval_snoc_zero_X, esymm_powersetCard_cons_zero, iterationFamily]

/-- **The universal iteration polynomial** `P_{n,m}`: the integer polynomial, in the variables
`X r` standing for `e_(r + 1)`, with
`P_{n,m}(e₁(s), e₂(s), …) = eₙ(products of the m-element submultisets of s)` for every finite
multiset `s` in every commutative ring (`TauCeti.aeval_lambdaIterationPoly`). In a special λ-ring
it expresses `λⁿ (λᵐ x)` through `λ¹ x, …, λⁿᵐ x`. -/
noncomputable def lambdaIterationPoly (n m : ℕ) : MvPolynomial ℕ ℤ :=
  polyOfFamily (iterationFamily n m) (iterationFamily_mem n m) (aeval_snoc_zero_iterationFamily n m)

/-- **The defining identity of the universal iteration polynomial**: for every finite multiset
`s` of elements of a commutative ring,
`P_{n,m}(e₁(s), e₂(s), …) = eₙ(products of the m-element submultisets of s)`. -/
@[simp]
theorem aeval_lambdaIterationPoly {S : Type*} [CommRing S] (n m : ℕ) (s : Multiset S) :
    aeval (fun r => s.esymm (r + 1)) (lambdaIterationPoly n m) =
      ((s.powersetCard m).map Multiset.prod).esymm n := by
  obtain ⟨l, rfl⟩ : ∃ l : List S, (l : Multiset S) = s := Quot.exists_rep s
  rw [show (l : Multiset S) = Finset.univ.val.map l.get by simp]
  rw [aeval_def, lambdaIterationPoly, eval₂_polyOfFamily, iterationFamily, ← coe_eval₂Hom,
    map_esymm_powersetCard_prod, Multiset.map_map]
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
  simp only [SymmetricFunction.specialization_esymmAlgHom, esymm_eq_multiset_esymm, aeval_def,
    algebraMap_int_eq] at hp hP ⊢
  rw [RingHom.ext_int (algebraMap ℤ _) (Int.castRingHom _), hp, hP]

/-- `P_{0,m} = 1`. -/
@[simp]
theorem lambdaIterationPoly_zero_left (m : ℕ) : lambdaIterationPoly 0 m = 1 :=
  (eq_lambdaIterationPoly fun _ _ _ => by simp).symm

/-- `P_{1,m} = a_m` for `m ≠ 0`: `λ¹ (λᵐ x) = λᵐ x`. -/
theorem lambdaIterationPoly_one_left {m : ℕ} (hm : m ≠ 0) :
    lambdaIterationPoly 1 m = X (m - 1) := by
  refine (eq_lambdaIterationPoly fun _ _ s => ?_).symm
  rw [aeval_X, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm), Multiset.esymm_one,
    Multiset.esymm]

/-- `P_{n,1} = aₙ` for `n ≠ 0`: `λⁿ (λ¹ x) = λⁿ x`. -/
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

/-- The value `coeff n ∏_{y ∈ t} G(y u)` commutes with ring homomorphisms. -/
private theorem map_coeff_prod_rescale {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (n : ℕ) (G : PowerSeries A) (t : Multiset A) :
    g (PowerSeries.coeff n (t.map fun y => PowerSeries.rescale y G).prod) =
      PowerSeries.coeff n ((t.map g).map fun y => PowerSeries.rescale y (G.map g)).prod := by
  rw [← PowerSeries.coeff_map, map_multiset_prod, Multiset.map_map, Multiset.map_map]
  simp [PowerSeries.rescale_map]

/-- **The elementary symmetric functions of a product alphabet**: `eₙ(s t)` is the coefficient of
`uⁿ` in `∏_{y ∈ t} ∑ₖ eₖ(s) (y u)ᵏ`. -/
private theorem esymm_map_mul_product {S : Type*} [CommRing S] (s t : Multiset S) (n : ℕ) :
    ((s ×ˢ t).map fun x => x.1 * x.2).esymm n =
      PowerSeries.coeff n
        (t.map fun y => PowerSeries.rescale y (PowerSeries.mk fun k => s.esymm k)).prod := by
  have h := congrArg (PowerSeries.coeff n)
    (Multiset.mk_esymm_eq_prod_one_add_X ((s ×ˢ t).map fun x => x.1 * x.2))
  rw [PowerSeries.coeff_mk] at h
  rw [h, Multiset.mk_esymm_eq_prod_one_add_X, Multiset.map_map,
    Multiset.prod_map_product_eq_prod_prod, Multiset.prod_map_prod_map]
  simp [map_multiset_prod, PowerSeries.rescale_C, mul_comm, mul_left_comm]

/-- The generating series `1 + ∑ₖ aₖ uᵏ` of the coefficients `aₖ = X (k - 1)`, which stand for the
elementary symmetric functions `eₖ` of the first alphabet. -/
private noncomputable def coeffSeries : PowerSeries (MvPolynomial ℕ ℤ) :=
  PowerSeries.mk fun k => if k = 0 then 1 else X (k - 1)

/-- Specializing the coefficients of `coeffSeries` to the elementary symmetric functions of `s`
gives their generating series. -/
private theorem map_coeffSeries {S : Type*} [CommRing S] (s : Multiset S) :
    coeffSeries.map
      ((aeval fun r => s.esymm (r + 1) : MvPolynomial ℕ ℤ →ₐ[ℤ] S) : MvPolynomial ℕ ℤ →+* S) =
      PowerSeries.mk fun k => s.esymm k := by
  ext (_ | k) <;> simp [coeffSeries]

/-- The coefficient of `uⁿ` in `∏ᵢ ∑ₖ aₖ (xᵢ u)ᵏ`, as a compatible family of symmetric polynomials
of degree `n` over the ring of polynomials in the coefficients `aₖ`. -/
private noncomputable def productFamily (n d : ℕ) : MvPolynomial (Fin d) (MvPolynomial ℕ ℤ) :=
  PowerSeries.coeff n ((Finset.univ.val.map (X : Fin d → MvPolynomial (Fin d) _)).map
    fun y => PowerSeries.rescale y (coeffSeries.map C)).prod

/-- Changing the variables by an algebra homomorphism over the coefficients does not change the
coefficient series. -/
private theorem map_map_C_coeffSeries {σ τ : Type*}
    (g : MvPolynomial σ (MvPolynomial ℕ ℤ) →ₐ[MvPolynomial ℕ ℤ] MvPolynomial τ (MvPolynomial ℕ ℤ)) :
    (coeffSeries.map C).map
      (g : MvPolynomial σ (MvPolynomial ℕ ℤ) →+* MvPolynomial τ (MvPolynomial ℕ ℤ)) =
      coeffSeries.map C := by
  ext k
  simp

private theorem productFamily_mem (n d : ℕ) :
    productFamily n d ∈ symmetricHomogeneousSubmodule (Fin d) (MvPolynomial ℕ ℤ) n := by
  refine mem_symmetricHomogeneousSubmodule.mpr ⟨fun e => ?_, ?_⟩
  · rw [productFamily, ← AlgHom.coe_toRingHom, map_coeff_prod_rescale,
      map_map_C_coeffSeries, AlgHom.coe_toRingHom, univ_val_map_rename_X]
  · rw [productFamily, Multiset.map_map, ← Finset.prod_eq_multiset_prod, PowerSeries.coeff_prod]
    refine IsHomogeneous.sum _ _ _ fun l hl => ?_
    rw [← (Finset.mem_finsuppAntidiag.mp hl).1]
    refine IsHomogeneous.prod _ _ _ fun j _ => ?_
    simpa [PowerSeries.coeff_rescale] using (isHomogeneous_X_pow j (l j)).mul (isHomogeneous_C _ _)

private theorem aeval_snoc_zero_productFamily (n d : ℕ) :
    aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) (MvPolynomial ℕ ℤ)) 0)
      (productFamily n (d + 1)) = productFamily n d := by
  rw [productFamily, ← AlgHom.coe_toRingHom, map_coeff_prod_rescale,
    map_map_C_coeffSeries, AlgHom.coe_toRingHom, map_aeval_snoc_zero_X, Multiset.map_cons,
    Multiset.prod_cons, PowerSeries.rescale_zero_apply,
    show PowerSeries.constantCoeff (coeffSeries.map C) = 1 by
      simp [coeffSeries, ← PowerSeries.coeff_zero_eq_constantCoeff_apply], map_one, one_mul,
    productFamily]

/-- **The universal product polynomial** `Pₙ`: the integer polynomial, in the variables
`X (Sum.inl r)` and `X (Sum.inr r)` standing for `e_(r + 1)` of a first and a second alphabet,
with `Pₙ(e₁(s), e₂(s), …; e₁(t), e₂(t), …) = eₙ(s t)` for all finite multisets `s`, `t` in every
commutative ring (`TauCeti.aeval_lambdaProductPoly`). In a special λ-ring it expresses
`λⁿ (x y)` through `λ¹ x, …, λⁿ x` and `λ¹ y, …, λⁿ y`. -/
noncomputable def lambdaProductPoly (n : ℕ) : MvPolynomial (ℕ ⊕ ℕ) ℤ :=
  eval₂ ((rename Sum.inl : MvPolynomial ℕ ℤ →ₐ[ℤ] MvPolynomial (ℕ ⊕ ℕ) ℤ) :
    MvPolynomial ℕ ℤ →+* MvPolynomial (ℕ ⊕ ℕ) ℤ) (fun r => X (Sum.inr r))
    (polyOfFamily (productFamily n) (productFamily_mem n) (aeval_snoc_zero_productFamily n))

/-- **The defining identity of the universal product polynomial**: for all finite multisets `s`
and `t` of elements of a commutative ring, `Pₙ(e₁(s), e₂(s), …; e₁(t), e₂(t), …) = eₙ(s t)`. -/
@[simp]
theorem aeval_lambdaProductPoly {S : Type*} [CommRing S] (n : ℕ) (s t : Multiset S) :
    aeval (Sum.elim (fun r => s.esymm (r + 1)) (fun r => t.esymm (r + 1))) (lambdaProductPoly n) =
      ((s ×ˢ t).map fun x => x.1 * x.2).esymm n := by
  obtain ⟨l, rfl⟩ : ∃ l : List S, (l : Multiset S) = t := Quot.exists_rep t
  rw [show (l : Multiset S) = Finset.univ.val.map l.get by simp]
  generalize l.length = d, l.get = f
  set φ : MvPolynomial ℕ ℤ →+* S :=
    ((aeval fun r => s.esymm (r + 1) : MvPolynomial ℕ ℤ →ₐ[ℤ] S) : MvPolynomial ℕ ℤ →+* S)
  have key : ((aeval (R := ℤ) (Sum.elim (fun r => s.esymm (r + 1))
      fun r => (Finset.univ.val.map f).esymm (r + 1)) : MvPolynomial (ℕ ⊕ ℕ) ℤ →ₐ[ℤ] S) :
        MvPolynomial (ℕ ⊕ ℕ) ℤ →+* S).comp
        (eval₂Hom ((rename Sum.inl : MvPolynomial ℕ ℤ →ₐ[ℤ] MvPolynomial (ℕ ⊕ ℕ) ℤ) :
    MvPolynomial ℕ ℤ →+* MvPolynomial (ℕ ⊕ ℕ) ℤ) fun r => X (Sum.inr r)) =
      eval₂Hom φ fun r => (Finset.univ.val.map f).esymm (r + 1) := by
    ext <;> simp [φ]
  have hF : (coeffSeries.map C).map (eval₂Hom φ f) = coeffSeries.map φ := by
    ext k
    simp
  rw [lambdaProductPoly, ← coe_eval₂Hom, ← AlgHom.coe_toRingHom, ← RingHom.comp_apply, key,
    coe_eval₂Hom, eval₂_polyOfFamily, productFamily, ← coe_eval₂Hom, map_coeff_prod_rescale, hF,
    esymm_map_mul_product, ← map_coeffSeries s, Multiset.map_map, Multiset.map_map]
  simp [Function.comp_def, φ]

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
  rw [aeval_rename] at hp hP
  simp only [aeval_def, algebraMap_int_eq] at hp hP ⊢
  rw [RingHom.ext_int (algebraMap ℤ _) (Int.castRingHom _), hfam, hp, hP]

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
