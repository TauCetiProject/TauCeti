/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant.Basic
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import TauCeti.RingTheory.MvPolynomial.Prime

/-!
# Divisibility by the Vandermonde alternant

Over any commutative ring `R`, differences `X j - X i` (`i ≠ j`) of distinct variables are regular
and satisfy joint divisibility via `MvPolynomial.prod_X_sub_X_dvd_of_forall_dvd`. Consequently:

* Any polynomial divisible by each difference `X j - X i` (`i < j`) is divisible by the
  Vandermonde product `∏_{i < j} (X j - X i)` (`MvPolynomial.vandermonde_dvd_of_forall_dvd`).
* When `2` is regular in `R`, any polynomial that changes sign under every transposition of two
  variables is divisible by the Vandermonde product (`MvPolynomial.vandermonde_dvd_of_rename_swap`).
* A symmetric polynomial divisible by one difference `X a - X b` (`a ≠ b`) is divisible by all of
  them, so by `δ`; when `2` is regular, the quotient is antisymmetric, so the polynomial is
  divisible by `δ ^ 2` (`MvPolynomial.vandermonde_sq_dvd_of_isSymmetric`).
* Over any commutative ring, both the Vandermonde product `δ` and the labelwise Vandermonde product
  `TauCeti.prodVandermonde Φ n R` are regular (`MvPolynomial.isRegular_vandermonde`,
  `TauCeti.isRegular_prodVandermonde`, `TauCeti.prodVandermonde_ne_zero`), and the labelwise
  Vandermonde product divides every polynomial divisible by each within-label difference
  `X (τ, j) - X (τ, i)` (`MvPolynomial.prodVandermonde_dvd_of_forall_dvd`).
* If a polynomial `p` whose variable permutations remain associated to `p` (in particular, any
  symmetric or antisymmetric polynomial) is divisible by one root difference `X i₀ - X j₀`
  (`i₀ ≠ j₀`), then it is divisible by the entire Vandermonde alternant
  (`TauCeti.alternant_fin_val_dvd_of_associated_rename`,
  `TauCeti.alternant_fin_val_dvd_of_isSymmetric`), with no domain or unique factorization
  assumption on `R`.

## Main results

* `MvPolynomial.isRegular_vandermonde`: the Vandermonde product is regular over any commutative
  ring.
* `MvPolynomial.vandermonde_dvd_of_forall_dvd`: the Vandermonde product divides every polynomial
  divisible by each difference `X j - X i`.
* `MvPolynomial.vandermonde_dvd_of_rename_swap`: if `2` is regular, the Vandermonde product
  divides every polynomial that changes sign under every transposition of variables.
* `MvPolynomial.vandermonde_sq_dvd_of_isSymmetric`: if `2` is regular, `δ ^ 2` divides every
  symmetric polynomial divisible by some difference `X a - X b` with `a ≠ b`.
* `MvPolynomial.prodVandermonde_dvd_of_forall_dvd`: the labelwise Vandermonde product divides
  every polynomial divisible by each within-label difference `X (τ, j) - X (τ, i)`.
* `TauCeti.isRegular_prodVandermonde`, `TauCeti.prodVandermonde_ne_zero`: the labelwise
  Vandermonde product is regular over any commutative ring and nonzero over any nontrivial ring.
* `TauCeti.alternant_fin_val_dvd_of_associated_rename`,
  `TauCeti.alternant_fin_val_dvd_of_isSymmetric`: divisibility by the Vandermonde alternant from
  a single root-difference divisor.
-/

public section

namespace MvPolynomial

open Equiv Finset

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The Vandermonde product is regular over any commutative coefficient ring. -/
theorem isRegular_vandermonde :
    IsRegular (∏ i : Fin n, ∏ j ∈ Ioi i, (X j - X i : MvPolynomial (Fin n) R)) :=
  IsRegular.prod fun _ _ ↦ IsRegular.prod fun _ hj ↦
    TauCeti.isRegular_X_sub_X (mem_Ioi.mp hj).ne'

/-- A polynomial divisible by each difference `X j - X i` of two variables is
divisible by their product, the Vandermonde product. -/
theorem vandermonde_dvd_of_forall_dvd {p : MvPolynomial (Fin n) R}
    (h : ∀ i j : Fin n, i < j → X j - X i ∣ p) :
    ∏ i : Fin n, ∏ j ∈ Ioi i, (X j - X i : MvPolynomial (Fin n) R) ∣ p := by
  classical
  rw [← prod_finset_product' {q : Fin n × Fin n | q.1 < q.2} univ Ioi (by simp)]
  refine p.prod_X_sub_X_dvd_of_forall_dvd ?_ fun q hq ↦ h _ _ (mem_filter.1 hq).2
  exact fun q hq hswap ↦ (mem_filter.1 hq).2.not_gt (mem_filter.1 hswap).2

/-- If `2` is regular, a polynomial that changes sign under every transposition of
two variables is divisible by the Vandermonde product. -/
theorem vandermonde_dvd_of_rename_swap (h2 : IsLeftRegular (2 : R)) {p : MvPolynomial (Fin n) R}
    (hp : ∀ i j : Fin n, i ≠ j → rename (swap i j) p = -p) :
    ∏ i : Fin n, ∏ j ∈ Ioi i, (X j - X i : MvPolynomial (Fin n) R) ∣ p :=
  vandermonde_dvd_of_forall_dvd fun i j hij ↦ p.X_sub_X_dvd_of_rename_swap
    h2 (swap_comm i j ▸ hp i j hij.ne)

/-- If `2` is regular, a symmetric polynomial divisible by one difference `X a - X b`
of two distinct variables is divisible by the square of the Vandermonde product. -/
theorem vandermonde_sq_dvd_of_isSymmetric (h2 : IsLeftRegular (2 : R)) {p : MvPolynomial (Fin n) R}
    (hp : p.IsSymmetric) {a b : Fin n} (hab : a ≠ b) (h : X a - X b ∣ p) :
    (∏ i : Fin n, ∏ j ∈ Ioi i, (X j - X i : MvPolynomial (Fin n) R)) ^ 2 ∣ p := by
  -- Moving `a` to `j` and `b` to `i`, the symmetric `p` is divisible by every `X j - X i`.
  have hall : ∀ i j : Fin n, i < j → X j - X i ∣ p := by
    intro i j hij
    have hc : swap a j b ≠ j := by simpa using (swap a j).injective.ne hab.symm
    have he₁ : (swap (swap a j b) i * swap a j) a = j := by
      rw [Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne hc.symm hij.ne']
    have he₂ : (swap (swap a j b) i * swap a j) b = i := by
      rw [Perm.mul_apply, swap_apply_left]
    have := map_dvd (rename (swap (swap a j b) i * swap a j)) h
    rwa [hp, map_sub, rename_X, rename_X, he₁, he₂] at this
  obtain ⟨q, rfl⟩ := vandermonde_dvd_of_forall_dvd hall
  -- The quotient by the antisymmetric Vandermonde product is antisymmetric.
  have hq : ∀ i j : Fin n, i ≠ j → rename (swap i j) q = -q := by
    intro i j hij
    have := hp (swap i j)
    rw [map_mul, rename_vandermonde, Perm.sign_swap hij, Units.neg_smul, one_smul, neg_mul,
      ← mul_neg] at this
    exact neg_eq_iff_eq_neg.1 (isRegular_vandermonde.left this)
  rw [sq]
  exact mul_dvd_mul_left _ (vandermonde_dvd_of_rename_swap h2 hq)

open TauCeti in
/-- A polynomial divisible by each difference `X (τ, j) - X (τ, i)` of two
variables with the same label is divisible by the product over the labels of the Vandermonde
products. -/
theorem prodVandermonde_dvd_of_forall_dvd {Φ : Type*} [Fintype Φ] (P : MvPolynomial (Φ × Fin n) R)
    (h : ∀ (τ : Φ) (i j : Fin n), i < j → X (τ, j) - X (τ, i) ∣ P) :
    prodVandermonde Φ n R ∣ P := by
  classical
  have hΔ : (∏ τ : Φ, ∏ i : Fin n, ∏ j ∈ Ioi i, (X (τ, j) - X (τ, i)) :
      MvPolynomial (Φ × Fin n) R) = ∏ x ∈ (univ : Finset Φ) ×ˢ
        ({q : Fin n × Fin n | q.1 < q.2} : Finset (Fin n × Fin n)),
          (X (x.1, x.2.2) - X (x.1, x.2.1)) := by
    rw [prod_product]
    exact prod_congr rfl fun τ _ ↦ (prod_finset_product' _ _ _ (by simp)
      (f := fun i j ↦ (X (τ, j) - X (τ, i) : MvPolynomial (Φ × Fin n) R))).symm
  let e : Φ × (Fin n × Fin n) ↪ (Φ × Fin n) × (Φ × Fin n) :=
    ⟨fun x ↦ ((x.1, x.2.1), (x.1, x.2.2)), by
      rintro ⟨τ, i, j⟩ ⟨σ, a, b⟩ he
      simp only [Prod.mk.injEq] at he ⊢
      exact ⟨he.1.1, he.1.2, he.2.2⟩⟩
  have he (τ : Φ) (i j : Fin n) : e (τ, i, j) = ((τ, i), (τ, j)) := rfl
  let s := (univ : Finset Φ) ×ˢ ({q : Fin n × Fin n | q.1 < q.2} : Finset (Fin n × Fin n))
  have hlt (x) (hx : x ∈ s) : x.2.1 < x.2.2 := by simpa [s] using hx
  have hordered (x) (hx : x ∈ s.map e) : x.1.2 < x.2.2 := by
    obtain ⟨⟨τ, i, j⟩, hy, rfl⟩ := mem_map.mp hx
    simpa only [he] using hlt (τ, i, j) hy
  have hdvd : ∏ x ∈ s.map e, (X x.2 - X x.1) ∣ P := by
    refine P.prod_X_sub_X_dvd_of_forall_dvd
      (fun x hx hswap ↦ (hordered x hx).not_gt (hordered x.swap hswap)) ?_
    intro x hx
    obtain ⟨⟨τ, i, j⟩, hy, rfl⟩ := mem_map.mp hx
    simpa only [he] using h τ i j (hlt (τ, i, j) hy)
  rw [prodVandermonde_eq_prod, hΔ]
  simpa only [prod_map, he, Prod.mk.eta] using hdvd

end MvPolynomial

namespace TauCeti

open MvPolynomial Equiv Finset

variable {R : Type*} [CommRing R]

/-- The labelwise Vandermonde product is regular over any commutative coefficient ring. -/
theorem isRegular_prodVandermonde {Φ : Type*} [Fintype Φ] {n : ℕ} :
    IsRegular (prodVandermonde Φ n R) := by
  rw [prodVandermonde_eq_prod]
  exact IsRegular.prod fun τ _ ↦ IsRegular.prod fun i _ ↦ IsRegular.prod fun j hj ↦
    isRegular_X_sub_X fun h ↦ (mem_Ioi.mp hj).ne' (congrArg Prod.snd h)

/-- The labelwise Vandermonde product is nonzero over any nontrivial coefficient ring. -/
theorem prodVandermonde_ne_zero {Φ : Type*} [Fintype Φ] {n : ℕ} [Nontrivial R] :
    prodVandermonde Φ n R ≠ 0 :=
  isRegular_prodVandermonde.ne_zero

/-- If `p : MvPolynomial (Fin m) R` satisfies `Associated (rename e p) p` for every permutation
`e` (in particular, if `p` is symmetric or antisymmetric) and is divisible by one root difference
`X i₀ - X j₀` (`i₀ ≠ j₀`), then it is divisible by the Vandermonde alternant
`alternant (Fin m) R (fun j => (j : ℕ))`. -/
theorem alternant_fin_val_dvd_of_associated_rename {m : ℕ}
    {p : MvPolynomial (Fin m) R} (hp : ∀ e : Equiv.Perm (Fin m), Associated (rename e p) p)
    {i₀ j₀ : Fin m} (h₀ : i₀ ≠ j₀) (hdvd₀ : X i₀ - X j₀ ∣ p) :
    alternant (Fin m) R (fun j => (j : ℕ)) ∣ p := by
  rw [alternant_fin_val_eq_vandermonde]
  refine vandermonde_dvd_of_forall_dvd fun i j hij => ?_
  obtain ⟨e, he1, he2⟩ := MulAction.is_two_pretransitive_iff.mp
    (Equiv.Perm.isMultiplyPretransitive (Fin m) 2) h₀ hij.ne'
  simp only [Equiv.Perm.smul_def] at he1 he2
  have hmap : X j - X i ∣ rename (R := R) e p := by
    have hd := _root_.map_dvd (rename (R := R) e) hdvd₀
    simpa [he1, he2] using hd
  exact hmap.trans (hp e).dvd

/-- If a symmetric polynomial in `Fin m` is divisible by one root difference `X i₀ - X j₀`
(`i₀ ≠ j₀`), then it is divisible by the Vandermonde alternant
`alternant (Fin m) R (fun j => (j : ℕ))`. -/
theorem alternant_fin_val_dvd_of_isSymmetric {m : ℕ}
    {p : MvPolynomial (Fin m) R} (hp : p.IsSymmetric) {i₀ j₀ : Fin m}
    (h₀ : i₀ ≠ j₀) (hdvd₀ : X i₀ - X j₀ ∣ p) :
    alternant (Fin m) R (fun j => (j : ℕ)) ∣ p :=
  alternant_fin_val_dvd_of_associated_rename (fun e => by rw [hp e]) h₀ hdvd₀

end TauCeti
