/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Prime
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant

/-!
# The squared Vandermonde product is prime among symmetric polynomials

Let `δ = ∏_{i < j} (X j - X i)` be the Vandermonde product of the variables of
`MvPolynomial (Fin n) R`. Permuting the variables multiplies `δ` by the sign of the permutation
(`MvPolynomial.rename_vandermonde`), so `δ ^ 2`, the discriminant of `∏ i, (X - X i)`, is
symmetric.

Over a commutative ring `R` in which `2` is regular:

* a polynomial that changes sign under every transposition of two variables vanishes on each
  diagonal `X i = X j`, so it is divisible by each difference `X j - X i`, and hence by `δ`
  (`MvPolynomial.vandermonde_dvd_of_rename_swap`);
* a symmetric polynomial divisible by one difference `X a - X b` is divisible by all of them, so
  by `δ`; the quotient is antisymmetric, so it is divisible by `δ` again, and the polynomial is
  divisible by `δ ^ 2` (`MvPolynomial.vandermonde_sq_dvd_of_isSymmetric`);
* over a domain and for `n ≥ 2`, `δ ^ 2` is a prime element of the symmetric subalgebra
  (`MvPolynomial.prime_vandermonde_sq`). Through the fundamental theorem of symmetric polynomials
  this says that the discriminant of the generic monic polynomial of degree `n` is prime.

The regularity hypothesis on `2` is essential for primality. In characteristic `2` the
Vandermonde product `δ` is itself symmetric, and `δ ^ 2` is not prime among symmetric polynomials.

The same divisibility argument applies to the labelwise Vandermonde product
`TauCeti.prodVandermonde Φ n R`, the product over labels `τ : Φ` of the Vandermonde products of the
variables `X (τ, i)`: it divides every polynomial divisible by each within-label difference
`X (τ, j) - X (τ, i)`, and it is regular over any commutative ring.

## Main results

* `MvPolynomial.isSymmetric_vandermonde_sq`: `δ ^ 2` is symmetric.
* `MvPolynomial.isRegular_vandermonde`: `δ` is regular over any commutative ring.
* `MvPolynomial.vandermonde_dvd_of_forall_dvd`: `δ` divides every polynomial divisible by each
  difference `X j - X i`.
* `TauCeti.alternant_fin_val_dvd_alternant`: the Vandermonde alternant divides every alternant.
* `TauCeti.C_dvd_of_alternant_mul_eq_sum_smul`: a scalar divides a polynomial `F` if it divides the
  coefficients of an expansion of `F` times the Vandermonde alternant in alternants.
* `MvPolynomial.vandermonde_dvd_of_rename_swap`: `δ` divides every antisymmetric polynomial.
* `MvPolynomial.exists_isSymmetric_eq_vandermonde_mul`: if `2` is regular, a polynomial that
  every permutation multiplies by its sign is `δ` times a symmetric polynomial.
* `MvPolynomial.vandermonde_sq_dvd_of_isSymmetric`: `δ ^ 2` divides every symmetric polynomial
  divisible by some difference `X a - X b`.
* `MvPolynomial.prime_vandermonde_sq`: `δ ^ 2` is prime in `symmetricSubalgebra (Fin n) R`.
* `MvPolynomial.prodVandermonde_dvd_of_forall_dvd`: the labelwise Vandermonde product divides
  every polynomial divisible by each within-label difference `X (τ, j) - X (τ, i)`.
* `TauCeti.isRegular_prodVandermonde`: the labelwise Vandermonde product is regular over any
  commutative ring.
* `TauCeti.prodVandermonde_ne_zero`: the labelwise Vandermonde product is nonzero over any
  nontrivial commutative ring.
-/

public section

open Finset Equiv

namespace MvPolynomial

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The square of the Vandermonde product is a symmetric polynomial. -/
theorem isSymmetric_vandermonde_sq :
    ((∏ i : Fin n, ∏ j ∈ Ioi i, (X j - X i)) ^ 2 : MvPolynomial (Fin n) R).IsSymmetric := by
  intro e
  rw [map_pow, rename_vandermonde, smul_pow, Int.units_sq, one_smul]

/-- The Vandermonde product is regular over any commutative coefficient ring. -/
theorem isRegular_vandermonde :
    IsRegular (∏ i : Fin n, ∏ j ∈ Ioi i, (X j - X i : MvPolynomial (Fin n) R)) :=
  IsRegular.prod fun _ _ ↦ IsRegular.prod fun _ hj ↦
    TauCeti.isRegular_X_sub_X (mem_Ioi.mp hj).ne'

/-- The descending-staircase alternant is regular over every commutative coefficient ring. -/
theorem _root_.TauCeti.isRegular_alternant_rev_fin_val :
    IsRegular (TauCeti.alternant (Fin n) R (fun i => (Fin.rev i).val)) := by
  rw [TauCeti.alternant_rev_fin_val_eq_vandermonde]
  exact IsRegular.prod fun _ _ => IsRegular.prod fun _ hj =>
    TauCeti.isRegular_X_sub_X (mem_Ioi.mp hj).ne

/-- A polynomial divisible by each difference `X j - X i` of two variables is
divisible by their product, the Vandermonde product. -/
theorem vandermonde_dvd_of_forall_dvd {p : MvPolynomial (Fin n) R}
    (h : ∀ i j : Fin n, i < j → X j - X i ∣ p) :
    ∏ i : Fin n, ∏ j ∈ Ioi i, (X j - X i : MvPolynomial (Fin n) R) ∣ p := by
  classical
  rw [← prod_finset_product' {q : Fin n × Fin n | q.1 < q.2} univ Ioi (by simp)]
  refine p.prod_X_sub_X_dvd_of_forall_dvd ?_ fun q hq ↦ h _ _ (mem_filter.1 hq).2
  exact fun q hq hswap ↦ (mem_filter.1 hq).2.not_gt (mem_filter.1 hswap).2

/-- **The Vandermonde alternant divides every alternant**: `a_δ`, with `δ = (0, 1, …, n - 1)`,
divides `a_α` for every exponent vector `α`, over every commutative ring. -/
theorem _root_.TauCeti.alternant_fin_val_dvd_alternant (α : Fin n → ℕ) :
    TauCeti.alternant (Fin n) R (fun i ↦ i) ∣ TauCeti.alternant (Fin n) R α := by
  rw [TauCeti.alternant_fin_val_eq_vandermonde]
  refine vandermonde_dvd_of_forall_dvd fun i j hij ↦ X_sub_X_dvd_iff.2 ?_
  rw [TauCeti.alternant_def, AlgHom.map_det]
  apply Matrix.det_zero_of_row_eq hij.ne'
  funext k
  simp [Function.update_of_ne hij.ne]

/-- **Divisibility by a constant through the alternant form**: if `a_δ F = ∑_{i ∈ s} cᵢ a_{eᵢ}`,
with `δ = (0, 1, …, n - 1)`, and the scalar `a` divides every coefficient `cᵢ`, then `a` divides
the polynomial `F`, over every commutative ring. -/
theorem _root_.TauCeti.C_dvd_of_alternant_mul_eq_sum_smul {ι : Type*} {s : Finset ι} {a : R}
    {F : MvPolynomial (Fin n) R} {c : ι → R} {e : ι → Fin n → ℕ}
    (hF : TauCeti.alternant (Fin n) R (fun i ↦ i) * F =
      ∑ i ∈ s, c i • TauCeti.alternant (Fin n) R (e i)) (hc : ∀ i ∈ s, a ∣ c i) : C a ∣ F := by
  have hreg : IsLeftRegular (TauCeti.alternant (Fin n) R fun i ↦ i) := by
    rw [TauCeti.alternant_fin_val_eq_vandermonde]
    exact isRegular_vandermonde.left
  rw [← hreg.dvd_cancel_left, hF, mul_comm]
  refine dvd_sum fun i hi ↦ ?_
  rw [smul_eq_C_mul]
  exact mul_dvd_mul (map_dvd C (hc i hi)) (TauCeti.alternant_fin_val_dvd_alternant _)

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

/-- If `2` is regular, a polynomial that changes sign under every transposition of
two variables is divisible by the Vandermonde product. -/
theorem vandermonde_dvd_of_rename_swap (h2 : IsLeftRegular (2 : R)) {p : MvPolynomial (Fin n) R}
    (hp : ∀ i j : Fin n, i ≠ j → rename (swap i j) p = -p) :
    ∏ i : Fin n, ∏ j ∈ Ioi i, (X j - X i : MvPolynomial (Fin n) R) ∣ p :=
  vandermonde_dvd_of_forall_dvd fun i j hij ↦ p.X_sub_X_dvd_of_rename_swap
    h2 (swap_comm i j ▸ hp i j hij.ne)

/-- **Antisymmetric polynomials.** If `2` is regular, a polynomial that renaming along every
permutation multiplies by its sign is the Vandermonde product times a symmetric polynomial. -/
theorem exists_isSymmetric_eq_vandermonde_mul (h2 : IsLeftRegular (2 : R))
    {p : MvPolynomial (Fin n) R} (hp : ∀ e : Perm (Fin n), rename e p = Perm.sign e • p) :
    ∃ q : MvPolynomial (Fin n) R, q.IsSymmetric ∧
      p = (∏ i : Fin n, ∏ j ∈ Ioi i, (X j - X i)) * q := by
  obtain ⟨q, rfl⟩ := vandermonde_dvd_of_rename_swap h2 fun i j hij ↦ by
    rw [hp, Perm.sign_swap hij, Units.neg_smul, one_smul]
  refine ⟨q, fun e ↦ isRegular_vandermonde.left (MulAction.injective (Perm.sign e) ?_), rfl⟩
  simpa only [map_mul, rename_vandermonde, smul_mul_assoc] using hp e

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

variable [IsDomain R]

/-- **The discriminant in the roots is prime among symmetric polynomials.** Over a domain in which
`2 ≠ 0`, for `n ≥ 2`, the square of the Vandermonde product of `n` variables is a prime element of
the subalgebra of symmetric polynomials. -/
theorem prime_vandermonde_sq (h2 : (2 : R) ≠ 0) (hn : 2 ≤ n) :
    Prime (⟨_, isSymmetric_vandermonde_sq⟩ : symmetricSubalgebra (Fin n) R) := by
  set δ : MvPolynomial (Fin n) R := ∏ i : Fin n, ∏ j ∈ Ioi i, (X j - X i)
  obtain ⟨a, b, hab⟩ : ∃ a b : Fin n, a < b :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, Fin.mk_lt_mk.2 one_pos⟩
  have hπ : Prime (X b - X a : MvPolynomial (Fin n) R) := prime_X_sub_X hab.ne'
  have hπδ : X b - X a ∣ δ ^ 2 :=
    (X_sub_X_dvd_vandermonde hab.ne').trans (dvd_pow_self δ two_ne_zero)
  -- A symmetric polynomial divisible by `X b - X a` is a multiple of `δ ^ 2` in the subalgebra.
  have hdvd (x : symmetricSubalgebra (Fin n) R) (hx : X b - X a ∣ (x : MvPolynomial (Fin n) R)) :
      (⟨_, isSymmetric_vandermonde_sq⟩ : symmetricSubalgebra (Fin n) R) ∣ x := by
    obtain ⟨t, ht⟩ :=
      vandermonde_sq_dvd_of_isSymmetric (IsRegular.of_ne_zero h2).left x.property hab.ne' hx
    have hδ : δ ^ 2 ≠ 0 := pow_ne_zero 2 vandermonde_ne_zero
    have hts : t.IsSymmetric := fun e ↦ mul_left_cancel₀ hδ <|
      calc δ ^ 2 * rename e t = rename e (δ ^ 2 * t) := by
            rw [map_mul, isSymmetric_vandermonde_sq e]
        _ = δ ^ 2 * t := by rw [← ht, x.property e]
    exact ⟨⟨t, hts⟩, Subtype.ext ht⟩
  refine ⟨fun h0 ↦ pow_ne_zero 2 vandermonde_ne_zero congr(Subtype.val $h0), fun hu ↦
    hπ.not_isUnit (isUnit_of_dvd_unit hπδ (hu.map (symmetricSubalgebra (Fin n) R).val)),
    fun x y hxy ↦ ?_⟩
  have := hπδ.trans (map_dvd (symmetricSubalgebra (Fin n) R).val hxy)
  rw [map_mul] at this
  exact (hπ.dvd_or_dvd this).imp (hdvd x) (hdvd y)

end MvPolynomial

namespace TauCeti

open MvPolynomial

variable {R Φ : Type*} [CommRing R] [Fintype Φ] {n : ℕ}

/-- The labelwise Vandermonde product is regular over any commutative coefficient ring. -/
theorem isRegular_prodVandermonde : IsRegular (prodVandermonde Φ n R) := by
  rw [prodVandermonde_eq_prod]
  exact IsRegular.prod fun τ _ ↦ IsRegular.prod fun i _ ↦ IsRegular.prod fun j hj ↦
    isRegular_X_sub_X fun h ↦ (mem_Ioi.mp hj).ne' (congrArg Prod.snd h)

/-- The labelwise Vandermonde product is nonzero over any nontrivial coefficient ring. -/
theorem prodVandermonde_ne_zero [Nontrivial R] : prodVandermonde Φ n R ≠ 0 :=
  isRegular_prodVandermonde.ne_zero

end TauCeti
