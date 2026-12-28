/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.QPochhammer.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Symmetrizer
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.QAntisymmetrization

/-!
# Hall–Littlewood polynomials in finitely many variables

For a decreasing weight `λ = (λ₀ ≥ ⋯ ≥ λ_{N-1} ≥ 0)`, in which the value `b` occurs `m_b` times,
the Hall–Littlewood polynomial `P_λ(x; t)` is given by the rational expression

`P_λ(x; t) = v_λ(t)⁻¹ ∑_{w ∈ S_N} w(x^λ ∏_{i < j} (xᵢ - t xⱼ) / (xᵢ - xⱼ))`,
`v_λ(t) = ∏_b [m_b]_t!`,

where `[m]_t! = ∏_{k = 1}^m (1 + t + ⋯ + t^{k-1})`. The poles along `xᵢ = xⱼ` cancel because
`∑_w w(p / ∏_{i < j} (xᵢ - xⱼ))` is a polynomial for every polynomial `p`, the symmetrization
`TauCeti.symmetrizer` of `p`. This file shows that the division by `v_λ(t)` can be carried out as
well: `P_λ(x; t)` is the symmetrization of

`x^λ ∏_{i < j, λᵢ = λⱼ} xᵢ ∏_{i < j, λᵢ ≠ λⱼ} (xᵢ - t xⱼ)`.

This formula is the definition `TauCeti.hallLittlewood`. It makes sense for `t` in any commutative
ring, commutes with every change of the coefficient ring, and for `t` the variable of `ℤ[t]` shows
that `P_λ(x; t)` has coefficients in `ℤ[t]`. In particular `P_λ(x; t)` is defined at the roots of
unity `t` where `v_λ(t) = 0`.

## Main definitions

* `TauCeti.hallLittlewoodNumerator t λ`: the polynomial
  `x^λ ∏_{i < j, λᵢ = λⱼ} xᵢ ∏_{i < j, λᵢ ≠ λⱼ} (xᵢ - t xⱼ)`.
* `TauCeti.hallLittlewood t λ`: the Hall–Littlewood polynomial `P_λ(x; t)`, the symmetrization of
  the numerator.

## Main results

* `TauCeti.hallLittlewood_isSymmetric`, `TauCeti.isHomogeneous_hallLittlewood`: `P_λ(x; t)` is
  symmetric, and homogeneous of degree `∑ᵢ λᵢ`.
* `TauCeti.prod_qFactorial_smul_hallLittlewood`: for decreasing `λ`, `v_λ(t) P_λ(x; t)` is the
  symmetrization of `x^λ ∏_{i < j} (xᵢ - t xⱼ)`, over every commutative ring.
* `TauCeti.algebraMap_hallLittlewood`: the rational expression for `P_λ(x; t)` when `v_λ(t) ≠ 0`.
* `TauCeti.symmetrizer_prod_X_sub_C_mul_X`: the symmetrization of `∏_{i < j} (xᵢ - t xⱼ)` is the
  constant `[N]_t!`.
* `TauCeti.hallLittlewood_add_const`: adding `c` to every entry of `λ` multiplies `P_λ` by
  `(x₀ ⋯ x_{N-1})^c`, the relation through which `P_λ` extends to weights with negative entries.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter III, §1 for the symmetrization of `∏_{i < j} (xᵢ - t xⱼ)` and the integrality of
  `P_λ(x; t)`, and §2, (2.1) for the rational expression.
-/

public section

open Finset Equiv MvPolynomial

namespace TauCeti

variable {R : Type*} [CommRing R] {N : ℕ}

/-- The polynomial `x^λ ∏_{i < j, λᵢ = λⱼ} xᵢ ∏_{i < j, λᵢ ≠ λⱼ} (xᵢ - t xⱼ)`, whose symmetrization
is the Hall–Littlewood polynomial `P_λ(x; t)` (`TauCeti.hallLittlewood`). -/
noncomputable def hallLittlewoodNumerator (t : R) (lam : Fin N → ℕ) : MvPolynomial (Fin N) R :=
  (∏ i, X i ^ lam i) * ∏ i, ∏ j ∈ Ioi i, if lam i = lam j then X i else X i - C t * X j

/-- The defining formula of the numerator of a Hall–Littlewood polynomial. -/
theorem hallLittlewoodNumerator_def (t : R) (lam : Fin N → ℕ) :
    hallLittlewoodNumerator t lam = (∏ i, X i ^ lam i) *
      ∏ i, ∏ j ∈ Ioi i, if lam i = lam j then X i else X i - C t * X j :=
  (rfl)

/-- The numerator of the Hall–Littlewood polynomial of `λ` is homogeneous of degree
`N(N - 1)/2 + ∑ᵢ λᵢ`. -/
theorem isHomogeneous_hallLittlewoodNumerator (t : R) (lam : Fin N → ℕ) :
    (hallLittlewoodNumerator t lam).IsHomogeneous (N.choose 2 + ∑ i, lam i) := by
  have hpairs : ∑ i : Fin N, ∑ _j ∈ Ioi i, 1 = N.choose 2 := by
    rw [← sum_finset_product' {p : Fin N × Fin N | p.1 < p.2} univ Ioi (by simp),
      ← card_eq_sum_ones, Fintype.card_product_filter_lt, Fintype.card_fin]
  rw [hallLittlewoodNumerator_def, add_comm, ← hpairs]
  refine (IsHomogeneous.prod _ _ _ fun i _ ↦ isHomogeneous_X_pow i _).mul
    (IsHomogeneous.prod _ _ _ fun i _ ↦ IsHomogeneous.prod _ _ _ fun j _ ↦ ?_)
  split_ifs
  · exact isHomogeneous_X R i
  · exact (isHomogeneous_X R i).sub ((isHomogeneous_X R j).C_mul t)

/-- The numerators of the Hall–Littlewood polynomials specialize along homomorphisms of the
coefficient ring: `t` is replaced by `f t`. -/
@[simp]
theorem _root_.RingHom.map_hallLittlewoodNumerator {S : Type*} [CommRing S] (f : R →+* S) (t : R)
    (lam : Fin N → ℕ) :
    MvPolynomial.map f (hallLittlewoodNumerator t lam) = hallLittlewoodNumerator (f t) lam := by
  simp only [hallLittlewoodNumerator_def, map_mul, map_prod, map_pow, map_X, apply_ite, map_sub,
    map_C]

/-- The **Hall–Littlewood polynomial** `P_λ(x; t)` of a weight `λ : Fin N → ℕ`, over any commutative
ring: the symmetrization `∑_w w(p / ∏_{i < j} (xᵢ - xⱼ))` of the polynomial
`p = x^λ ∏_{i < j, λᵢ = λⱼ} xᵢ ∏_{i < j, λᵢ ≠ λⱼ} (xᵢ - t xⱼ)`. For decreasing `λ` this is
Macdonald's `P_λ(x; t)`, by `TauCeti.prod_qFactorial_smul_hallLittlewood`; no denominators in `t`
occur in this form. -/
noncomputable def hallLittlewood (t : R) (lam : Fin N → ℕ) : MvPolynomial (Fin N) R :=
  symmetrizer N R (hallLittlewoodNumerator t lam)

/-- The Hall–Littlewood polynomial is the symmetrization of its numerator. -/
theorem hallLittlewood_eq_symmetrizer (t : R) (lam : Fin N → ℕ) :
    hallLittlewood t lam = symmetrizer N R (hallLittlewoodNumerator t lam) :=
  (rfl)

/-- The defining formula of the Hall–Littlewood polynomials. -/
theorem hallLittlewood_def (t : R) (lam : Fin N → ℕ) :
    hallLittlewood t lam = symmetrizer N R ((∏ i, X i ^ lam i) *
      ∏ i, ∏ j ∈ Ioi i, if lam i = lam j then X i else X i - C t * X j) :=
  (rfl)

/-- Hall–Littlewood polynomials are symmetric. -/
theorem hallLittlewood_isSymmetric (t : R) (lam : Fin N → ℕ) :
    (hallLittlewood t lam).IsSymmetric := by
  rw [hallLittlewood_def]
  exact isSymmetric_symmetrizer _

/-- Permuting the variables fixes the Hall–Littlewood polynomials. -/
@[simp]
theorem rename_hallLittlewood (t : R) (lam : Fin N → ℕ) (w : Perm (Fin N)) :
    rename w (hallLittlewood t lam) = hallLittlewood t lam :=
  hallLittlewood_isSymmetric t lam w

/-- The Hall–Littlewood polynomial of `λ` is homogeneous of degree `∑ᵢ λᵢ`. -/
theorem isHomogeneous_hallLittlewood (t : R) (lam : Fin N → ℕ) :
    (hallLittlewood t lam).IsHomogeneous (∑ i, lam i) := by
  rw [hallLittlewood_eq_symmetrizer]
  exact (isHomogeneous_hallLittlewoodNumerator t lam).symmetrizer

/-- Hall–Littlewood polynomials specialize along homomorphisms of the coefficient ring: `P_λ(x; t)`
is sent to `P_λ(x; f t)`. -/
@[simp]
theorem _root_.RingHom.map_hallLittlewood {S : Type*} [CommRing S] (f : R →+* S) (t : R)
    (lam : Fin N → ℕ) :
    MvPolynomial.map f (hallLittlewood t lam) = hallLittlewood (f t) lam := by
  simp only [hallLittlewood_eq_symmetrizer, map_symmetrizer, RingHom.map_hallLittlewoodNumerator]

/-- Adding a constant `c` to every entry of `λ` multiplies `P_λ` by `(x₀ ⋯ x_{N-1}) ^ c`. -/
theorem hallLittlewood_add_const (t : R) (lam : Fin N → ℕ) (c : ℕ) :
    hallLittlewood t (fun i ↦ lam i + c) = (∏ i, X i) ^ c * hallLittlewood t lam := by
  have hsymm : ((∏ i, X i : MvPolynomial (Fin N) R) ^ c).IsSymmetric :=
    (symmetricSubalgebra (Fin N) R).pow_mem (isSymmetric_prod_X (Fin N) R) c
  simp only [hallLittlewood_def, ← symmetrizer_mul_of_isSymmetric hsymm, Nat.add_right_cancel_iff,
    pow_add, prod_mul_distrib, prod_pow]
  congr 1
  ring

/-- The Hall–Littlewood polynomial of the zero weight is one, for every `t`. -/
@[simp]
theorem hallLittlewood_zero (t : R) : hallLittlewood t (0 : Fin N → ℕ) = 1 := by
  rw [hallLittlewood_def, ← symmetrizer_staircase (R := R) (n := N)]
  simp [Nat.sub_sub, add_comm]

/-- The Hall–Littlewood polynomial of a constant weight `c` is `(x₀ ⋯ x_{N-1}) ^ c`. -/
@[simp]
theorem hallLittlewood_const (t : R) (c : ℕ) :
    hallLittlewood t (fun _ : Fin N ↦ c) = (∏ i, X i) ^ c := by
  simpa using hallLittlewood_add_const t (0 : Fin N → ℕ) c

/-- **The Hall–Littlewood polynomials in Macdonald's normalization.** For a decreasing weight `λ`,
whose value `b` is taken `m_b` times, `∏_b [m_b]_t! · P_λ(x; t)` is the symmetrization
`∑_w w(x^λ ∏_{i < j} (xᵢ - t xⱼ) / (xᵢ - xⱼ))`, over every commutative ring. In particular the
polynomial on the right is divisible by `v_λ(t) = ∏_b [m_b]_t!`. -/
theorem prod_qFactorial_smul_hallLittlewood (t : R) {lam : Fin N → ℕ} (hlam : Antitone lam) :
    (∏ b ∈ univ.image lam, qFactorial t #{i | lam i = b}) • hallLittlewood t lam =
      symmetrizer N R ((∏ i, X i ^ lam i) * ∏ i, ∏ j ∈ Ioi i, (X i - C t * X j)) := by
  -- `F` collects the factors that are symmetric within each block of equal weights.
  set F : MvPolynomial (Fin N) R :=
    (∏ i, X i ^ lam i) * ∏ i, ∏ j, if lam j < lam i then X i - C t * X j else 1 with hFdef
  have hF : ∀ i ∈ univ, ∀ j ∈ univ, lam i = lam j → rename (swap i j) F = F := by
    intro i _ j _ hij
    have hw := Equiv.apply_swap_eq_self hij
    have h₁ : rename (swap i j) (∏ k, X k ^ lam k : MvPolynomial (Fin N) R) = ∏ k, X k ^ lam k := by
      rw [map_prod, ← Equiv.prod_comp (swap i j)]
      simp [hw]
    rw [hFdef, map_mul, h₁, map_prod]
    congr 1
    refine prod_equiv (swap i j) (by simp) fun k _ ↦ ?_
    rw [map_prod]
    refine prod_equiv (swap i j) (by simp) fun l _ ↦ ?_
    rw [hw, hw]
    split_ifs <;> simp
  have hsplit (f : Fin N → Fin N → MvPolynomial (Fin N) R) :
      (∏ i, X i ^ lam i) * ∏ i, ∏ j ∈ Ioi i, (if lam i = lam j then f i j else X i - C t * X j) =
        F * ∏ i, ∏ j with i < j, if lam i = lam j then f i j else 1 := by
    rw [hFdef, mul_assoc]
    congr 1
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [prod_filter, ← prod_mul_distrib, ← filter_lt_eq_Ioi, prod_filter]
    refine prod_congr rfl fun j _ ↦ ?_
    have hle : i ≤ j → lam j ≤ lam i := fun h ↦ hlam h
    have hge : j ≤ i → lam i ≤ lam j := fun h ↦ hlam h
    split_ifs <;> grind
  have hfull := hsplit fun i j ↦ X i - C t * X j
  simp only [ite_self] at hfull
  rw [eq_comm, symmetrizer_eq_iff, mul_smul_comm, hallLittlewood_def, alternant_mul_symmetrizer,
    hsplit fun i _ ↦ X i, hfull]
  exact (antisymmetrization_mul_prod_sub_eq_prod_qFactorial_smul t lam
    (fun i _ ↦ mem_image_of_mem lam (mem_univ i)) hF).symm

/-- **The symmetrization of `∏_{i < j} (xᵢ - t xⱼ)`** is the constant
`∑_w w(∏_{i < j} (xᵢ - t xⱼ) / (xᵢ - xⱼ)) = [N]_t!`. -/
@[simp]
theorem symmetrizer_prod_X_sub_C_mul_X (t : R) :
    symmetrizer N R (∏ i, ∏ j ∈ Ioi i, (X i - C t * X j)) = C (qFactorial t N) := by
  have hv : ∏ b ∈ univ.image (0 : Fin N → ℕ), qFactorial t #{i | (0 : Fin N → ℕ) i = b} =
      qFactorial t N := by
    cases N <;> simp [image_const, Pi.zero_def]
  have h := prod_qFactorial_smul_hallLittlewood t (lam := (0 : Fin N → ℕ)) antitone_const
  rw [hv, hallLittlewood_zero, smul_eq_C_mul, mul_one] at h
  simp [h]

/-- **The Hall–Littlewood polynomials as rational functions**: for a decreasing weight `λ`, whose
value `b` is taken `m_b` times, and `v_λ(t) = ∏_b [m_b]_t!`, if `v_λ(t)` is nonzero in `K` then
`P_λ(x; t) = v_λ(t)⁻¹ ∑_w w(x^λ ∏_{i < j} (xᵢ - t xⱼ) / (xᵢ - xⱼ))`
in every field `K` over the polynomial ring in which the variables have distinct images. This covers
both the fields containing the polynomial ring and the evaluations at distinct elements of a
field. -/
theorem algebraMap_hallLittlewood {K : Type*} [Field K] [Algebra (MvPolynomial (Fin N) R) K]
    (hX : Function.Injective fun i ↦ algebraMap (MvPolynomial (Fin N) R) K (X i))
    {t : R} {lam : Fin N → ℕ} (hlam : Antitone lam)
    (ht : algebraMap (MvPolynomial (Fin N) R) K
      (C (∏ b ∈ univ.image lam, qFactorial t #{i | lam i = b})) ≠ 0) :
    algebraMap _ K (hallLittlewood t lam) =
      (algebraMap (MvPolynomial (Fin N) R) K
        (C (∏ b ∈ univ.image lam, qFactorial t #{i | lam i = b})))⁻¹ *
      ∑ w : Perm (Fin N), (∏ i, algebraMap (MvPolynomial (Fin N) R) K (X (w i)) ^ lam i) *
        ∏ i, ∏ j ∈ Ioi i,
          (algebraMap (MvPolynomial (Fin N) R) K (X (w i)) -
            algebraMap (MvPolynomial (Fin N) R) K (C t) *
              algebraMap (MvPolynomial (Fin N) R) K (X (w j))) /
          (algebraMap (MvPolynomial (Fin N) R) K (X (w i)) -
            algebraMap (MvPolynomial (Fin N) R) K (X (w j))) := by
  rw [eq_inv_mul_iff_mul_eq₀ ht, ← map_mul, ← smul_eq_C_mul,
    prod_qFactorial_smul_hallLittlewood t hlam, algebraMap_symmetrizer hX]
  refine sum_congr rfl fun w _ ↦ ?_
  simp only [map_mul, map_prod, map_pow, map_sub, rename_X, rename_C, prod_div_distrib,
    mul_div_assoc]

end TauCeti
