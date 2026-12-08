/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Homogenize.Substitution
public import TauCeti.RingTheory.Polynomial.Resultant.BinaryForm

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.Polynomial.Resultant.FormDiscriminant

/-!
# The resultant of binary forms under linear changes of variables

A `2 × 2` matrix `A` acts on a pair `(F₀, F₁)` of binary forms in two ways: by recombining the
forms, `(A₀₀ F₀ + A₀₁ F₁, A₁₀ F₀ + A₁₁ F₁)`, and by substituting `X_i ↦ ∑ⱼ A_ij X_j` in both
(`MvPolynomial.linearSubst`). This file computes the effect of both on the resultant
`Res_{m,n}(F, G)` (`MvPolynomial.binaryResultant`), over any commutative ring and for any matrix,
singular or not.

* Recombining two forms of degree `d` multiplies the resultant by `det(A) ^ d`.
* Substituting in forms of degrees `m` and `n` multiplies the resultant by `det(A) ^ (m n)`.
* Combining the two, Rumely's homogeneous conjugate `adj(A) ∘ F ∘ A` of a pair of forms of
  degree `d` has resultant `det(A) ^ (d² + d) · Res_{d,d}(F₀, F₁)`. For invertible `A` this is a
  lift of the conjugate `A⁻¹ ∘ f ∘ A` of the rational map `f` lifted by `F`, so the formula
  controls how the resultant of a rational map of `ℙ¹`, and with it good reduction, changes under
  conjugation.

The recombination formula is a computation with Mathlib's row operations on resultants
(`Polynomial.resultant_add_mul_right`, `Polynomial.resultant_C_mul_right`) after replacing the
entry `A₀₀` by the non-zero-divisor `A₀₀ + T` of `R[T]`. The substitution formula is proved by
factoring both forms into linear forms over an algebraically closed field, where it follows from
bimultiplicativity and the case of two linear forms; the general case follows by specialising the
universal polynomials (`TauCeti.universalPoly`) and the universal matrix.

## Main results

* `Polynomial.resultant_C_mul_add_C_mul`: Mathlib's resultant with formal degrees `d, d` of
  `(a f + b g, c f + e g)` is `(a e - b c) ^ d` times that of `(f, g)`.
* `Polynomial.resultant_homogSubst`: homogeneous substitution (`Polynomial.homogSubst`) multiplies
  Mathlib's resultant with formal degrees `m, n` by `det(A) ^ (m n)`.
* `MvPolynomial.binaryResultant_sum_smul`: `Res_{d,d}(∑ⱼ A₀ⱼ Fⱼ, ∑ⱼ A₁ⱼ Fⱼ) = det(A) ^ d ·
  Res_{d,d}(F₀, F₁)`.
* `MvPolynomial.binaryResultant_linearSubst`: for forms `F, G` of degrees `m, n`,
  `Res_{m,n}(F ∘ A, G ∘ A) = det(A) ^ (m n) · Res_{m,n}(F, G)`.
* `MvPolynomial.binaryResultant_sum_adjugate_smul_linearSubst`: the resultant of the homogeneous
  conjugate `adj(A) ∘ F ∘ A` of a pair of forms of degree `d` is
  `det(A) ^ (d² + d) · Res_{d,d}(F₀, F₁)`.

## References

* J. Milnor, *Geometry and dynamics of quadratic rational maps*, Experiment. Math. 2 (1993),
  Appendix A.
* R. Rumely, *The minimal resultant locus*, Acta Arith. 169 (2015), §1.
-/

public section

open Polynomial

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- The recombination formula multiplied by `a ^ d`, which follows from row operations alone. -/
private theorem pow_mul_resultant_C_mul_add_C_mul {f g : R[X]} {d : ℕ} (hf : f.natDegree ≤ d)
    (hg : g.natDegree ≤ d) (a b c e : R) :
    a ^ d * (C a * f + C b * g).resultant (C c * f + C e * g) d d =
      a ^ d * ((a * e - b * c) ^ d * f.resultant g d d) := by
  have hfg : (C a * f + C b * g).natDegree ≤ d :=
    natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans hf)
      ((natDegree_C_mul_le _ _).trans hg)
  have h₁ : C a * (C c * f + C e * g) = C (a * e - b * c) * g + (C a * f + C b * g) * C c := by
    simp only [map_sub, map_mul]
    ring
  have h₂ : C a * f + C b * g = C a * f + g * C b := by ring
  rw [← resultant_C_mul_right, h₁, resultant_add_mul_right _ _ _ _ _ (by simp) hfg,
    resultant_C_mul_right, h₂, resultant_add_mul_left _ _ _ _ _ (by simp) hg,
    resultant_C_mul_left]
  ring

/-- **The resultant under a linear change of the pair**, for polynomials of degree at most the
formal degree. -/
private theorem resultant_C_mul_add_C_mul_of_natDegree_le {f g : R[X]} {d : ℕ}
    (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d) (a b c e : R) :
    (C a * f + C b * g).resultant (C c * f + C e * g) d d =
      (a * e - b * c) ^ d * f.resultant g d d := by
  -- Replace `a` by `a + T` in `R[T]`, where it is not a zero divisor, then set `T = 0`.
  have key := pow_mul_resultant_C_mul_add_C_mul (f := f.map C) (g := g.map C)
    (natDegree_map_le.trans hf) (natDegree_map_le.trans hg) (X + C a) (C b) (C c) (C e)
  have hC : (evalRingHom 0).comp (C : R →+* R[X]) = RingHom.id R := by ext; simp
  have hmap (u : R[X]) : (u.map C).map (evalRingHom 0) = u := by
    rw [Polynomial.map_map, hC, Polynomial.map_id]
  have hcomb (u v : R) (u' v' : R[X]) (hu : u'.eval 0 = u) (hv : v'.eval 0 = v) :
      (C u' * f.map C + C v' * g.map C).map (evalRingHom 0) = C u * f + C v * g := by
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, hmap, coe_evalRingHom, hu, hv]
  have h := congrArg (evalRingHom 0) (((monic_X_add_C a).pow d).isRegular.left key)
  rw [← resultant_map_map, hcomb a b _ _ (by simp) (by simp), hcomb c e _ _ (by simp) (by simp),
    map_mul, map_pow, ← resultant_map_map, hmap, hmap] at h
  simpa using h

/-- **The resultant under a linear change of the pair.** For polynomials `f, g` and the formal
degrees `d, d`, `Res(a f + b g, c f + e g) = (a e - b c) ^ d · Res(f, g)`. Only the coefficients of
index at most `d` enter, so no degree bound is needed. -/
theorem resultant_C_mul_add_C_mul (f g : R[X]) (d : ℕ) (a b c e : R) :
    (C a * f + C b * g).resultant (C c * f + C e * g) d d =
      (a * e - b * c) ^ d * f.resultant g d d := by
  -- Truncate `f` and `g` at degree `d` by homogenising and dehomogenising.
  set f' : R[X] := MvPolynomial.aeval ![X, 1] (f.homogenize d)
  set g' : R[X] := MvPolynomial.aeval ![X, 1] (g.homogenize d)
  have hf (i : ℕ) (hi : i ≤ d) : f.coeff i = f'.coeff i := (coeff_aeval_homogenize_X_one f hi).symm
  have hg (i : ℕ) (hi : i ≤ d) : g.coeff i = g'.coeff i := (coeff_aeval_homogenize_X_one g hi).symm
  have hcomb (u v : R) (i : ℕ) (hi : i ≤ d) :
      (C u * f + C v * g).coeff i = (C u * f' + C v * g').coeff i := by
    simp [hf i hi, hg i hi]
  rw [resultant_congr_of_coeff_eq (hcomb a b) (hcomb c e), resultant_congr_of_coeff_eq hf hg,
    resultant_C_mul_add_C_mul_of_natDegree_le (isHomogeneous_homogenize f).natDegree_aeval_X_one_le
      (isHomogeneous_homogenize g).natDegree_aeval_X_one_le]

end Polynomial

namespace MvPolynomial

variable {R : Type*} [CommRing R]

/-- **The resultant under a linear change of the pair of forms.** For binary forms `F, G`,
`Res_{d,d}(a F + b G, c F + e G) = (a e - b c) ^ d · Res_{d,d}(F, G)`. -/
theorem binaryResultant_smul_add_smul (a b c e : R) (F G : MvPolynomial (Fin 2) R) (d : ℕ) :
    (a • F + b • G).binaryResultant (c • F + e • G) d d =
      (a * e - b * c) ^ d * F.binaryResultant G d d := by
  have h (u v : R) : (MvPolynomial.aeval ![Polynomial.X, 1] (u • F + v • G) : R[X]) =
      Polynomial.C u * MvPolynomial.aeval ![Polynomial.X, 1] F +
        Polynomial.C v * MvPolynomial.aeval ![Polynomial.X, 1] G := by
    rw [map_add, map_smul, map_smul, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul]
  rw [binaryResultant_def, h, h, resultant_C_mul_add_C_mul, binaryResultant_def]

/-- **The resultant under a linear change of the pair of forms**, in matrix form: for a `2 × 2`
matrix `A` and binary forms `F₀, F₁`,
`Res_{d,d}(A₀₀ F₀ + A₀₁ F₁, A₁₀ F₀ + A₁₁ F₁) = det(A) ^ d · Res_{d,d}(F₀, F₁)`. -/
theorem binaryResultant_sum_smul (A : Matrix (Fin 2) (Fin 2) R)
    (F : Fin 2 → MvPolynomial (Fin 2) R) (d : ℕ) :
    (∑ j, A 0 j • F j).binaryResultant (∑ j, A 1 j • F j) d d =
      A.det ^ d * (F 0).binaryResultant (F 1) d d := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two, binaryResultant_smul_add_smul, Matrix.det_fin_two]

/-- The linear form `a X₀ + b X₁` attached to `ℓ = (a, b)`. -/
private noncomputable abbrev linearForm (ℓ : R × R) : MvPolynomial (Fin 2) R :=
  C ℓ.1 * X 0 + C ℓ.2 * X 1

private theorem isHomogeneous_linearForm (ℓ : R × R) : (linearForm ℓ).IsHomogeneous 1 :=
  (isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)

/-- A scalar times a product of `card s` linear forms is homogeneous of degree `card s`. -/
private theorem isHomogeneous_C_mul_prod_linearForm (c : R) (s : Multiset (R × R)) :
    (C c * (s.map linearForm).prod).IsHomogeneous (Multiset.card s) := by
  induction s using Multiset.induction_on with
  | empty => simpa using isHomogeneous_C _ c
  | cons ℓ s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm, Multiset.card_cons, add_comm]
    exact (isHomogeneous_linearForm ℓ).mul ih

/-- The substitution formula for two linear forms. -/
private theorem binaryResultant_linearSubst_linearForm (A : Matrix (Fin 2) (Fin 2) R)
    (ℓ ℓ' : R × R) :
    (linearSubst A (linearForm ℓ)).binaryResultant (linearSubst A (linearForm ℓ')) 1 1 =
      A.det ^ (1 * 1) * (linearForm ℓ).binaryResultant (linearForm ℓ') 1 1 := by
  have h (ℓ : R × R) : linearSubst A (linearForm ℓ) =
      C (ℓ.1 * A 0 0 + ℓ.2 * A 1 0) * X 0 + C (ℓ.1 * A 0 1 + ℓ.2 * A 1 1) * X 1 := by
    simp only [map_add, map_mul, algHom_C, algebraMap_eq, linearSubst_X, Fin.sum_univ_two]
    ring
  rw [h, h, binaryResultant_C_mul_X_add_C_mul_X, binaryResultant_C_mul_X_add_C_mul_X,
    Matrix.det_fin_two]
  ring

/-- The substitution formula is multiplicative in the second form. -/
private theorem binaryResultant_linearSubst_mul_right (A : Matrix (Fin 2) (Fin 2) R)
    {F G₁ G₂ : MvPolynomial (Fin 2) R} {m n₁ n₂ : ℕ} (hG₁ : G₁.IsHomogeneous n₁)
    (hG₂ : G₂.IsHomogeneous n₂)
    (h₁ : (linearSubst A F).binaryResultant (linearSubst A G₁) m n₁ =
      A.det ^ (m * n₁) * F.binaryResultant G₁ m n₁)
    (h₂ : (linearSubst A F).binaryResultant (linearSubst A G₂) m n₂ =
      A.det ^ (m * n₂) * F.binaryResultant G₂ m n₂) :
    (linearSubst A F).binaryResultant (linearSubst A (G₁ * G₂)) m (n₁ + n₂) =
      A.det ^ (m * (n₁ + n₂)) * F.binaryResultant (G₁ * G₂) m (n₁ + n₂) := by
  rw [map_mul, binaryResultant_mul_right (hG₁.linearSubst A) (hG₂.linearSubst A),
    binaryResultant_mul_right hG₁ hG₂, h₁, h₂, mul_add, pow_add]
  ring

/-- The substitution formula is multiplicative in the first form. -/
private theorem binaryResultant_linearSubst_mul_left (A : Matrix (Fin 2) (Fin 2) R)
    {F₁ F₂ G : MvPolynomial (Fin 2) R} {m₁ m₂ n : ℕ} (hF₁ : F₁.IsHomogeneous m₁)
    (hF₂ : F₂.IsHomogeneous m₂)
    (h₁ : (linearSubst A F₁).binaryResultant (linearSubst A G) m₁ n =
      A.det ^ (m₁ * n) * F₁.binaryResultant G m₁ n)
    (h₂ : (linearSubst A F₂).binaryResultant (linearSubst A G) m₂ n =
      A.det ^ (m₂ * n) * F₂.binaryResultant G m₂ n) :
    (linearSubst A (F₁ * F₂)).binaryResultant (linearSubst A G) (m₁ + m₂) n =
      A.det ^ ((m₁ + m₂) * n) * (F₁ * F₂).binaryResultant G (m₁ + m₂) n := by
  rw [map_mul, binaryResultant_mul_left (hF₁.linearSubst A) (hF₂.linearSubst A),
    binaryResultant_mul_left hF₁ hF₂, h₁, h₂, add_mul, pow_add]
  ring

/-- The substitution formula for a first form `F` and a second form that is a scalar times a
product of linear forms, given the formula for `F` against each linear form. -/
private theorem binaryResultant_linearSubst_C_mul_prod_right (A : Matrix (Fin 2) (Fin 2) R)
    {F : MvPolynomial (Fin 2) R} {m : ℕ}
    (hF : ∀ ℓ : R × R, (linearSubst A F).binaryResultant (linearSubst A (linearForm ℓ)) m 1 =
      A.det ^ (m * 1) * F.binaryResultant (linearForm ℓ) m 1)
    (c : R) (t : Multiset (R × R)) :
    (linearSubst A F).binaryResultant (linearSubst A (C c * (t.map linearForm).prod)) m
        (Multiset.card t) =
      A.det ^ (m * Multiset.card t) *
        F.binaryResultant (C c * (t.map linearForm).prod) m (Multiset.card t) := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons ℓ t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm, Multiset.card_cons, add_comm]
    exact binaryResultant_linearSubst_mul_right A (isHomogeneous_linearForm ℓ)
      (isHomogeneous_C_mul_prod_linearForm c t) (hF ℓ) ih

/-- The substitution formula for two forms that are scalars times products of linear forms. -/
private theorem binaryResultant_linearSubst_C_mul_prod (A : Matrix (Fin 2) (Fin 2) R)
    (c c' : R) (s t : Multiset (R × R)) :
    (linearSubst A (C c * (s.map linearForm).prod)).binaryResultant
        (linearSubst A (C c' * (t.map linearForm).prod)) (Multiset.card s) (Multiset.card t) =
      A.det ^ (Multiset.card s * Multiset.card t) *
        (C c * (s.map linearForm).prod).binaryResultant (C c' * (t.map linearForm).prod)
          (Multiset.card s) (Multiset.card t) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons ℓ s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm, Multiset.card_cons, add_comm]
    exact binaryResultant_linearSubst_mul_left A (isHomogeneous_linearForm ℓ)
      (isHomogeneous_C_mul_prod_linearForm c s)
      (binaryResultant_linearSubst_C_mul_prod_right A
        (binaryResultant_linearSubst_linearForm A ℓ) c' t) ih

/-- The substitution formula over an algebraically closed field, where every binary form is a
scalar times a product of linear forms. -/
private theorem binaryResultant_linearSubst_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K]
    (A : Matrix (Fin 2) (Fin 2) K) {F G : MvPolynomial (Fin 2) K} {m n : ℕ}
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) :
    (linearSubst A F).binaryResultant (linearSubst A G) m n =
      A.det ^ (m * n) * F.binaryResultant G m n := by
  obtain ⟨c, s, rfl, rfl⟩ :=
    hF.exists_eq_C_mul_multiset_prod IsAlgClosed.card_roots_eq_natDegree
  obtain ⟨c', t, rfl, rfl⟩ :=
    hG.exists_eq_C_mul_multiset_prod IsAlgClosed.card_roots_eq_natDegree
  exact binaryResultant_linearSubst_C_mul_prod A c c' s t

end MvPolynomial

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- The resultant of homogeneous substitutions is the resultant of the binary forms they
dehomogenise. -/
private theorem resultant_homogSubst_eq_binaryResultant (p q : R[X]) (m n : ℕ)
    (A : Matrix (Fin 2) (Fin 2) R) :
    (p.homogSubst m A).resultant (q.homogSubst n A) m n =
      (MvPolynomial.linearSubst A (p.homogenize m)).binaryResultant
        (MvPolynomial.linearSubst A (q.homogenize n)) m n := by
  rw [← homogenize_homogSubst, ← homogenize_homogSubst, binaryResultant_homogenize]

/-- A ring hom carries the resultant of homogeneous substitutions to the resultant of the
substitutions of the mapped polynomials by the mapped matrix. -/
private theorem map_resultant_homogSubst {S : Type*} [CommRing S] (φ : R →+* S) (p q : R[X])
    (m n : ℕ) (A : Matrix (Fin 2) (Fin 2) R) :
    φ ((p.homogSubst m A).resultant (q.homogSubst n A) m n) =
      ((p.map φ).homogSubst m (A.map φ)).resultant ((q.map φ).homogSubst n (A.map φ)) m n := by
  rw [← resultant_map_map, map_homogSubst, map_homogSubst]

/-- A ring hom carries the right side `det(A) ^ k · Res_{m,n}(p, q)` of the substitution formula
to the same expression for the mapped matrix and polynomials. -/
private theorem map_det_pow_mul_resultant {S : Type*} [CommRing S] (φ : R →+* S) (p q : R[X])
    (m n k : ℕ) (A : Matrix (Fin 2) (Fin 2) R) :
    φ (A.det ^ k * p.resultant q m n) = (A.map φ).det ^ k * (p.map φ).resultant (q.map φ) m n := by
  rw [map_mul, map_pow, RingHom.map_det, RingHom.mapMatrix_apply, resultant_map_map]

/-- The substitution formula over a ring that embeds in an algebraically closed field. -/
private theorem resultant_homogSubst_of_injective {K : Type*} [Field K] [IsAlgClosed K]
    (ι : R →+* K) (hι : Function.Injective ι) (p q : R[X]) (m n : ℕ)
    (A : Matrix (Fin 2) (Fin 2) R) :
    (p.homogSubst m A).resultant (q.homogSubst n A) m n = A.det ^ (m * n) * p.resultant q m n := by
  apply hι
  have h := MvPolynomial.binaryResultant_linearSubst_of_isAlgClosed (A.map ι)
    (isHomogeneous_homogenize (p.map ι) (n := m)) (isHomogeneous_homogenize (q.map ι) (n := n))
  rw [← resultant_homogSubst_eq_binaryResultant, binaryResultant_homogenize] at h
  rw [map_resultant_homogSubst, h, map_det_pow_mul_resultant]

/-- The substitution formula over a domain, through an algebraic closure of its fraction field. -/
private theorem resultant_homogSubst_of_isDomain [IsDomain R] (p q : R[X]) (m n : ℕ)
    (A : Matrix (Fin 2) (Fin 2) R) :
    (p.homogSubst m A).resultant (q.homogSubst n A) m n = A.det ^ (m * n) * p.resultant q m n :=
  resultant_homogSubst_of_injective
    ((algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R))).comp
      (algebraMap R (FractionRing R)))
    ((algebraMap (FractionRing R) _).injective.comp (IsFractionRing.injective R (FractionRing R)))
    p q m n A

open TauCeti in
/-- **The resultant under homogeneous substitution.** For polynomials `p, q`, formal degrees
`m, n` and a `2 × 2` matrix `A` over a commutative ring, substituting `A` in the binary forms of
degrees `m, n` attached to `p, q` (`Polynomial.homogSubst`) multiplies the resultant by
`det(A) ^ (m n)`. The matrix may be singular, and only the coefficients of index at most `m` and
`n` enter. -/
theorem resultant_homogSubst (p q : R[X]) (m n : ℕ) (A : Matrix (Fin 2) (Fin 2) R) :
    (p.homogSubst m A).resultant (q.homogSubst n A) m n = A.det ^ (m * n) * p.resultant q m n := by
  -- Specialise the universal polynomials of formal degrees `m, n` and the universal matrix.
  let v : (Fin (m + 1) ⊕ Fin (n + 1)) ⊕ Fin 2 × Fin 2 → R :=
    Sum.elim (Sum.elim (fun i ↦ p.coeff i) (fun i ↦ q.coeff i)) fun ij ↦ A ij.1 ij.2
  let φ := (MvPolynomial.aeval (R := ℤ) v).toRingHom
  let P := (universalPoly m).map (MvPolynomial.rename (R := ℤ)
    (Sum.inl ∘ Sum.inl : Fin (m + 1) → (Fin (m + 1) ⊕ Fin (n + 1)) ⊕ Fin 2 × Fin 2)).toRingHom
  let Q := (universalPoly n).map (MvPolynomial.rename (R := ℤ)
    (Sum.inl ∘ Sum.inr : Fin (n + 1) → (Fin (m + 1) ⊕ Fin (n + 1)) ⊕ Fin 2 × Fin 2)).toRingHom
  let M : Matrix (Fin 2) (Fin 2) (MvPolynomial ((Fin (m + 1) ⊕ Fin (n + 1)) ⊕ Fin 2 × Fin 2) ℤ) :=
    Matrix.of fun i j ↦ MvPolynomial.X (Sum.inr (i, j))
  have hP (i : ℕ) (hi : i ≤ m) : (P.map φ).coeff i = p.coeff i := by
    rw [coeff_map, coeff_map, coeff_universalPoly_of_le hi]
    simp [φ, v]
  have hQ (i : ℕ) (hi : i ≤ n) : (Q.map φ).coeff i = q.coeff i := by
    rw [coeff_map, coeff_map, coeff_universalPoly_of_le hi]
    simp [φ, v]
  have hM : M.map φ = A := by
    ext i j
    simp [M, φ, v]
  have h := congrArg φ (resultant_homogSubst_of_isDomain P Q m n M)
  rw [map_resultant_homogSubst, map_det_pow_mul_resultant, hM, homogSubst_congr hP,
    homogSubst_congr hQ, resultant_congr_of_coeff_eq hP hQ] at h
  exact h

end Polynomial

namespace MvPolynomial

variable {R : Type*} [CommRing R]

/-- **The resultant under a linear substitution of the variables.** For binary forms `F, G`
homogeneous of degrees `m, n` over a commutative ring and a `2 × 2` matrix `A`, substituting
`X_i ↦ ∑ⱼ A_ij X_j` multiplies the resultant by `det(A) ^ (m n)`:
`Res_{m,n}(F ∘ A, G ∘ A) = det(A) ^ (m n) · Res_{m,n}(F, G)`. The matrix may be singular. -/
theorem binaryResultant_linearSubst (A : Matrix (Fin 2) (Fin 2) R) {F G : MvPolynomial (Fin 2) R}
    {m n : ℕ} (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) :
    (linearSubst A F).binaryResultant (linearSubst A G) m n =
      A.det ^ (m * n) * F.binaryResultant G m n := by
  rw [← Polynomial.homogenize_eq_of_isHomogeneous hF rfl,
    ← Polynomial.homogenize_eq_of_isHomogeneous hG rfl, ← homogenize_homogSubst,
    ← homogenize_homogSubst, binaryResultant_homogenize, binaryResultant_homogenize,
    resultant_homogSubst]

/-- **The resultant of a conjugated pair of forms.** For binary forms `F₀, F₁` homogeneous of
degree `d` and a `2 × 2` matrix `A`, Rumely's homogeneous conjugate
`(adj(A) ∘ F ∘ A)ᵢ = ∑ⱼ adj(A)ᵢⱼ (Fⱼ ∘ A)` has resultant `det(A) ^ (d² + d) · Res_{d,d}(F₀, F₁)`.
For invertible `A` it lifts the conjugate `A⁻¹ ∘ f ∘ A` of the map `f` lifted by `F`. -/
theorem binaryResultant_sum_adjugate_smul_linearSubst (A : Matrix (Fin 2) (Fin 2) R)
    {F : Fin 2 → MvPolynomial (Fin 2) R} {d : ℕ} (hF : ∀ i, (F i).IsHomogeneous d) :
    (∑ j, A.adjugate 0 j • linearSubst A (F j)).binaryResultant
        (∑ j, A.adjugate 1 j • linearSubst A (F j)) d d =
      A.det ^ (d * d + d) * (F 0).binaryResultant (F 1) d d := by
  rw [binaryResultant_sum_smul, Matrix.det_adjugate, binaryResultant_linearSubst A (hF 0) (hF 1),
    Fintype.card_fin, pow_add]
  ring

end MvPolynomial
