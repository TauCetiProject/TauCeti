/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Homogenize.Substitution
public import TauCeti.RingTheory.Polynomial.Resultant.BinaryForm

import Mathlib.Algebra.MvPolynomial.Counit
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.RingTheory.MvPolynomial.Symmetric.Homogeneous
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# The resultant of binary forms under composition and linear changes of variables

Let `F, G` be binary forms of degrees `m, n` over a commutative ring, and let `g = (g₀, g₁)` be a
pair of binary forms of the same degree `h`. The composites `F ∘ g = F(g₀, g₁)` and `G ∘ g` are
forms of degrees `h m` and `h n`, and their resultant (`MvPolynomial.binaryResultant`) is
`Res_{hm,hn}(F ∘ g, G ∘ g) = Res_{m,n}(F, G) ^ h · Res_{h,h}(g₀, g₁) ^ (m n)`.
All the degrees may be zero.

A `2 × 2` matrix `A` acts on a pair `(F₀, F₁)` of binary forms in two ways: by recombining the
forms, `(A₀₀ F₀ + A₀₁ F₁, A₁₀ F₀ + A₁₁ F₁)`, and by substituting `X_i ↦ ∑ⱼ A_ij X_j` in both
(`MvPolynomial.linearSubst`). These are the cases of composition in which the outer pair,
respectively the inner pair, consists of linear forms. The matrix may be singular.

* Recombining two forms of degree `d` multiplies the resultant by `det(A) ^ d`.
* Substituting in forms of degrees `m` and `n` multiplies the resultant by `det(A) ^ (m n)`.
* Combining the two, Rumely's homogeneous conjugate `adj(A) ∘ F ∘ A` of a pair of forms of
  degree `d` has resultant `det(A) ^ (d² + d) · Res_{d,d}(F₀, F₁)`. For invertible `A` this is a
  lift of the conjugate `A⁻¹ ∘ f ∘ A` of the rational map `f` lifted by `F`, so the formula
  controls how the resultant of a rational map of `ℙ¹`, and with it good reduction, changes under
  conjugation.

The recombination formula is a computation with Mathlib's row operations on resultants
(`Polynomial.resultant_add_mul_right`, `Polynomial.resultant_C_mul_right`) after replacing the
entry `A₀₀` by the non-zero-divisor `A₀₀ + T` of `R[T]`. For the composition formula, we lift
the forms to the domain `MvPolynomial R ℤ`, the polynomial ring over `ℤ` with one variable for
each element of `R`. The counit sends `X r` to `r`. We then pass to an algebraically closed field,
where each of `F` and `G` is a scalar times a product of linear forms. Both sides are
multiplicative in each form, and for linear forms the claim is the recombination formula for
`(g₀, g₁)`.

## Main results

* `Polynomial.resultant_C_mul_add_C_mul`: Mathlib's resultant with formal degrees `d, d` of
  `(a f + b g, c f + e g)` is `(a e - b c) ^ d` times that of `(f, g)`.
* `Polynomial.resultant_homogSubst`: homogeneous substitution (`Polynomial.homogSubst`) multiplies
  Mathlib's resultant with formal degrees `m, n` by `det(A) ^ (m n)`.
* `MvPolynomial.binaryResultant_sum_smul`: `Res_{d,d}(∑ⱼ A₀ⱼ Fⱼ, ∑ⱼ A₁ⱼ Fⱼ) = det(A) ^ d ·
  Res_{d,d}(F₀, F₁)`.
* `MvPolynomial.binaryResultant_aeval`: for forms `F, G` of degrees `m, n` and a pair `g` of forms
  of degree `h`,
  `Res_{hm,hn}(F ∘ g, G ∘ g) = Res_{m,n}(F, G) ^ h · Res_{h,h}(g₀, g₁) ^ (m n)`.
* `Polynomial.resultant_comp`: for polynomials `f, g, q` of degrees at most `m, n, h`, Mathlib's
  resultant with formal degrees `m h, n h` of `(f ∘ q, g ∘ q)` is
  `Res_{m,n}(f, g) ^ h · q_h ^ (h m n)`, where `q_h` is the coefficient of `X ^ h` in `q`.
* `MvPolynomial.binaryResultant_linearSubst`: for forms `F, G` of degrees `m, n`,
  `Res_{m,n}(F ∘ A, G ∘ A) = det(A) ^ (m n) · Res_{m,n}(F, G)`.
* `MvPolynomial.binaryResultant_sum_adjugate_smul_linearSubst`: the resultant of the homogeneous
  conjugate `adj(A) ∘ F ∘ A` of a pair of forms of degree `d` is
  `det(A) ^ (d² + d) · Res_{d,d}(F₀, F₁)`.

## References

* J.-P. Jouanolou, *Le formalisme du résultant*, Adv. Math. 90 (1991), 117–263, §5.12: the
  composition formula for `n` forms in `n` variables, all of positive degree, with a different
  proof.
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
  have hs : ∀ F ∈ s.map linearForm, F.IsHomogeneous 1 :=
    Multiset.forall_mem_map_iff.mpr fun ℓ _ ↦ isHomogeneous_linearForm ℓ
  simpa only [Multiset.card_map, mul_one] using
    (IsHomogeneous.multiset_prod _ hs).C_mul c

/-- The composition formula for two linear forms, which is the recombination formula. -/
private theorem binaryResultant_aeval_linearForm (g : Fin 2 → MvPolynomial (Fin 2) R) (h : ℕ)
    (ℓ ℓ' : R × R) :
    (aeval g (linearForm ℓ)).binaryResultant (aeval g (linearForm ℓ')) (h * 1) (h * 1) =
      (linearForm ℓ).binaryResultant (linearForm ℓ') 1 1 ^ h *
        (g 0).binaryResultant (g 1) h h ^ (1 * 1) := by
  have hℓ (ℓ : R × R) : aeval g (linearForm ℓ) = ℓ.1 • g 0 + ℓ.2 • g 1 := by
    simp [algebraMap_eq, smul_eq_C_mul]
  simp only [hℓ, mul_one, pow_one]
  rw [binaryResultant_smul_add_smul, binaryResultant_C_mul_X_add_C_mul_X]

/-- The composition formula is multiplicative in the second form. -/
private theorem binaryResultant_aeval_mul_right {g : Fin 2 → MvPolynomial (Fin 2) R} {h : ℕ}
    (hg : ∀ i, (g i).IsHomogeneous h) {F G₁ G₂ : MvPolynomial (Fin 2) R} {m n₁ n₂ : ℕ}
    (hG₁ : G₁.IsHomogeneous n₁) (hG₂ : G₂.IsHomogeneous n₂)
    (h₁ : (aeval g F).binaryResultant (aeval g G₁) (h * m) (h * n₁) =
      F.binaryResultant G₁ m n₁ ^ h * (g 0).binaryResultant (g 1) h h ^ (m * n₁))
    (h₂ : (aeval g F).binaryResultant (aeval g G₂) (h * m) (h * n₂) =
      F.binaryResultant G₂ m n₂ ^ h * (g 0).binaryResultant (g 1) h h ^ (m * n₂)) :
    (aeval g F).binaryResultant (aeval g (G₁ * G₂)) (h * m) (h * (n₁ + n₂)) =
      F.binaryResultant (G₁ * G₂) m (n₁ + n₂) ^ h *
        (g 0).binaryResultant (g 1) h h ^ (m * (n₁ + n₂)) := by
  rw [map_mul, mul_add h]
  rw [binaryResultant_mul_right (hG₁.aeval g hg) (hG₂.aeval g hg),
    binaryResultant_mul_right hG₁ hG₂]
  rw [h₁, h₂]
  ring

/-- The composition formula is multiplicative in the first form. -/
private theorem binaryResultant_aeval_mul_left {g : Fin 2 → MvPolynomial (Fin 2) R} {h : ℕ}
    (hg : ∀ i, (g i).IsHomogeneous h) {F₁ F₂ G : MvPolynomial (Fin 2) R} {m₁ m₂ n : ℕ}
    (hF₁ : F₁.IsHomogeneous m₁) (hF₂ : F₂.IsHomogeneous m₂)
    (h₁ : (aeval g F₁).binaryResultant (aeval g G) (h * m₁) (h * n) =
      F₁.binaryResultant G m₁ n ^ h * (g 0).binaryResultant (g 1) h h ^ (m₁ * n))
    (h₂ : (aeval g F₂).binaryResultant (aeval g G) (h * m₂) (h * n) =
      F₂.binaryResultant G m₂ n ^ h * (g 0).binaryResultant (g 1) h h ^ (m₂ * n)) :
    (aeval g (F₁ * F₂)).binaryResultant (aeval g G) (h * (m₁ + m₂)) (h * n) =
      (F₁ * F₂).binaryResultant G (m₁ + m₂) n ^ h *
        (g 0).binaryResultant (g 1) h h ^ ((m₁ + m₂) * n) := by
  rw [map_mul, mul_add h]
  rw [binaryResultant_mul_left (hF₁.aeval g hg) (hF₂.aeval g hg),
    binaryResultant_mul_left hF₁ hF₂]
  rw [h₁, h₂]
  ring

/-- The composition formula for a first form `F` and a second form that is a scalar times a
product of linear forms, given the formula for `F` against each linear form. -/
private theorem binaryResultant_aeval_C_mul_prod_right {g : Fin 2 → MvPolynomial (Fin 2) R} {h : ℕ}
    (hg : ∀ i, (g i).IsHomogeneous h) {F : MvPolynomial (Fin 2) R} {m : ℕ}
    (hF : ∀ ℓ : R × R, (aeval g F).binaryResultant (aeval g (linearForm ℓ)) (h * m) (h * 1) =
      F.binaryResultant (linearForm ℓ) m 1 ^ h * (g 0).binaryResultant (g 1) h h ^ (m * 1))
    (c : R) (t : Multiset (R × R)) :
    (aeval g F).binaryResultant (aeval g (C c * (t.map linearForm).prod)) (h * m)
        (h * Multiset.card t) =
      F.binaryResultant (C c * (t.map linearForm).prod) m (Multiset.card t) ^ h *
        (g 0).binaryResultant (g 1) h h ^ (m * Multiset.card t) := by
  induction t using Multiset.induction_on with
  | empty => simp [algebraMap_eq, ← pow_mul, mul_comm h m]
  | cons ℓ t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm]
    rw [Multiset.card_cons, add_comm]
    exact binaryResultant_aeval_mul_right hg (isHomogeneous_linearForm ℓ)
      (isHomogeneous_C_mul_prod_linearForm c t) (hF ℓ) ih

/-- The composition formula for two forms that are scalars times products of linear forms. -/
private theorem binaryResultant_aeval_C_mul_prod {g : Fin 2 → MvPolynomial (Fin 2) R} {h : ℕ}
    (hg : ∀ i, (g i).IsHomogeneous h) (c c' : R) (s t : Multiset (R × R)) :
    (aeval g (C c * (s.map linearForm).prod)).binaryResultant
        (aeval g (C c' * (t.map linearForm).prod)) (h * Multiset.card s) (h * Multiset.card t) =
      (C c * (s.map linearForm).prod).binaryResultant (C c' * (t.map linearForm).prod)
          (Multiset.card s) (Multiset.card t) ^ h *
        (g 0).binaryResultant (g 1) h h ^ (Multiset.card s * Multiset.card t) := by
  induction s using Multiset.induction_on with
  | empty => simp [algebraMap_eq, ← pow_mul, mul_comm h]
  | cons ℓ s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm]
    rw [Multiset.card_cons, add_comm]
    exact binaryResultant_aeval_mul_left hg (isHomogeneous_linearForm ℓ)
      (isHomogeneous_C_mul_prod_linearForm c s)
      (binaryResultant_aeval_C_mul_prod_right hg (binaryResultant_aeval_linearForm g h ℓ) c' t) ih

/-- The composition formula over a domain. Over an algebraic closure of the fraction field, every
binary form is a scalar times a product of linear forms. -/
private theorem binaryResultant_aeval_of_isDomain [IsDomain R]
    {g : Fin 2 → MvPolynomial (Fin 2) R} {h : ℕ} (hg : ∀ i, (g i).IsHomogeneous h)
    {F G : MvPolynomial (Fin 2) R} {m n : ℕ} (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) :
    (aeval g F).binaryResultant (aeval g G) (h * m) (h * n) =
      F.binaryResultant G m n ^ h * (g 0).binaryResultant (g 1) h h ^ (m * n) := by
  let ι : R →+* AlgebraicClosure (FractionRing R) :=
    (algebraMap (FractionRing R) _).comp (algebraMap R (FractionRing R))
  have hι : Function.Injective ι :=
    (algebraMap (FractionRing R) _).injective.comp (IsFractionRing.injective R (FractionRing R))
  apply hι
  obtain ⟨c, s, rfl, hs⟩ :=
    (hF.map ι).exists_eq_C_mul_multiset_prod IsAlgClosed.card_roots_eq_natDegree
  obtain ⟨c', t, rfl, ht⟩ :=
    (hG.map ι).exists_eq_C_mul_multiset_prod IsAlgClosed.card_roots_eq_natDegree
  simp only [map_mul, map_pow, ← binaryResultant_map, map_aeval_eq_aeval_map_map]
  rw [hs, ht]
  exact binaryResultant_aeval_C_mul_prod (fun i ↦ (hg i).map ι) c c' s t

/-- **The resultant of a composite.** For binary forms `F, G` homogeneous of degrees `m, n` over a
commutative ring and a pair `g = (g₀, g₁)` of binary forms homogeneous of the same degree `h`,
`Res_{hm,hn}(F ∘ g, G ∘ g) = Res_{m,n}(F, G) ^ h · Res_{h,h}(g₀, g₁) ^ (m n)`. The degrees `m`, `n`
and `h` may be zero. -/
theorem binaryResultant_aeval {g : Fin 2 → MvPolynomial (Fin 2) R} {h : ℕ}
    (hg : ∀ i, (g i).IsHomogeneous h) {F G : MvPolynomial (Fin 2) R} {m n : ℕ}
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) :
    (aeval g F).binaryResultant (aeval g G) (h * m) (h * n) =
      F.binaryResultant G m n ^ h * (g 0).binaryResultant (g 1) h h ^ (m * n) := by
  -- Lift the forms to the domain `MvPolynomial R ℤ` along the counit `X r ↦ r`.
  obtain ⟨F', hF', rfl⟩ := hF.exists_map_eq (counit_surjective R)
  obtain ⟨G', hG', rfl⟩ := hG.exists_map_eq (counit_surjective R)
  choose g' hg' hgg' using fun i ↦ (hg i).exists_map_eq (counit_surjective R)
  obtain rfl : (fun i ↦ (g' i).map (counit R)) = g := funext hgg'
  simpa only [map_mul, map_pow, ← binaryResultant_map, map_aeval_eq_aeval_map_map] using
    congrArg (counit R) (binaryResultant_aeval_of_isDomain hg' hF' hG')

/-- **The resultant under a linear substitution of the variables.** For binary forms `F, G`
homogeneous of degrees `m, n` over a commutative ring and a `2 × 2` matrix `A`, substituting
`X_i ↦ ∑ⱼ A_ij X_j` multiplies the resultant by `det(A) ^ (m n)`:
`Res_{m,n}(F ∘ A, G ∘ A) = det(A) ^ (m n) · Res_{m,n}(F, G)`. The matrix may be singular. -/
theorem binaryResultant_linearSubst (A : Matrix (Fin 2) (Fin 2) R) {F G : MvPolynomial (Fin 2) R}
    {m n : ℕ} (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) :
    (linearSubst A F).binaryResultant (linearSubst A G) m n =
      A.det ^ (m * n) * F.binaryResultant G m n := by
  have h := binaryResultant_aeval A.toMvPolynomial_isHomogeneous hF hG
  rw [A.binaryResultant_toMvPolynomial, aeval_toMvPolynomial_eq_linearSubst] at h
  simpa only [one_mul, pow_one] using h.trans (mul_comm _ _)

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

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- **The resultant under homogeneous substitution.** For polynomials `p, q`, formal degrees
`m, n` and a `2 × 2` matrix `A` over a commutative ring, substituting `A` in the binary forms of
degrees `m, n` attached to `p, q` (`Polynomial.homogSubst`) multiplies the resultant by
`det(A) ^ (m n)`. The matrix may be singular, and only the coefficients of index at most `m` and
`n` enter. -/
theorem resultant_homogSubst (p q : R[X]) (m n : ℕ) (A : Matrix (Fin 2) (Fin 2) R) :
    (p.homogSubst m A).resultant (q.homogSubst n A) m n = A.det ^ (m * n) * p.resultant q m n := by
  rw [← binaryResultant_homogenize, homogenize_homogSubst, homogenize_homogSubst,
    MvPolynomial.binaryResultant_linearSubst A (isHomogeneous_homogenize p)
      (isHomogeneous_homogenize q), binaryResultant_homogenize]

/-- **The resultant of polynomials composed with a polynomial.** For polynomials `f, g, q` of
degrees at most `m, n, h` over a commutative ring,
`Res_{mh,nh}(f ∘ q, g ∘ q) = Res_{m,n}(f, g) ^ h · q_h ^ (h m n)`, where `q_h` is the coefficient of
`X ^ h` in `q`. The formal degrees `m`, `n` and `h` may be zero. -/
theorem resultant_comp {f g q : R[X]} {m n h : ℕ} (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n)
    (hq : q.natDegree ≤ h) :
    (f.comp q).resultant (g.comp q) (m * h) (n * h) =
      f.resultant g m n ^ h * q.coeff h ^ (h * (m * n)) := by
  -- Compose the homogenisations of `f` and `g` with the pair `(q.homogenize h, X₁ ^ h)`.
  have hpair (i : Fin 2) :
      (![q.homogenize h, MvPolynomial.X 1 ^ h] i : MvPolynomial (Fin 2) R).IsHomogeneous h := by
    fin_cases i
    · exact isHomogeneous_homogenize q
    · exact MvPolynomial.isHomogeneous_X_pow 1 h
  have hres : (q.homogenize h).binaryResultant (MvPolynomial.X 1 ^ h) h h = q.coeff h ^ h := by
    rw [← homogenize_one, binaryResultant_homogenize, resultant_one_right]
  calc (f.comp q).resultant (g.comp q) (m * h) (n * h)
      = (MvPolynomial.aeval ![q.homogenize h, MvPolynomial.X 1 ^ h]
            (f.homogenize m)).binaryResultant
          (MvPolynomial.aeval ![q.homogenize h, MvPolynomial.X 1 ^ h] (g.homogenize n))
          (h * m) (h * n) := by
        rw [← binaryResultant_homogenize, homogenize_comp f q hf hq, homogenize_comp g q hg hq]
        rw [mul_comm m, mul_comm n]
    _ = (f.homogenize m).binaryResultant (g.homogenize n) m n ^ h *
          (q.homogenize h).binaryResultant (MvPolynomial.X 1 ^ h) h h ^ (m * n) := by
        simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using
          MvPolynomial.binaryResultant_aeval hpair (isHomogeneous_homogenize f)
            (isHomogeneous_homogenize g)
    _ = f.resultant g m n ^ h * q.coeff h ^ (h * (m * n)) := by
        rw [binaryResultant_homogenize, hres, ← pow_mul]

end Polynomial
