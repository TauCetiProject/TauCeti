/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Presentation
public import TauCeti.RepresentationTheory.KLR.CentralScalars
public import TauCeti.Algebra.Polynomial.Center
public import TauCeti.Algebra.Polynomial.Eval.Pi

import Mathlib.Tactic.NoncommRing

/-!
# Invariant polynomial scalars in the quiver Hecke algebra

A family `f` of polynomials indexed by colour sequences defines the element
`∑ᵢ fᵢ(y) e(i)` of the finite-colour quiver Hecke algebra. These elements form the image of an
algebra map `QuiverHeckeAlgebra.polynomialFamilyMap` from the product of polynomial rings over
all sequences: sequence idempotents are orthogonal, sum to one and commute with dots.

Moving a polynomial in dots through a crossing gives its variable transposition and, on
equal-colour sequences, minus its Demazure divided difference. For families this reads
`ψᵣ F(f) = F(sᵣ f) ψᵣ - F(∂ᵣ f)`, where `sᵣ` acts on both the variables and the sequence labels
and `∂ᵣ f` is supported on sequences whose colours at `r` and `r + 1` agree. Consequently the
families invariant under simultaneous permutation of variables and colours,
`TauCeti.KLR.invariantPolynomialFamilies`, are mapped into the centre. This makes the quiver
Hecke algebra an algebra over them, and in particular over the symmetric polynomials in the dots.
Each fixed-content summand of the invariant families is the ring usually denoted `Z(ν)`.
The construction `centralColorPolynomial` evaluates colour-dependent products in the dots
while retaining an extra polynomial indeterminate; every coefficient is central.
Its specialization `colorCharacteristicPolynomial` is the product of `T - yᵣ` over strands
of a given colour. Its square supplies the divisor in Kang–Kashiwara Lemma 5.5, used in
the same-colour induction–restriction relation (Theorem 5.2).

Everything here uses only the defining relations. It holds over every commutative coefficient
ring and for all parameters. Neither the polynomial representation nor the basis theorem is
used; those are what identify the invariant families with the whole centre.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2, for the crossing–polynomial
  commutation rule and the central symmetric polynomials.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.3, for the centre of the quiver Hecke algebra.
* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, Remark 4.20(i) and Lemma 5.5.
* The commutation formula follows its nilHecke analogue
  `TauCeti.NilHeckeAlgebra.d_mul_polynomialMap`.
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

open _root_.MvPolynomial BraidGroup

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n : ℕ}

/-- Move one dot through a crossing, on a fixed colour sequence. -/
private theorem psi_mul_y_mul_e (r : Fin (n - 1)) (t : Fin n) (i : Fin n → I) :
    psi (P := P) r * y t * e i =
      y (Equiv.swap (strand r) (strandSucc r) t) * psi r * e i -
        if i (strand r) = i (strandSucc r) then
          orderedProdEval y (demazure k (strand_ne_strandSucc r) (X t)) * e i
        else 0 := by
  by_cases h₀ : t = strand r
  · subst t
    rw [Equiv.swap_apply_left, demazure_X_left, orderedProdEval_one, one_mul]
    have hrel := y_mul_psi (P := P) r i
    simp only [mk_eq_strand, mk_eq_strandSucc] at hrel
    rw [hrel]
    split_ifs <;> simp [add_mul]
  · by_cases h₁ : t = strandSucc r
    · subst t
      rw [Equiv.swap_apply_right, demazure_X_right, map_neg, orderedProdEval_one]
      have hrel := psi_mul_y (P := P) r i
      simp only [mk_eq_strand, mk_eq_strandSucc] at hrel
      rw [hrel]
      split_ifs <;> simp [add_mul]
    · have h₀' : (t : ℕ) ≠ r := fun h => h₀ (Fin.ext (h.trans (val_strand r).symm))
      have h₁' : (t : ℕ) ≠ r + 1 := fun h => h₁ (Fin.ext (h.trans (val_strandSucc r).symm))
      rw [Equiv.swap_apply_of_ne_of_ne h₀ h₁, demazure_X_of_ne _ h₀ h₁, map_zero, zero_mul,
        ite_self, sub_zero, (commute_psi_y r t h₀' h₁').eq]

/-- Move a polynomial in dots through a crossing, on a fixed colour sequence. The polynomial
is transposed, and on equal-colour sequences its Demazure divided difference is subtracted.
This matches the sign convention `ψᵣ ↦ -∂ᵣ` of the polynomial representation. -/
theorem psi_mul_orderedProdEval_y_mul_e (r : Fin (n - 1)) (p : MvPolynomial (Fin n) k)
    (i : Fin n → I) :
    psi (P := P) r * orderedProdEval y p * e i =
      orderedProdEval y (rename (Equiv.swap (strand r) (strandSucc r)) p) * psi r * e i -
        if i (strand r) = i (strandSucc r) then
          orderedProdEval y (demazure k (strand_ne_strandSucc r) p) * e i
        else 0 := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [orderedProdEval_C, rename_C, demazure_C, map_zero, zero_mul, ite_self, sub_zero,
      Algebra.commutes]
  | add p q hp hq =>
    simp only [map_add, mul_add, add_mul, hp, hq]
    split_ifs <;> abel
  | mul_X p t hp =>
    have hey := (commute_y_e (P := P) t i).eq
    have hmove := psi_mul_y_mul_e (P := P) r t i
    simp only [map_mul, rename_X, demazure_mul, map_add, orderedProdEval_y_mul,
      orderedProdEval_X]
    -- Move the new dot to the far right, apply the induction hypothesis, then move the dot
    -- back through the crossing.
    have hshift : psi (P := P) r * (orderedProdEval y p * y t) * e i =
        (psi r * orderedProdEval y p * e i) * y t := by
      simp only [mul_assoc, hey]
    by_cases hi : i (strand r) = i (strandSucc r)
    · simp only [hi, ↓reduceIte] at hp hmove ⊢
      rw [hshift, hp]
      calc (orderedProdEval y (rename (Equiv.swap (strand r) (strandSucc r)) p) * psi r * e i -
            orderedProdEval y (demazure k (strand_ne_strandSucc r) p) * e i) * y t
          = orderedProdEval y (rename (Equiv.swap (strand r) (strandSucc r)) p) *
              (psi r * y t * e i) -
            orderedProdEval y (demazure k (strand_ne_strandSucc r) p) * y t * e i := by
            simp only [sub_mul, mul_assoc, hey]
        _ = _ := by
            rw [hmove]
            noncomm_ring
    · simp only [hi, ↓reduceIte, sub_zero] at hp hmove ⊢
      rw [hshift, hp]
      calc orderedProdEval y (rename (Equiv.swap (strand r) (strandSucc r)) p) * psi r * e i *
            y t
          = orderedProdEval y (rename (Equiv.swap (strand r) (strandSucc r)) p) *
              (psi r * y t * e i) := by
            simp only [mul_assoc, hey]
        _ = _ := by
            rw [hmove]
            noncomm_ring

/-- A polynomial in the dots that is symmetric in two adjacent strands commutes with the
crossing of those strands. -/
theorem commute_psi_orderedProdEval_of_rename_swap_eq (r : Fin (n - 1))
    {p : MvPolynomial (Fin n) k} (hp : rename (Equiv.swap (strand r) (strandSucc r)) p = p) :
    Commute (psi (P := P) r) (orderedProdEval y p) := by
  refine eq_of_forall_mul_e_eq fun i => ?_
  rw [psi_mul_orderedProdEval_y_mul_e, hp, (demazure_eq_zero_iff _).mpr hp, map_zero, zero_mul,
    ite_self, sub_zero, mul_assoc]

/-- A sum of elements cut by sequence idempotents, multiplied by one of the idempotents. -/
private theorem sum_mul_e_mul_e (a : (Fin n → I) → QuiverHeckeAlgebra P n) (i : Fin n → I) :
    (∑ j, a j * e j) * e i = a i * e i := by
  rw [Finset.sum_mul, Finset.sum_eq_single i (fun j _ hj => by
    rw [mul_assoc, e_mul_e, ite_eq_right hj, mul_zero]) (by simp), mul_assoc, e_mul_e,
    ite_eq_left rfl]

variable (P n) in
/-- Evaluation of a family of polynomials indexed by colour sequences at the dots, each
member cut by its sequence idempotent: `f ↦ ∑ᵢ fᵢ(y) e(i)`. -/
def polynomialFamilyMap :
    ((Fin n → I) → MvPolynomial (Fin n) k) →ₐ[k] QuiverHeckeAlgebra P n where
  toFun f := ∑ i, orderedProdEval y (f i) * e i
  map_one' := by simp [sum_e]
  map_mul' f g := by
    -- Commute each idempotent of the right factor past its polynomial, then cut the left factor.
    simp only [Finset.mul_sum, Pi.mul_apply, orderedProdEval_y_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hg : Commute (e (P := P) i) (orderedProdEval y (g i)) := by
      simpa only [id_eq] using commute_e_orderedProdEval i id (g i)
    rw [← hg.eq, ← mul_assoc, sum_mul_e_mul_e, mul_assoc, mul_assoc _ (e i), hg.eq]
  map_zero' := by simp
  map_add' f g := by simp [add_mul, Finset.sum_add_distrib]
  commutes' c := by
    simp only [MvPolynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      Pi.algebraMap_apply, orderedProdEval_C, ← Finset.mul_sum, sum_e, mul_one]

/-- The defining sum of `polynomialFamilyMap`. -/
theorem polynomialFamilyMap_apply (f : (Fin n → I) → MvPolynomial (Fin n) k) :
    polynomialFamilyMap P n f = ∑ i, orderedProdEval y (f i) * e i := (rfl)

/-- Cutting by a sequence idempotent on the right picks out the member of that sequence. -/
@[simp]
theorem polynomialFamilyMap_mul_e (f : (Fin n → I) → MvPolynomial (Fin n) k) (i : Fin n → I) :
    polynomialFamilyMap P n f * e i = orderedProdEval y (f i) * e i := by
  rw [polynomialFamilyMap_apply, sum_mul_e_mul_e]

/-- After applying an algebra homomorphism, polynomial evaluation of a dot family on a sequence
idempotent is evaluation at that sequence's member. -/
theorem aeval_polynomialFamilyMap_mul_e {B : Type*} [Ring B] [Algebra k B]
    (f : QuiverHeckeAlgebra P n →ₐ[k] B) (g : (Fin n → I) → MvPolynomial (Fin n) k)
    (i : Fin n → I) (p : Polynomial k) :
    Polynomial.aeval (f (polynomialFamilyMap P n g)) p * f (e i) =
      Polynomial.aeval (f (orderedProdEval y (g i))) p * f (e i) := by
  let evalDots := aevalOfCommute (R := k) (y (P := P) (n := n)) commute_y
  calc
    _ = f (polynomialFamilyMap P n (Polynomial.aeval g p) * e i) := by
      simp only [Polynomial.aeval_algHom_apply, map_mul]
    _ = f (evalDots (Polynomial.aeval (g i) p) * e i) := by
      rw [polynomialFamilyMap_mul_e, ← aevalOfCommute_y]
      exact congrArg (fun q ↦ f (evalDots q * e i))
        (Polynomial.aeval_algHom_apply (Pi.evalAlgHom k _ i) g p).symm
    _ = _ := by
      rw [← Polynomial.aeval_algHom_apply evalDots, map_mul, ← Polynomial.aeval_algHom_apply f]
      simp only [evalDots, aevalOfCommute_y]

/-- Polynomial families commute with sequence idempotents. -/
theorem commute_polynomialFamilyMap_e (f : (Fin n → I) → MvPolynomial (Fin n) k)
    (i : Fin n → I) : Commute (polynomialFamilyMap P n f) (e i) := by
  have hcomm (j : Fin n → I) : Commute (e (P := P) i) (orderedProdEval y (f j)) := by
    simpa only [id_eq] using commute_e_orderedProdEval i id (f j)
  refine (polynomialFamilyMap_mul_e f i).trans ?_
  rw [polynomialFamilyMap_apply, Finset.mul_sum, Finset.sum_eq_single i (fun j _ hj => by
    rw [← mul_assoc, (hcomm j).eq, mul_assoc, e_mul_e,
      ite_eq_right (Ne.symm hj), mul_zero]) (by simp),
    ← mul_assoc, (hcomm i).eq, mul_assoc, e_mul_e, ite_eq_left rfl]

/-- Cutting by a sequence idempotent on the left picks out the member of that sequence. -/
@[simp]
theorem e_mul_polynomialFamilyMap (f : (Fin n → I) → MvPolynomial (Fin n) k) (i : Fin n → I) :
    e i * polynomialFamilyMap P n f = orderedProdEval y (f i) * e i := by
  rw [← (commute_polynomialFamilyMap_e f i).eq, polynomialFamilyMap_mul_e]

/-- A family supported on one sequence evaluates to that member cut by its idempotent. -/
@[simp]
theorem polynomialFamilyMap_single (i : Fin n → I) (p : MvPolynomial (Fin n) k) :
    polynomialFamilyMap P n (Pi.single i p) = orderedProdEval y p * e i := by
  rw [polynomialFamilyMap_apply, Finset.sum_eq_single i (fun j _ hj => by
    rw [Pi.single_eq_of_ne hj, map_zero, zero_mul]) (by simp), Pi.single_eq_same]

/-- The constant family evaluates to the polynomial in the dots. -/
@[simp]
theorem polynomialFamilyMap_const (p : MvPolynomial (Fin n) k) :
    polynomialFamilyMap P n (fun _ => p) = orderedProdEval y p := by
  rw [polynomialFamilyMap_apply, ← Finset.mul_sum, sum_e, mul_one]

/-- Polynomial families commute with dots. -/
theorem commute_polynomialFamilyMap_y (f : (Fin n → I) → MvPolynomial (Fin n) k) (t : Fin n) :
    Commute (polynomialFamilyMap P n f) (y t) :=
  Commute.sum_left _ _ _ fun i _ =>
    ((commute_orderedProdEval (fun s => commute_y t s) (f i)).symm).mul_left
      (commute_y_e t i).symm

/-- Move a polynomial family through a crossing. The family is transformed by the crossing's
transposition, acting on both the variables and the sequence labels. The correction is minus
the Demazure divided difference of the members whose colours at the two crossed strands
agree. -/
theorem psi_mul_polynomialFamilyMap (r : Fin (n - 1))
    (f : (Fin n → I) → MvPolynomial (Fin n) k) :
    psi r * polynomialFamilyMap P n f =
      polynomialFamilyMap P n (fun i => rename (Equiv.swap (strand r) (strandSucc r))
          (f (i ∘ Equiv.swap (strand r) (strandSucc r)))) * psi r -
        polynomialFamilyMap P n (fun i => if i (strand r) = i (strandSucc r) then
          demazure k (strand_ne_strandSucc r) (f i) else 0) := by
  have hσ : Function.Involutive fun i : Fin n → I => i ∘ Equiv.swap (strand r) (strandSucc r) :=
    fun i => by ext; simp
  simp only [polynomialFamilyMap_apply, Finset.mul_sum, ← mul_assoc,
    psi_mul_orderedProdEval_y_mul_e, Finset.sum_sub_distrib, Finset.sum_mul]
  congr 1
  · refine Fintype.sum_bijective _ hσ.bijective _ _ fun i => ?_
    have hi : (i ∘ Equiv.swap (strand r) (strandSucc r)) ∘ Equiv.swap (strand r) (strandSucc r) =
        i := hσ i
    have hpsi : psi (P := P) r * e i =
        e (i ∘ Equiv.swap (strand r) (strandSucc r)) * psi r := by
      simpa only [mk_eq_strand, mk_eq_strandSucc] using psi_mul_e (P := P) r i
    rw [mul_assoc, hpsi, ← mul_assoc, hi]
  · refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp

/-- Move a polynomial family from the left of a crossing to its right. The correction is the
divided difference of the transformed family on sequences with equal colours at the crossing. -/
theorem polynomialFamilyMap_mul_psi (r : Fin (n - 1))
    (f : (Fin n → I) → MvPolynomial (Fin n) k) :
    let s := Equiv.swap (strand r) (strandSucc r)
    let g : (Fin n → I) → MvPolynomial (Fin n) k := fun i => rename s (f (i ∘ s))
    polynomialFamilyMap P n f * psi r =
      psi r * polynomialFamilyMap P n g +
        polynomialFamilyMap P n (fun i => if i (strand r) = i (strandSucc r) then
          demazure k (strand_ne_strandSucc r) (g i) else 0) := by
  dsimp only
  let s := Equiv.swap (strand r) (strandSucc r)
  let g : (Fin n → I) → MvPolynomial (Fin n) k := fun i => rename s (f (i ∘ s))
  have hss : (s : Fin n → Fin n) ∘ s = id := by
    funext i
    simp [s]
  have hswap (i : Fin n → I) : rename s (g (i ∘ s)) = f i := by
    simp only [g, rename_rename, Function.comp_assoc, hss, Function.comp_id, rename_id_apply]
  have hg := psi_mul_polynomialFamilyMap (P := P) r g
  simp only [s, hswap] at hg
  exact (eq_sub_iff_add_eq.mp hg).symm

/-- A crossing commutes with a polynomial family fixed by its simultaneous swap of dot
variables and sequence labels. -/
theorem commute_psi_polynomialFamilyMap_of_rename_swap_eq (r : Fin (n - 1))
    {f : (Fin n → I) → MvPolynomial (Fin n) k}
    (hf : ∀ i, rename (Equiv.swap (strand r) (strandSucc r))
      (f (i ∘ Equiv.swap (strand r) (strandSucc r))) = f i) :
    Commute (psi (P := P) r) (polynomialFamilyMap P n f) := by
  have hdem (i : Fin n → I) : (if i (strand r) = i (strandSucc r) then
      demazure k (strand_ne_strandSucc r) (f i) else 0) = 0 := by
    split_ifs with hi
    · refine (demazure_eq_zero_iff _).mpr ?_
      have hfix : i ∘ Equiv.swap (strand r) (strandSucc r) = i :=
        funext (Equiv.apply_swap_eq_self hi)
      simpa only [hfix] using hf i
    · rfl
  refine (psi_mul_polynomialFamilyMap r f).trans ?_
  simp only [hf, hdem]
  rw [← Pi.zero_def, map_zero, sub_zero]

/-- An invariant polynomial family commutes with every crossing. -/
theorem commute_polynomialFamilyMap_psi {f : (Fin n → I) → MvPolynomial (Fin n) k}
    (hf : f ∈ invariantPolynomialFamilies I (Fin n) k) (r : Fin (n - 1)) :
    Commute (polynomialFamilyMap P n f) (psi r) := by
  rw [mem_invariantPolynomialFamilies_iff_adjacent] at hf
  refine (commute_psi_polynomialFamilyMap_of_rename_swap_eq r fun i => ?_).symm
  rw [← transposition_eq_swap, hf, rename_rename, ← Equiv.Perm.coe_mul, transposition_eq_swap,
    Equiv.swap_mul_self, Equiv.Perm.coe_one, rename_id_apply]

/-- Invariant polynomial families are central in the quiver Hecke algebra. -/
theorem polynomialFamilyMap_mem_center {f : (Fin n → I) → MvPolynomial (Fin n) k}
    (hf : f ∈ invariantPolynomialFamilies I (Fin n) k) :
    polynomialFamilyMap P n f ∈ Subalgebra.center k (QuiverHeckeAlgebra P n) := by
  refine Subalgebra.mem_center_iff.mpr fun a => ?_
  have ha : a ∈ Algebra.adjoin k (Set.range (e (P := P) (n := n)) ∪ Set.range y ∪
      Set.range psi) := by
    rw [adjoin_range_e_union_range_y_union_range_psi]
    trivial
  refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute
    (a := polynomialFamilyMap P n f) ha ?_).symm.eq
  rintro b ((⟨i, rfl⟩ | ⟨t, rfl⟩) | ⟨r, rfl⟩)
  · exact commute_polynomialFamilyMap_e f i
  · exact commute_polynomialFamilyMap_y f t
  · exact commute_polynomialFamilyMap_psi hf r

variable (P) in
/-- Evaluate the dot variables in a colour product, leaving its extra indeterminate free.
This assembles the products on individual sequences into a single polynomial over `Rₙ`. -/
def centralColorPolynomial (n : ℕ) (F : I → MvPolynomial (Fin 2) k) :
    Polynomial (QuiverHeckeAlgebra P n) :=
  Polynomial.map (polynomialFamilyMap P n).toRingHom
    ((Polynomial.piEquiv (fun _ : Fin n → I => MvPolynomial (Fin n) k)).symm
      (colorPolynomialProduct F))

/-- Each coefficient is obtained by evaluating the corresponding invariant family. -/
@[simp]
theorem coeff_centralColorPolynomial (F : I → MvPolynomial (Fin 2) k) (m : ℕ) :
    (centralColorPolynomial P n F).coeff m =
      polynomialFamilyMap P n (fun i => (colorPolynomialProduct F i).coeff m) := by
  rw [centralColorPolynomial, Polynomial.coeff_map]
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  apply congrArg (polynomialFamilyMap P n)
  funext i
  exact Polynomial.coeff_piEquiv_symm _ _ m i

/-- Colour products have central coefficients. -/
theorem coeff_centralColorPolynomial_mem_center (F : I → MvPolynomial (Fin 2) k) (m : ℕ) :
    (centralColorPolynomial P n F).coeff m ∈ Subalgebra.center k (QuiverHeckeAlgebra P n) := by
  rw [coeff_centralColorPolynomial]
  exact polynomialFamilyMap_mem_center
    (coeff_colorPolynomialProduct_mem_invariantPolynomialFamilies F m)

/-- Projecting a colour polynomial to a sequence evaluates its whole strandwise product. -/
@[simp]
theorem centralColorPolynomial_mul_C_e (F : I → MvPolynomial (Fin 2) k) (i : Fin n → I) :
    centralColorPolynomial P n F * Polynomial.C (e i) =
      (colorPolynomialProduct F i).map
        (aevalOfCommute (y (P := P)) commute_y).toRingHom * Polynomial.C (e i) := by
  ext m
  simp only [Polynomial.coeff_mul_C, coeff_centralColorPolynomial,
    polynomialFamilyMap_mul_e, Polynomial.coeff_map, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, orderedProdEval_eq_aevalOfCommute y commute_y]

/-- A colour polynomial is central as a polynomial, not just coefficientwise. -/
theorem centralColorPolynomial_mem_center (F : I → MvPolynomial (Fin 2) k) :
    centralColorPolynomial P n F ∈ Subalgebra.center k (Polynomial (QuiverHeckeAlgebra P n)) :=
  (Polynomial.mem_center_iff _).mpr (coeff_centralColorPolynomial_mem_center F)

variable (P) in
/-- The product `∏_(r : iᵣ = c) (T - yᵣ)` on each sequence. -/
def colorCharacteristicPolynomial (n : ℕ) (c : I) : Polynomial (QuiverHeckeAlgebra P n) :=
  centralColorPolynomial P n (fun j => if j = c then X 0 - X 1 else 1)

/-- The sequence projection of the whole colour characteristic polynomial. -/
@[simp]
theorem colorCharacteristicPolynomial_mul_C_e (c : I) (i : Fin n → I) :
    colorCharacteristicPolynomial P n c * Polynomial.C (e i) =
      (∏ r : Fin n, if i r = c then
        (Polynomial.X : Polynomial (MvPolynomial (Fin n) k)) - Polynomial.C (X r)
        else 1).map (aevalOfCommute (y (P := P)) commute_y).toRingHom *
          Polynomial.C (e i) := by
  simp only [colorCharacteristicPolynomial, centralColorPolynomial_mul_C_e,
    colorPolynomialProduct_def, apply_ite, eval₂_sub, eval₂_X, eval₂_one,
    Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The defining sequence formula for the coefficients of the colour characteristic product. -/
@[simp]
theorem coeff_colorCharacteristicPolynomial_mul_e (c : I) (m : ℕ) (i : Fin n → I) :
    (colorCharacteristicPolynomial P n c).coeff m * e i =
      orderedProdEval y ((∏ r : Fin n, if i r = c then
        (Polynomial.X : Polynomial (MvPolynomial (Fin n) k)) - Polynomial.C (X r)
        else 1).coeff m) * e i := by
  simpa only [Polynomial.coeff_mul_C, Polynomial.coeff_map,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aevalOfCommute_y] using
    congrArg (fun p => p.coeff m) (colorCharacteristicPolynomial_mul_C_e (P := P) c i)

/-- The colour characteristic polynomial belongs to the polynomial algebra's centre. -/
theorem colorCharacteristicPolynomial_mem_center (c : I) :
    colorCharacteristicPolynomial P n c ∈
      Subalgebra.center k (Polynomial (QuiverHeckeAlgebra P n)) :=
  centralColorPolynomial_mem_center _

/-- The colour characteristic polynomial has central coefficients. -/
theorem coeff_colorCharacteristicPolynomial_mem_center (c : I) (m : ℕ) :
    (colorCharacteristicPolynomial P n c).coeff m ∈
      Subalgebra.center k (QuiverHeckeAlgebra P n) :=
  (Polynomial.mem_center_iff _).mp (colorCharacteristicPolynomial_mem_center (P := P) c) m

/-- Symmetric polynomials in the dots are central in the quiver Hecke algebra. -/
theorem orderedProdEval_y_mem_center {p : MvPolynomial (Fin n) k} (hp : p.IsSymmetric) :
    orderedProdEval y p ∈ Subalgebra.center k (QuiverHeckeAlgebra P n) := by
  have hc : ((constantSymmetricFamily (I := I) ⟨p, hp⟩ : invariantPolynomialFamilies I (Fin n) k) :
      (Fin n → I) → MvPolynomial (Fin n) k) = fun _ => p :=
    funext fun i => constantSymmetricFamily_apply _ i
  simpa [hc] using polynomialFamilyMap_mem_center (P := P)
    (constantSymmetricFamily (I := I) ⟨p, hp⟩).property

variable (P n)

/-- The central scalar structure of the quiver Hecke algebra over the invariant polynomial
families. -/
instance algebraInvariantPolynomialFamilies :
    Algebra (invariantPolynomialFamilies I (Fin n) k) (QuiverHeckeAlgebra P n) :=
  ((polynomialFamilyMap P n).comp
    (invariantPolynomialFamilies I (Fin n) k).val).toRingHom.toAlgebra'
    fun f a => (Subalgebra.mem_center_iff.mp (polynomialFamilyMap_mem_center f.property) a).symm

/-- Invariant families act through `polynomialFamilyMap`. -/
@[simp]
theorem algebraMap_invariantPolynomialFamilies_apply
    (f : invariantPolynomialFamilies I (Fin n) k) :
    algebraMap (invariantPolynomialFamilies I (Fin n) k) (QuiverHeckeAlgebra P n) f =
      polynomialFamilyMap P n f := (rfl)

/-- The invariant-family scalars extend the coefficient-ring scalars. -/
instance : IsScalarTower k (invariantPolynomialFamilies I (Fin n) k) (QuiverHeckeAlgebra P n) :=
  IsScalarTower.of_algebraMap_eq fun c => by
    rw [algebraMap_invariantPolynomialFamilies_apply, Subalgebra.coe_algebraMap,
      AlgHom.commutes]

/-- The central scalar structure of the quiver Hecke algebra over the symmetric polynomials,
acting through the dots. -/
instance algebraSymmetricSubalgebra :
    Algebra (symmetricSubalgebra (Fin n) k) (QuiverHeckeAlgebra P n) :=
  Algebra.compHom (QuiverHeckeAlgebra P n)
    (algebraMap (symmetricSubalgebra (Fin n) k) (invariantPolynomialFamilies I (Fin n) k))

/-- A symmetric polynomial acts as its evaluation at the dots. -/
@[simp]
theorem algebraMap_symmetricSubalgebra_apply (p : symmetricSubalgebra (Fin n) k) :
    algebraMap (symmetricSubalgebra (Fin n) k) (QuiverHeckeAlgebra P n) p =
      orderedProdEval (y (P := P)) (p : MvPolynomial (Fin n) k) := by
  have hc : ((constantSymmetricFamily (I := I) p : invariantPolynomialFamilies I (Fin n) k) :
      (Fin n → I) → MvPolynomial (Fin n) k) = fun _ => (p : MvPolynomial (Fin n) k) :=
    funext (constantSymmetricFamily_apply p)
  rw [Algebra.compHom_algebraMap_apply, algebraMap_invariantPolynomialFamilies_apply,
    algebraMap_symmetricSubalgebra_invariantPolynomialFamilies, hc, polynomialFamilyMap_const]

/-- The symmetric-polynomial scalars factor through the invariant families. -/
instance : IsScalarTower (symmetricSubalgebra (Fin n) k)
    (invariantPolynomialFamilies I (Fin n) k) (QuiverHeckeAlgebra P n) :=
  IsScalarTower.of_algebraMap_eq fun _ => (rfl)

/-- The symmetric-polynomial scalars extend the coefficient-ring scalars. -/
instance : IsScalarTower k (symmetricSubalgebra (Fin n) k) (QuiverHeckeAlgebra P n) :=
  IsScalarTower.of_algebraMap_eq fun c => by
    rw [algebraMap_symmetricSubalgebra_apply, Subalgebra.coe_algebraMap, MvPolynomial.algebraMap_eq,
      orderedProdEval_C, Algebra.algebraMap_eq_smul_one]

end TauCeti.KLR.QuiverHeckeAlgebra
