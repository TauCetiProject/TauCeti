/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.BraidPolynomial
public import TauCeti.RingTheory.MvPolynomial.OrderedEval
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic

import TauCeti.Algebra.Algebra.Subalgebra.Lattice

/-!
# The finite-colour quiver Hecke algebra

For a finite colour set, `TauCeti.KLR.QuiverHeckeAlgebra P n` is the quiver Hecke algebra on
all length-`n` colour sequences, with Rouquier parameters `P`. Its generators are the sequence
idempotents, dots and crossings. All relations are imposed in a free associative algebra;
in particular the braid defect is a polynomial, without division or homogeneity assumptions.

This is the algebra usually denoted `Rₙ`, before selecting a fixed-content block. Finiteness
of the colour set makes its sum of sequence idempotents a finite unital relation. The
universal property `QuiverHeckeAlgebra.lift` constructs representations from generator families
satisfying
`QuiverHeckeAlgebra.Relations`, and `QuiverHeckeAlgebra.hom_ext` gives uniqueness. The sign
convention is
`ψᵣ yᵣ₊₁ e(i) = (yᵣ ψᵣ + δ)e(i)`, so equal-colour crossings act by minus the polynomial
Demazure operator. In particular, on two strands of equal colour `ψ² = 0`, `ψ yᵣ ψ = -ψ` and
`ψ yᵣ₊₁ ψ = ψ`, as for the nilHecke algebra.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §§3.2.2–3.2.3.
* J. Brundan, *On the definition of Kac–Moody 2-category*, §1.
* The quotient and universal-property construction follows
  `TauCeti.Algebra.NilHecke.Basic`.
-/

public section

noncomputable section

open MvPolynomial

namespace TauCeti.KLR

namespace Parameters

variable {I k : Type*} [CommRing k] {A : SymmetrizableDatum I} (P : Parameters A k)
  {B : Type*} [Ring B] [Algebra k B]

/-- If `a_ij = -1`, then `Q_ij(u, v) = t_ij u + Q_ij(0, v)`, in any algebra: the variable `u`
occurs only in the leading term. -/
theorem orderedProdEval_Q_eq_smul_add_of_cartan_eq_neg_one {i j : I} (hij : A.cartan i j = -1)
    (u v : B) :
    orderedProdEval ![u, v] (P.Q i j) =
      (P.t i j (A.ne_of_cartan_eq_neg_one hij) : k) • u + orderedProdEval ![0, v] (P.Q i j) := by
  have h := A.ne_of_cartan_eq_neg_one hij
  have hdeg := edgeDegree_eq_one_of_cartan_eq_neg_one A hij
  have hp (p : Fin (edgeDegree A i j)) : (p : ℕ) = 0 := Nat.lt_one_iff.mp (hdeg ▸ p.isLt)
  rw [Q_of_cartan_ne_zero P h (by omega)]
  simp [hdeg, hp, C_mul_X_pow_eq_monomial, C_mul_X_eq_monomial]
  abel

/-- If `a_ij = -1`, then `Q_ji(u, v) = Q_ji(u, 0) + t_ij v`, in any algebra: the variable `v`
occurs only in the leading term. -/
theorem orderedProdEval_Q_eq_add_smul_of_cartan_eq_neg_one {i j : I} (hij : A.cartan i j = -1)
    (u v : B) :
    orderedProdEval ![u, v] (P.Q j i) =
      orderedProdEval ![u, 0] (P.Q j i) + (P.t i j (A.ne_of_cartan_eq_neg_one hij) : k) • v := by
  have h := A.ne_of_cartan_eq_neg_one hij
  have hdeg := edgeDegree_eq_one_of_cartan_eq_neg_one A hij
  have hq (q : Fin (edgeDegree A i j)) : (q : ℕ) = 0 := Nat.lt_one_iff.mp (hdeg ▸ q.isLt)
  rw [Q_of_cartan_ne_zero P (Ne.symm h)
    (fun h0 => by simp [(A.isGeneralizedCartan.zero_comm i j).mpr h0] at hij)]
  simp [hdeg, hq, C_mul_X_pow_eq_monomial, C_mul_X_eq_monomial]

/-- Exchanging both the colours of `Q` and its two arguments leaves its evaluation unchanged, in
any algebra, provided the two arguments commute. -/
theorem orderedProdEval_Q_swap {u v : B} (h : Commute u v) (i j : I) :
    orderedProdEval ![u, v] (P.Q j i) = orderedProdEval ![v, u] (P.Q i j) := by
  rw [← P.rename_swap_Q i j, orderedProdEval_rename_of_pairwise_commute
    (fun r s _ => by
      fin_cases r <;> fin_cases s <;> first | exact Commute.refl _ | exact h | exact h.symm)]
  exact congrArg (fun x => orderedProdEval x _) (funext fun s => by fin_cases s <;> rfl)

end Parameters

namespace QuiverHeckeAlgebra

/-- The sequence idempotents, dots and crossings of the quiver Hecke presentation. -/
inductive Generator (I : Type*) (n : ℕ)
  | idempotent : (Fin n → I) → Generator I n
  | dot : Fin n → Generator I n
  | crossing : Fin (n - 1) → Generator I n

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (n : ℕ)

/-- The defining relations, including the unital sum and the polynomial braid defect. -/
inductive Rel : FreeAlgebra k (Generator I n) → FreeAlgebra k (Generator I n) → Prop
  | idempotents (i j : Fin n → I) :
      Rel ((FreeAlgebra.ι k (Generator.idempotent i)) * (FreeAlgebra.ι k (Generator.idempotent j)))
        (if i = j then (FreeAlgebra.ι k (Generator.idempotent i)) else 0)
  | sum_idempotents :
      Rel (∑ i : Fin n → I, (FreeAlgebra.ι k (Generator.idempotent i)))
        (1)
  | dot_idempotent (r : Fin n) (i : Fin n → I) :
      Rel ((FreeAlgebra.ι k (Generator.dot r)) * (FreeAlgebra.ι k (Generator.idempotent i)))
        ((FreeAlgebra.ι k (Generator.idempotent i)) * (FreeAlgebra.ι k (Generator.dot r)))
  | crossing_idempotent (r : Fin (n - 1)) (i : Fin n → I) :
      Rel ((FreeAlgebra.ι k (Generator.crossing r)) * (FreeAlgebra.ι k (Generator.idempotent i)))
        ((FreeAlgebra.ι k (Generator.idempotent (i ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by
          omega⟩))) * (FreeAlgebra.ι k (Generator.crossing r)))
  | dots (r s : Fin n) :
      Rel ((FreeAlgebra.ι k (Generator.dot r)) * (FreeAlgebra.ι k (Generator.dot s)))
        ((FreeAlgebra.ι k (Generator.dot s)) * (FreeAlgebra.ι k (Generator.dot r)))
  | distant_dot (r : Fin (n - 1)) (s : Fin n)
      (h₀ : (s : ℕ) ≠ r) (h₁ : (s : ℕ) ≠ r + 1) :
      Rel ((FreeAlgebra.ι k (Generator.crossing r)) * (FreeAlgebra.ι k (Generator.dot s)))
        ((FreeAlgebra.ι k (Generator.dot s)) * (FreeAlgebra.ι k (Generator.crossing r)))
  | distant_crossing {r s : Fin (n - 1)} (h : (r : ℕ) + 2 ≤ s) :
      Rel ((FreeAlgebra.ι k (Generator.crossing r)) * (FreeAlgebra.ι k (Generator.crossing s)))
        ((FreeAlgebra.ι k (Generator.crossing s)) * (FreeAlgebra.ι k (Generator.crossing r)))
  | psi_mul_y (r : Fin (n - 1)) (i : Fin n → I) :
      Rel ((FreeAlgebra.ι k (Generator.crossing r))
        * (FreeAlgebra.ι k (Generator.dot ⟨r + 1, by omega⟩))
        * (FreeAlgebra.ι k (Generator.idempotent i)))
        (((FreeAlgebra.ι k (Generator.dot ⟨r, by omega⟩))
          * (FreeAlgebra.ι k (Generator.crossing r)) +
          if i ⟨r, by omega⟩ = i ⟨r + 1, by omega⟩ then 1 else 0)
            * (FreeAlgebra.ι k (Generator.idempotent i)))
  | y_mul_psi (r : Fin (n - 1)) (i : Fin n → I) :
      Rel ((FreeAlgebra.ι k (Generator.dot ⟨r + 1, by omega⟩))
        * (FreeAlgebra.ι k (Generator.crossing r)) * (FreeAlgebra.ι k (Generator.idempotent i)))
        (((FreeAlgebra.ι k (Generator.crossing r))
          * (FreeAlgebra.ι k (Generator.dot ⟨r, by omega⟩)) +
          if i ⟨r, by omega⟩ = i ⟨r + 1, by omega⟩ then 1 else 0)
            * (FreeAlgebra.ι k (Generator.idempotent i)))
  | quadratic (r : Fin (n - 1)) (i : Fin n → I) :
      Rel ((FreeAlgebra.ι k (Generator.crossing r))
        * (FreeAlgebra.ι k (Generator.crossing r)) * (FreeAlgebra.ι k (Generator.idempotent i)))
        (orderedProdEval ![(FreeAlgebra.ι k (Generator.dot ⟨r, by omega⟩)),
          (FreeAlgebra.ι k (Generator.dot ⟨r + 1, by omega⟩))]
          (P.Q (i ⟨r, by omega⟩) (i ⟨r + 1, by omega⟩))
            * (FreeAlgebra.ι k (Generator.idempotent i)))
  | braid {r s : Fin (n - 1)} (h : (r : ℕ) + 1 = s) (i : Fin n → I) :
      Rel (((FreeAlgebra.ι k (Generator.crossing s))
        * (FreeAlgebra.ι k (Generator.crossing r)) * (FreeAlgebra.ι k (Generator.crossing s)) -
          (FreeAlgebra.ι k (Generator.crossing r)) * (FreeAlgebra.ι k (Generator.crossing s))
            * (FreeAlgebra.ι k (Generator.crossing r)))
            * (FreeAlgebra.ι k (Generator.idempotent i)))
        (if i ⟨r, by omega⟩ = i ⟨s + 1, by omega⟩ then
          orderedProdEval ![(FreeAlgebra.ι k (Generator.dot ⟨r, by omega⟩)),
            (FreeAlgebra.ι k (Generator.dot ⟨s + 1, by omega⟩)),
            (FreeAlgebra.ι k (Generator.dot ⟨s, by omega⟩))]
            (P.braidPolynomial (i ⟨r, by omega⟩) (i ⟨s, by omega⟩))
              * (FreeAlgebra.ι k (Generator.idempotent i))
        else 0)

end QuiverHeckeAlgebra

/-- The quiver Hecke algebra on all length-`n` sequences in a finite colour set. -/
def QuiverHeckeAlgebra {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
    {A : SymmetrizableDatum I} (P : Parameters A k) (n : ℕ) : Type _ :=
  RingQuot (QuiverHeckeAlgebra.Rel P n)

namespace QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n : ℕ}

instance : Ring (QuiverHeckeAlgebra P n) := inferInstanceAs (Ring (RingQuot (Rel P n)))

instance : Algebra k (QuiverHeckeAlgebra P n) :=
  inferInstanceAs (Algebra k (RingQuot (Rel P n)))

/-- The quotient map from the free algebra on the quiver Hecke generators. -/
def mkAlgHom : FreeAlgebra k (Generator I n) →ₐ[k] QuiverHeckeAlgebra P n :=
  RingQuot.mkAlgHom k (Rel P n)

/-- The idempotent for a colour sequence. -/
def e (i : Fin n → I) : QuiverHeckeAlgebra P n := mkAlgHom (FreeAlgebra.ι k (.idempotent i))

/-- The dot on strand `r`. -/
def y (r : Fin n) : QuiverHeckeAlgebra P n := mkAlgHom (FreeAlgebra.ι k (.dot r))

/-- The crossing of strands `r` and `r + 1`. -/
def psi (r : Fin (n - 1)) : QuiverHeckeAlgebra P n := mkAlgHom (FreeAlgebra.ι k (.crossing r))

@[simp]
theorem mkAlgHom_idempotent (i : Fin n → I) :
    mkAlgHom (FreeAlgebra.ι k (.idempotent i)) = e (P := P) i := (rfl)

@[simp]
theorem mkAlgHom_dot (r : Fin n) :
    mkAlgHom (FreeAlgebra.ι k (.dot r)) = y (P := P) r := (rfl)

@[simp]
theorem mkAlgHom_crossing (r : Fin (n - 1)) :
    mkAlgHom (FreeAlgebra.ι k (.crossing r)) = psi (P := P) r := (rfl)

/-- Every quiver Hecke element is represented by a free associative polynomial. -/
theorem mkAlgHom_surjective : Function.Surjective (mkAlgHom (P := P) (n := n)) :=
  RingQuot.mkAlgHom_surjective k _

/-- A defining relation holds in the quotient algebra. -/
theorem mkAlgHom_rel {a b : FreeAlgebra k (Generator I n)} (h : Rel P n a b) :
    mkAlgHom (P := P) a = mkAlgHom b := RingQuot.mkAlgHom_rel k h

/-- Sequence idempotents are pairwise orthogonal. -/
@[simp]
theorem e_mul_e (i j : Fin n → I) :
    e (P := P) i * e (P := P) j =
      if i = j then e (P := P) i else 0 := by
  simpa [apply_ite]
    using mkAlgHom_rel (Rel.idempotents (P := P) i j)

variable (P n) in
/-- Sequence idempotents are idempotent. -/
theorem isIdempotentElem_e (i : Fin n → I) : IsIdempotentElem (e (P := P) i) := by
  simp [IsIdempotentElem]

/-- Sequence idempotents commute with each other. -/
theorem commute_e (i j : Fin n → I) : Commute (e (P := P) i) (e j) := by
  rw [commute_iff_eq, e_mul_e, e_mul_e]
  by_cases h : i = j
  · rw [h]
  · simp [h, Ne.symm h]

/-- The sequence idempotents sum to the unit. -/
theorem sum_e : ∑ i : Fin n → I, e (P := P) i = 1 := by
  simpa using mkAlgHom_rel (Rel.sum_idempotents (P := P))

/-- Two elements agreeing after right multiplication by every sequence idempotent are equal. -/
theorem eq_of_forall_mul_e_eq {a b : QuiverHeckeAlgebra P n} (h : ∀ i, a * e i = b * e i) :
    a = b := by
  rw [← mul_one a, ← mul_one b, ← sum_e, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => h i

/-- Sequence projections determine a polynomial over the quiver Hecke algebra. -/
theorem eq_of_forall_mul_C_e_eq {p q : Polynomial (QuiverHeckeAlgebra P n)}
    (h : ∀ i, p * Polynomial.C (e i) = q * Polynomial.C (e i)) : p = q := by
  ext m
  apply eq_of_forall_mul_e_eq
  intro i
  simpa only [Polynomial.coeff_mul_C] using congrArg (fun p => p.coeff m) (h i)

/-- Dots commute with sequence idempotents. -/
theorem commute_y_e (r : Fin n) (i : Fin n → I) :
    Commute (y (P := P) r) (e i) := by
  simpa [commute_iff_eq]
    using mkAlgHom_rel (Rel.dot_idempotent (P := P) r i)

/-- A dot power on `e(i)` splits off one dot on `e(i)`, since `e(i)` is an idempotent commuting
with the dots. -/
theorem y_pow_succ_mul_e (r : Fin n) (m : ℕ) (i : Fin n → I) :
    y (P := P) r ^ (m + 1) * e i = y r ^ m * e i * (y r * e i) := by
  rw [(commute_y_e r i).symm.mul_mul_mul_comm, ← pow_succ]
  simp

/-- Sequence idempotents commute with polynomials in a dot. -/
theorem commute_e_aeval_y (i : Fin n → I) (r : Fin n) (p : Polynomial k) :
    Commute (e (P := P) i) (Polynomial.aeval (y r) p) :=
  Algebra.commute_of_mem_adjoin_singleton_of_commute (Polynomial.aeval_mem_adjoin_singleton k _)
    (commute_y_e r i).symm

/-- Sequence idempotents commute with polynomials in the dots taken in any order: for
`σ : Fin m → Fin n`, `e(i)` commutes with `p(y_{σ 1}, …, y_{σ m})`. -/
theorem commute_e_orderedProdEval {m : ℕ} (i : Fin n → I) (σ : Fin m → Fin n)
    (p : MvPolynomial (Fin m) k) :
    Commute (e (P := P) i) (orderedProdEval (fun r ↦ y (σ r)) p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial d a =>
    rw [orderedProdEval_monomial]
    refine (Commute.list_prod_right _ _ fun z hz ↦ ?_).smul_right a
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hz
    exact (commute_y_e _ i).symm.pow_right _
  | add p q hp hq =>
    rw [map_add]
    exact hp.add_right hq

/-- Sequence idempotents commute with polynomials in the dots. -/
theorem commute_e_orderedProdEval_y (i : Fin n → I) (p : MvPolynomial (Fin n) k) :
    Commute (e (P := P) i) (orderedProdEval y p) :=
  commute_e_orderedProdEval i id p

/-- A crossing exchanges the two adjacent colours of a sequence idempotent. -/
theorem psi_mul_e (r : Fin (n - 1)) (i : Fin n → I) :
    psi (P := P) r * e (P := P) i =
      e (P := P) (i ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩) * psi (P := P) r := by
  simpa using mkAlgHom_rel (Rel.crossing_idempotent (P := P) r i)

/-- Multiplication by a dot preserves the left support of an element fixed by a sequence
idempotent. -/
theorem e_mul_y_mul_of_e_mul_eq {j : Fin n → I} {b : QuiverHeckeAlgebra P n} (hb : e j * b = b)
    (r : Fin n) : e j * (y r * b) = y r * b := by
  rw [← mul_assoc, ← (commute_y_e r j).eq, mul_assoc, hb]

/-- Multiplication by a crossing swaps the left support of an element fixed by a sequence
idempotent. -/
theorem e_mul_psi_mul_of_e_mul_eq {j : Fin n → I} {b : QuiverHeckeAlgebra P n} (hb : e j * b = b)
    (r : Fin (n - 1)) :
    e (j ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩) * (psi r * b) = psi r * b := by
  have h₂ : psi r * b = e (j ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩) * psi r * b := by
    conv_lhs => rw [← hb]
    rw [← mul_assoc, psi_mul_e]
  rw [h₂, ← mul_assoc, ← mul_assoc, (isIdempotentElem_e P n _).eq]

/-- A coloured dot has left support equal to its sequence idempotent. -/
theorem e_mul_y_mul_e (r : Fin n) (j : Fin n → I) :
    e (P := P) j * (y r * e j) = y r * e j :=
  e_mul_y_mul_of_e_mul_eq (isIdempotentElem_e P n j).eq r

/-- A coloured crossing has left support given by the swapped sequence idempotent. -/
theorem e_mul_psi_mul_e (r : Fin (n - 1)) (j : Fin n → I) :
    e (P := P) (j ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩) * (psi r * e j) =
      psi r * e j :=
  e_mul_psi_mul_of_e_mul_eq (isIdempotentElem_e P n j).eq r

/-- Dot generators commute. -/
theorem commute_y (r s : Fin n) :
    Commute (y (P := P) r) (y s) := by
  simpa [commute_iff_eq]
    using mkAlgHom_rel (Rel.dots (P := P) r s)

/-- Evaluation at the commuting dots has the ordered dot evaluation as its normal form. -/
@[simp]
theorem aevalOfCommute_y (p : MvPolynomial (Fin n) k) :
    aevalOfCommute (y (P := P)) commute_y p = orderedProdEval y p :=
  (orderedProdEval_eq_aevalOfCommute y commute_y p).symm

/-- Evaluation of polynomials at the dots is multiplicative, since the dots commute. -/
theorem orderedProdEval_y_mul (p q : MvPolynomial (Fin n) k) :
    orderedProdEval (y (P := P)) (p * q) = orderedProdEval y p * orderedProdEval y q :=
  orderedProdEval_mul_of_pairwise_commute (fun a b _ => commute_y a b) p q

/-- Evaluating a renamed polynomial at the dots evaluates it at the renamed dots. -/
theorem orderedProdEval_y_rename {m : ℕ} (σ : Fin m → Fin n) (p : MvPolynomial (Fin m) k) :
    orderedProdEval (y (P := P)) (rename σ p) = orderedProdEval (y ∘ σ) p :=
  orderedProdEval_rename_of_pairwise_commute (fun _ _ _ => commute_y _ _) σ p

/-- A dot multiplies a dot monomial by the corresponding variable. -/
theorem y_mul_orderedProdEval_monomial (s : Fin n) (a : Fin n →₀ ℕ) :
    y (P := P) s * orderedProdEval y (monomial a (1 : k)) =
      orderedProdEval y (monomial (Finsupp.single s 1 + a) (1 : k)) := by
  rw [← orderedProdEval_X (R := k) (y (P := P)) s, ← orderedProdEval_y_mul, X,
    monomial_mul_monomial, one_mul]

/-- A crossing commutes with dots on the other strands. -/
theorem commute_psi_y (r : Fin (n - 1)) (s : Fin n)
      (h₀ : (s : ℕ) ≠ r) (h₁ : (s : ℕ) ≠ r + 1) :
    Commute (psi (P := P) r) (y s) := by
  simpa [commute_iff_eq]
    using mkAlgHom_rel (Rel.distant_dot (P := P) r s h₀ h₁)

/-- Crossings on disjoint pairs of strands commute. -/
theorem commute_psi {r s : Fin (n - 1)}
    (h : (r : ℕ) + 2 ≤ s ∨ (s : ℕ) + 2 ≤ r) :
    Commute (psi (P := P) r) (psi s) := by
  rcases h with h | h
  · simpa [commute_iff_eq] using mkAlgHom_rel (Rel.distant_crossing (P := P) h)
  · apply Commute.symm
    simpa [commute_iff_eq] using mkAlgHom_rel (Rel.distant_crossing (P := P) h)

/-- Moving a right dot through a crossing contributes the equal-colour idempotent. -/
theorem psi_mul_y (r : Fin (n - 1)) (i : Fin n → I) :
    psi (P := P) r * y (P := P) ⟨r + 1, by omega⟩ * e (P := P) i =
      (y (P := P) ⟨r, by omega⟩ * psi (P := P) r +
          if i ⟨r, by omega⟩ = i ⟨r + 1, by omega⟩ then 1 else 0) * e (P := P) i := by
  simpa using mkAlgHom_rel (Rel.psi_mul_y (P := P) r i)

/-- The second dot–crossing relation has the same equal-colour correction. -/
theorem y_mul_psi (r : Fin (n - 1)) (i : Fin n → I) :
    y (P := P) ⟨r + 1, by omega⟩ * psi (P := P) r * e (P := P) i =
      (psi (P := P) r * y (P := P) ⟨r, by omega⟩ +
          if i ⟨r, by omega⟩ = i ⟨r + 1, by omega⟩ then 1 else 0) * e (P := P) i := by
  simpa using mkAlgHom_rel (Rel.y_mul_psi (P := P) r i)

variable (P) in
/-- The sum of the sequence idempotents whose colours at strands `r` and `r + 1` agree. -/
def sameColorIdempotent (r : Fin (n - 1)) : QuiverHeckeAlgebra P n :=
  ∑ i : Fin n → I, if i ⟨r, by omega⟩ = i ⟨r + 1, by omega⟩ then e i else 0

/-- Unfolds the equal-colour idempotent to its defining sum. -/
theorem sameColorIdempotent_def (r : Fin (n - 1)) :
    sameColorIdempotent P r =
      ∑ i : Fin n → I, if i ⟨r, by omega⟩ = i ⟨r + 1, by omega⟩ then e i else 0 := (rfl)

/-- The equal-colour projector selects exactly the sequences with matching adjacent colours. -/
@[simp]
theorem sameColorIdempotent_mul_e (r : Fin (n - 1)) (i : Fin n → I) :
    sameColorIdempotent P r * e i =
      if i ⟨r, by omega⟩ = i ⟨r + 1, by omega⟩ then e i else 0 := by
  rw [sameColorIdempotent_def, Finset.sum_mul]
  rw [Finset.sum_eq_single i]
  · split_ifs <;> simp
  · intro j _ hji
    simp [ite_mul, hji]
  · simp

/-- A sequence idempotent on the left is selected by the same adjacent-colour condition. -/
@[simp]
theorem e_mul_sameColorIdempotent (i : Fin n → I) (r : Fin (n - 1)) :
    e i * sameColorIdempotent P r =
      if i ⟨r, by omega⟩ = i ⟨r + 1, by omega⟩ then e i else 0 := by
  rw [sameColorIdempotent_def, Finset.mul_sum]
  rw [Finset.sum_eq_single i]
  · split_ifs <;> simp
  · intro j _ hji
    simp [mul_ite, Ne.symm hji]
  · simp

/-- The equal-colour projector is idempotent. -/
@[simp]
theorem sameColorIdempotent_mul_self (r : Fin (n - 1)) :
    sameColorIdempotent P r * sameColorIdempotent P r = sameColorIdempotent P r := by
  apply eq_of_forall_mul_e_eq
  intro i
  by_cases h : i ⟨r, by omega⟩ = i ⟨r + 1, by omega⟩ <;> simp [mul_assoc, h]

/-- Moving the right dot of a crossing to the left contributes the equal-colour idempotent. -/
theorem y_succ_mul_psi (r : Fin (n - 1)) :
    y (P := P) ⟨r + 1, by omega⟩ * psi r =
      psi r * y ⟨r, by omega⟩ + sameColorIdempotent P r := by
  calc y (P := P) ⟨r + 1, by omega⟩ * psi r
      = ∑ i : Fin n → I, y (P := P) ⟨r + 1, by omega⟩ * psi r * e i := by
        rw [← Finset.mul_sum, sum_e, mul_one]
    _ = ∑ i : Fin n → I, (psi r * y ⟨r, by omega⟩ * e i +
          if i ⟨r, by omega⟩ = i ⟨r + 1, by omega⟩ then e i else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [y_mul_psi, add_mul]
        split_ifs <;> simp
    _ = psi r * y ⟨r, by omega⟩ + sameColorIdempotent P r := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_e, mul_one, sameColorIdempotent_def]

/-- Moving the left dot of a crossing to the right subtracts the equal-colour idempotent. -/
theorem y_mul_psi_eq_sub (r : Fin (n - 1)) :
    y (P := P) ⟨r, by omega⟩ * psi r =
      psi r * y ⟨r + 1, by omega⟩ - sameColorIdempotent P r := by
  refine eq_sub_of_add_eq ?_
  calc y (P := P) ⟨r, by omega⟩ * psi r + sameColorIdempotent P r
      = ∑ i : Fin n → I, (y (P := P) ⟨r, by omega⟩ * psi r * e i +
          if i ⟨r, by omega⟩ = i ⟨r + 1, by omega⟩ then e i else 0) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_e, mul_one, sameColorIdempotent_def]
    _ = ∑ i : Fin n → I, psi (P := P) r * y ⟨r + 1, by omega⟩ * e i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [psi_mul_y, add_mul]
        split_ifs <;> simp
    _ = psi r * y ⟨r + 1, by omega⟩ := by
        rw [← Finset.mul_sum, sum_e, mul_one]

/-- A crossing of two different colours moves the right dot to the left strand:
`ψᵣ yᵣ₊₁ e(i) = yᵣ ψᵣ e(i)` when `iᵣ ≠ iᵣ₊₁`. -/
theorem psi_mul_y_mul_e_of_ne (r : Fin (n - 1)) (i : Fin n → I)
    (h : i ⟨r, by omega⟩ ≠ i ⟨r + 1, by omega⟩) :
    psi (P := P) r * y ⟨r + 1, by omega⟩ * e i = y ⟨r, by omega⟩ * psi r * e i := by
  simpa [h] using psi_mul_y (P := P) r i

/-- A crossing of two different colours moves the left dot to the right strand:
`yᵣ₊₁ ψᵣ e(i) = ψᵣ yᵣ e(i)` when `iᵣ ≠ iᵣ₊₁`. -/
theorem y_mul_psi_mul_e_of_ne (r : Fin (n - 1)) (i : Fin n → I)
    (h : i ⟨r, by omega⟩ ≠ i ⟨r + 1, by omega⟩) :
    y (P := P) ⟨r + 1, by omega⟩ * psi r * e i = psi r * y ⟨r, by omega⟩ * e i := by
  simpa [h] using y_mul_psi (P := P) r i

/-- A crossing squared is the parameter polynomial on each colour sequence. -/
theorem psi_mul_self_mul_e (r : Fin (n - 1)) (i : Fin n → I) :
    psi (P := P) r * psi (P := P) r * e (P := P) i =
      orderedProdEval ![y (P := P) ⟨r, by omega⟩, y (P := P) ⟨r + 1, by omega⟩]
          (P.Q (i ⟨r, by omega⟩) (i ⟨r + 1, by omega⟩)) * e (P := P) i := by
  simpa [AlgHom.map_orderedProdEval_vec2]
    using mkAlgHom_rel (Rel.quadratic (P := P) r i)

/-- A crossing of two disconnected colours squares to their constant unit: `ψᵣ² e(i) = t e(i)`
when `iᵣ ≠ iᵣ₊₁` have Cartan entry zero. Hence right multiplications by `ψᵣ e(i)` and by
`t⁻¹ ψᵣ e(sᵣ i)` are mutually inverse isomorphisms between the projectives `R e(sᵣ i)` and
`R e(i)` (the second composite uses `t_ij = t_ji`). -/
theorem psi_mul_self_mul_e_of_cartan_eq_zero (r : Fin (n - 1)) (i : Fin n → I)
    (h : i ⟨r, by omega⟩ ≠ i ⟨r + 1, by omega⟩)
    (hA : A.cartan (i ⟨r, by omega⟩) (i ⟨r + 1, by omega⟩) = 0) :
    psi (P := P) r * psi r * e i = algebraMap k _ (P.t _ _ h : k) * e i := by
  rw [psi_mul_self_mul_e, P.Q_of_cartan_eq_zero h hA, orderedProdEval_C]

/-- The crossing and its unit-normalized reverse are equivalence witnesses for the
idempotents of sequences differing by a swap of disconnected colours. -/
theorem psi_mul_e_mul_smul_psi_mul_e_of_cartan_eq_zero (P : Parameters A k)
    (r : Fin (n - 1)) (i : Fin n → I)
    (ha : A.cartan (i ⟨r, by omega⟩) (i ⟨r + 1, by omega⟩) = 0) :
    (psi (P := P) r * e (i ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩)) *
        ((↑(P.t _ _ (A.ne_of_cartan_eq_zero ha))⁻¹ : k) • (psi r * e i)) = e i := by
  rw [mul_smul_comm, mul_assoc, e_mul_psi_mul_e, ← mul_assoc,
    psi_mul_self_mul_e_of_cartan_eq_zero r i (A.ne_of_cartan_eq_zero ha) ha,
    ← Algebra.smul_def, smul_smul]
  simp

/-- The reverse composite of the disconnected-colour crossing witnesses is the
idempotent of the swapped sequence. -/
theorem smul_psi_mul_e_mul_psi_mul_e_of_cartan_eq_zero (P : Parameters A k)
    (r : Fin (n - 1)) (i : Fin n → I)
    (ha : A.cartan (i ⟨r, by omega⟩) (i ⟨r + 1, by omega⟩) = 0) :
    ((↑(P.t _ _ (A.ne_of_cartan_eq_zero ha))⁻¹ : k) • (psi (P := P) r * e i)) *
        (psi r * e (i ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩)) =
      e (i ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩) := by
  let s := Equiv.swap (⟨r, by omega⟩ : Fin n) ⟨r + 1, by omega⟩
  have hswap : (i ∘ s) ⟨r, by omega⟩ = i ⟨r + 1, by omega⟩ := by simp [s]
  have hswap' : (i ∘ s) ⟨r + 1, by omega⟩ = i ⟨r, by omega⟩ := by simp [s]
  have h := psi_mul_e_mul_smul_psi_mul_e_of_cartan_eq_zero P r (i ∘ s)
    (by simpa only [hswap, hswap'] using (A.isGeneralizedCartan.zero_comm _ _).mp ha)
  have hi : (i ∘ s) ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩ = i :=
    funext fun a => by simp [s]
  simpa only [hi, hswap, hswap', ← P.t_symm _ _ (A.ne_of_cartan_eq_zero ha) ha,
    smul_mul_assoc, mul_smul_comm] using h

/-- The braid defect is the divided-difference polynomial when the outside colours agree. -/
theorem psi_braid {r s : Fin (n - 1)} (h : (r : ℕ) + 1 = s) (i : Fin n → I) :
    (psi (P := P) s * psi (P := P) r * psi (P := P) s -
          psi (P := P) r * psi (P := P) s * psi (P := P) r) * e (P := P) i =
      if i ⟨r, by omega⟩ = i ⟨s + 1, by omega⟩ then
          orderedProdEval ![y (P := P) ⟨r, by omega⟩, y (P := P) ⟨s + 1, by omega⟩,
            y (P := P) ⟨s, by omega⟩]
            (P.braidPolynomial (i ⟨r, by omega⟩) (i ⟨s, by omega⟩)) * e (P := P) i
        else 0 := by
  simpa [AlgHom.map_orderedProdEval_vec3, apply_ite]
    using mkAlgHom_rel (Rel.braid (P := P) h i)

/-- At three dots, the braid polynomial is the exact quotient of the difference of the two
evaluations of `Q`: this is the numerator of the braid defect in `psi_braid`. -/
theorem sub_mul_orderedProdEval_braidPolynomial (t t' u : Fin n) (a b : I) :
    (y (P := P) t' - y t) * orderedProdEval ![y (P := P) t, y t', y u] (P.braidPolynomial a b) =
      orderedProdEval ![y (P := P) t', y u] (P.Q a b) -
        orderedProdEval ![y (P := P) t, y u] (P.Q a b) := by
  have hx : ![y (P := P) t, y t', y u] = y ∘ ![t, t', u] := FinVec.map_eq y ![t, t', u]
  have hc : Pairwise fun r s : Fin 3 =>
      Commute ((y (P := P) ∘ ![t, t', u]) r) ((y ∘ ![t, t', u]) s) :=
    fun _ _ _ => commute_y _ _
  have h := congrArg (orderedProdEval (R := k) (y (P := P) ∘ ![t, t', u]))
    (P.sub_mul_braidPolynomial a b)
  rw [orderedProdEval_mul_of_pairwise_commute hc, map_sub, map_sub, orderedProdEval_X,
    orderedProdEval_X, orderedProdEval_rename_of_pairwise_commute hc,
    orderedProdEval_rename_of_pairwise_commute hc] at h
  have h₁ : (y (P := P) ∘ ![t, t', u]) ∘ ![1, 2] = ![y t', y u] := by
    ext r; fin_cases r <;> simp
  have h₀ : (y (P := P) ∘ ![t, t', u]) ∘ ![0, 2] = ![y t, y u] := by
    ext r; fin_cases r <;> simp
  rwa [hx, ← h₁, ← h₀]

/-- An element of the quiver Hecke algebra is determined by its products with all sequence
idempotents on the left. -/
theorem eq_of_forall_e_mul_eq {z w : QuiverHeckeAlgebra P n} (h : ∀ l, e l * z = e l * w) :
    z = w := by
  rw [← one_mul z, ← one_mul w, ← sum_e (P := P), Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ ↦ h l

/-- A sequence idempotent moves to the right of a crossing with its adjacent colours
exchanged. -/
theorem e_mul_psi (j : Fin n → I) (r : Fin (n - 1)) :
    e (P := P) j * psi r =
      psi r * e (j ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩) := by
  rw [psi_mul_e]
  congr 2
  ext t
  simp

/-- A sequence idempotent moves to the right of a product of crossings, with its colours
permuted by the corresponding product of adjacent transpositions. -/
theorem e_mul_psi_prod (ω : List (Fin (n - 1))) (j : Fin n → I) :
    e (P := P) j * (ω.map psi).prod =
      (ω.map psi).prod *
        e (j ∘ ⇑(ω.map fun r : Fin (n - 1) =>
          Equiv.swap (⟨r, by omega⟩ : Fin n) ⟨r + 1, by omega⟩).prod) := by
  induction ω generalizing j with
  | nil => simp
  | cons r ω ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [← mul_assoc, e_mul_psi, mul_assoc, ih, ← mul_assoc, Equiv.Perm.coe_mul,
      Function.comp_assoc]

/-- A product of crossings commutes with an element commuting with each of its letters. -/
theorem commute_psi_prod {x : QuiverHeckeAlgebra P n} {ω : List (Fin (n - 1))}
    (h : ∀ j ∈ ω, Commute x (psi j)) : Commute x (ω.map psi).prod :=
  Commute.list_prod_right _ _ (List.forall_mem_map.mpr h)

/-- A crossing of two strands of equal colour commutes with the sequence idempotent. -/
theorem commute_psi_e_of_eq (r : Fin (n - 1)) {i : Fin n → I}
    (h : i ⟨r, by omega⟩ = i ⟨r + 1, by omega⟩) :
    Commute (psi (P := P) r) (e i) := by
  rw [commute_iff_eq, psi_mul_e]
  congr 2
  exact funext (Equiv.apply_swap_eq_self h)

/-- A crossing of two strands of equal colour squares to zero. -/
theorem psi_mul_self_mul_e_of_eq (r : Fin (n - 1)) {i : Fin n → I}
    (h : i ⟨r, by omega⟩ = i ⟨r + 1, by omega⟩) :
    psi (P := P) r * psi r * e i = 0 := by
  rw [psi_mul_self_mul_e, h, P.Q_self, map_zero, zero_mul]

/-- On two strands of equal colour, `ψᵣ yᵣ ψᵣ e(i) = -ψᵣ e(i)`. -/
theorem psi_mul_y_mul_psi_mul_e_of_eq (r : Fin (n - 1)) {i : Fin n → I}
    (h : i ⟨r, by omega⟩ = i ⟨r + 1, by omega⟩) :
    psi (P := P) r * y ⟨r, by omega⟩ * psi r * e i = -(psi r * e i) := by
  have hy := y_mul_psi (P := P) r i
  simp only [h, ↓reduceIte, add_mul, one_mul] at hy
  have hs := (commute_psi_e_of_eq (P := P) r h).eq
  calc psi (P := P) r * y ⟨r, by omega⟩ * psi r * e i
      = (psi r * y ⟨r, by omega⟩ * e i) * psi r := by rw [mul_assoc _ (psi r), hs, ← mul_assoc]
    _ = y ⟨r + 1, by omega⟩ * (psi r * psi r * e i) - psi r * e i := by
      rw [eq_sub_of_add_eq hy.symm, sub_mul, mul_assoc, ← hs]
      simp only [mul_assoc]
    _ = -(psi r * e i) := by rw [psi_mul_self_mul_e_of_eq r h, mul_zero, zero_sub]

/-- On two strands of equal colour, `ψᵣ yᵣ₊₁ ψᵣ e(i) = ψᵣ e(i)`. -/
theorem psi_mul_y_succ_mul_psi_mul_e_of_eq (r : Fin (n - 1)) {i : Fin n → I}
    (h : i ⟨r, by omega⟩ = i ⟨r + 1, by omega⟩) :
    psi (P := P) r * y ⟨r + 1, by omega⟩ * psi r * e i = psi r * e i := by
  have hy := psi_mul_y (P := P) r i
  simp only [h, ↓reduceIte, add_mul, one_mul] at hy
  have hs := (commute_psi_e_of_eq (P := P) r h).eq
  calc psi (P := P) r * y ⟨r + 1, by omega⟩ * psi r * e i
      = (psi r * y ⟨r + 1, by omega⟩ * e i) * psi r := by
        rw [mul_assoc _ (psi r), hs, ← mul_assoc]
    _ = y ⟨r, by omega⟩ * (psi r * psi r * e i) + psi r * e i := by
      rw [hy, add_mul, mul_assoc, ← hs]
      simp only [mul_assoc]
    _ = psi r * e i := by rw [psi_mul_self_mul_e_of_eq r h, mul_zero, zero_add]

section Diagonal

/-- The diagonal element `∑ᵢ f(i) e(i)` attached to a function on colour sequences. -/
def diagonal (f : (Fin n → I) → k) : QuiverHeckeAlgebra P n :=
  ∑ i, f i • e i

/-- The diagonal element is the sum of the sequence idempotents weighted by `f`. -/
theorem diagonal_def (f : (Fin n → I) → k) : diagonal (P := P) f = ∑ i, f i • e i :=
  (rfl)

@[simp]
theorem diagonal_mul_e (f : (Fin n → I) → k) (i : Fin n → I) :
    diagonal (P := P) f * e i = f i • e i := by
  simp [diagonal, Finset.sum_mul]

@[simp]
theorem e_mul_diagonal (f : (Fin n → I) → k) (i : Fin n → I) :
    e i * diagonal (P := P) f = f i • e i := by
  simp [diagonal, Finset.mul_sum]

/-- The diagonal element of the constant function `1` is the identity. -/
@[simp]
theorem diagonal_one : diagonal (P := P) (n := n) 1 = 1 := by
  simp [diagonal, sum_e]

/-- The diagonal element is additive in its weights. -/
theorem diagonal_add (f g : (Fin n → I) → k) :
    diagonal (P := P) (f + g) = diagonal f + diagonal g := by
  simp [diagonal, add_smul, Finset.sum_add_distrib]

/-- The diagonal element commutes with scalar multiplication of its weights. -/
theorem diagonal_smul (c : k) (f : (Fin n → I) → k) :
    diagonal (P := P) (c • f) = c • diagonal f := by
  simp [diagonal, Finset.smul_sum, smul_smul]

/-- The diagonal element is multiplicative in its weights. -/
theorem diagonal_mul_diagonal (f g : (Fin n → I) → k) :
    diagonal (P := P) f * diagonal g = diagonal (f * g) := by
  refine eq_of_forall_mul_e_eq fun i => ?_
  rw [mul_assoc, diagonal_mul_e, mul_smul_comm, diagonal_mul_e, diagonal_mul_e, smul_smul,
    Pi.mul_apply, mul_comm]

theorem commute_diagonal_e (f : (Fin n → I) → k) (i : Fin n → I) :
    Commute (diagonal (P := P) f) (e i) := by
  rw [commute_iff_eq, diagonal_mul_e, e_mul_diagonal]

theorem commute_diagonal_y (f : (Fin n → I) → k) (r : Fin n) :
    Commute (diagonal (P := P) f) (y r) :=
  Commute.sum_left _ _ _ fun i _ => ((commute_y_e r i).symm).smul_left _

theorem commute_diagonal_diagonal (f g : (Fin n → I) → k) :
    Commute (diagonal (P := P) f) (diagonal g) :=
  Commute.sum_right _ _ _ fun i _ => (commute_diagonal_e f i).smul_right _

/-- Diagonal elements move past a crossing by permuting the two colours it crosses. -/
theorem diagonal_mul_psi (f : (Fin n → I) → k) (r : Fin (n - 1)) :
    diagonal (P := P) f * psi r =
      psi r * diagonal (fun i => f (i ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩)) := by
  refine eq_of_forall_mul_e_eq fun i => ?_
  rw [mul_assoc, psi_mul_e, ← mul_assoc, diagonal_mul_e, mul_assoc, diagonal_mul_e,
    smul_mul_assoc, mul_smul_comm, psi_mul_e]

theorem diagonal_mul_psi_assoc (f : (Fin n → I) → k) (r : Fin (n - 1))
    (z : QuiverHeckeAlgebra P n) :
    diagonal f * (psi r * z) =
      psi r * (diagonal (fun i => f (i ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩)) * z) := by
  rw [← mul_assoc, diagonal_mul_psi, mul_assoc]

/-- Diagonal elements move past a product of crossings, with the colours permuted by the
inverse of the corresponding product of adjacent transpositions. -/
theorem diagonal_mul_psi_prod (f : (Fin n → I) → k) (ω : List (Fin (n - 1))) :
    diagonal (P := P) f * (ω.map psi).prod =
      (ω.map psi).prod *
        diagonal (fun i => f (i ∘ ⇑(ω.map fun r : Fin (n - 1) =>
          Equiv.swap (⟨r, by omega⟩ : Fin n) ⟨r + 1, by omega⟩).prod⁻¹)) := by
  induction ω generalizing f with
  | nil => simp
  | cons r ω ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [diagonal_mul_psi_assoc, ih, ← mul_assoc, mul_inv_rev, Equiv.swap_inv,
      Equiv.Perm.coe_mul]
    simp only [Function.comp_assoc]

/-- The same-colour idempotent of a crossing is the diagonal element of the indicator of equal
adjacent colours. -/
theorem sameColorIdempotent_eq_diagonal (r : Fin (n - 1)) :
    sameColorIdempotent P r =
      diagonal fun i => if i ⟨r, by omega⟩ = i ⟨r + 1, by omega⟩ then 1 else 0 := by
  simp [sameColorIdempotent_def, diagonal_def, ite_smul]

theorem diagonal_mul_y_assoc (f : (Fin n → I) → k) (r : Fin n) (z : QuiverHeckeAlgebra P n) :
    diagonal f * (y r * z) = y r * (diagonal f * z) := by
  rw [← mul_assoc, (commute_diagonal_y f r).eq, mul_assoc]

end Diagonal

section UniversalProperty

variable {B : Type*} [Ring B] [Algebra k B]

/-- Generator families satisfying the full quiver Hecke presentation. -/
structure Relations (E : (Fin n → I) → B) (Y : Fin n → B) (Ψ : Fin (n - 1) → B) : Prop where
  /-- Sequence idempotents are pairwise orthogonal and idempotent. -/
  idempotents : ∀ (i j : Fin n → I),
    E i * E j =
      if i = j then E i else 0
  /-- The unital sum of sequence idempotents. -/
  sum_idempotents : ∑ i : Fin n → I, E i = 1
  /-- Dots commute with sequence idempotents. -/
  dot_idempotent : ∀ (r : Fin n) (i : Fin n → I),
    Y r * E i =
      E i * Y r
  /-- A crossing exchanges the two adjacent colours of a sequence idempotent. -/
  crossing_idempotent : ∀ (r : Fin (n - 1)) (i : Fin n → I),
    Ψ r * E i =
      E (i ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩) * Ψ r
  /-- Dot generators commute with each other. -/
  dots : ∀ (r s : Fin n),
    Y r * Y s =
      Y s * Y r
  /-- A crossing commutes with dots off its two strands. -/
  distant_dot : ∀ (r : Fin (n - 1)) (s : Fin n)
      (_h₀ : (s : ℕ) ≠ r) (_h₁ : (s : ℕ) ≠ r + 1),
    Ψ r * Y s =
      Y s * Ψ r
  /-- Crossings on disjoint pairs of strands commute. -/
  distant_crossing : ∀ {r s : Fin (n - 1)} (_h : (r : ℕ) + 2 ≤ s),
    Ψ r * Ψ s =
      Ψ s * Ψ r
  /-- Moving a right dot through a crossing adds the equal-colour idempotent. -/
  psi_mul_y : ∀ (r : Fin (n - 1)) (i : Fin n → I),
    Ψ r * Y ⟨r + 1, by omega⟩ * E i =
      (Y ⟨r, by omega⟩ * Ψ r +
          if i ⟨r, by omega⟩ = i ⟨r + 1, by omega⟩ then 1 else 0) * E i
  /-- Moving a crossing through a right dot adds the equal-colour idempotent. -/
  y_mul_psi : ∀ (r : Fin (n - 1)) (i : Fin n → I),
    Y ⟨r + 1, by omega⟩ * Ψ r * E i =
      (Ψ r * Y ⟨r, by omega⟩ +
          if i ⟨r, by omega⟩ = i ⟨r + 1, by omega⟩ then 1 else 0) * E i
  /-- A squared crossing is the parameter polynomial evaluated at its adjacent dots. -/
  quadratic : ∀ (r : Fin (n - 1)) (i : Fin n → I),
    Ψ r * Ψ r * E i =
      orderedProdEval ![Y ⟨r, by omega⟩, Y ⟨r + 1, by omega⟩]
          (P.Q (i ⟨r, by omega⟩) (i ⟨r + 1, by omega⟩)) * E i
  /-- The braid defect is the divided difference of the parameter polynomial when the outer
  colours agree, and zero otherwise. -/
  braid : ∀ {r s : Fin (n - 1)} (h : (r : ℕ) + 1 = s) (i : Fin n → I),
    (Ψ s * Ψ r * Ψ s -
          Ψ r * Ψ s * Ψ r) * E i =
      if i ⟨r, by omega⟩ = i ⟨s + 1, by omega⟩ then
          orderedProdEval ![Y ⟨r, by omega⟩, Y ⟨s + 1, by omega⟩,
            Y ⟨s, by omega⟩]
            (P.braidPolynomial (i ⟨r, by omega⟩) (i ⟨s, by omega⟩)) * E i
        else 0

/-- The canonical generators satisfy all defining relations. -/
theorem relations : Relations (P := P) (e (P := P) (n := n)) y psi where
  idempotents := e_mul_e
  sum_idempotents := sum_e
  dot_idempotent := fun r i => (commute_y_e r i).eq
  crossing_idempotent := psi_mul_e
  dots := fun r s => (commute_y r s).eq
  distant_dot := fun r s h₀ h₁ => (commute_psi_y r s h₀ h₁).eq
  distant_crossing := fun h => (commute_psi (.inl h)).eq
  psi_mul_y := psi_mul_y
  y_mul_psi := y_mul_psi
  quadratic := psi_mul_self_mul_e
  braid := psi_braid

variable {E : (Fin n → I) → B} {Y : Fin n → B} {Ψ : Fin (n - 1) → B}

/-- Algebra homomorphisms preserve the quiver Hecke relations, including their coefficients. -/
theorem Relations.map (h : Relations (P := P) E Y Ψ) {C : Type*} [Ring C] [Algebra k C]
    (f : B →ₐ[k] C) : Relations (P := P) (f ∘ E) (f ∘ Y) (f ∘ Ψ) where
  idempotents i j := by simpa [apply_ite] using congrArg f (h.idempotents i j)
  sum_idempotents := by simpa using congrArg f h.sum_idempotents
  dot_idempotent r i := by simpa using congrArg f (h.dot_idempotent r i)
  crossing_idempotent r i := by simpa using congrArg f (h.crossing_idempotent r i)
  dots r s := by simpa using congrArg f (h.dots r s)
  distant_dot r s h₀ h₁ := by simpa using congrArg f (h.distant_dot r s h₀ h₁)
  distant_crossing h₀ := by simpa using congrArg f (h.distant_crossing h₀)
  psi_mul_y r i := by simpa [apply_ite] using congrArg f (h.psi_mul_y r i)
  y_mul_psi r i := by simpa [apply_ite] using congrArg f (h.y_mul_psi r i)
  quadratic r i := by
    simpa [AlgHom.map_orderedProdEval_vec2] using congrArg f (h.quadratic r i)
  braid h₀ i := by
    simpa [apply_ite, AlgHom.map_orderedProdEval_vec3] using congrArg f (h.braid h₀ i)

/-- The unique representation with prescribed generator images satisfying the relations. -/
def lift (E : (Fin n → I) → B) (Y : Fin n → B) (Ψ : Fin (n - 1) → B)
    (h : Relations (P := P) E Y Ψ) : QuiverHeckeAlgebra P n →ₐ[k] B :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (fun g => match g with
    | .idempotent i => E i
    | .dot r => Y r
    | .crossing r => Ψ r), by
      intro a b hab
      cases hab with
      | idempotents i j =>
          simpa [apply_ite] using h.idempotents i j
      | sum_idempotents =>
          simpa using h.sum_idempotents
      | dot_idempotent r i =>
          simpa using h.dot_idempotent r i
      | crossing_idempotent r i =>
          simpa using h.crossing_idempotent r i
      | dots r s =>
          simpa using h.dots r s
      | distant_dot r s h₀ h₁ =>
          simpa using h.distant_dot r s h₀ h₁
      | distant_crossing hr =>
          simpa using h.distant_crossing hr
      | psi_mul_y r i =>
          simpa using h.psi_mul_y r i
      | y_mul_psi r i =>
          simpa using h.y_mul_psi r i
      | quadratic r i =>
          simpa [AlgHom.map_orderedProdEval_vec2] using h.quadratic r i
      | braid hr i =>
          simpa [AlgHom.map_orderedProdEval_vec3, apply_ite] using h.braid hr i⟩

@[simp]
theorem lift_e (h : Relations (P := P) E Y Ψ) (i : Fin n → I) :
    lift E Y Ψ h (e i) = E i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

@[simp]
theorem lift_y (h : Relations (P := P) E Y Ψ) (r : Fin n) :
    lift E Y Ψ h (y r) = Y r :=
  (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

@[simp]
theorem lift_psi (h : Relations (P := P) E Y Ψ) (r : Fin (n - 1)) :
    lift E Y Ψ h (psi r) = Ψ r :=
  (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- Algebra maps are determined by their values on sequence idempotents, dots and crossings. -/
@[ext high]
theorem hom_ext {f g : QuiverHeckeAlgebra P n →ₐ[k] B}
    (he : ∀ i, f (e i) = g (e i)) (hy : ∀ r, f (y r) = g (y r))
    (hpsi : ∀ r, f (psi r) = g (psi r)) : f = g := by
  apply RingQuot.ringQuot_ext' k f g
  apply FreeAlgebra.hom_ext
  funext a
  cases a with
  | idempotent i => exact he i
  | dot r => exact hy r
  | crossing r => exact hpsi r

/-- Ring homomorphisms are determined by their values on scalars, sequence idempotents, dots and
crossings. This applies to maps which are not linear over the coefficient ring, such as
coefficient changes. -/
theorem ringHom_ext {C : Type*} [Semiring C] {f g : QuiverHeckeAlgebra P n →+* C}
    (hk : ∀ a, f (algebraMap k _ a) = g (algebraMap k _ a))
    (he : ∀ i, f (e i) = g (e i)) (hy : ∀ r, f (y r) = g (y r))
    (hpsi : ∀ r, f (psi r) = g (psi r)) : f = g := by
  apply RingHom.ext
  intro z
  obtain ⟨a, rfl⟩ := mkAlgHom_surjective z
  induction a using FreeAlgebra.induction with
  | grade0 a => simpa only [AlgHom.commutes] using hk a
  | grade1 a => cases a with
    | idempotent i => exact he i
    | dot r => exact hy r
    | crossing r => exact hpsi r
  | mul a b ha hb => simpa only [map_mul] using congrArg₂ (· * ·) ha hb
  | add a b ha hb => simpa only [map_add] using congrArg₂ (· + ·) ha hb

/-- Any algebra map with the specified generator values is the universal representation. -/
theorem lift_unique (h : Relations (P := P) E Y Ψ) (f : QuiverHeckeAlgebra P n →ₐ[k] B)
    (he : ∀ i, f (e i) = E i) (hy : ∀ r, f (y r) = Y r)
    (hpsi : ∀ r, f (psi r) = Ψ r) : f = lift E Y Ψ h := by
  apply hom_ext <;> intro i <;> simp [he, hy, hpsi]

/-- Every algebra map is reconstructed by lifting its values on the generators. -/
theorem lift_comp_e_comp_y_comp_psi (f : QuiverHeckeAlgebra P n →ₐ[k] B) :
    lift (f ∘ e) (f ∘ y) (f ∘ psi) (relations.map f) = f :=
  (lift_unique _ f (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).symm

end UniversalProperty

/-- Sequence idempotents, dots and crossings generate the quiver Hecke algebra. -/
theorem adjoin_range_e_union_range_y_union_range_psi :
    Algebra.adjoin k (Set.range (e (P := P) (n := n)) ∪ Set.range y ∪ Set.range psi) = ⊤ := by
  have hgen : Set.range (mkAlgHom (P := P) (n := n) ∘ FreeAlgebra.ι k) =
      Set.range e ∪ Set.range y ∪ Set.range psi := by
    ext a
    constructor
    · rintro ⟨g, rfl⟩
      cases g with
      | idempotent i => exact Or.inl (Or.inl ⟨i, rfl⟩)
      | dot r => exact Or.inl (Or.inr ⟨r, rfl⟩)
      | crossing r => exact Or.inr ⟨r, rfl⟩
    · rintro ((⟨i, rfl⟩ | ⟨r, rfl⟩) | ⟨r, rfl⟩)
      · exact ⟨.idempotent i, rfl⟩
      · exact ⟨.dot r, rfl⟩
      · exact ⟨.crossing r, rfl⟩
  rw [← hgen, Set.range_comp,
    Algebra.adjoin_image_eq_range _ (FreeAlgebra.adjoin_range_ι k _)]
  exact (AlgHom.range_eq_top _).mpr mkAlgHom_surjective

/-- A representation commutes with an element as soon as its values on the generators do. -/
theorem commute_map_of_commute {B : Type*} [Ring B] [Algebra k B]
    (f : QuiverHeckeAlgebra P n →ₐ[k] B) {c : B} (he : ∀ i, Commute (f (e i)) c)
    (hy : ∀ r, Commute (f (y r)) c) (hpsi : ∀ r, Commute (f (psi r)) c)
    (z : QuiverHeckeAlgebra P n) : Commute (f z) c := by
  have hz : f z ∈ Algebra.adjoin k (f '' (Set.range e ∪ Set.range y ∪ Set.range psi)) := by
    rw [Algebra.adjoin_image, adjoin_range_e_union_range_y_union_range_psi]
    exact ⟨z, trivial, rfl⟩
  refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hz ?_).symm
  rintro _ ⟨_, (⟨i, rfl⟩ | ⟨r, rfl⟩) | ⟨r, rfl⟩, rfl⟩
  exacts [(he i).symm, (hy r).symm, (hpsi r).symm]

/-- Two representations are intertwined by `X`, `f z * X = X * g z`, as soon as they are on the
generators `e(i)`, `yᵣ` and `ψᵣ`. -/
theorem map_mul_eq_mul_map_of_generators {B : Type*} [Ring B] [Algebra k B]
    (f g : QuiverHeckeAlgebra P n →ₐ[k] B) (X : B)
    (he : ∀ i, f (e i) * X = X * g (e i)) (hy : ∀ r, f (y r) * X = X * g (y r))
    (hpsi : ∀ r, f (psi r) * X = X * g (psi r)) (z : QuiverHeckeAlgebra P n) :
    f z * X = X * g z := by
  have hz : z ∈ Algebra.adjoin k (Set.range (e (P := P) (n := n)) ∪ Set.range y ∪ Set.range psi) :=
    by rw [adjoin_range_e_union_range_y_union_range_psi]; trivial
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with (⟨i, rfl⟩ | ⟨r, rfl⟩) | ⟨r, rfl⟩
    exacts [he i, hy r, hpsi r]
  | algebraMap a => simp [Algebra.commutes]
  | add a b _ _ ha hb => rw [map_add, map_add, add_mul, mul_add, ha, hb]
  | mul a b _ _ ha hb => rw [map_mul, map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]

/-- A diagonal element whose weights are invariant under permuting the colour sequence is
central, since it commutes with every sequence idempotent, dot and crossing. -/
theorem isMulCentral_diagonal (g : (Fin n → I) → k)
    (hg : ∀ (i : Fin n → I) (σ : Equiv.Perm (Fin n)), g (i ∘ σ) = g i) :
    IsMulCentral (diagonal (P := P) g) := by
  rw [← Set.mem_center_iff, Semigroup.mem_center_iff]
  intro a
  have ha : a ∈ Algebra.adjoin k (Set.range (e (P := P) (n := n)) ∪ Set.range y ∪
      Set.range psi) := by
    rw [adjoin_range_e_union_range_y_union_range_psi]
    exact Algebra.mem_top
  refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute ha ?_).symm.eq
  rintro _ ((⟨i, rfl⟩ | ⟨r, rfl⟩) | ⟨r, rfl⟩)
  · exact commute_diagonal_e g i
  · exact commute_diagonal_y g r
  · rw [commute_iff_eq, diagonal_mul_psi]
    simp only [hg]

end QuiverHeckeAlgebra

end TauCeti.KLR
