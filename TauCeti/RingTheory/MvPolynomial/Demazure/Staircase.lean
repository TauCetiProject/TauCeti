/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Demazure.Perm
public import TauCeti.GroupTheory.Perm.LongestElement

/-!
# The staircase normalization of the longest divided difference

The divided difference indexed by order reversal sends the descending staircase monomial
to one over every commutative coefficient ring. Its values are symmetric, so multiplication
by the staircase followed by this divided difference retracts onto symmetric polynomials.
This normalization is the polynomial calculation underlying the nilHecke divided-power
idempotent.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2, for the longest divided difference and the nilHecke idempotent.
-/

public section

noncomputable section

namespace TauCeti

open MvPolynomial BraidGroup

private def staircaseExponent (n : ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ n - (i.val + 1)

-- Each sweep acts first, lowering the staircase before recursion on the remaining strands.
private def triangularWord : (n : ℕ) → List (Fin n)
  | 0 => []
  | n + 1 => (triangularWord n).map Fin.castSucc ++ (List.finRange (n + 1)).reverse

private def wordOperator (R : Type*) [CommRing R] {n : ℕ} (ω : List (Fin n)) :
    Module.End R (MvPolynomial (Fin (n + 1)) R) :=
  (ω.map fun r ↦ demazure R (Fin.castSucc_lt_succ (i := r)).ne).prod

private theorem wordOperator_append (R : Type*) [CommRing R] {n : ℕ}
    (ω ω' : List (Fin n)) :
    wordOperator R (ω ++ ω') = wordOperator R ω * wordOperator R ω' := by
  simp [wordOperator]

private theorem wordOperator_rename (R : Type*) [CommRing R] {n : ℕ}
    (ω : List (Fin n)) (f : MvPolynomial (Fin (n + 1)) R) :
    wordOperator R (ω.map Fin.castSucc) (rename Fin.castSucc f) =
      rename Fin.castSucc (wordOperator R ω f) := by
  induction ω with
  | nil => simp [wordOperator]
  | cons r ω ih =>
    simp only [wordOperator, List.map_cons, List.map_map, List.prod_cons,
      mul_apply_eq_comp] at ih ⊢
    rw [ih, rename_demazure (Fin.castSucc_lt_succ (i := r)).ne (Fin.castSucc_injective _)]

private def sweepExponent (n k : ℕ) : Fin (n + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ n - i.val - if i.val < k then 1 else 0

private theorem demazure_sweepExponent (R : Type*) [CommRing R] {n k : ℕ} (hk : k < n) :
    demazure R (Fin.castSucc_lt_succ (i := (⟨k, hk⟩ : Fin n))).ne
        (monomial (sweepExponent n k) 1) =
      monomial (sweepExponent n (k + 1)) 1 := by
  have hd : sweepExponent n (k + 1) (⟨k, hk⟩ : Fin n).castSucc =
      sweepExponent n (k + 1) (⟨k, hk⟩ : Fin n).succ := by
    simp only [sweepExponent, Finsupp.coe_equivFunOnFinite_symm,
      Fin.val_castSucc, Fin.val_succ]
    simp only [Nat.lt_succ_self, lt_self_iff_false, ite_true, ite_false]
    omega
  have he : sweepExponent n k =
      Finsupp.single (⟨k, hk⟩ : Fin n).castSucc 1 + sweepExponent n (k + 1) := by
    ext i
    simp only [sweepExponent, Finsupp.coe_equivFunOnFinite_symm,
      Finsupp.add_apply, Finsupp.single_apply, Fin.ext_iff, Fin.val_castSucc]
    split_ifs <;> omega
  rw [he]
  exact demazure_monomial_single_add _ _ _ hd

private theorem wordOperator_sweep (R : Type*) [CommRing R] (n : ℕ) :
    wordOperator R (List.finRange n).reverse (monomial (staircaseExponent (n + 1)) 1) =
      rename Fin.castSucc (monomial (staircaseExponent n) 1) := by
  have hstep (k : ℕ) (hk : k ≤ n) :
      wordOperator R ((List.finRange n).take k).reverse
          (monomial (sweepExponent n 0) 1) = monomial (sweepExponent n k) 1 := by
    induction k with
    | zero => simp [wordOperator]
    | succ k ih =>
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega),
        List.getElem_finRange, Option.toList_some, List.reverse_append,
        wordOperator_append]
      simp only [List.reverse_singleton, wordOperator, List.map_singleton,
        List.prod_singleton, mul_apply_eq_comp] at ih ⊢
      rw [ih (by omega)]
      exact demazure_sweepExponent R (n := n) (k := k) (by omega)
  have hstart : sweepExponent n 0 = staircaseExponent (n + 1) := by
    ext i
    simp only [sweepExponent, staircaseExponent,
      Finsupp.coe_equivFunOnFinite_symm]
    split_ifs <;> omega
  have hend : sweepExponent n n = (staircaseExponent n).mapDomain Fin.castSucc := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [sweepExponent, Finsupp.mapDomain_of_notMem_range]
    · simp only [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective _),
        sweepExponent, staircaseExponent, Finsupp.coe_equivFunOnFinite_symm,
        Fin.val_castSucc]
      simp only [j.isLt, ite_true]
      omega
  have ht : (List.finRange n).take n = List.finRange n := List.take_of_length_le (by simp)
  simpa only [ht, hstart, hend, rename_monomial] using hstep n le_rfl

private theorem wordOperator_triangularWord (R : Type*) [CommRing R] (n : ℕ) :
    wordOperator R (triangularWord n) (monomial (staircaseExponent (n + 1)) 1) = 1 := by
  induction n with
  | zero =>
    have he : staircaseExponent 1 = 0 := by
      ext
      simp [staircaseExponent]
    simp [wordOperator, triangularWord, he]
  | succ n ih =>
    rw [triangularWord, wordOperator_append, mul_apply_eq_comp, wordOperator_sweep,
      wordOperator_rename, ih, map_one]

private theorem wordOperator_apply_eq (R : Type*) [CommRing R] {n : ℕ}
    (ω : List (Fin n)) (f : MvPolynomial (Fin (n + 1)) R) :
    wordOperator R ω f =
      (ω.map fun r ↦ demazureSymmetric R (strand_ne_strandSucc (n := n + 1) r)).prod f := by
  induction ω with
  | nil => simp [wordOperator]
  | cons r ω ih =>
    simp only [wordOperator, List.map_cons, List.prod_cons, mul_apply_eq_comp,
      demazureSymmetric_apply] at ih ⊢
    have hs : strand (n := n + 1) r = r.castSucc := Fin.ext (by simp)
    have ht : strandSucc (n := n + 1) r = r.succ := Fin.ext (by simp)
    simpa only [hs, ht] using
      congrArg (demazure R (Fin.castSucc_lt_succ (i := r)).ne) ih

private theorem triangularWord_reduced (n : ℕ) :
    (permCoxeterSystem (n + 1)).IsReduced (triangularWord n) := by
  -- A non-reduced word would act by zero over ℤ, contradicting its value one.
  by_contra h
  have hz := LinearMap.congr_fun (prod_map_demazureSymmetric_eq_zero ℤ h)
    (monomial (staircaseExponent (n + 1)) 1)
  rw [← wordOperator_apply_eq, wordOperator_triangularWord, LinearMap.zero_apply] at hz
  exact one_ne_zero hz

private theorem triangularWord_length (n : ℕ) : (triangularWord n).length = (n + 1).choose 2 := by
  induction n with
  | zero => simp [triangularWord]
  | succ n ih =>
    rw [triangularWord, List.length_append, List.length_map, List.length_reverse,
      List.length_finRange, ih, Nat.choose_succ_succ' (n + 1) 1]
    simp [Nat.add_comm]

private theorem triangularWord_wordProd (n : ℕ) :
    (permCoxeterSystem (n + 1)).wordProd (triangularWord n) = Fin.revPerm := by
  apply CoxeterSystem.IsLongest.unique _ (isLongest_permCoxeterSystem_revPerm (n + 1))
  apply CoxeterSystem.isLongest_of_forall_length_le
  intro v
  rw [(triangularWord_reduced n).eq, triangularWord_length, ← permCoxeterSystem_length_revPerm]
  exact (isLongest_permCoxeterSystem_revPerm (n + 1)).length_le v

/-- The longest divided difference sends the descending staircase monomial to one,
including over coefficient rings with zero divisors and for zero strands. -/
@[simp]
theorem demazurePerm_revPerm_staircase (R : Type*) [CommRing R] (n : ℕ) :
    demazurePerm R (Fin.revPerm : Equiv.Perm (Fin n))
      (∏ i : Fin n, X i ^ (n - (i.val + 1))) = 1 := by
  cases n with
  | zero =>
    have he : (Fin.revPerm : Equiv.Perm (Fin 0)) = 1 := Subsingleton.elim _ _
    simp [he]
  | succ n =>
    rw [← triangularWord_wordProd n, demazurePerm_wordProd R (triangularWord_reduced n)]
    have hm : (∏ i : Fin (n + 1), (X i : MvPolynomial (Fin (n + 1)) R) ^
        (n + 1 - (i.val + 1))) = monomial (staircaseExponent (n + 1)) 1 := by
      rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      simp only [staircaseExponent, Finsupp.coe_equivFunOnFinite_symm]
    rw [hm, ← wordOperator_apply_eq, wordOperator_triangularWord]

/-- The longest divided difference takes values in the symmetric polynomials. -/
@[simp]
theorem _root_.MvPolynomial.isSymmetric_demazurePerm_revPerm {R : Type*} [CommRing R] {n : ℕ}
    (f : MvPolynomial (Fin n) R) :
    (demazurePerm R (Fin.revPerm : Equiv.Perm (Fin n)) f).IsSymmetric := by
  have hfix (r : Fin (n - 1)) :
      rename (Equiv.swap (strand r) (strandSucc r)) (demazurePerm R Fin.revPerm f) =
        demazurePerm R Fin.revPerm f := by
    apply (demazure_eq_zero_iff (strand_ne_strandSucc r)).mp
    have hlen := (isLongest_permCoxeterSystem_revPerm n).length_mul_add_length
      ((permCoxeterSystem n).simple r)
    rw [CoxeterSystem.length_simple, permCoxeterSystem_simple] at hlen
    have hne : (permCoxeterSystem n).length (transposition r * Fin.revPerm) ≠
        (permCoxeterSystem n).length (transposition r) +
          (permCoxeterSystem n).length (Fin.revPerm : Equiv.Perm (Fin n)) := by
      have hs := (permCoxeterSystem n).length_simple r
      rw [permCoxeterSystem_simple] at hs
      omega
    have hz := demazurePerm_mul R (transposition r) Fin.revPerm
    rw [ite_eq_right hne, demazurePerm_transposition] at hz
    simpa only [mul_apply_eq_comp, demazureSymmetric_apply, LinearMap.zero_apply] using
      LinearMap.congr_fun hz f
  intro w
  refine (permCoxeterSystem n).simple_induction
    (p := fun w ↦ rename w (demazurePerm R Fin.revPerm f) = demazurePerm R Fin.revPerm f)
    w (fun r ↦ ?_) (by simp) (fun u v hu hv ↦ ?_)
  · simpa only [permCoxeterSystem_simple, transposition_eq_swap] using hfix r
  · simpa only [Equiv.Perm.coe_mul, ← rename_rename, hv] using hu

/-- Multiplication by the descending staircase is a section of the longest divided
difference on symmetric polynomials. -/
theorem demazurePerm_revPerm_mul_staircase {R : Type*} [CommRing R] {n : ℕ}
    {a : MvPolynomial (Fin n) R} (ha : a.IsSymmetric) :
    demazurePerm R (Fin.revPerm : Equiv.Perm (Fin n))
      (a * ∏ i : Fin n, X i ^ (n - (i.val + 1))) = a := by
  simpa only [Subalgebra.smul_def, smul_eq_mul, demazurePerm_revPerm_staircase, mul_one]
    using (demazurePerm R (Fin.revPerm : Equiv.Perm (Fin n))).map_smul
      (⟨a, ha⟩ : symmetricSubalgebra (Fin n) R)
      (∏ i : Fin n, X i ^ (n - (i.val + 1)))

/-- The image of the longest divided difference is exactly the symmetric polynomials. -/
@[simp]
theorem exists_demazurePerm_revPerm_eq_iff {R : Type*} [CommRing R] {n : ℕ}
    {a : MvPolynomial (Fin n) R} :
    (∃ f, demazurePerm R (Fin.revPerm : Equiv.Perm (Fin n)) f = a) ↔ a.IsSymmetric := by
  constructor
  · rintro ⟨f, rfl⟩
    exact isSymmetric_demazurePerm_revPerm f
  · intro ha
    exact ⟨a * ∏ i : Fin n, X i ^ (n - (i.val + 1)),
      demazurePerm_revPerm_mul_staircase ha⟩

/-- The polynomial operator given by the descending staircase times the longest divided
difference is idempotent. -/
theorem isIdempotentElem_mulLeft_staircase_demazurePerm_revPerm (R : Type*) [CommRing R]
    (n : ℕ) :
    IsIdempotentElem
      (LinearMap.mulLeft (symmetricSubalgebra (Fin n) R)
        (∏ i : Fin n, (X i : MvPolynomial (Fin n) R) ^ (n - (i.val + 1))) *
          demazurePerm R (Fin.revPerm : Equiv.Perm (Fin n))) := by
  apply LinearMap.ext
  intro f
  simp only [mul_apply_eq_comp, LinearMap.mulLeft_apply]
  have hn := demazurePerm_revPerm_mul_staircase (isSymmetric_demazurePerm_revPerm f)
  rw [mul_comm (demazurePerm R (Fin.revPerm : Equiv.Perm (Fin n)) f)] at hn
  rw [hn]

end TauCeti
