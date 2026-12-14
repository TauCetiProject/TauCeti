/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Demazure.Perm
public import TauCeti.GroupTheory.Perm.LongestElement
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# The staircase normalization of the longest divided difference

The divided difference indexed by order reversal sends the descending staircase monomial
to one over every commutative coefficient ring. Its values are symmetric, so multiplication
by the staircase followed by this divided difference retracts onto symmetric polynomials.
This normalization is the polynomial calculation underlying the nilHecke divided-power
idempotent.

The longest divided difference is also alternating: renaming the variables by a permutation
multiplies it by the sign (`TauCeti.demazurePerm_revPerm_rename`), so it kills every polynomial
fixed by a transposition (`TauCeti.demazurePerm_revPerm_eq_zero_of_rename_swap`), in particular
every monomial with a repeated exponent.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2, for the longest divided difference and the nilHecke idempotent.
* I. G. Macdonald, *Notes on Schubert polynomials*, Chapter II, for the antisymmetry of the
  longest divided difference.
-/

public section

noncomputable section

namespace TauCeti

open MvPolynomial BraidGroup

/-- The sum of the staircase exponents is the sum of the first `n` natural numbers. -/
theorem sum_staircase {n : ℕ} :
    ∑ i : Fin n, (n - (i.val + 1)) = ∑ i ∈ Finset.range n, i := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ n - (i + 1)) n, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  omega

/-- The descending staircase monomial has degree `choose n 2` times the common weight
of its variables. -/
theorem isWeightedHomogeneous_staircase (R : Type*) [CommSemiring R] {M : Type*}
    [AddCommMonoid M] (c : M) (n : ℕ) :
    (∏ i : Fin n, (X i : MvPolynomial (Fin n) R) ^ (n - (i.val + 1))).IsWeightedHomogeneous
      (fun _ ↦ c) (n.choose 2 • c) := by
  have h := IsWeightedHomogeneous.prod Finset.univ
    (fun i : Fin n ↦ (X i : MvPolynomial (Fin n) R) ^ (n - (i.val + 1)))
    (fun i ↦ (n - (i.val + 1)) • c)
    (fun i _ ↦ (isWeightedHomogeneous_X R (fun _ ↦ c) i).pow _)
  simpa only [Finset.sum_nsmul_assoc, sum_staircase,
    Finset.sum_range_id, ← Nat.choose_two_right] using h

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

/-! ### The longest divided difference is alternating -/

section Alternating

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The longest divided difference factors through each adjacent divided difference, applied
first: `∂_{w₀} = ∂_{w₀ s_r} ∂_r`. -/
theorem demazurePerm_revPerm_eq_mul (r : Fin (n - 1)) :
    demazurePerm R (Fin.revPerm : Equiv.Perm (Fin n)) =
      demazurePerm R (Fin.revPerm * transposition r) *
        demazureSymmetric R (strand_ne_strandSucc r) := by
  have hdesc := (isLongest_permCoxeterSystem_revPerm n).isRightDescent r
  rw [CoxeterSystem.isRightDescent_iff, permCoxeterSystem_simple] at hdesc
  have hlen : (permCoxeterSystem n).length (transposition r) = 1 := by
    simpa using (permCoxeterSystem n).length_simple r
  -- Right multiplication by the descent `s_r` adds its length `1`.
  have hadd : (permCoxeterSystem n).length (Fin.revPerm : Equiv.Perm (Fin n)) =
      (permCoxeterSystem n).length (Fin.revPerm * transposition r) +
        (permCoxeterSystem n).length (transposition r) := by
    rw [hlen]
    omega
  have hmul := demazurePerm_mul R (Fin.revPerm * transposition r) (transposition r)
  rw [mul_assoc, transposition_eq_swap, Equiv.swap_mul_self, mul_one, ← transposition_eq_swap,
    ite_eq_left hadd, demazurePerm_transposition] at hmul
  exact hmul.symm

/-- Renaming the variables by an adjacent transposition negates the longest divided
difference. -/
private theorem demazurePerm_revPerm_rename_swap (r : Fin (n - 1)) (f : MvPolynomial (Fin n) R) :
    demazurePerm R Fin.revPerm (rename (Equiv.swap (strand r) (strandSucc r)) f) =
      -demazurePerm R Fin.revPerm f := by
  rw [demazurePerm_revPerm_eq_mul r, mul_apply_eq_comp, mul_apply_eq_comp,
    demazureSymmetric_apply, demazureSymmetric_apply, demazure_rename_swap, map_neg]

/-- The longest divided difference is alternating: renaming the variables by a permutation `w`
multiplies it by the sign of `w`. -/
theorem demazurePerm_revPerm_rename (w : Equiv.Perm (Fin n)) (f : MvPolynomial (Fin n) R) :
    demazurePerm R Fin.revPerm (rename w f) =
      Equiv.Perm.sign w • demazurePerm R Fin.revPerm f := by
  induction w using (permCoxeterSystem n).simple_induction generalizing f with
  | simple r =>
    rw [permCoxeterSystem_simple, transposition_eq_swap, demazurePerm_revPerm_rename_swap,
      Equiv.Perm.sign_swap (strand_ne_strandSucc r), Units.neg_smul, one_smul]
  | one => simp
  | mul u v hu hv =>
    rw [Equiv.Perm.coe_mul, ← rename_rename, hu, hv, Equiv.Perm.sign_mul, mul_smul]

/-- The longest divided difference kills every polynomial fixed by a transposition of two
variables. -/
theorem demazurePerm_revPerm_eq_zero_of_rename_swap {i j : Fin n} (hij : i ≠ j)
    {f : MvPolynomial (Fin n) R} (hf : rename (Equiv.swap i j) f = f) :
    demazurePerm R Fin.revPerm f = 0 := by
  have hn : 0 < n - 1 := by
    have := Fin.val_ne_of_ne hij
    omega
  let r : Fin (n - 1) := ⟨0, hn⟩
  -- Conjugating `i, j` to adjacent positions, the renamed polynomial is killed by `∂_r`.
  obtain ⟨σ, hσ⟩ := isConj_iff.1 (Equiv.Perm.isConj_swap hij (strand_ne_strandSucc r))
  have hconj : Equiv.swap (strand r) (strandSucc r) * σ = σ * Equiv.swap i j := by
    rw [← hσ, inv_mul_cancel_right]
  have hfix : rename (Equiv.swap (strand r) (strandSucc r)) (rename σ f) = rename σ f := by
    rw [rename_rename, ← Equiv.Perm.coe_mul, hconj, Equiv.Perm.coe_mul, ← rename_rename, hf]
  have hzero : demazurePerm R Fin.revPerm (rename σ f) = 0 := by
    rw [demazurePerm_revPerm_eq_mul r, mul_apply_eq_comp, demazureSymmetric_apply,
      (demazure_eq_zero_iff _).2 hfix, map_zero]
  rwa [demazurePerm_revPerm_rename, smul_eq_zero_iff_eq] at hzero

/-- The longest divided difference kills every monomial with a repeated exponent. -/
theorem demazurePerm_revPerm_prod_X_pow_eq_zero {e : Fin n → ℕ}
    (he : ¬Function.Injective e) :
    demazurePerm R Fin.revPerm (∏ i, (X i : MvPolynomial (Fin n) R) ^ e i) = 0 := by
  obtain ⟨i, j, hij, hne⟩ : ∃ i j, e i = e j ∧ i ≠ j := by
    simpa [Function.Injective] using he
  refine demazurePerm_revPerm_eq_zero_of_rename_swap hne ?_
  simp only [map_prod, map_pow, rename_X]
  refine Fintype.prod_equiv (Equiv.swap i j) _ _ fun k ↦ ?_
  congr 1
  rw [Equiv.swap_apply_def]
  split_ifs with h₁ h₂
  · rw [h₁, hij]
  · rw [h₂, hij]
  · rfl

end Alternating

end TauCeti
