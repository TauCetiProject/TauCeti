/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Polynomial.Braid
public import TauCeti.RepresentationTheory.KLR.Polynomial.Factors
public import TauCeti.RepresentationTheory.KLR.CrossingDegree
public import TauCeti.RingTheory.MvPolynomial.IndependentRenaming
public import TauCeti.GroupTheory.Coxeter.DemazureProduct

import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.Algebra.MvPolynomial.Rename
import Mathlib.Tactic.LinearCombination

/-!
# Independence of coloured polynomial crossing words

A crossing word acts on a polynomial summand by following its source colours through each
suffix permutation. For any choice of a reduced expression for each permutation, these
operators are linearly independent over the polynomial ring acting on their outputs.
Polynomial coefficients multiplying the inputs are unique as well. Both statements hold
for any factorization of the parameter polynomials over a commutative coefficient ring.

This is the independence step in the quiver Hecke basis theorem. Equal-colour crossings
contribute minus the polynomial divided difference; distinct-colour crossings contribute a
regular factor times a variable exchange. Clearing regular variable differences gives a
triangular expansion in the independent variable renamings. The terms are supported below the
Demazure product in Bruhat order, giving the corresponding bound on the reduced-word
coefficients of an arbitrary crossing word.
No fraction field is used. The local operators are `polynomialCrossing`. Coefficient
comparison uses `TauCeti.linearIndependent_renameEquiv`.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.3, Propositions 3.7–3.8.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.3.
-/

public section

noncomputable section

namespace TauCeti.KLR

open _root_.MvPolynomial BraidGroup

variable {I k : Type*} [CommRing k] {n : ℕ}

/-- The polynomial operator of a crossing word on the summand with source colours `c`.
The rightmost crossing acts first, so the colours of the first crossing are transported
by the inverse permutation of the suffix. -/
def polynomialCrossingWord [DecidableEq I] (F : I → I → MvPolynomial (Fin 2) k) :
    List (Fin (n - 1)) → (Fin n → I) → Module.End k (MvPolynomial (Fin n) k)
  | [], _ => 1
  | r :: ω, c =>
    polynomialCrossing F
      (c (((permCoxeterSystem n).wordProd ω)⁻¹ (strand r)))
      (c (((permCoxeterSystem n).wordProd ω)⁻¹ (strandSucc r)))
      (strand_ne_strandSucc r) * polynomialCrossingWord F ω c

@[simp]
theorem polynomialCrossingWord_nil [DecidableEq I]
    (F : I → I → MvPolynomial (Fin 2) k) (c : Fin n → I) :
    polynomialCrossingWord F [] c = 1 := (rfl)

/-- The first crossing uses the colours emerging from the suffix. -/
@[simp]
theorem polynomialCrossingWord_cons [DecidableEq I]
    (F : I → I → MvPolynomial (Fin 2) k)
    (r : Fin (n - 1)) (ω : List (Fin (n - 1))) (c : Fin n → I) :
    polynomialCrossingWord F (r :: ω) c =
      polynomialCrossing F
        (c (((permCoxeterSystem n).wordProd ω)⁻¹ (strand r)))
        (c (((permCoxeterSystem n).wordProd ω)⁻¹ (strandSucc r)))
        (strand_ne_strandSucc r) * polynomialCrossingWord F ω c := (rfl)

/-- A degree-indexed family of polynomial submodules preserved by each adjacent
crossing is preserved by every crossing word, with its colour-tracking degree shift. -/
theorem polynomialCrossingWord_mem [DecidableEq I] (A : SymmetrizableDatum I)
    (F : I → I → MvPolynomial (Fin 2) k)
    (S : (Fin n → I) → ℤ → Submodule k (MvPolynomial (Fin n) k))
    (hS : ∀ (c : Fin n → I) (r : Fin (n - 1)) {d : ℤ} {f : MvPolynomial (Fin n) k},
      f ∈ S c d →
        polynomialCrossing F (c (strand r)) (c (strandSucc r))
          (strand_ne_strandSucc r) f ∈
        S (c ∘ Equiv.swap (strand r) (strandSucc r))
          (d - (A.symmetrizer (c (strand r)) : ℤ) *
            A.cartan (c (strand r)) (c (strandSucc r))))
    (ω : List (Fin (n - 1))) (c : Fin n → I) {d : ℤ} {f : MvPolynomial (Fin n) k}
    (hf : f ∈ S c d) :
    polynomialCrossingWord F ω c f ∈
      S (c ∘ ⇑((permCoxeterSystem n).wordProd ω)⁻¹) (d + A.wordDegree ω c) := by
  induction ω with
  | nil => simpa using hf
  | cons r ω ih =>
    rw [polynomialCrossingWord_cons, mul_apply_eq_comp, comp_inv_permCoxeterSystem_wordProd_cons,
      A.wordDegree_cons_eq_sub_symmetrizer_mul_cartan, ← add_sub_assoc]
    exact hS (c ∘ ⇑((permCoxeterSystem n).wordProd ω)⁻¹) r ih

/-- Concatenating crossing words composes their operators, transporting the source colours
of the first word through the inverse permutation of the second. -/
@[simp]
theorem polynomialCrossingWord_append [DecidableEq I]
    (F : I → I → MvPolynomial (Fin 2) k)
    (ω₁ ω₂ : List (Fin (n - 1))) (c : Fin n → I) :
    polynomialCrossingWord F (ω₁ ++ ω₂) c =
      polynomialCrossingWord F ω₁ (c ∘ ⇑((permCoxeterSystem n).wordProd ω₂)⁻¹) *
        polynomialCrossingWord F ω₂ c := by
  induction ω₁ with
  | nil => simp
  | cons r ω₁ ih =>
    simp only [List.cons_append, polynomialCrossingWord_cons, ih,
      CoxeterSystem.wordProd_append, mul_inv_rev, Equiv.Perm.coe_mul,
      Function.comp_apply, mul_assoc]

private theorem crossing_expansion [DecidableEq I] {A : SymmetrizableDatum I}
    (P : Parameters A k) (F : I → I → MvPolynomial (Fin 2) k)
    (hF : ∀ i j, i ≠ j → F i j * rename (Equiv.swap 0 1) (F j i) = P.Q i j)
    (i j : I) (r : Fin (n - 1)) :
    ∃ d a b : MvPolynomial (Fin n) k, IsRegular d ∧ IsRegular a ∧
      ∀ f, d * polynomialCrossing F i j (strand_ne_strandSucc r) f =
        a * rename (transposition r) f + b * f := by
  by_cases hij : i = j
  · subst j
    refine ⟨X (strand r) - X (strandSucc r), 1, -1,
      isRegular_X_sub_X (strand_ne_strandSucc r), isRegular_one, ?_⟩
    intro f
    simp only [polynomialCrossing_self, LinearMap.neg_apply, mul_neg, one_mul,
      neg_one_mul, transposition_eq_swap]
    rw [X_sub_X_mul_demazure]
    ring
  · refine ⟨1, rename ![strandSucc r, strand r] (F i j), 0, isRegular_one,
      P.isRegular_rename_of_mul_rename_swap_eq_Q (hF i j hij) hij
        (strand_ne_strandSucc r).symm, ?_⟩
    intro f
    simp [polynomialCrossing_apply_of_ne _ hij, transposition_eq_swap]

private theorem crossingWord_cons_expansion_apply [DecidableEq I]
    (F : I → I → MvPolynomial (Fin 2) k)
    (r : Fin (n - 1)) (ω : List (Fin (n - 1))) (c : Fin n → I)
    (d e u v : MvPolynomial (Fin n) k) (a : Equiv.Perm (Fin n) → MvPolynomial (Fin n) k)
    (hexp : ∀ f, d * polynomialCrossingWord F ω c f = ∑ w, a w * rename w f)
    (hcross : ∀ f, e * polynomialCrossing F
      (c (((permCoxeterSystem n).wordProd ω)⁻¹ (strand r)))
      (c (((permCoxeterSystem n).wordProd ω)⁻¹ (strandSucc r)))
      (strand_ne_strandSucc r) f = u * rename (transposition r) f + v * f)
    (f : MvPolynomial (Fin n) k) :
    e * d * rename (transposition r) d * polynomialCrossingWord F (r :: ω) c f =
      ∑ w, (u * d * rename (transposition r) (a (transposition r * w)) +
        v * rename (transposition r) d * a w) * rename w f := by
  classical
  let s := transposition r
  have h1 := congrArg (fun p => rename s p) (hexp f)
  simp only [map_mul, map_sum, rename_rename, ← Equiv.Perm.coe_mul] at h1
  have h2 := hcross (polynomialCrossingWord F ω c f)
  have hreindex : (∑ w, rename s (a w) * rename (s * w) f) =
      ∑ w, rename s (a (s * w)) * rename w f := by
    exact Fintype.sum_equiv (Equiv.mulLeft s) _ _ (by
      intro w
      simp only [Equiv.coe_mulLeft, s, ← mul_assoc, transposition_mul_self, one_mul])
  rw [hreindex] at h1
  rw [polynomialCrossingWord_cons, mul_apply_eq_comp]
  calc
    _ = u * d * (rename s d * rename s (polynomialCrossingWord F ω c f)) +
        v * rename s d * (d * polynomialCrossingWord F ω c f) := by
      linear_combination d * rename s d * h2
    _ = _ := by
      rw [h1, hexp f]
      simp only [Finset.mul_sum, Finset.sum_add_distrib, add_mul, mul_assoc, s]

-- Each of the two terms of a local crossing either retains or omits that reflection.
private theorem crossingWord_cons_support
    (r : Fin (n - 1)) (ω : List (Fin (n - 1)))
    (a : Equiv.Perm (Fin n) → MvPolynomial (Fin n) k)
    (ha : ∀ w, ¬(permCoxeterSystem n).BruhatLE w ((permCoxeterSystem n).demazureProd ω) →
      a w = 0) (w : Equiv.Perm (Fin n))
    (hw : ¬(permCoxeterSystem n).BruhatLE w ((permCoxeterSystem n).demazureProd (r :: ω))) :
    a (transposition r * w) = 0 ∧ a w = 0 := by
  let cs := permCoxeterSystem n
  refine ⟨ha _ (fun h ↦ hw ?_), ha _ (fun h ↦ hw
    (h.trans (cs.bruhatLE_demazureProd_cons r ω)))⟩
  have hmul := cs.mul_bruhatLE_demazureMul (cs.bruhatLE_refl (cs.simple r)) h
  have hs : cs.simple r * (transposition r * w) = w := by
    simp [cs, ← mul_assoc, transposition_mul_self]
  rw [hs, ← cs.demazureProd_singleton, ← cs.demazureProd_append] at hmul
  exact hmul

private theorem crossingWord_expansion [DecidableEq I] {A : SymmetrizableDatum I}
    (P : Parameters A k) (F : I → I → MvPolynomial (Fin 2) k)
    (hF : ∀ i j, i ≠ j → F i j * rename (Equiv.swap 0 1) (F j i) = P.Q i j)
    (ω : List (Fin (n - 1))) (c : Fin n → I) :
    ∃ d : MvPolynomial (Fin n) k, ∃ a : Equiv.Perm (Fin n) → MvPolynomial (Fin n) k,
      IsRegular d ∧ ((permCoxeterSystem n).IsReduced ω →
        IsRegular (a ((permCoxeterSystem n).wordProd ω))) ∧
      (∀ w, ¬(permCoxeterSystem n).BruhatLE w ((permCoxeterSystem n).demazureProd ω) →
        a w = 0) ∧
      ∀ f, d * polynomialCrossingWord F ω c f =
        ∑ w, a w * rename w f := by
  classical
  induction ω with
  | nil =>
    refine ⟨1, fun w ↦ if w = 1 then 1 else 0, isRegular_one, fun _ ↦ ?_,
      fun w hw ↦ ?_, fun f ↦ ?_⟩
    · simp [CoxeterSystem.wordProd_nil, isRegular_one]
    · rw [CoxeterSystem.demazureProd_nil] at hw
      exact ite_eq_right (fun h ↦ hw ((permCoxeterSystem n).bruhatLE_one_iff.mpr h))
    · simp [ite_mul, Finset.sum_ite_eq']
  | cons r ω ih =>
    obtain ⟨d, a, hd, ha, hsupport, hexp⟩ := ih
    obtain ⟨e, u, v, he, hu, hcross⟩ := crossing_expansion P F hF
      (c (((permCoxeterSystem n).wordProd ω)⁻¹ (strand r)))
      (c (((permCoxeterSystem n).wordProd ω)⁻¹ (strandSucc r))) r
    -- Clear the suffix denominator and its transposed copy before adding the next crossing.
    let s := transposition r
    let b := fun w => u * d * rename s (a (s * w)) + v * rename s d * a w
    refine ⟨e * d * rename s d, b, (he.mul hd).mul (hd.rename_equiv s), ?_, ?_,
      crossingWord_cons_expansion_apply F r ω c d e u v a hexp hcross⟩
    · intro hω
      have htail : (permCoxeterSystem n).IsReduced ω := by simpa using hω.drop 1
      have hz : a ((permCoxeterSystem n).wordProd (r :: ω)) = 0 := by
        apply hsupport
        rw [(permCoxeterSystem n).demazureProd_eq_wordProd_of_isReduced htail]
        intro h
        have hlen := h.length_le
        rw [hω.eq, htail.eq] at hlen
        simp at hlen
      simp only [CoxeterSystem.wordProd_cons, permCoxeterSystem_simple] at hz ⊢
      simp only [b, s, ← mul_assoc, transposition_mul_self, one_mul, hz, mul_zero, add_zero]
      exact (hu.mul hd).mul ((ha htail).rename_equiv s)
    · intro w hw
      obtain ⟨h₁, h₂⟩ := crossingWord_cons_support r ω a hsupport w hw
      simp [b, s, h₁, h₂]

private theorem crossingWord_common_expansion [DecidableEq I] {A : SymmetrizableDatum I}
    (P : Parameters A k) (F : I → I → MvPolynomial (Fin 2) k)
    (hF : ∀ i j, i ≠ j → F i j * rename (Equiv.swap 0 1) (F j i) = P.Q i j)
    (ω : Equiv.Perm (Fin n) → List (Fin (n - 1)))
    (hω : ∀ w, (permCoxeterSystem n).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem n).wordProd (ω w) = w) (c : Fin n → I) :
    ∃ D : MvPolynomial (Fin n) k,
      ∃ a : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → MvPolynomial (Fin n) k,
      (∀ w, IsRegular (a w w)) ∧
      (∀ w v, ¬(permCoxeterSystem n).BruhatLE v w → a w v = 0) ∧
      ∀ w f, D * polynomialCrossingWord F (ω w) c f =
        ∑ v, a w v * rename v f := by
  classical
  have hx := fun w => crossingWord_expansion P F hF (ω w) c
  choose d a hd ha hs he using hx
  let b := fun w => ∏ v ∈ Finset.univ.erase w, d v
  refine ⟨∏ w, d w, fun w v => b w * a w v, ?_, ?_, ?_⟩
  · intro w
    apply (IsRegular.prod (fun v _ => hd v)).mul
    simpa only [hprod] using ha w (hω w)
  · intro w v hv
    dsimp only
    rw [hs w v, mul_zero]
    rwa [(permCoxeterSystem n).demazureProd_eq_wordProd_of_isReduced (hω w), hprod]
  · intro w f
    have hD : ∏ v, d v = b w * d w := (Finset.prod_erase_mul _ _ (Finset.mem_univ w)).symm
    rw [hD, mul_assoc, he w f, Finset.mul_sum]
    simp only [mul_assoc]

private theorem crossingWord_coefficients_eq_zero [DecidableEq I] {A : SymmetrizableDatum I}
    (P : Parameters A k) (F : I → I → MvPolynomial (Fin 2) k)
    (hF : ∀ i j, i ≠ j → F i j * rename (Equiv.swap 0 1) (F j i) = P.Q i j)
    (ω : Equiv.Perm (Fin n) → List (Fin (n - 1)))
    (hω : ∀ w, (permCoxeterSystem n).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem n).wordProd (ω w) = w) (c : Fin n → I)
    (g : Equiv.Perm (Fin n) → MvPolynomial (Fin n) k)
    (hg : ∀ f, ∑ w, g w * polynomialCrossingWord F (ω w) c f = 0) :
    ∀ w, g w = 0 := by
  classical
  obtain ⟨D, a, ha, hs, he⟩ := crossingWord_common_expansion P F hF ω hω hprod c
  have hc : ∀ v, ∑ w, g w * a w v = 0 := by
    apply (sum_mul_renameEquiv_eq_zero_iff k (Fin n) _).mp
    intro f
    have h := congrArg (D * ·) (hg f)
    simp only [Finset.mul_sum, mul_zero] at h
    simp_rw [mul_left_comm D, he, Finset.mul_sum] at h
    rw [Finset.sum_comm] at h
    simpa only [Finset.sum_mul, ← mul_assoc] using h
  exact Matrix.forall_eq_zero_of_sum_mul_eq_zero a (permCoxeterSystem n).length
    (fun w => (ha w).right)
    (fun w v hv hne ↦ hs w v (fun h ↦ (not_lt_of_ge hv) (h.length_lt_of_ne hne))) g hc

/-- For any choice of reduced expressions and any fixed source colour sequence, the
corresponding polynomial crossing operators are linearly independent over the polynomial
ring, acting by multiplication on operator outputs. This holds for every factorization
of the parameter polynomials over any commutative coefficient ring. -/
theorem Parameters.linearIndependent_polynomialCrossingWord [DecidableEq I]
    {A : SymmetrizableDatum I} (P : Parameters A k) (F : I → I → MvPolynomial (Fin 2) k)
    (hF : ∀ i j, i ≠ j → F i j * rename (Equiv.swap 0 1) (F j i) = P.Q i j)
    (ω : Equiv.Perm (Fin n) → List (Fin (n - 1)))
    (hω : ∀ w, (permCoxeterSystem n).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem n).wordProd (ω w) = w) (c : Fin n → I) :
    LinearIndependent (MvPolynomial (Fin n) k)
      (fun w => polynomialCrossingWord F (ω w) c) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro g hg
  apply crossingWord_coefficients_eq_zero P F hF ω hω hprod c g
  intro f
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
    using LinearMap.congr_fun hg f

private theorem crossingWord_coefficients_eq_zero_outside [DecidableEq I]
    {A : SymmetrizableDatum I} (P : Parameters A k) (F : I → I → MvPolynomial (Fin 2) k)
    (hF : ∀ i j, i ≠ j → F i j * rename (Equiv.swap 0 1) (F j i) = P.Q i j)
    (ω : Equiv.Perm (Fin n) → List (Fin (n - 1)))
    (hω : ∀ w, (permCoxeterSystem n).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem n).wordProd (ω w) = w) (c : Fin n → I)
    (g : Equiv.Perm (Fin n) → MvPolynomial (Fin n) k)
    {S : Set (Equiv.Perm (Fin n))}
    (hS : ∀ {v w}, (permCoxeterSystem n).BruhatLE v w → w ∈ S → v ∈ S)
    {d : MvPolynomial (Fin n) k} (hd : IsRegular d)
    {b : Equiv.Perm (Fin n) → MvPolynomial (Fin n) k} (hb : ∀ v ∉ S, b v = 0)
    (hg : ∀ f, d * (∑ w, polynomialCrossingWord F (ω w) c (g w * f)) =
      ∑ v, b v * rename v f) :
    ∀ w ∉ S, g w = 0 := by
  classical
  obtain ⟨D, a, ha, hs, he⟩ := crossingWord_common_expansion P F hF ω hω hprod c
  have hc : ∀ v, ∑ w, d * a w v * rename v (g w) - D * b v = 0 := by
    apply (sum_mul_renameEquiv_eq_zero_iff k (Fin n) _).mp
    intro f
    have h := congrArg (D * ·) (hg f)
    rw [mul_left_comm, Finset.mul_sum, Finset.mul_sum] at h
    simp only [he, map_mul, Finset.mul_sum, ← mul_assoc] at h
    rw [Finset.sum_comm] at h
    simpa only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, ← mul_assoc, sub_eq_zero]
      using h
  -- A column outside the lower set receives contributions only from rows outside it.
  -- Undo the column's variable permutation before solving the restricted triangular system.
  let T := {v : Equiv.Perm (Fin n) // v ∉ S}
  have hz := Matrix.forall_eq_zero_of_sum_mul_eq_zero
    (fun (w v : T) ↦ rename (v.val⁻¹ : Equiv.Perm (Fin n)) (d * a w v))
    (fun w ↦ (permCoxeterSystem n).length w.val) (fun w ↦ ((hd.mul (ha w)).rename_equiv _).right)
    (fun w v hlen hne ↦ by
      rw [hs w v (fun h ↦ (not_lt_of_ge hlen)
        (h.length_lt_of_ne (fun e ↦ hne (Subtype.ext e)))), mul_zero, map_zero])
    (fun w ↦ g w) (fun v ↦ by
      have h := hc v
      rw [hb v v.property, mul_zero, sub_zero] at h
      have hsum : ∑ w : T, d * a w v * rename v.val (g w) = 0 := by
        rw [← Finset.sum_subtype (p := (· ∉ S)) (Finset.univ.filter (· ∉ S))
          (fun _ ↦ by simp) (fun w ↦ d * a w v * rename v.val (g w))]
        rw [Finset.sum_filter_of_ne]
        · exact h
        · intro w _ hw
          by_contra hws
          exact hw (by rw [hs w v (fun hvw ↦ v.property (hS hvw hws)),
            mul_zero, zero_mul])
      have hinv := congrArg (rename (v.val⁻¹ : Equiv.Perm (Fin n))) hsum
      simpa only [map_sum, map_mul, rename_rename, Equiv.Perm.inv_def, Equiv.symm_comp_self,
        rename_id_apply, map_zero, mul_comm] using hinv)
  exact fun w hw ↦ hz ⟨w, hw⟩

/-- Right polynomial coefficients of reduced crossing operators are unique for every
factorization of the parameter polynomials. The input polynomial is multiplied before
the crossings act, as in the ordered elements
`ψ_w y^a e(c)` of the quiver Hecke basis. -/
theorem Parameters.sum_polynomialCrossingWord_mul_eq_zero_iff [DecidableEq I]
    {A : SymmetrizableDatum I} (P : Parameters A k) (F : I → I → MvPolynomial (Fin 2) k)
    (hF : ∀ i j, i ≠ j → F i j * rename (Equiv.swap 0 1) (F j i) = P.Q i j)
    (ω : Equiv.Perm (Fin n) → List (Fin (n - 1)))
    (hω : ∀ w, (permCoxeterSystem n).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem n).wordProd (ω w) = w) (c : Fin n → I)
    (g : Equiv.Perm (Fin n) → MvPolynomial (Fin n) k) :
    (∀ f, ∑ w, polynomialCrossingWord F (ω w) c (g w * f) = 0) ↔
      ∀ w, g w = 0 := by
  refine ⟨fun hg w ↦ ?_, fun hg f ↦ by simp [hg]⟩
  refine crossingWord_coefficients_eq_zero_outside P F hF ω hω hprod c g
    (S := ∅) (fun _ h ↦ h.elim) (d := 1) isRegular_one (b := 0) (fun _ _ ↦ rfl)
    (fun f ↦ by simp [hg f]) w (Set.notMem_empty w)

/-- If a crossing word is expanded in reduced crossing operators with polynomial coefficients
on the input, its coefficients vanish outside the Bruhat interval below the Demazure product
of the word. -/
theorem Parameters.crossingWord_coefficients_eq_zero_of_not_bruhatLE [DecidableEq I]
    {A : SymmetrizableDatum I} (P : Parameters A k) (F : I → I → MvPolynomial (Fin 2) k)
    (hF : ∀ i j, i ≠ j → F i j * rename (Equiv.swap 0 1) (F j i) = P.Q i j)
    (ω : Equiv.Perm (Fin n) → List (Fin (n - 1)))
    (hω : ∀ w, (permCoxeterSystem n).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem n).wordProd (ω w) = w) (c : Fin n → I)
    (g : Equiv.Perm (Fin n) → MvPolynomial (Fin n) k) (τ : List (Fin (n - 1)))
    (hg : ∀ f, ∑ w, polynomialCrossingWord F (ω w) c (g w * f) =
      polynomialCrossingWord F τ c f) {v : Equiv.Perm (Fin n)}
    (hv : ¬(permCoxeterSystem n).BruhatLE v ((permCoxeterSystem n).demazureProd τ)) :
    g v = 0 := by
  obtain ⟨d, a, hd, _, hs, he⟩ := crossingWord_expansion P F hF τ c
  exact crossingWord_coefficients_eq_zero_outside P F hF ω hω hprod c g
    (S := {w | (permCoxeterSystem n).BruhatLE w ((permCoxeterSystem n).demazureProd τ)})
    (fun huv h ↦ huv.trans h) hd hs (fun f ↦ (congrArg (d * ·) (hg f)).trans (he f)) v hv

end TauCeti.KLR
