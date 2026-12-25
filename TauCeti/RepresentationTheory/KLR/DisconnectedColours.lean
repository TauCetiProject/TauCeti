/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Data.Finset.Inversions
public import TauCeti.Data.Fin.Basic
public import TauCeti.RepresentationTheory.KLR.Grading
public import TauCeti.RepresentationTheory.KLR.Presentation
public import TauCeti.RingTheory.Idempotents.Corner.Basic
public import TauCeti.Data.Matrix.Lift

/-!
# Crossings of disconnected colours

Let `c ≠ d` be colours with Cartan entry `a_cd = 0`, so that `Q_cd = t_cd` is a constant unit
(and `t_cd = t_dc`). On two strands, the idempotent `e(cd) + e(dc)` is central in the
finite-colour quiver Hecke algebra `R₂`, and its corner is the fixed-content algebra
`R(α_c + α_d)`. This file identifies that corner with the matrix algebra `M₂(k[y₁, y₂])`:

* `f(y₁, y₂) e(cd) ↦ f(y₁, y₂) E₁₁` and `f(y₁, y₂) e(dc) ↦ f(y₂, y₁) E₂₂`;
* `ψ₁ e(cd) ↦ E₂₁` and `ψ₁ e(dc) ↦ t_cd E₁₂`.

The dots do not go to scalar matrices, since `ψ₁ y₂ e(cd) = y₁ ψ₁ e(cd)`: a crossing of two
different colours exchanges the dots. The isomorphism holds over every commutative ring, for every
finite colour set and all parameters. The relations defining `R(α_c + α_d)` only involve the
colours `c` and `d`, so for an infinite colour set it applies to the parameters restricted
(`TauCeti.KLR.Parameters.restrict`) to any finite set of colours containing `c` and `d`.

Both directions are built from universal properties, so neither the basis theorem nor the
polynomial representation is used. The map `TauCeti.KLR.QuiverHeckeAlgebra.toMatrix` out of `R₂`
comes from the presentation and kills the other sequence idempotents. The inverse comes from the
universal property of matrix algebras (`Matrix.liftOfMatrixUnits`): the elements `e(cd)`,
`t_cd⁻¹ ψ₁ e(dc)`, `ψ₁ e(cd)` and `e(dc)` form a complete system of matrix units in the corner,
because `ψ₁² e(cd) = t_cd e(cd)` and `ψ₁² e(dc) = t_cd e(dc)`; these are instances of
`TauCeti.KLR.QuiverHeckeAlgebra.psi_mul_self_mul_e_of_cartan_eq_zero`.

For arbitrary reduced words whose inversions only cross disconnected colours, the reversed
word gives an inverse up to a unit scalar between the two sequence idempotents.

## Main definitions

* `TauCeti.KLR.QuiverHeckeAlgebra.toMatrix`: the map `R₂ → M₂(k[y₁, y₂])` above.
* `TauCeti.KLR.QuiverHeckeAlgebra.cornerMatrixEquiv`:
  `(e(cd) + e(dc)) R₂ (e(cd) + e(dc)) ≃ₐ M₂(k[y₁, y₂])`.

## Main results

* `TauCeti.KLR.QuiverHeckeAlgebra.exists_unit_psi_prod_mul_psi_prod_reverse`: reduced crossing
  words of disconnected colours are invertible between the corresponding sequence idempotents.

* `TauCeti.KLR.QuiverHeckeAlgebra.isMulCentral_e_add_e`: `e(cd) + e(dc)` is central.
* `TauCeti.KLR.QuiverHeckeAlgebra.val_cornerMatrixEquiv_symm_single_zero_zero` and
  `TauCeti.KLR.QuiverHeckeAlgebra.val_cornerMatrixEquiv_symm_single_one_one`: the inverse sends
  `f E₁₁` to `f(y₁, y₂) e(cd)` and `f E₂₂` to `f(y₂, y₁) e(dc)`, for every polynomial `f`.
* `TauCeti.KLR.QuiverHeckeAlgebra.toMatrix_surjective` and
  `TauCeti.KLR.QuiverHeckeAlgebra.ker_toMatrix`: `M₂(k[y₁, y₂])` is the quotient of `R₂` by
  `1 - e(cd) - e(dc)`.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.1.
-/

public section

noncomputable section

open MvPolynomial Matrix

namespace TauCeti.KLR.QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k)

/-! ### Crossing words of disconnected colours are invertible -/

section Crossings

open BraidGroup

variable {n : ℕ}

/-- For disconnected neighbouring colours, `ψᵣ²` acts by one and the same unit of `k` on the
sequence `l` and on the sequence obtained by swapping these colours. -/
private theorem exists_unit_psi_mul_self_mul_e {r : Fin (n - 1)} {l : Fin n → I}
    (hA : A.cartan (l ⟨r, by omega⟩) (l ⟨r + 1, by omega⟩) = 0) :
    ∃ t : kˣ, psi r * psi r * e (P := P) l = (t : k) • e l ∧
      psi r * psi r * e (P := P) (l ∘ transposition r) = (t : k) • e (l ∘ transposition r) := by
  have h₁ : (l ∘ transposition r) ⟨r, by omega⟩ = l ⟨r + 1, by omega⟩ := by
    simp [mk_eq_strand, mk_eq_strandSucc]
  have h₂ : (l ∘ transposition r) ⟨r + 1, by omega⟩ = l ⟨r, by omega⟩ := by
    simp [mk_eq_strand, mk_eq_strandSucc]
  have hA' : A.cartan ((l ∘ transposition r) ⟨r, by omega⟩)
      ((l ∘ transposition r) ⟨r + 1, by omega⟩) = 0 := by
    rw [h₁, h₂]
    exact (A.isGeneralizedCartan.zero_comm _ _).mp hA
  have ht := psi_mul_self_mul_e_of_cartan_eq_zero (P := P) r l (A.ne_of_cartan_eq_zero hA) hA
  have ht' := psi_mul_self_mul_e_of_cartan_eq_zero (P := P) r (l ∘ transposition r)
    (A.ne_of_cartan_eq_zero hA') hA'
  rw [← Algebra.smul_def] at ht ht'
  refine ⟨P.t _ _ (A.ne_of_cartan_eq_zero hA), ht, ?_⟩
  rw [P.t_symm _ _ _ hA]
  simpa only [h₁, h₂] using ht'

/-- Prepending a letter `r` to a word `ω` of `w`, with reduced result, adds to the inversions the
pair of strands which `w` carries to the positions `r` and `r + 1`. -/
private theorem inversions_wordProd_cons {r : Fin (n - 1)} {ω : List (Fin (n - 1))}
    (hω : (permCoxeterSystem n).IsReduced (r :: ω)) :
    Finset.univ.inversions ((permCoxeterSystem n).wordProd (r :: ω)) =
      insert (((permCoxeterSystem n).wordProd ω).symm (strand r),
          ((permCoxeterSystem n).wordProd ω).symm (strandSucc r))
        (Finset.univ.inversions ((permCoxeterSystem n).wordProd ω)) := by
  have hdesc := isLeftDescent_permCoxeterSystem_iff.mp hω.isLeftDescent_wordProd_cons
  simp only [CoxeterSystem.wordProd_cons, permCoxeterSystem_simple] at hdesc ⊢
  set w := (permCoxeterSystem n).wordProd ω
  have hab : w.symm (strand r) < w.symm (strandSucc r) := by
    simpa [Equiv.Perm.inv_def] using hdesc
  have hcover : strand r ⋖ strandSucc r := Fin.covBy_of_val_add_one_eq (by simp)
  rw [transposition_eq_swap, w.inversions_swap_mul_of_lt hcover hab, Equiv.Perm.inv_def]

/-- **Crossing words of disconnected colours are invertible.** Let `ω` be a reduced word of `w` and
`l` a sequence such that `w` only crosses strands of disconnected colours: `A.cartan (l a) (l b)`
vanishes for every inversion `a < b`, `w b < w a`. Then `ψ_(ωʳᵉᵛ) ψ_ω e(l) = c e(l)` and
`ψ_ω ψ_(ωʳᵉᵛ) e(l ∘ w⁻¹) = c e(l ∘ w⁻¹)` for a unit `c` of `k`, so that `ψ_ω e(l)` and
`c⁻¹ e(l) ψ_(ωʳᵉᵛ)` are mutually inverse. -/
theorem exists_unit_psi_prod_mul_psi_prod_reverse {ω : List (Fin (n - 1))}
    (hω : (permCoxeterSystem n).IsReduced ω) {l : Fin n → I}
    (hl : ∀ a b, a < b → (permCoxeterSystem n).wordProd ω b < (permCoxeterSystem n).wordProd ω a →
      A.cartan (l a) (l b) = 0) :
    ∃ c : kˣ, (ω.map psi).reverse.prod * (ω.map psi).prod * e (P := P) l = (c : k) • e l ∧
      (ω.map psi).prod * (ω.map psi).reverse.prod *
        e (P := P) (l ∘ ((permCoxeterSystem n).wordProd ω).symm) =
          (c : k) • e (l ∘ ((permCoxeterSystem n).wordProd ω).symm) := by
  induction ω with
  | nil => exact ⟨1, by simp, by simp⟩
  | cons r ω ih =>
    have hinversions := inversions_wordProd_cons hω
    simp only [CoxeterSystem.wordProd_cons, permCoxeterSystem_simple] at hl hinversions ⊢
    set w := (permCoxeterSystem n).wordProd ω with hw
    have hcartan (a b) (hm : (a, b) ∈ Finset.univ.inversions (transposition r * w)) :
        A.cartan (l a) (l b) = 0 := by
      simp only [Finset.mem_inversions, Finset.mem_univ, true_and] at hm
      exact hl a b hm.1 hm.2
    obtain ⟨c, hc, hc'⟩ := ih (by simpa using hω.drop 1) fun a b hlt hinv ↦ hcartan a b (by
      rw [hinversions]
      exact Finset.mem_insert_of_mem
        (by simpa only [Finset.mem_inversions, Finset.mem_univ, true_and] using And.intro hlt hinv))
    have hA := hcartan _ _ (by rw [hinversions]; exact Finset.mem_insert_self _ _)
    -- On either side of the crossing at `r`, the square of `ψ_r` is the same unit.
    obtain ⟨t, ht, ht'⟩ := exists_unit_psi_mul_self_mul_e P (l := l ∘ w.symm)
      (by simpa only [mk_eq_strand, mk_eq_strandSucc, Function.comp_apply] using hA)
    have hsymm : l ∘ (transposition r * w).symm = (l ∘ w.symm) ∘ transposition r := by
      rw [Function.comp_assoc, Equiv.Perm.mul_def, Equiv.symm_trans, symm_transposition,
        Equiv.coe_trans]
    have hcomm : e (P := P) (l ∘ w.symm) * (ω.map psi).prod = (ω.map psi).prod * e l := by
      rw [e_mul_psi_prod_wordProd, Function.comp_assoc, ← hw, Equiv.symm_comp_self,
        Function.comp_id]
    have hcomm' : e (P := P) (l ∘ w.symm) * psi r =
        psi r * e ((l ∘ w.symm) ∘ transposition r) := by
      rw [e_mul_psi, transposition_eq_swap, mk_eq_strand, mk_eq_strandSucc]
    refine ⟨t * c, ?_, ?_⟩
    · calc _ = (ω.map psi).reverse.prod *
            (psi r * psi r * (e (l ∘ w.symm) * (ω.map psi).prod)) := by
            simp only [hcomm, List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons,
              List.prod_nil, mul_one, mul_assoc]
        _ = (t : k) • ((ω.map psi).reverse.prod * (ω.map psi).prod * e l) := by
            rw [← mul_assoc (psi r * psi r), ht]
            simp only [smul_mul_assoc, mul_smul_comm, hcomm, mul_assoc]
        _ = _ := by rw [hc, smul_smul, Units.val_mul]
    · rw [hsymm]
      calc _ = psi r * ((ω.map psi).prod * (ω.map psi).reverse.prod * e (l ∘ w.symm)) * psi r := by
            simp only [hcomm', List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons,
              List.prod_nil, mul_one, mul_assoc]
        _ = (c : k) • (psi r * psi r * e ((l ∘ w.symm) ∘ transposition r)) := by
            simp only [hc', mul_smul_comm, smul_mul_assoc, hcomm', mul_assoc]
        _ = _ := by rw [ht', smul_smul, Units.val_mul, mul_comm (c : k)]

end Crossings

variable {c d : I}

section Idempotent

variable (c d)

/-- A crossing of two strands exchanges `e(cd)` and `e(dc)`. -/
private theorem psi_mul_e_pair : psi (P := P) (n := 2) 0 * e ![c, d] = e ![d, c] * psi 0 := by
  simpa using psi_mul_e (P := P) (n := 2) 0 ![c, d]

variable {P}

private theorem e_pair_mul_e_pair_swap (hcd : c ≠ d) : e (P := P) ![c, d] * e ![d, c] = 0 := by
  simp [e_mul_e, funext_iff, Fin.forall_fin_two, hcd]

variable (P)

/-- The two arrangements of two distinct colours give an idempotent `e(cd) + e(dc)`. -/
theorem isIdempotentElem_e_add_e (hcd : c ≠ d) :
    IsIdempotentElem (e (P := P) ![c, d] + e ![d, c]) := by
  have h₁ := e_pair_mul_e_pair_swap (P := P) c d hcd
  have h₂ := e_pair_mul_e_pair_swap (P := P) d c hcd.symm
  simp only [IsIdempotentElem, add_mul, mul_add, h₁, h₂, (isIdempotentElem_e P 2 _).eq,
    add_zero, zero_add]

/-- The idempotent `e(cd) + e(dc)` is central: crossings exchange its two summands. -/
theorem isMulCentral_e_add_e : IsMulCentral (e (P := P) ![c, d] + e ![d, c]) := by
  classical
  let w : (Fin 2 → I) → k := fun i =>
    (if i = ![c, d] then 1 else 0) + (if i = ![d, c] then 1 else 0)
  have hw : diagonal (P := P) w = e ![c, d] + e ![d, c] := by
    simp [diagonal_def, w, add_smul, Finset.sum_add_distrib]
  rw [← hw]
  refine isMulCentral_diagonal w fun i σ => ?_
  rcases Equiv.Perm.eq_one_or_swap_fin_two σ with rfl | rfl
  · rfl
  · simp [w, Function.comp_def, funext_iff, Fin.forall_fin_two, and_comm, add_comm]

end Idempotent

variable (hcd : c ≠ d) (hA : A.cartan c d = 0)

/-- The generator images of `toMatrix`. -/
private def matrixIdempotent (c d : I) (i : Fin 2 → I) :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) k) :=
  if i = ![c, d] then single 0 0 1 else if i = ![d, c] then single 1 1 1 else 0

private def matrixDot (r : Fin 2) : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) k) :=
  Matrix.diagonal ![X r, X r.rev]

private def matrixCrossing : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) k) :=
  single 1 0 1 + single 0 1 (C (P.t c d hcd : k))

omit [Fintype I] [DecidableEq I] in
private theorem vec_ne (hcd : c ≠ d) : (![c, d] : Fin 2 → I) ≠ ![d, c] :=
  fun h ↦ hcd (congrFun h 0)

omit [Fintype I] [DecidableEq I] in
private theorem trichotomy (c d : I) (i : Fin 2 → I) :
    i = ![c, d] ∨ i = ![d, c] ∨
      (i ≠ ![c, d] ∧ i ≠ ![d, c] ∧ ![c, d] ≠ i ∧ ![d, c] ≠ i) := by
  by_cases h : i = ![c, d]
  · exact .inl h
  by_cases h' : i = ![d, c]
  · exact .inr (.inl h')
  exact .inr (.inr ⟨h, h', Ne.symm h, Ne.symm h'⟩)

omit [Fintype I] in
include hcd in
private theorem matrixDot_mul_matrixIdempotent (r : Fin 2) (i : Fin 2 → I) :
    matrixDot (k := k) r * matrixIdempotent c d i = matrixIdempotent c d i * matrixDot r := by
  unfold matrixIdempotent matrixDot
  rcases trichotomy c d i with rfl | rfl | ⟨hi, hi', -, -⟩
  · ext a b
    fin_cases a <;> fin_cases b <;> simp
  · ext a b
    fin_cases a <;> fin_cases b <;> simp [(vec_ne hcd).symm]
  · simp [hi, hi']

omit [Fintype I] in
private theorem matrixCrossing_mul_matrixIdempotent (i : Fin 2 → I) :
    matrixCrossing P hcd * matrixIdempotent c d i =
      matrixIdempotent c d (i ∘ Equiv.swap 0 1) * matrixCrossing P hcd := by
  unfold matrixIdempotent matrixCrossing
  have key (j : Fin 2 → I) (h : i ∘ Equiv.swap 0 1 = j) : i = j ∘ Equiv.swap 0 1 := by
    subst h
    ext x
    simp
  rcases trichotomy c d i with rfl | rfl | ⟨hi, hi', -, -⟩
  · ext a b
    fin_cases a <;> fin_cases b <;> simp [(vec_ne hcd).symm]
  · ext a b
    fin_cases a <;> fin_cases b <;> simp [(vec_ne hcd).symm]
  · have h₁ : i ∘ Equiv.swap 0 1 ≠ ![c, d] := fun h ↦ hi' (by simpa using key _ h)
    have h₂ : i ∘ Equiv.swap 0 1 ≠ ![d, c] := fun h ↦ hi (by simpa using key _ h)
    simp [hi, hi', h₁, h₂]

omit [Fintype I] [DecidableEq I] in
/-- Moving a dot matrix across the matrix crossing exchanges the two dots. -/
private theorem matrixCrossing_mul_matrixDot (r : Fin 2) :
    matrixCrossing P hcd * matrixDot r = matrixDot r.rev * matrixCrossing P hcd := by
  unfold matrixCrossing matrixDot
  ext a b : 1
  fin_cases r <;> fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

omit [Fintype I] in
include hcd in
/-- Neither image idempotent has two equal colours, so the equal-colour correction vanishes. -/
private theorem ite_mul_matrixIdempotent (i : Fin 2 → I) :
    (if i 0 = i 1 then 1 else 0) * matrixIdempotent (k := k) c d i = 0 := by
  unfold matrixIdempotent
  rcases trichotomy c d i with rfl | rfl | ⟨hi, hi', -, -⟩
  · simp [hcd]
  · simp [Ne.symm hcd]
  · simp [hi, hi']

omit [Fintype I] in
private theorem matrixCrossing_mul_matrixDot_mul_matrixIdempotent (i : Fin 2 → I) :
    matrixCrossing P hcd * matrixDot 1 * matrixIdempotent c d i =
      (matrixDot 0 * matrixCrossing P hcd + if i 0 = i 1 then 1 else 0) *
        matrixIdempotent c d i := by
  simp only [add_mul, ite_mul_matrixIdempotent hcd, add_zero, matrixCrossing_mul_matrixDot,
    Fin.reduceRev]

omit [Fintype I] in
private theorem matrixDot_mul_matrixCrossing_mul_matrixIdempotent (i : Fin 2 → I) :
    matrixDot 1 * matrixCrossing P hcd * matrixIdempotent c d i =
      (matrixCrossing P hcd * matrixDot 0 + if i 0 = i 1 then 1 else 0) *
        matrixIdempotent c d i := by
  simp only [add_mul, ite_mul_matrixIdempotent hcd, add_zero, matrixCrossing_mul_matrixDot,
    Fin.reduceRev]

omit [Fintype I] in
private theorem matrixCrossing_mul_matrixCrossing_mul_matrixIdempotent (hA : A.cartan c d = 0)
    (i : Fin 2 → I) :
    matrixCrossing P hcd * matrixCrossing P hcd * matrixIdempotent c d i =
      orderedProdEval ![matrixDot 0, matrixDot 1] (P.Q (i 0) (i 1)) * matrixIdempotent c d i := by
  unfold matrixIdempotent matrixCrossing
  rcases trichotomy c d i with rfl | rfl | ⟨hi, hi', -, -⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, P.Q_of_cartan_eq_zero hcd hA,
      orderedProdEval_C]
    ext a b : 1
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, algebraMap_matrix_apply, mul_comm]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      P.Q_of_cartan_eq_zero hcd.symm ((A.isGeneralizedCartan.zero_comm c d).mp hA),
      orderedProdEval_C,
      ← P.t_symm c d hcd hA]
    ext a b : 1
    fin_cases a <;> fin_cases b <;> simp [(vec_ne hcd).symm, Matrix.mul_apply,
      Fin.sum_univ_two, algebraMap_matrix_apply, mul_comm]
  · simp [hi, hi']

private theorem toMatrixRelations (hA : A.cartan c d = 0) :
    Relations (P := P) (matrixIdempotent c d) matrixDot (fun _ => matrixCrossing P hcd) where
  idempotents i j := by
    unfold matrixIdempotent
    rcases trichotomy c d i with rfl | rfl | ⟨hi, hi', -, -⟩ <;>
      rcases trichotomy c d j with rfl | rfl | ⟨hj, hj', hj₂, hj₂'⟩ <;>
      simp [(vec_ne hcd).symm, *]
  sum_idempotents := by
    unfold matrixIdempotent
    rw [Finset.sum_eq_add_of_mem ![c, d] ![d, c] (Finset.mem_univ _) (Finset.mem_univ _)
      (vec_ne hcd) fun i _ hi ↦ by simp [hi.1, hi.2]]
    ext a b : 1
    fin_cases a <;> fin_cases b <;> simp [(vec_ne hcd).symm]
  dot_idempotent r i := matrixDot_mul_matrixIdempotent hcd r i
  crossing_idempotent r i := by
    obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) _ _
    -- The strands `⟨0, _⟩` and `⟨0 + 1, _⟩` of the presentation are the numerals `0` and `1`.
    exact matrixCrossing_mul_matrixIdempotent P hcd i
  dots r s := by
    unfold matrixDot
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext a
    exact mul_comm _ _
  distant_dot r s h₀ h₁ := by
    omega
  distant_crossing h := by
    omega
  psi_mul_y r i := by
    obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) _ _
    -- The strands `⟨0, _⟩` and `⟨0 + 1, _⟩` of the presentation are the numerals `0` and `1`.
    exact matrixCrossing_mul_matrixDot_mul_matrixIdempotent P hcd i
  y_mul_psi r i := by
    obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) _ _
    -- The strands `⟨0, _⟩` and `⟨0 + 1, _⟩` of the presentation are the numerals `0` and `1`.
    exact matrixDot_mul_matrixCrossing_mul_matrixIdempotent P hcd i
  quadratic r i := by
    obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) _ _
    -- The strands `⟨0, _⟩` and `⟨0 + 1, _⟩` of the presentation are the numerals `0` and `1`.
    exact matrixCrossing_mul_matrixCrossing_mul_matrixIdempotent P hcd hA i
  braid h i := by
    omega

/-- The map from the two-strand quiver Hecke algebra to `M₂(k[y₁, y₂])` for disconnected colours
`c ≠ d`. It sends `e(cd)` and `e(dc)` to the diagonal matrix units and kills every other sequence
idempotent; `y₁ ↦ diag(y₁, y₂)`, `y₂ ↦ diag(y₂, y₁)` and `ψ₁ ↦ E₂₁ + t_cd E₁₂`. -/
def toMatrix : QuiverHeckeAlgebra P 2 →ₐ[k] Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) k) :=
  lift _ _ _ (toMatrixRelations P hcd hA)

@[simp]
theorem toMatrix_e (i : Fin 2 → I) :
    toMatrix P hcd hA (e i) =
      if i = ![c, d] then single 0 0 1 else if i = ![d, c] then single 1 1 1 else 0 :=
  lift_e _ i

@[simp]
theorem toMatrix_y (r : Fin 2) : toMatrix P hcd hA (y r) = Matrix.diagonal ![X r, X r.rev] :=
  lift_y _ r

@[simp]
theorem toMatrix_psi (r : Fin (2 - 1)) :
    toMatrix P hcd hA (psi r) = single 1 0 1 + single 0 1 (C (P.t c d hcd : k)) :=
  lift_psi _ r

/-- The idempotent `e(cd) + e(dc)` goes to the unit. -/
theorem toMatrix_e_add_e : toMatrix P hcd hA (e ![c, d] + e ![d, c]) = 1 := by
  ext a b : 1
  fin_cases a <;> fin_cases b <;> simp [(vec_ne hcd).symm]

/-! ### Matrix units in the corner -/

section MatrixUnits

private theorem e_pair_mul_psi_mul (c d : I) (z : QuiverHeckeAlgebra P 2) :
    e ![c, d] * (psi 0 * z) = psi 0 * (e ![d, c] * z) := by
  rw [← mul_assoc, ← psi_mul_e_pair, mul_assoc]

/-- A crossing of two different colours exchanges the dots. -/
private theorem psi_mul_y_mul_e {i : Fin 2 → I} (hi : i 0 ≠ i 1) (r : Fin 2) :
    psi (P := P) 0 * (y r * e i) = y r.rev * (psi 0 * e i) := by
  -- The strands `⟨0, _⟩` and `⟨0 + 1, _⟩` of the presentation are the numerals `0` and `1`.
  fin_cases r
  · have h : y 1 * psi 0 * e i = psi 0 * y 0 * e i := y_mul_psi_mul_e_of_ne (P := P) 0 i hi
    simpa [mul_assoc] using h.symm
  · have h : psi 0 * y 1 * e i = y 0 * psi 0 * e i := psi_mul_y_mul_e_of_ne (P := P) 0 i hi
    simpa [mul_assoc] using h

/-- The first column of matrix units, `E₁₁ = e(cd)` and `E₂₁ = ψ₁ e(cd)`. -/
private def unitCol (c d : I) : Fin 2 → QuiverHeckeAlgebra P 2 :=
  ![e ![c, d], psi 0 * e ![c, d]]

/-- The first row of matrix units, `E₁₁ = e(cd)` and `E₁₂ = t_cd⁻¹ ψ₁ e(dc)`. -/
private def unitRow : Fin 2 → QuiverHeckeAlgebra P 2 :=
  ![e ![c, d], (↑(P.t c d hcd)⁻¹ : k) • (psi 0 * e ![d, c])]

include hA in
private theorem psi_mul_psi_mul_e_pair :
    psi (P := P) 0 * (psi 0 * e ![c, d]) = (P.t c d hcd : k) • e ![c, d] := by
  rw [← mul_assoc, psi_mul_self_mul_e_of_cartan_eq_zero (P := P) (n := 2) 0 ![c, d]
    (by simpa using hcd) (by simpa using hA), Algebra.smul_def]
  simp

include hA in
private theorem psi_mul_psi_mul_e_pair_swap :
    psi (P := P) 0 * (psi 0 * e ![d, c]) = (P.t c d hcd : k) • e ![d, c] := by
  rw [← mul_assoc, psi_mul_self_mul_e_of_cartan_eq_zero (P := P) (n := 2) 0 ![d, c]
    (by simpa using hcd.symm) (by simpa using (A.isGeneralizedCartan.zero_comm c d).mp hA),
    Algebra.smul_def]
  simp [P.t_symm c d hcd hA]

include hA in
private theorem unitRow_mul_unitCol (b a : Fin 2) :
    unitRow P hcd b * unitCol P c d a = if b = a then e ![c, d] else 0 := by
  fin_cases b <;> fin_cases a <;>
    simp [unitRow, unitCol, e_mul_e, mul_assoc, e_pair_mul_psi_mul, (vec_ne hcd).symm,
      psi_mul_psi_mul_e_pair P hcd hA, smul_smul]

/-- The matrix units `E_ab = E_a1 E_1b` of the corner, before compression. -/
private def unitMat (a b : Fin 2) : QuiverHeckeAlgebra P 2 := unitCol P c d a * unitRow P hcd b

private theorem unitCol_mul_e (a : Fin 2) : unitCol P c d a * e ![c, d] = unitCol P c d a := by
  fin_cases a <;> simp [unitCol, mul_assoc, (isIdempotentElem_e P 2 _).eq]

include hA in
private theorem unitMat_mul_unitMat (a b a' b' : Fin 2) :
    unitMat P hcd a b * unitMat P hcd a' b' = if b = a' then unitMat P hcd a b' else 0 := by
  rw [unitMat, unitMat, mul_assoc, ← mul_assoc (unitRow P hcd b), unitRow_mul_unitCol P hcd hA]
  split_ifs
  · rw [← mul_assoc, unitCol_mul_e, unitMat]
  · rw [zero_mul, mul_zero]

private theorem unitMat_zero_zero : unitMat P hcd 0 0 = e ![c, d] := by
  simp [unitMat, unitCol, unitRow, (isIdempotentElem_e P 2 _).eq]

include hA in
private theorem unitMat_one_one : unitMat P hcd 1 1 = e ![d, c] := by
  simp [unitMat, unitCol, unitRow, mul_assoc, e_pair_mul_psi_mul, e_mul_e,
    psi_mul_psi_mul_e_pair_swap P hcd hA, smul_smul]

private theorem unitMat_one_zero : unitMat P hcd 1 0 = psi 0 * e ![c, d] := by
  simp [unitMat, unitCol, unitRow, mul_assoc, (isIdempotentElem_e P 2 _).eq]

private theorem unitMat_zero_one :
    unitMat P hcd 0 1 = (↑(P.t c d hcd)⁻¹ : k) • (psi 0 * e ![d, c]) := by
  simp [unitMat, unitCol, unitRow, e_pair_mul_psi_mul, e_mul_e]

/-- The image of the scalar `y_r`: `y_r e(cd) + y_{3-r} e(dc)`. -/
private def dotPair (c d : I) (r : Fin 2) : QuiverHeckeAlgebra P 2 :=
  y r * e ![c, d] + y r.rev * e ![d, c]

include hcd in
private theorem dotPair_mul_unitCol (r a : Fin 2) :
    dotPair P c d r * unitCol P c d a = unitCol P c d a * (y r * e ![c, d]) := by
  fin_cases a <;>
    simp [dotPair, unitCol, add_mul, mul_assoc, e_mul_e, (vec_ne hcd).symm,
      (commute_y_e _ _).symm.left_comm, e_pair_mul_psi_mul,
      psi_mul_y_mul_e P (i := ![c, d]) (by simpa using hcd)]

private theorem unitRow_mul_dotPair (r b : Fin 2) :
    unitRow P hcd b * dotPair P c d r = y r * e ![c, d] * unitRow P hcd b := by
  fin_cases b <;>
    simp [dotPair, unitRow, mul_add, mul_assoc, e_mul_e, hcd, (commute_y_e _ _).symm.left_comm,
      e_pair_mul_psi_mul, psi_mul_y_mul_e P (i := ![d, c]) (by simpa using hcd.symm)]

private theorem commute_unitMat_dotPair (a b r : Fin 2) :
    Commute (unitMat P hcd a b) (dotPair P c d r) := by
  rw [commute_iff_eq]
  calc unitMat P hcd a b * dotPair P c d r
      = unitCol P c d a * (unitRow P hcd b * dotPair P c d r) := mul_assoc _ _ _
    _ = unitCol P c d a * (y r * e ![c, d]) * unitRow P hcd b := by
        rw [unitRow_mul_dotPair, ← mul_assoc]
    _ = dotPair P c d r * unitMat P hcd a b := by
        rw [← dotPair_mul_unitCol P hcd, mul_assoc, unitMat]

private theorem commute_dotPair (r s : Fin 2) : Commute (dotPair P c d r) (dotPair P c d s) := by
  have h (r s : Fin 2) (i j : Fin 2 → I) : Commute (y (P := P) r * e i) (y s * e j) :=
    ((commute_y r s).mul_right (commute_y_e r j)).mul_left
      ((commute_y_e s i).symm.mul_right (commute_e i j))
  exact ((h _ _ _ _).add_right (h _ _ _ _)).add_left ((h _ _ _ _).add_right (h _ _ _ _))

end MatrixUnits

/-! ### The corner as a matrix algebra -/

section Corner

/-- Compression onto the corner of the central idempotent `e(cd) + e(dc)`. -/
private def compress : QuiverHeckeAlgebra P 2 →ₐ[k] (isIdempotentElem_e_add_e P c d hcd).Corner :=
  (isIdempotentElem_e_add_e P c d hcd).compressAlgHom k (isMulCentral_e_add_e P c d)

private theorem val_compress (x : QuiverHeckeAlgebra P 2) :
    (compress P hcd x).val = (e ![c, d] + e ![d, c]) * x :=
  IsIdempotentElem.val_compressAlgHom _ _ _ x

private theorem compress_e_add_e : compress P hcd (e ![c, d] + e ![d, c]) = 1 :=
  IsIdempotentElem.compressAlgHom_self _ _ _

/-- The matrix units of the corner. -/
private def cornerUnit (a b : Fin 2) : (isIdempotentElem_e_add_e P c d hcd).Corner :=
  compress P hcd (unitMat P hcd a b)

include hA in
private theorem cornerUnit_mul (a b a' b' : Fin 2) :
    cornerUnit P hcd a b * cornerUnit P hcd a' b' =
      if b = a' then cornerUnit P hcd a b' else 0 := by
  rw [cornerUnit, cornerUnit, ← map_mul, unitMat_mul_unitMat P hcd hA]
  split_ifs
  · rfl
  · exact map_zero _

include hA in
private theorem sum_cornerUnit : ∑ a, cornerUnit P hcd a a = 1 := by
  rw [Fin.sum_univ_two, cornerUnit, cornerUnit, ← map_add, unitMat_zero_zero,
    unitMat_one_one P hcd hA, compress_e_add_e]

/-- The commutative subalgebra of the corner generated by the images
`y_r e(cd) + y_{3-r} e(dc)` of the scalar dots. -/
private abbrev dotsSubalgebra : Subalgebra k (isIdempotentElem_e_add_e P c d hcd).Corner :=
  Algebra.adjoin k (Set.range fun r ↦ compress P hcd (dotPair P c d r))

private instance : IsMulCommutative (dotsSubalgebra P hcd) :=
  Algebra.isMulCommutative_adjoin k <| by
    rintro _ ⟨r, rfl⟩ _ ⟨s, rfl⟩ _
    exact (commute_dotPair P r s).map _

open scoped IsMulCommutative in
/-- Evaluation of polynomials at the images `y_r e(cd) + y_{3-r} e(dc)` of the scalar dots. -/
private def cornerDots :
    MvPolynomial (Fin 2) k →ₐ[k] (isIdempotentElem_e_add_e P c d hcd).Corner :=
  (dotsSubalgebra P hcd).val.comp (MvPolynomial.aeval fun r ↦
    ⟨compress P hcd (dotPair P c d r), Algebra.subset_adjoin (Set.mem_range_self r)⟩)

open scoped IsMulCommutative in
private theorem cornerDots_apply (p : MvPolynomial (Fin 2) k) :
    cornerDots P hcd p = (MvPolynomial.aeval (fun r ↦ (⟨compress P hcd (dotPair P c d r),
      Algebra.subset_adjoin (Set.mem_range_self r)⟩ : dotsSubalgebra P hcd)) p).val :=
  (rfl)

open scoped IsMulCommutative in
private theorem cornerDots_X (r : Fin 2) :
    cornerDots P hcd (X r) = compress P hcd (dotPair P c d r) := by
  rw [cornerDots_apply, aeval_X]

private theorem cornerDots_mem (p : MvPolynomial (Fin 2) k) :
    cornerDots P hcd p ∈ dotsSubalgebra P hcd := by
  rw [cornerDots_apply]
  exact Subtype.prop _

private theorem commute_cornerDots_cornerUnit (p : MvPolynomial (Fin 2) k) (a b : Fin 2) :
    Commute (cornerDots P hcd p) (cornerUnit P hcd a b) := by
  refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (cornerDots_mem P hcd p) ?_).symm
  rintro _ ⟨r, rfl⟩
  exact (commute_unitMat_dotPair P hcd a b r).map _

/-- The inverse of `toMatrix` on the corner. -/
private def fromMatrix :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) k) →ₐ[k]
      (isIdempotentElem_e_add_e P c d hcd).Corner :=
  liftOfMatrixUnits (cornerDots P hcd) ⟨cornerUnit_mul P hcd hA, sum_cornerUnit P hcd hA⟩
    (commute_cornerDots_cornerUnit P hcd)

private theorem fromMatrix_single (a b : Fin 2) (p : MvPolynomial (Fin 2) k) :
    fromMatrix P hcd hA (single a b p) = cornerDots P hcd p * cornerUnit P hcd a b :=
  liftOfMatrixUnits_single _ _ _ a b p

/-- The inverse sends `y_r` times a matrix unit to the compressed product with the dot pair. -/
private theorem fromMatrix_single_X (a b r : Fin 2) :
    fromMatrix P hcd hA (single a b (X r)) =
      compress P hcd (dotPair P c d r * unitMat P hcd a b) := by
  rw [fromMatrix_single, cornerDots_X, cornerUnit, map_mul]

/-- The inverse sends a constant times a matrix unit to the compressed scaled unit. -/
private theorem fromMatrix_single_C (a b : Fin 2) (t : k) :
    fromMatrix P hcd hA (single a b (C t)) = compress P hcd (t • unitMat P hcd a b) := by
  rw [fromMatrix_single, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, ← Algebra.smul_def,
    cornerUnit, map_smul]

private theorem fromMatrix_scalar (p : MvPolynomial (Fin 2) k) :
    fromMatrix P hcd hA (scalar (Fin 2) p) = cornerDots P hcd p :=
  liftOfMatrixUnits_scalar _ _ _ p

private theorem toMatrix_unitMat (a b : Fin 2) :
    toMatrix P hcd hA (unitMat P hcd a b) = single a b 1 := by
  fin_cases a <;> fin_cases b <;>
  · ext i j : 1
    fin_cases i <;> fin_cases j <;>
      simp [unitMat, unitCol, unitRow, (vec_ne hcd).symm, Matrix.mul_apply, Fin.sum_univ_two,
        smul_eq_C_mul, ← C_mul]

private theorem toMatrix_dotPair (r : Fin 2) :
    toMatrix P hcd hA (dotPair P c d r) = scalar (Fin 2) (X r) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [dotPair, (vec_ne hcd).symm]

private theorem restrictCorner_toMatrix_comp_cornerDots :
    ((isIdempotentElem_e_add_e P c d hcd).restrictCorner (toMatrix P hcd hA)
      (toMatrix_e_add_e P hcd hA)).comp (cornerDots P hcd) = scalarAlgHom (Fin 2) k := by
  refine MvPolynomial.algHom_ext fun r ↦ ?_
  simp [cornerDots_X, val_compress, toMatrix_e_add_e, toMatrix_dotPair]

private theorem fromMatrix_comp_toMatrix :
    (fromMatrix P hcd hA).comp (toMatrix P hcd hA) = compress P hcd := by
  refine hom_ext (fun i ↦ ?_) (fun r ↦ ?_) (fun r ↦ ?_)
  · rcases trichotomy c d i with rfl | rfl | ⟨hi, hi', hi₂, hi₂'⟩
    · simp [fromMatrix, cornerUnit, unitMat_zero_zero]
    · simp [fromMatrix, cornerUnit, unitMat_one_one P hcd hA, (vec_ne hcd).symm]
    · refine Subtype.ext ?_
      simp [hi, hi', val_compress, add_mul, e_mul_e, hi₂, hi₂']
  · have hdiag : Matrix.diagonal ![X r, X r.rev] =
        single 0 0 (X r) + single 1 1 (X r.rev : MvPolynomial (Fin 2) k) := by
      ext i j : 1
      fin_cases i <;> fin_cases j <;> simp
    have key : dotPair P c d r * unitMat P hcd 0 0 + dotPair P c d r.rev * unitMat P hcd 1 1 =
        y r * (e ![c, d] + e ![d, c]) := by
      simp [unitMat_zero_zero, unitMat_one_one P hcd hA, dotPair, add_mul, mul_add, mul_assoc,
        e_mul_e, vec_ne hcd, (vec_ne hcd).symm]
    rw [AlgHom.comp_apply, toMatrix_y, hdiag, map_add, fromMatrix_single_X, fromMatrix_single_X,
      ← map_add, key, map_mul, compress_e_add_e, mul_one]
  · obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) _ _
    have key : unitMat P hcd 1 0 + (P.t c d hcd : k) • unitMat P hcd 0 1 =
        psi 0 * (e ![c, d] + e ![d, c]) := by
      simp [unitMat_one_zero, unitMat_zero_one, smul_smul, mul_add]
    rw [AlgHom.comp_apply, toMatrix_psi, ← C_1, map_add, fromMatrix_single_C, fromMatrix_single_C,
      one_smul, ← map_add, key, map_mul, compress_e_add_e, mul_one]

/-- The corner `(e(cd) + e(dc)) R₂ (e(cd) + e(dc))` of two disconnected colours, which is the
fixed-content algebra `R(α_c + α_d)`, is the matrix algebra `M₂(k[y₁, y₂])`. -/
def cornerMatrixEquiv :
    (isIdempotentElem_e_add_e P c d hcd).Corner ≃ₐ[k]
      Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) k) :=
  AlgEquiv.ofAlgHom
    ((isIdempotentElem_e_add_e P c d hcd).restrictCorner (toMatrix P hcd hA)
      (toMatrix_e_add_e P hcd hA))
    (fromMatrix P hcd hA)
    (algHom_ext (fun x ↦ by
        rw [AlgHom.comp_apply, fromMatrix_scalar, AlgHom.id_apply]
        exact DFunLike.congr_fun (restrictCorner_toMatrix_comp_cornerDots P hcd hA) x)
      (fun a b ↦ by
        simp [fromMatrix, cornerUnit, val_compress, toMatrix_e_add_e, toMatrix_unitMat]))
    (AlgHom.ext fun x ↦ by
      simpa [compress] using DFunLike.congr_fun (fromMatrix_comp_toMatrix P hcd hA) x.val)

@[simp]
theorem cornerMatrixEquiv_apply (x : (isIdempotentElem_e_add_e P c d hcd).Corner) :
    cornerMatrixEquiv P hcd hA x = toMatrix P hcd hA x.val := by
  simp [cornerMatrixEquiv]

private theorem symm_cornerMatrixEquiv_apply
    (M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) k)) :
    (cornerMatrixEquiv P hcd hA).symm M = fromMatrix P hcd hA M := by
  rw [cornerMatrixEquiv, AlgEquiv.ofAlgHom_symm, AlgEquiv.ofAlgHom_apply]

private theorem val_cornerMatrixEquiv_symm_single (a b : Fin 2) :
    ((cornerMatrixEquiv P hcd hA).symm (single a b 1)).val = unitMat P hcd a b := by
  have hcol : (e ![c, d] + e ![d, c]) * unitCol P c d a = unitCol P c d a := by
    fin_cases a <;> simp [unitCol, add_mul, e_mul_e, e_pair_mul_psi_mul, (vec_ne hcd).symm]
  rw [symm_cornerMatrixEquiv_apply, fromMatrix_single, map_one, one_mul, cornerUnit,
    val_compress, unitMat, ← mul_assoc, hcol]

/-- An element of the corner is recovered from its matrix. -/
private theorem val_cornerMatrixEquiv_symm_eq {x : QuiverHeckeAlgebra P 2}
    (hx : (e ![c, d] + e ![d, c]) * x = x) {M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) k)}
    (hM : toMatrix P hcd hA x = M) : ((cornerMatrixEquiv P hcd hA).symm M).val = x := by
  rw [← hM, ← hx, ← val_compress P hcd, ← cornerMatrixEquiv_apply, AlgEquiv.symm_apply_apply]

/-- Evaluating a polynomial at the dots, in the order given by `σ`, maps to a diagonal matrix. -/
private theorem toMatrix_orderedProdEval (σ : Fin 2 → Fin 2) (p : MvPolynomial (Fin 2) k) :
    toMatrix P hcd hA (orderedProdEval (fun r ↦ y (σ r)) p) =
      Matrix.diagonal ![aeval (fun r ↦ X (σ r)) p, aeval (fun r ↦ X (σ r).rev) p] := by
  have h : (toMatrix P hcd hA ∘ fun r ↦ y (σ r)) =
      diagonalAlgHom k ∘ fun r ↦ ![X (σ r), X (σ r).rev] := by
    funext r
    simp
  have hev (a : Fin 2) : (aeval (fun r ↦ ![X (σ r), X (σ r).rev]) p) a =
      aeval (fun r ↦ ![X (σ r), X (σ r).rev] a) p :=
    comp_aeval_apply _ (Pi.evalAlgHom k (fun _ : Fin 2 ↦ MvPolynomial (Fin 2) k) a) p
  rw [AlgHom.map_orderedProdEval, h, ← AlgHom.map_orderedProdEval, orderedProdEval_eq_aeval,
    diagonalAlgHom_apply]
  congr 1
  funext a
  fin_cases a <;> simp [hev]

/-- The inverse sends `f E₁₁` to `f(y₁, y₂) e(cd)`. -/
@[simp]
theorem val_cornerMatrixEquiv_symm_single_zero_zero (p : MvPolynomial (Fin 2) k) :
    ((cornerMatrixEquiv P hcd hA).symm (single 0 0 p)).val = orderedProdEval y p * e ![c, d] := by
  refine val_cornerMatrixEquiv_symm_eq P hcd hA ?_ ?_
  · rw [← mul_assoc, ((commute_e_orderedProdEval (P := P) _ (fun r ↦ r) p).add_left
      (commute_e_orderedProdEval (P := P) _ (fun r ↦ r) p)).eq, mul_assoc, add_mul, e_mul_e,
      e_mul_e]
    simp [(vec_ne hcd).symm]
  · rw [map_mul, toMatrix_orderedProdEval P hcd hA (fun r ↦ r)]
    ext a b : 1
    fin_cases a <;> fin_cases b <;> simp [aeval_X_left_apply]

/-- The inverse sends `f E₂₂` to `f(y₂, y₁) e(dc)`. -/
@[simp]
theorem val_cornerMatrixEquiv_symm_single_one_one (p : MvPolynomial (Fin 2) k) :
    ((cornerMatrixEquiv P hcd hA).symm (single 1 1 p)).val =
      orderedProdEval (fun r ↦ y r.rev) p * e ![d, c] := by
  refine val_cornerMatrixEquiv_symm_eq P hcd hA ?_ ?_
  · rw [← mul_assoc, ((commute_e_orderedProdEval (P := P) _ Fin.rev p).add_left
      (commute_e_orderedProdEval (P := P) _ Fin.rev p)).eq, mul_assoc, add_mul, e_mul_e, e_mul_e]
    simp [vec_ne hcd]
  · rw [map_mul, toMatrix_orderedProdEval P hcd hA Fin.rev]
    ext a b : 1
    fin_cases a <;> fin_cases b <;> simp [(vec_ne hcd).symm, aeval_X_left_apply]

/-- The inverse sends `E₂₁` to `ψ₁ e(cd)`. -/
@[simp]
theorem val_cornerMatrixEquiv_symm_single_one_zero :
    ((cornerMatrixEquiv P hcd hA).symm (single 1 0 1)).val = psi 0 * e ![c, d] := by
  rw [val_cornerMatrixEquiv_symm_single, unitMat_one_zero]

/-- The inverse sends `E₁₂` to `t_cd⁻¹ ψ₁ e(dc)`. -/
@[simp]
theorem val_cornerMatrixEquiv_symm_single_zero_one :
    ((cornerMatrixEquiv P hcd hA).symm (single 0 1 1)).val =
      (↑(P.t c d hcd)⁻¹ : k) • (psi 0 * e ![d, c]) := by
  rw [val_cornerMatrixEquiv_symm_single, unitMat_zero_one]

/-- The inverse sends the scalar matrix `f` to `f(y₁, y₂) e(cd) + f(y₂, y₁) e(dc)`. -/
@[simp]
theorem val_cornerMatrixEquiv_symm_diagonal (p : MvPolynomial (Fin 2) k) :
    ((cornerMatrixEquiv P hcd hA).symm (Matrix.diagonal fun _ ↦ p)).val =
      orderedProdEval y p * e ![c, d] + orderedProdEval (fun r ↦ y r.rev) p * e ![d, c] := by
  have h : (Matrix.diagonal fun _ ↦ p : Matrix (Fin 2) (Fin 2) _) =
      single 0 0 p + single 1 1 p := by
    ext a b : 1
    fin_cases a <;> fin_cases b <;> simp
  rw [h, map_add, IsIdempotentElem.Corner.val_add, val_cornerMatrixEquiv_symm_single_zero_zero,
    val_cornerMatrixEquiv_symm_single_one_one]

/-- The map `toMatrix` is surjective. -/
theorem toMatrix_surjective : Function.Surjective (toMatrix P hcd hA) :=
  (isIdempotentElem_e_add_e P c d hcd).surjective_of_surjective_restrictCorner _
    (toMatrix_e_add_e P hcd hA) (cornerMatrixEquiv P hcd hA).surjective

/-- The kernel of `toMatrix` is generated by `1 - e(cd) - e(dc)`: the matrix algebra is the
quotient of the two-strand quiver Hecke algebra by the complementary central idempotent. -/
theorem ker_toMatrix :
    RingHom.ker (toMatrix P hcd hA :
      QuiverHeckeAlgebra P 2 →+* Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) k)) =
      Ideal.span {1 - (e ![c, d] + e ![d, c])} :=
  (isIdempotentElem_e_add_e P c d hcd).ker_eq_span_one_sub_of_injective_restrictCorner k
    (isMulCentral_e_add_e P c d) _ (toMatrix_e_add_e P hcd hA)
    (cornerMatrixEquiv P hcd hA).injective

end Corner


end TauCeti.KLR.QuiverHeckeAlgebra
