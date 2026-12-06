/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.AevalOfCommute
public import TauCeti.Data.Matrix.LiftAlgHom
public import TauCeti.RepresentationTheory.KLR.Presentation
public import TauCeti.RingTheory.Idempotents.Corner.Basic
import TauCeti.Data.Fin.VecNotation

/-!
# Two disconnected colours on two strands

Let `i ≠ j` be colours with Cartan entry `aᵢⱼ = 0`, so that `Qᵢⱼ = Qⱼᵢ` is the constant unit
`t = tᵢⱼ`. On two strands the idempotent `e(ij) + e(ji)` is central in the quiver Hecke algebra
`R₂`, and its corner is the fixed-content algebra `R(αᵢ + αⱼ)`. This file identifies that corner
with the algebra of `2 × 2` matrices over the polynomial ring `k[y₁, y₂]`:

* `f(y₁, y₂) e(ij) ↦ f(y₁, y₂) E₁₁` and `f(y₁, y₂) e(ji) ↦ f(y₂, y₁) E₂₂`;
* `ψ₁ e(ij) ↦ E₂₁` and `ψ₁ e(ji) ↦ t E₁₂`.

The map `TauCeti.KLR.QuiverHeckeAlgebra.toMatrix` is defined on all of `R₂` by the universal
property and kills the other sequence idempotents. The inverse of its restriction to the corner
is built from the matrix units `e(ij)`, `e(ji)`, `ψ₁ e(ij)` and `t⁻¹ ψ₁ e(ji)` of the corner,
together with the commuting elements `y₁ e(ij) + y₂ e(ji)` and `y₂ e(ij) + y₁ e(ji)`, which play
the role of the scalar polynomials `y₁` and `y₂`. Thus `ψ₁ e(ij)` and `t⁻¹ ψ₁ e(ji)` are mutually
inverse off-diagonal matrix units, which is what makes the projective modules `R e(ij)` and
`R e(ji)` isomorphic for disconnected colours. Neither a basis theorem nor a polynomial
representation is used, and everything holds over every commutative ring and for all parameters.

The dots are not sent to scalar matrices: `ψ₁ y₂ e(ij) = y₁ ψ₁ e(ij)`, so `y₁` acts by `y₁` on
`e(ij)` and by `y₂` on `e(ji)`. In Lean the strands are `0, 1 : Fin 2`, and `r.rev` is the strand
other than `r`.

## Main definitions

* `TauCeti.KLR.QuiverHeckeAlgebra.toMatrix`: the map `R₂ → Mat₂(k[y₁, y₂])`.
* `TauCeti.KLR.QuiverHeckeAlgebra.cornerMatrixEquiv`: `(e(ij) + e(ji)) R₂ (e(ij) + e(ji)) ≃ₐ
  Mat₂(k[y₁, y₂])`.

## Main results

* `TauCeti.KLR.QuiverHeckeAlgebra.isMulCentral_e_add_e`: `e(ij) + e(ji)` is central.
* `TauCeti.KLR.QuiverHeckeAlgebra.val_cornerMatrixEquiv_symm_single`: the inverse sends
  `f E_ab` to `f` evaluated at the commuting elements
  `TauCeti.KLR.QuiverHeckeAlgebra.pairDot r = y_r e(ij) + y_(r.rev) e(ji)` times a matrix unit.
* `TauCeti.KLR.QuiverHeckeAlgebra.toMatrix_surjective` and
  `TauCeti.KLR.QuiverHeckeAlgebra.ker_toMatrix`: `Mat₂(k[y₁, y₂])` is the quotient of `R₂` by the
  complementary central idempotent `1 - e(ij) - e(ji)`.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.1, for the quiver Hecke algebras of disconnected colours.
* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2, for the relations.
* The corner construction follows `TauCeti.RepresentationTheory.KLR.SingleColour`
  (`TauCeti.KLR.QuiverHeckeAlgebra.cornerNilHeckeEquiv`).
-/

public section

noncomputable section

open MvPolynomial Matrix

namespace TauCeti.KLR.QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k)

omit [Fintype I] [DecidableEq I] in
private theorem vec_ne {i j : I} (hij : i ≠ j) : (![i, j] : Fin 2 → I) ≠ ![j, i] :=
  fun h => hij (congrFun h 0)

/-- The only crossing of two strands. -/
private theorem eq_zero_of_two (r : Fin (2 - 1)) : r = 0 := Fin.ext (by omega)

/-- The left strand of the only crossing of two strands. -/
private theorem mk_zero_two (h : ((0 : Fin (2 - 1)) : ℕ) < 2) :
    (⟨((0 : Fin (2 - 1)) : ℕ), h⟩ : Fin 2) = 0 := (rfl)

/-- The right strand of the only crossing of two strands. -/
private theorem mk_one_two (h : ((0 : Fin (2 - 1)) : ℕ) + 1 < 2) :
    (⟨((0 : Fin (2 - 1)) : ℕ) + 1, h⟩ : Fin 2) = 1 := (rfl)

/-- The crossing of two strands exchanges the colours of a sequence idempotent. -/
private theorem psi_mul_e_two (s : Fin 2 → I) :
    psi (P := P) 0 * e s = e (s ∘ Equiv.swap 0 1) * psi 0 := by
  simpa using psi_mul_e (P := P) (n := 2) 0 s

/-- On two strands, `e(ij) + e(ji)` is central: crossings exchange its two summands. -/
theorem isMulCentral_e_add_e (i j : I) : IsMulCentral (e (P := P) ![i, j] + e ![j, i]) := by
  rw [← Set.mem_center_iff, Semigroup.mem_center_iff]
  intro a
  have ha : a ∈ Algebra.adjoin k (Set.range (e (P := P) (n := 2)) ∪ Set.range y ∪
      Set.range psi) := by
    rw [adjoin_range_e_union_range_y_union_range_psi (P := P) (n := 2)]
    exact Algebra.mem_top
  refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute ha ?_).symm.eq
  rintro _ ((⟨s, rfl⟩ | ⟨r, rfl⟩) | ⟨r, rfl⟩)
  · simp only [commute_iff_eq, mul_add, add_mul, e_mul_e]
    by_cases h₁ : s = ![i, j] <;> by_cases h₂ : s = ![j, i] <;> simp_all [eq_comm]
  · exact ((commute_y_e (P := P) r _).add_right (commute_y_e r _)).symm
  · obtain rfl := eq_zero_of_two r
    simp only [commute_iff_eq, mul_add, add_mul, psi_mul_e_two, cons_cons_comp_swap_zero_one,
      add_comm]

variable {i j : I} (hij : i ≠ j) (hA : A.cartan i j = 0)

include hij in
/-- For distinct colours, `e(ij) + e(ji)` is an idempotent. -/
theorem isIdempotentElem_e_add_e : IsIdempotentElem (e (P := P) ![i, j] + e ![j, i]) :=
  have hne := vec_ne hij
  (isIdempotentElem_e P 2 _).add (isIdempotentElem_e P 2 _) (by simp [hne, hne.symm])

/-- The image of a sequence idempotent: a diagonal matrix unit for `ij` and `ji`, and zero for
every other sequence. -/
private def matrixIdempotent (i j : I) (s : Fin 2 → I) :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) k) :=
  (if s = ![i, j] then single 0 0 1 else 0) + (if s = ![j, i] then single 1 1 1 else 0)

/-- The image of the crossing, `E₂₁ + t E₁₂`. -/
private def matrixCrossing (t : k) : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) k) :=
  single 1 0 1 + single 0 1 (C t)

include hij in
omit [Fintype I] in
private theorem matrixIdempotent_left : matrixIdempotent (k := k) i j ![i, j] = single 0 0 1 := by
  simp [matrixIdempotent, hij]

include hij in
omit [Fintype I] in
private theorem matrixIdempotent_right : matrixIdempotent (k := k) i j ![j, i] = single 1 1 1 := by
  simp [matrixIdempotent, hij]

omit [Fintype I] in
private theorem matrixIdempotent_of_ne {s : Fin 2 → I} (h₁ : s ≠ ![i, j]) (h₂ : s ≠ ![j, i]) :
    matrixIdempotent (k := k) i j s = 0 := by
  simp [matrixIdempotent, h₁, h₂]

omit [Fintype I] [DecidableEq I] in
/-- Every two-strand sequence is `ij`, `ji` or neither. -/
private theorem trichotomy (s : Fin 2 → I) :
    s = ![i, j] ∨ s = ![j, i] ∨ (s ≠ ![i, j] ∧ s ≠ ![j, i]) := by
  tauto

include hij in
omit [Fintype I] in
private theorem matrixIdempotent_mul (s s' : Fin 2 → I) :
    matrixIdempotent (k := k) i j s * matrixIdempotent i j s' =
      if s = s' then matrixIdempotent i j s else 0 := by
  rcases trichotomy (i := i) (j := j) s with rfl | rfl | ⟨h₁, h₂⟩ <;>
  rcases trichotomy (i := i) (j := j) s' with rfl | rfl | ⟨h₃, h₄⟩ <;>
  simp [matrixIdempotent_left hij, matrixIdempotent_right hij, matrixIdempotent_of_ne, *,
    Ne.symm, (vec_ne hij).symm]

omit [DecidableEq I] in
private theorem sum_matrixIdempotent [DecidableEq I] :
    ∑ s, matrixIdempotent (k := k) i j s = 1 := by
  simp only [matrixIdempotent, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp

include hij in
omit [Fintype I] in
private theorem diagonal_mul_matrixIdempotent (d : Fin 2 → MvPolynomial (Fin 2) k)
    (s : Fin 2 → I) :
    diagonal d * matrixIdempotent i j s = matrixIdempotent i j s * diagonal d := by
  rcases trichotomy (i := i) (j := j) s with rfl | rfl | ⟨h₁, h₂⟩
  · rw [matrixIdempotent_left hij]
    refine Matrix.ext fun a b => ?_
    fin_cases a <;> fin_cases b <;> simp
  · rw [matrixIdempotent_right hij]
    refine Matrix.ext fun a b => ?_
    fin_cases a <;> fin_cases b <;> simp
  · simp [matrixIdempotent_of_ne h₁ h₂]

include hij in
omit [Fintype I] in
private theorem matrixCrossing_mul_matrixIdempotent (t : k) (s : Fin 2 → I) :
    matrixCrossing t * matrixIdempotent i j s =
      matrixIdempotent i j (s ∘ Equiv.swap 0 1) * matrixCrossing t := by
  rcases trichotomy (i := i) (j := j) s with rfl | rfl | ⟨h₁, h₂⟩
  · rw [cons_cons_comp_swap_zero_one, matrixIdempotent_left hij, matrixIdempotent_right hij]
    refine Matrix.ext fun a b => ?_
    fin_cases a <;> fin_cases b <;> simp [matrixCrossing]
  · rw [cons_cons_comp_swap_zero_one, matrixIdempotent_left hij, matrixIdempotent_right hij]
    refine Matrix.ext fun a b => ?_
    fin_cases a <;> fin_cases b <;> simp [matrixCrossing]
  · rw [matrixIdempotent_of_ne h₁ h₂, matrixIdempotent_of_ne
      (by rwa [Ne, comp_swap_zero_one_eq_iff]) (by rwa [Ne, comp_swap_zero_one_eq_iff])]
    simp

include hij in
omit [Fintype I] in
/-- The crossing exchanges the two diagonal dot matrices. -/
private theorem matrixCrossing_mul_dot (t : k) (s : Fin 2 → I) (r : Fin 2) :
    matrixCrossing t * diagonal ![X r, X r.rev] * matrixIdempotent i j s =
      diagonal ![X r.rev, X r] * matrixCrossing t * matrixIdempotent i j s := by
  rcases trichotomy (i := i) (j := j) s with rfl | rfl | ⟨h₁, h₂⟩
  · rw [matrixIdempotent_left hij]
    refine Matrix.ext fun a b => ?_
    fin_cases a <;> fin_cases b <;> simp [matrixCrossing, add_mul, mul_add, mul_comm]
  · rw [matrixIdempotent_right hij]
    refine Matrix.ext fun a b => ?_
    fin_cases a <;> fin_cases b <;> simp [matrixCrossing, add_mul, mul_add, mul_comm]
  · simp [matrixIdempotent_of_ne h₁ h₂]

include hij in
omit [Fintype I] in
/-- The equal-colour correction of the dot–crossing relations vanishes, since `ij` and `ji` have
distinct colours. -/
private theorem ite_mul_matrixIdempotent (s : Fin 2 → I) :
    (if s 0 = s 1 then (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) k)) else 0) *
      matrixIdempotent i j s = 0 := by
  rcases trichotomy (i := i) (j := j) s with rfl | rfl | ⟨h₁, h₂⟩
  · simp [hij]
  · simp [hij.symm]
  · simp [matrixIdempotent_of_ne h₁ h₂]

include hA in
omit [Fintype I] in
/-- The squared crossing is the constant `t` on `ij` and on `ji`. -/
private theorem matrixCrossing_mul_self (s : Fin 2 → I) :
    matrixCrossing (P.t i j hij : k) * matrixCrossing (P.t i j hij : k) *
        matrixIdempotent i j s =
      orderedProdEval ![diagonal ![X 0, X (0 : Fin 2).rev], diagonal ![X 1, X (1 : Fin 2).rev]]
          (P.Q (s 0) (s 1)) * matrixIdempotent i j s := by
  rcases trichotomy (i := i) (j := j) s with rfl | rfl | ⟨h₁, h₂⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [matrixIdempotent_left hij, P.Q_of_cartan_eq_zero hij hA]
    refine Matrix.ext fun a b => ?_
    fin_cases a <;> fin_cases b <;> simp [matrixCrossing, algebraMap_eq_diagonal, add_mul, mul_add]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [matrixIdempotent_right hij, P.Q_of_cartan_eq_zero hij.symm ((A.zero_comm i j).mp hA),
      P.t_symm i j hij hA]
    refine Matrix.ext fun a b => ?_
    fin_cases a <;> fin_cases b <;> simp [matrixCrossing, algebraMap_eq_diagonal, add_mul, mul_add]
  · simp [matrixIdempotent_of_ne h₁ h₂]

include hA in
/-- The images of the generators of `R₂` in `Mat₂(k[y₁, y₂])` satisfy the relations. -/
private theorem toMatrixRelations :
    Relations (P := P) (n := 2) (matrixIdempotent i j) (fun r => diagonal ![X r, X r.rev])
      (fun _ => matrixCrossing (P.t i j hij : k)) where
  idempotents := matrixIdempotent_mul hij
  sum_idempotents := sum_matrixIdempotent
  dot_idempotent _ := diagonal_mul_matrixIdempotent hij _
  crossing_idempotent r s := by
    obtain rfl := eq_zero_of_two r
    simpa [mk_zero_two, mk_one_two] using matrixCrossing_mul_matrixIdempotent hij _ s
  dots _ _ := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    simp_rw [mul_comm]
  distant_dot r s h₀ h₁ := by omega
  distant_crossing h := by omega
  psi_mul_y r s := by
    obtain rfl := eq_zero_of_two r
    rw [mk_zero_two, mk_one_two, add_mul, ite_mul_matrixIdempotent hij, add_zero,
      matrixCrossing_mul_dot hij]
    simp
  y_mul_psi r s := by
    obtain rfl := eq_zero_of_two r
    rw [mk_zero_two, mk_one_two, add_mul, ite_mul_matrixIdempotent hij, add_zero,
      matrixCrossing_mul_dot hij]
    simp
  quadratic r s := by
    obtain rfl := eq_zero_of_two r
    simpa [mk_zero_two, mk_one_two] using matrixCrossing_mul_self P hij hA s
  braid h _ := by omega

/-- The map from the two-strand quiver Hecke algebra of a pair of disconnected colours `i ≠ j`
to `2 × 2` matrices over `k[y₁, y₂]`. It sends `e(ij)` and `e(ji)` to the diagonal matrix units and
kills every other sequence idempotent, sends the dot `y r` to the diagonal matrix with entries
`X r` and `X r.rev`, and sends the crossing to `E₂₁ + t E₁₂` with `t = tᵢⱼ`. -/
def toMatrix : QuiverHeckeAlgebra P 2 →ₐ[k] Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) k) :=
  lift _ _ _ (toMatrixRelations P hij hA)

@[simp]
theorem toMatrix_e (s : Fin 2 → I) :
    toMatrix P hij hA (e s) =
      (if s = ![i, j] then single 0 0 1 else 0) + (if s = ![j, i] then single 1 1 1 else 0) :=
  lift_e _ s

@[simp]
theorem toMatrix_y (r : Fin 2) : toMatrix P hij hA (y r) = diagonal ![X r, X r.rev] :=
  lift_y _ r

@[simp]
theorem toMatrix_psi (r : Fin (2 - 1)) :
    toMatrix P hij hA (psi r) = single 1 0 1 + single 0 1 (C (P.t i j hij : k)) :=
  lift_psi _ r

/-- The central idempotent `e(ij) + e(ji)` goes to the unit matrix. -/
theorem toMatrix_e_add_e : toMatrix P hij hA (e ![i, j] + e ![j, i]) = 1 := by
  have hne := vec_ne hij
  ext a b
  fin_cases a <;> fin_cases b <;> simp [hne, hne.symm]

/-! ### The inverse on the corner -/

section Inverse

/-- Moving a sequence idempotent to the right of the crossing. -/
private theorem e_mul_psi_mul (s : Fin 2 → I) (x : QuiverHeckeAlgebra P 2) :
    e s * (psi 0 * x) = psi 0 * (e (s ∘ Equiv.swap 0 1) * x) := by
  have hss : s ∘ Equiv.swap 0 1 ∘ Equiv.swap 0 1 = s := by
    funext r
    simp
  have h := psi_mul_e_two P (s ∘ Equiv.swap 0 1)
  rw [Function.comp_assoc, hss] at h
  rw [← mul_assoc, ← h, mul_assoc]

private theorem e_mul_y_mul (s : Fin 2 → I) (r : Fin 2) (x : QuiverHeckeAlgebra P 2) :
    e s * (y r * x) = y r * (e s * x) := by
  rw [← mul_assoc, ← mul_assoc, (commute_y_e r s).eq]

/-- A crossing moves a dot to the other strand on a sequence with distinct colours. -/
private theorem psi_mul_y_mul_e {s : Fin 2 → I} (hs : s 0 ≠ s 1) (r : Fin 2) :
    psi (P := P) 0 * (y r * e s) = y r.rev * (psi 0 * e s) := by
  fin_cases r
  · have h := y_mul_psi (P := P) (n := 2) 0 s
    simp only [mk_zero_two, mk_one_two, hs, ite_false, add_zero] at h
    simpa [mul_assoc] using h.symm
  · have h := psi_mul_y (P := P) (n := 2) 0 s
    simp only [mk_zero_two, mk_one_two, hs, ite_false, add_zero] at h
    simpa [mul_assoc] using h

include hA in
/-- A squared crossing on `ij` or `ji` is the unit `t`. -/
private theorem psi_mul_psi_mul_e {s : Fin 2 → I} (hs : s = ![i, j] ∨ s = ![j, i]) :
    psi (P := P) 0 * (psi 0 * e s) = (P.t i j hij : k) • e s := by
  have hQ : P.Q (s 0) (s 1) = C (P.t i j hij : k) := by
    rcases hs with rfl | rfl
    · exact P.Q_of_cartan_eq_zero hij hA
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [P.Q_of_cartan_eq_zero hij.symm ((A.zero_comm i j).mp hA), P.t_symm i j hij hA]
  have h := psi_mul_self_mul_e (P := P) (n := 2) 0 s
  simp only [mk_zero_two, mk_one_two, hQ, orderedProdEval_C] at h
  rw [← mul_assoc, h, Algebra.smul_def]

/-- The matrix units of the corner, as elements of `R₂`: `e(ij)`, `e(ji)`, `ψ₁ e(ij)` and
`t⁻¹ ψ₁ e(ji)`. -/
private def unitR (a b : Fin 2) : QuiverHeckeAlgebra P 2 :=
  ![![e ![i, j], (↑(P.t i j hij)⁻¹ : k) • (psi 0 * e ![j, i])],
    ![psi 0 * e ![i, j], e ![j, i]]] a b

include hA in
private theorem unitR_mul_unitR (a b c d : Fin 2) :
    unitR P hij a b * unitR P hij c d = if b = c then unitR P hij a d else 0 := by
  have hne := vec_ne hij
  have h₁ := psi_mul_psi_mul_e P hij hA (s := ![i, j]) (.inl rfl)
  have h₂ := psi_mul_psi_mul_e P hij hA (s := ![j, i]) (.inr rfl)
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [unitR, mul_assoc, e_mul_psi_mul, hne, hne.symm, h₁, h₂, smul_smul]

/-- The dot on strand `r` of `ij` together with the dot on the other strand of `ji`: the element
corresponding to the scalar matrix `y_r`. -/
def pairDot (i j : I) (r : Fin 2) : QuiverHeckeAlgebra P 2 :=
  y r * e ![i, j] + y r.rev * e ![j, i]

/-- The defining formula `pairDot r = y_r e(ij) + y_(r.rev) e(ji)`. -/
theorem pairDot_def (i j : I) (r : Fin 2) :
    pairDot P i j r = y r * e ![i, j] + y r.rev * e ![j, i] :=
  (rfl)

private theorem pairDot_mul_unitR (r a b : Fin 2) :
    pairDot P i j r * unitR P hij a b = unitR P hij a b * pairDot P i j r := by
  have hne := vec_ne hij
  have h₁ := psi_mul_y_mul_e P (s := ![i, j]) (by simpa using hij)
  have h₂ := psi_mul_y_mul_e P (s := ![j, i]) (by simpa using hij.symm)
  fin_cases a <;> fin_cases b <;>
    simp [unitR, pairDot, mul_assoc, add_mul, mul_add, e_mul_psi_mul, e_mul_y_mul, hne, hne.symm,
      h₁, h₂]

/-- The elements `pairDot r` commute with each other. -/
theorem commute_pairDot (i j : I) (r s : Fin 2) :
    Commute (pairDot P i j r) (pairDot P i j s) := by
  have he (s t : Fin 2 → I) : Commute (e (P := P) s) (e t) := by
    by_cases h : s = t
    · exact h ▸ Commute.refl _
    · simp [commute_iff_eq, h, Ne.symm h]
  have hye (r r' : Fin 2) (s t : Fin 2 → I) : Commute (y (P := P) r * e s) (y r' * e t) :=
    ((commute_y r r').mul_right (commute_y_e r t)).mul_left
      ((commute_y_e r' s).symm.mul_right (he s t))
  rw [pairDot_def, pairDot_def]
  exact ((hye ..).add_right (hye ..)).add_left ((hye ..).add_right (hye ..))

/-- Evaluation of a polynomial at the commuting elements `pairDot r`. -/
private abbrev pairDotEval (i j : I) : MvPolynomial (Fin 2) k →ₐ[k] QuiverHeckeAlgebra P 2 :=
  aevalOfCommute (pairDot P i j) (commute_pairDot P i j)

private theorem commute_pairDotEval_unitR (f : MvPolynomial (Fin 2) k) (a b : Fin 2) :
    Commute (pairDotEval P i j f) (unitR P hij a b) :=
  (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (aevalOfCommute_mem_adjoin _ _ f)
    (by rintro _ ⟨r, rfl⟩; exact (pairDot_mul_unitR P hij r a b).symm)).symm

/-- The compression of `R₂` onto the corner of `e(ij) + e(ji)`. -/
private abbrev compress : QuiverHeckeAlgebra P 2 →ₐ[k] (isIdempotentElem_e_add_e P hij).Corner :=
  (isIdempotentElem_e_add_e P hij).compressAlgHom k (isMulCentral_e_add_e P i j)

include hA in
/-- The inverse of `cornerMatrixEquiv`, from the matrix units `unitR` of the corner. -/
private def ofMatrix :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) k) →ₐ[k]
      (isIdempotentElem_e_add_e P hij).Corner :=
  Matrix.liftAlgHom ((compress P hij).comp (pairDotEval P i j))
    (fun a b => compress P hij (unitR P hij a b))
    (fun a b c d => by rw [← map_mul, unitR_mul_unitR P hij hA]; split_ifs <;> simp)
    (by
      rw [Fin.sum_univ_two, ← map_add]
      exact (isIdempotentElem_e_add_e P hij).compressAlgHom_self k _)
    (fun f a b => by
      rw [AlgHom.comp_apply]
      exact (commute_pairDotEval_unitR P hij f a b).map _)

private theorem ofMatrix_single (a b : Fin 2) (f : MvPolynomial (Fin 2) k) :
    ofMatrix P hij hA (single a b f) = compress P hij (pairDotEval P i j f * unitR P hij a b) := by
  simp [ofMatrix]

/-- `ofMatrix` on a sum of two matrices with a single nonzero entry. -/
private theorem ofMatrix_single_add_single (a b c d : Fin 2) (f g : MvPolynomial (Fin 2) k) :
    ofMatrix P hij hA (single a b f + single c d g) = compress P hij
      (pairDotEval P i j f * unitR P hij a b + pairDotEval P i j g * unitR P hij c d) := by
  rw [map_add, ofMatrix_single, ofMatrix_single, map_add]

private theorem toMatrix_pairDotEval (f : MvPolynomial (Fin 2) k) :
    toMatrix P hij hA (pairDotEval P i j f) = diagonal fun _ => f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [algHom_C, AlgHom.commutes, algebraMap_eq_diagonal, Pi.algebraMap_def,
      MvPolynomial.algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, hp, hq, diagonal_add]
  | mul_X p r hp =>
    rw [map_mul, map_mul, hp, aevalOfCommute_X]
    have hne := vec_ne hij
    simp only [pairDot, map_add, map_mul, toMatrix_y, toMatrix_e]
    refine Matrix.ext fun a b => ?_
    fin_cases a <;> fin_cases b <;> simp [hne, hne.symm, Matrix.mul_apply, Fin.sum_univ_two]

private theorem toMatrix_unitR (a b : Fin 2) :
    toMatrix P hij hA (unitR P hij a b) = single a b 1 := by
  have hne := vec_ne hij
  refine Matrix.ext fun c d => ?_
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [unitR, hne, hne.symm, Matrix.mul_apply, Fin.sum_univ_two, MvPolynomial.smul_eq_C_mul,
      ← MvPolynomial.C_mul]

/-- Compressing `x` agrees with compressing `x (e(ij) + e(ji))`. -/
private theorem compress_mul_e_add_e (x : QuiverHeckeAlgebra P 2) :
    compress P hij (x * (e ![i, j] + e ![j, i])) = compress P hij x := by
  rw [map_mul, IsIdempotentElem.compressAlgHom_self, mul_one]

private theorem ofMatrix_toMatrix_compress (x : QuiverHeckeAlgebra P 2) :
    ofMatrix P hij hA (toMatrix P hij hA x) = compress P hij x := by
  have hne := vec_ne hij
  suffices h : (ofMatrix P hij hA).comp (toMatrix P hij hA) = compress P hij from
    DFunLike.congr_fun h x
  refine hom_ext (fun s => ?_) (fun r => ?_) (fun r => ?_)
  · rcases trichotomy (i := i) (j := j) s with rfl | rfl | ⟨h₁, h₂⟩
    · simp [ofMatrix_single, unitR, hne]
    · simp [ofMatrix_single, unitR, hne.symm]
    · rw [AlgHom.comp_apply, toMatrix_e, ← compress_mul_e_add_e P hij]
      simp [mul_add, h₁, h₂]
  · rw [AlgHom.comp_apply, toMatrix_y, ← sum_single_eq_diagonal, Fin.sum_univ_two,
      ofMatrix_single_add_single, ← compress_mul_e_add_e P hij (y r)]
    congr 1
    simp [unitR, pairDot, aevalOfCommute_X, add_mul, mul_add, mul_assoc, e_mul_e, hne, hne.symm]
  · rw [AlgHom.comp_apply, toMatrix_psi, ofMatrix_single_add_single,
      ← compress_mul_e_add_e P hij (psi r), eq_zero_of_two r]
    congr 1
    simp [unitR, mul_add, Algebra.smul_def, ← mul_assoc, ← map_mul]

/-- On two strands, the corner `(e(ij) + e(ji)) R₂ (e(ij) + e(ji))` of a pair of disconnected
colours, which is the fixed-content algebra `R(αᵢ + αⱼ)`, is the algebra of `2 × 2` matrices over
`k[y₁, y₂]`. -/
def cornerMatrixEquiv :
    (isIdempotentElem_e_add_e P hij).Corner ≃ₐ[k] Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) k) :=
  AlgEquiv.ofAlgHom
    ((isIdempotentElem_e_add_e P hij).restrictCorner (toMatrix P hij hA)
      (toMatrix_e_add_e P hij hA))
    (ofMatrix P hij hA)
    (Matrix.algHom_ext fun a b f => by
      rw [AlgHom.comp_apply, ofMatrix_single, IsIdempotentElem.restrictCorner_compressAlgHom]
      ext c d
      simp [toMatrix_pairDotEval, toMatrix_unitR, single_apply])
    (AlgHom.ext fun x => by
      rw [AlgHom.comp_apply, IsIdempotentElem.restrictCorner_apply, ofMatrix_toMatrix_compress,
        IsIdempotentElem.compressAlgHom_val, AlgHom.id_apply])

@[simp]
theorem cornerMatrixEquiv_apply (x : (isIdempotentElem_e_add_e P hij).Corner) :
    cornerMatrixEquiv P hij hA x = toMatrix P hij hA x.val := by
  simp [cornerMatrixEquiv]

private theorem cornerMatrixEquiv_symm_apply (M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) k)) :
    (cornerMatrixEquiv P hij hA).symm M = ofMatrix P hij hA M := by
  rw [cornerMatrixEquiv, AlgEquiv.ofAlgHom_symm_apply]

/-- The idempotent `e(ij) + e(ji)` is the sum of the diagonal matrix units `unitR`. -/
private theorem e_add_e_eq_unitR : e ![i, j] + e ![j, i] = unitR P hij 0 0 + unitR P hij 1 1 := by
  simp [unitR]

include hA in
/-- The idempotent `e(ij) + e(ji)` is a left unit for the matrix units `unitR`. -/
private theorem e_add_e_mul_unitR (a b : Fin 2) :
    (e ![i, j] + e ![j, i]) * unitR P hij a b = unitR P hij a b := by
  rw [e_add_e_eq_unitR P hij, add_mul, unitR_mul_unitR P hij hA, unitR_mul_unitR P hij hA]
  fin_cases a <;> simp

/-- A matrix with a single nonzero entry `f` at `(a, b)` corresponds to the evaluation of `f` at the
elements `pairDot r` times the matrix unit `e(ij)`, `t⁻¹ ψ₁ e(ji)`, `ψ₁ e(ij)` or `e(ji)`. -/
theorem val_cornerMatrixEquiv_symm_single (a b : Fin 2) (f : MvPolynomial (Fin 2) k) :
    ((cornerMatrixEquiv P hij hA).symm (single a b f)).val =
      aevalOfCommute (pairDot P i j) (commute_pairDot P i j) f *
        ![![e ![i, j], (↑(P.t i j hij)⁻¹ : k) • (psi 0 * e ![j, i])],
          ![psi 0 * e ![i, j], e ![j, i]]] a b := by
  have hc : Commute (pairDotEval P i j f) (e ![i, j] + e ![j, i]) := by
    rw [e_add_e_eq_unitR P hij]
    exact (commute_pairDotEval_unitR P hij f 0 0).add_right (commute_pairDotEval_unitR P hij f 1 1)
  rw [cornerMatrixEquiv_symm_apply, ofMatrix_single, IsIdempotentElem.val_compressAlgHom,
    ← mul_assoc, ← hc.eq, mul_assoc, e_add_e_mul_unitR P hij hA, unitR]

/-- The matrix units of `Mat₂(k[y₁, y₂])` correspond to `e(ij)`, `t⁻¹ ψ₁ e(ji)`, `ψ₁ e(ij)` and
`e(ji)` in the corner. -/
theorem val_cornerMatrixEquiv_symm_single_one (a b : Fin 2) :
    ((cornerMatrixEquiv P hij hA).symm (single a b 1)).val =
      ![![e ![i, j], (↑(P.t i j hij)⁻¹ : k) • (psi 0 * e ![j, i])],
        ![psi 0 * e ![i, j], e ![j, i]]] a b := by
  have hne := vec_ne hij
  rw [cornerMatrixEquiv_symm_apply, ofMatrix_single, map_one, one_mul,
    IsIdempotentElem.val_compressAlgHom]
  fin_cases a <;> fin_cases b <;> simp [unitR, add_mul, e_mul_psi_mul, hne, hne.symm]

/-- The scalar matrix `y_r` corresponds to `y_r e(ij) + y_(r.rev) e(ji)` in the corner. -/
theorem val_cornerMatrixEquiv_symm_diagonal_X (r : Fin 2) :
    ((cornerMatrixEquiv P hij hA).symm (diagonal fun _ => X r)).val =
      y r * e ![i, j] + y r.rev * e ![j, i] := by
  have hne := vec_ne hij
  rw [cornerMatrixEquiv_symm_apply, ← sum_single_eq_diagonal, Fin.sum_univ_two,
    ofMatrix_single_add_single, IsIdempotentElem.val_compressAlgHom]
  simp [unitR, pairDot, aevalOfCommute_X, add_mul, mul_add, mul_assoc, e_mul_y_mul, hne, hne.symm]

/-- The map `toMatrix` is surjective. -/
theorem toMatrix_surjective : Function.Surjective (toMatrix P hij hA) :=
  (isIdempotentElem_e_add_e P hij).surjective_of_surjective_restrictCorner _
    (toMatrix_e_add_e P hij hA) (cornerMatrixEquiv P hij hA).surjective

/-- The kernel of `toMatrix` is generated by `1 - e(ij) - e(ji)`: the matrix algebra is the quotient
of the two-strand quiver Hecke algebra by the complementary central idempotent. -/
theorem ker_toMatrix :
    RingHom.ker (toMatrix P hij hA) = Ideal.span {1 - (e ![i, j] + e ![j, i])} :=
  (isIdempotentElem_e_add_e P hij).ker_eq_span_one_sub_of_injective_restrictCorner k
    (isMulCentral_e_add_e P i j) _ (toMatrix_e_add_e P hij hA)
    (cornerMatrixEquiv P hij hA).injective

end Inverse

end TauCeti.KLR.QuiverHeckeAlgebra
