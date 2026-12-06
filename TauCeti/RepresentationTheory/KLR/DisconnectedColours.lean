/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Presentation
public import TauCeti.RingTheory.Idempotents.Corner.Basic
public import TauCeti.Data.Matrix.Lift

/-!
# Two disconnected colours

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

## Main definitions

* `TauCeti.KLR.QuiverHeckeAlgebra.toMatrix`: the map `R₂ → M₂(k[y₁, y₂])` above.
* `TauCeti.KLR.QuiverHeckeAlgebra.cornerMatrixEquiv`:
  `(e(cd) + e(dc)) R₂ (e(cd) + e(dc)) ≃ₐ M₂(k[y₁, y₂])`.

## Main results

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
  rw [← Set.mem_center_iff, Semigroup.mem_center_iff]
  intro a
  have ha : a ∈ Algebra.adjoin k (Set.range (e (P := P) (n := 2)) ∪ Set.range y ∪
      Set.range psi) := by
    rw [adjoin_range_e_union_range_y_union_range_psi]
    exact Algebra.mem_top
  refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute ha ?_).symm.eq
  rintro _ ((⟨j, rfl⟩ | ⟨r, rfl⟩) | ⟨r, rfl⟩)
  · exact ((commute_e j _).add_right (commute_e j _)).symm
  · exact ((commute_y_e r _).add_right (commute_y_e r _)).symm
  · obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) _ _
    rw [commute_iff_eq, add_mul, mul_add, psi_mul_e_pair, psi_mul_e_pair, add_comm]

end Idempotent

variable (hcd : c ≠ d) (hA : A.cartan c d = 0)

/-- The generator images of `toMatrix`. -/
private def matrixIdempotent (c d : I) (i : Fin 2 → I) :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) k) :=
  if i = ![c, d] then single 0 0 1 else if i = ![d, c] then single 1 1 1 else 0

private def matrixDot (r : Fin 2) : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) k) :=
  diagonal ![X r, X r.rev]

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
  rw [add_mul, ite_mul_matrixIdempotent hcd, add_zero, matrixCrossing_mul_matrixDot]
  -- `Fin.rev 1` reduces to `0`.
  rfl

omit [Fintype I] in
private theorem matrixDot_mul_matrixCrossing_mul_matrixIdempotent (i : Fin 2 → I) :
    matrixDot 1 * matrixCrossing P hcd * matrixIdempotent c d i =
      (matrixCrossing P hcd * matrixDot 0 + if i 0 = i 1 then 1 else 0) *
        matrixIdempotent c d i := by
  rw [add_mul, ite_mul_matrixIdempotent hcd, add_zero, matrixCrossing_mul_matrixDot]
  -- `Fin.rev 1` reduces to `0`.
  rfl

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
      P.Q_of_cartan_eq_zero hcd.symm ((A.zero_comm c d).mp hA), orderedProdEval_C,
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
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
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
theorem toMatrix_y (r : Fin 2) : toMatrix P hcd hA (y r) = diagonal ![X r, X r.rev] :=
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

/-- Pushing a sequence idempotent past a dot. -/
private theorem e_mul_y_mul (i : Fin 2 → I) (r : Fin 2) (z : QuiverHeckeAlgebra P 2) :
    e i * (y r * z) = y r * (e i * z) := by
  rw [← mul_assoc, ← (commute_y_e r i).eq, mul_assoc]

private theorem e_pair_mul_psi_mul (c d : I) (z : QuiverHeckeAlgebra P 2) :
    e ![c, d] * (psi 0 * z) = psi 0 * (e ![d, c] * z) := by
  rw [← mul_assoc, ← psi_mul_e_pair, mul_assoc]

/-- A crossing of two different colours exchanges the dots. -/
private theorem psi_mul_y_mul_e {i : Fin 2 → I} (hi : i 0 ≠ i 1) (r : Fin 2) :
    psi (P := P) 0 * (y r * e i) = y r.rev * (psi 0 * e i) := by
  fin_cases r
  · have h := y_mul_psi (P := P) (n := 2) 0 i
    simp only [Fin.isValue, Fin.val_zero, zero_add, Fin.mk_one, Fin.zero_eta, hi, ite_false,
      add_zero, mul_assoc] at h
    simpa [mul_assoc] using h.symm
  · have h := psi_mul_y (P := P) (n := 2) 0 i
    simp only [Fin.isValue, Fin.val_zero, zero_add, Fin.mk_one, Fin.zero_eta, hi, ite_false,
      add_zero, mul_assoc] at h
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
    (by simpa using hcd.symm) (by simpa using (A.zero_comm c d).mp hA), Algebra.smul_def]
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
    simp [dotPair, unitCol, add_mul, mul_assoc, e_mul_e, (vec_ne hcd).symm, e_mul_y_mul,
      e_pair_mul_psi_mul, psi_mul_y_mul_e P (i := ![c, d]) (by simpa using hcd)]

private theorem unitRow_mul_dotPair (r b : Fin 2) :
    unitRow P hcd b * dotPair P c d r = y r * e ![c, d] * unitRow P hcd b := by
  fin_cases b <;>
    simp [dotPair, unitRow, mul_add, mul_assoc, e_mul_e, hcd, e_mul_y_mul,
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

private theorem commute_y_mul_e (r s : Fin 2) (i j : Fin 2 → I) :
    Commute (y (P := P) r * e i) (y s * e j) := by
  exact ((commute_y r s).mul_right (commute_y_e r j)).mul_left
    (((commute_y_e s i).symm).mul_right (commute_e i j))

private theorem commute_dotPair (r s : Fin 2) : Commute (dotPair P c d r) (dotPair P c d s) := by
  unfold dotPair
  exact ((commute_y_mul_e P _ _ _ _).add_right (commute_y_mul_e P _ _ _ _)).add_left
    ((commute_y_mul_e P _ _ _ _).add_right (commute_y_mul_e P _ _ _ _))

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
  liftOfMatrixUnits (cornerDots P hcd) (cornerUnit P hcd) (cornerUnit_mul P hcd hA)
    (sum_cornerUnit P hcd hA) (commute_cornerDots_cornerUnit P hcd)

private theorem fromMatrix_single (a b : Fin 2) (p : MvPolynomial (Fin 2) k) :
    fromMatrix P hcd hA (single a b p) = cornerDots P hcd p * cornerUnit P hcd a b :=
  liftOfMatrixUnits_single _ _ _ _ _ a b p

private theorem fromMatrix_scalar (p : MvPolynomial (Fin 2) k) :
    fromMatrix P hcd hA (scalar (Fin 2) p) = cornerDots P hcd p :=
  liftOfMatrixUnits_scalar _ _ _ _ _ p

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
  · have hdiag : diagonal ![X r, X r.rev] =
        single 0 0 (X r) + single 1 1 (X r.rev : MvPolynomial (Fin 2) k) := by
      ext i j : 1
      fin_cases i <;> fin_cases j <;> simp
    have key : dotPair P c d r * unitMat P hcd 0 0 + dotPair P c d r.rev * unitMat P hcd 1 1 =
        y r * (e ![c, d] + e ![d, c]) := by
      simp [unitMat_zero_zero, unitMat_one_one P hcd hA, dotPair, add_mul, mul_add, mul_assoc,
        e_mul_e, vec_ne hcd, (vec_ne hcd).symm]
    rw [AlgHom.comp_apply, toMatrix_y, hdiag, map_add, fromMatrix_single, fromMatrix_single,
      cornerDots_X, cornerDots_X, cornerUnit, cornerUnit, ← map_mul, ← map_mul, ← map_add, key,
      map_mul, compress_e_add_e, mul_one]
  · obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) _ _
    have key : unitMat P hcd 1 0 + (P.t c d hcd : k) • unitMat P hcd 0 1 =
        psi 0 * (e ![c, d] + e ![d, c]) := by
      simp [unitMat_one_zero, unitMat_zero_one, smul_smul, mul_add]
    rw [AlgHom.comp_apply, toMatrix_psi, map_add, fromMatrix_single, fromMatrix_single, map_one,
      one_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, ← Algebra.smul_def, cornerUnit,
      cornerUnit, ← map_smul, ← map_add, key, map_mul, compress_e_add_e, mul_one]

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
      diagonal ![aeval (fun r ↦ X (σ r)) p, aeval (fun r ↦ X (σ r).rev) p] := by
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

/-- Sequence idempotents commute with polynomials in the dots. -/
private theorem commute_e_orderedProdEval (i : Fin 2 → I) (σ : Fin 2 → Fin 2)
    (p : MvPolynomial (Fin 2) k) :
    Commute (e i) (orderedProdEval (fun r ↦ y (P := P) (σ r)) p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial d a =>
    rw [orderedProdEval_monomial]
    refine (Commute.list_prod_right _ _ fun z hz ↦ ?_).smul_right a
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hz
    exact ((commute_y_e _ i).symm.pow_right _)
  | add p q hp hq =>
    rw [map_add]
    exact hp.add_right hq

/-- The inverse sends `f E₁₁` to `f(y₁, y₂) e(cd)`. -/
@[simp]
theorem val_cornerMatrixEquiv_symm_single_zero_zero (p : MvPolynomial (Fin 2) k) :
    ((cornerMatrixEquiv P hcd hA).symm (single 0 0 p)).val = orderedProdEval y p * e ![c, d] := by
  refine val_cornerMatrixEquiv_symm_eq P hcd hA ?_ ?_
  · rw [← mul_assoc, ((commute_e_orderedProdEval P _ (fun r ↦ r) p).add_left
      (commute_e_orderedProdEval P _ (fun r ↦ r) p)).eq, mul_assoc, add_mul, e_mul_e, e_mul_e]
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
  · rw [← mul_assoc, ((commute_e_orderedProdEval P _ Fin.rev p).add_left
      (commute_e_orderedProdEval P _ Fin.rev p)).eq, mul_assoc, add_mul, e_mul_e, e_mul_e]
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
    ((cornerMatrixEquiv P hcd hA).symm (diagonal fun _ ↦ p)).val =
      orderedProdEval y p * e ![c, d] + orderedProdEval (fun r ↦ y r.rev) p * e ![d, c] := by
  have h : (diagonal fun _ ↦ p : Matrix (Fin 2) (Fin 2) _) = single 0 0 p + single 1 1 p := by
    ext a b : 1
    fin_cases a <;> fin_cases b <;> simp
  rw [h, map_add, IsIdempotentElem.Corner.val_add, val_cornerMatrixEquiv_symm_single_zero_zero,
    val_cornerMatrixEquiv_symm_single_one_one]

/-- The inverse sends the scalar matrix `y_r` to `y_r e(cd) + y_{3-r} e(dc)`. -/
theorem val_cornerMatrixEquiv_symm_diagonal_X (r : Fin 2) :
    ((cornerMatrixEquiv P hcd hA).symm (diagonal fun _ ↦ X r)).val =
      y r * e ![c, d] + y r.rev * e ![d, c] := by
  rw [val_cornerMatrixEquiv_symm_diagonal, orderedProdEval_X, orderedProdEval_X]

/-- The map `toMatrix` is surjective. -/
theorem toMatrix_surjective : Function.Surjective (toMatrix P hcd hA) :=
  (isIdempotentElem_e_add_e P c d hcd).surjective_of_surjective_restrictCorner _
    (toMatrix_e_add_e P hcd hA) (cornerMatrixEquiv P hcd hA).surjective

/-- The kernel of `toMatrix` is generated by `1 - e(cd) - e(dc)`: the matrix algebra is the
quotient of the two-strand quiver Hecke algebra by the complementary central idempotent. -/
theorem ker_toMatrix :
    RingHom.ker (toMatrix P hcd hA) = Ideal.span {1 - (e ![c, d] + e ![d, c])} :=
  (isIdempotentElem_e_add_e P c d hcd).ker_eq_span_one_sub_of_injective_restrictCorner k
    (isMulCentral_e_add_e P c d) _ (toMatrix_e_add_e P hcd hA)
    (cornerMatrixEquiv P hcd hA).injective

end Corner



end TauCeti.KLR.QuiverHeckeAlgebra
