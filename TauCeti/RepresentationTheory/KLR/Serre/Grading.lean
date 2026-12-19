/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Serre.Basic
public import TauCeti.RepresentationTheory.KLR.Grading
public import TauCeti.Algebra.Category.GradedModuleCat.Ideal

/-!
# Degrees in the Serre decomposition

For Cartan entry `a_ij = -1`, the Serre decomposition identifies
`R E₀⟨dᵢ⟩ ⊕ R E₂⟨dᵢ⟩` with `R E₁`, where the `Eₖ` are the Serre
idempotents on the three sequences `jii`, `iji`, `iij`. Only the outer two involve
divided powers; the middle one is the sequence idempotent `e(iji)`.
The existing splitting maps preserve these normalized degrees in both directions.
These are the graded projective relations used in categorification.

The degree calculations hold for all parameters; homogeneous parameters make the
word spans an actual grading.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  Proposition 2.13 (simply laced).
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups II*,
  Proposition 6.
* R. Rouquier, *2-Kac–Moody algebras*, Lemma 3.13.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.KLR.QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {i j : I}

/-- All three Serre idempotents have degree zero. -/
theorem serreIdempotent_mem_gradedPiece (i j : I) (r : Fin 3) :
    serreIdempotent P i j r ∈ gradedPiece P 3 0 := by
  have hyψ (t : Fin 2) (c : Fin 3 → I) (hc : c ⟨t, by omega⟩ = c ⟨t + 1, by omega⟩) :
      -(y ⟨t, by omega⟩ * psi t * e (P := P) c) ∈ gradedPiece P 3 0 := by
    have he : e c * (psi t * e (P := P) c) = psi t * e c := by
      rw [← mul_assoc, ← (commute_psi_e_of_eq (P := P) (n := 3) (i := c) t hc).eq, mul_assoc,
        (isIdempotentElem_e P 3 c).eq]
    have h := SetLike.mul_mem_graded (y_mul_e_mem_gradedPiece P ⟨t, by omega⟩ c)
      (psi_mul_e_mem_gradedPiece P t c)
    rw [mul_assoc, he, ← mul_assoc] at h
    simpa [hc] using (gradedPiece P 3 _).neg_mem h
  fin_cases r <;> simp only [Fin.reduceFinMk]
  · simpa only [serreIdempotent_zero, Fin.val_one, Fin.reduceFinMk] using hyψ 1 ![j, i, i] rfl
  · simpa only [serreIdempotent_one] using e_mem_gradedPiece P ![i, j, i]
  · simpa only [serreIdempotent_two, Fin.val_zero, Fin.reduceFinMk] using hyψ 0 ![i, i, j] rfl

/-- The left Serre differential has degree `dᵢ`. -/
theorem serreDifferential_zero_mem_gradedPiece (ha : A.cartan i j = -1) :
    serreDifferential P i j 0 ∈ gradedPiece P 3 (A.symmetrizer i : ℤ) := by
  have h := SetLike.mul_mem_graded (serreIdempotent_mem_gradedPiece (P := P) i j 0)
    (psi_mul_e_mem_gradedPiece P 0 ![i, j, i])
  simpa [serreDifferential_def, mul_assoc,
    SymmetrizableDatum.crossingDegree_eq_neg_symmetrizer_mul_cartan, ha] using h

private theorem psi_mul_psi_mul_e_mem_gradedPiece (b : Fin 2) (c : Fin 3 → I) :
    psi (1 - b) * psi b * e (P := P) c ∈ gradedPiece P 3
      (A.crossingDegree (c 0) (c 2) +
        A.crossingDegree (c ⟨b, by omega⟩) (c ⟨b + 1, by omega⟩)) := by
  have h := psi_prod_mul_e_mem_gradedPiece P [1 - b, b] c
  simp only [SymmetrizableDatum.wordDegree_cons, SymmetrizableDatum.wordDegree_nil,
    permCoxeterSystem_wordProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, BraidGroup.transposition_eq_swap] at h
  have h0 : BraidGroup.strand (0 : Fin 2) = (0 : Fin 3) := Fin.ext (by simp)
  have h1 : BraidGroup.strand (1 : Fin 2) = (1 : Fin 3) := Fin.ext (by simp)
  have h0' : BraidGroup.strandSucc (0 : Fin 2) = (1 : Fin 3) := Fin.ext (by simp)
  have h1' : BraidGroup.strandSucc (1 : Fin 2) = (2 : Fin 3) := Fin.ext (by simp)
  fin_cases b <;> simpa [h0, h1, h0', h1', Equiv.swap_apply_def] using h

/-- The right Serre differential has degree `-dᵢ`. -/
theorem serreDifferential_one_mem_gradedPiece (ha : A.cartan i j = -1) :
    serreDifferential P i j 1 ∈ gradedPiece P 3 (-(A.symmetrizer i : ℤ)) := by
  have h : psi 1 * psi 0 * e (P := P) ![i, i, j] ∈
      gradedPiece P 3 ((A.symmetrizer i : ℤ) + -(2 * A.symmetrizer i)) := by
    simpa [SymmetrizableDatum.crossingDegree_eq_neg_symmetrizer_mul_cartan, ha] using
      psi_mul_psi_mul_e_mem_gradedPiece (P := P) 0 ![i, i, j]
  have hd : (A.symmetrizer i : ℤ) + -(2 * A.symmetrizer i) = -A.symmetrizer i := by ring
  simpa only [serreDifferential_one, hd] using h

/-- The left Serre homotopy has degree `-dᵢ`. -/
theorem serreHomotopy_zero_mem_gradedPiece (ha : A.cartan i j = -1) :
    serreHomotopy P i j 0 ∈ gradedPiece P 3 (-(A.symmetrizer i : ℤ)) := by
  have h : psi 0 * psi 1 * e (P := P) ![j, i, i] ∈
      gradedPiece P 3 ((A.symmetrizer i : ℤ) + -(2 * A.symmetrizer i)) := by
    simpa [A.crossingDegree_comm j i,
      SymmetrizableDatum.crossingDegree_eq_neg_symmetrizer_mul_cartan, ha] using
      psi_mul_psi_mul_e_mem_gradedPiece (P := P) 1 ![j, i, i]
  have hd : (A.symmetrizer i : ℤ) + -(2 * A.symmetrizer i) = -A.symmetrizer i := by ring
  simpa only [serreHomotopy_zero, hd] using h

/-- The right Serre homotopy has degree `dᵢ`. -/
theorem serreHomotopy_one_mem_gradedPiece (ha : A.cartan i j = -1) :
    serreHomotopy P i j 1 ∈ gradedPiece P 3 (A.symmetrizer i : ℤ) := by
  have h := SetLike.mul_mem_graded (serreIdempotent_mem_gradedPiece (P := P) i j 2)
    (psi_mul_e_mem_gradedPiece P 1 ![i, j, i])
  simpa [serreHomotopy_def, mul_assoc, A.crossingDegree_comm j i,
    SymmetrizableDatum.crossingDegree_eq_neg_symmetrizer_mul_cartan, ha] using h

/-- The normalized right Serre homotopy has degree `dᵢ`. -/
theorem serreNormalizedHomotopy_one_mem_gradedPiece (ha : A.cartan i j = -1) :
    serreNormalizedHomotopy (P := P) ha 1 ∈ gradedPiece P 3 (A.symmetrizer i : ℤ) := by
  rw [serreNormalizedHomotopy_one ha]
  exact (gradedPiece P 3 _).smul_mem
    (↑(P.t i j (A.ne_of_cartan_eq_neg_one ha))⁻¹ : k)
    (serreHomotopy_one_mem_gradedPiece ha)

/-- **The normalized Serre decomposition preserves and reflects degrees.** An element in
`R E₀⟨dᵢ⟩ ⊕ R E₂⟨dᵢ⟩` has degree `d` exactly when its image in `R E₁` does.
This also holds for the word spans when the parameters are not homogeneous. -/
theorem serreEquiv_mem_gradedPiece_iff (ha : A.cartan i j = -1) (d : ℤ)
    (x : (Ideal.span {serreIdempotent P i j 0} : Ideal (QuiverHeckeAlgebra P 3)) ×
      (Ideal.span {serreIdempotent P i j 2} : Ideal (QuiverHeckeAlgebra P 3))) :
    (serreEquiv P ha x : QuiverHeckeAlgebra P 3) ∈ gradedPiece P 3 d ↔
      (x.1 : QuiverHeckeAlgebra P 3) ∈ gradedPiece P 3 (d - A.symmetrizer i) ∧
      (x.2 : QuiverHeckeAlgebra P 3) ∈ gradedPiece P 3 (d - A.symmetrizer i) := by
  constructor
  · intro hx
    have h₀ := (gradedPiece P 3 _).neg_mem ((gradedPiece P 3 _).smul_mem
      (↑(P.t i j (A.ne_of_cartan_eq_neg_one ha))⁻¹ : k)
      (SetLike.mul_mem_graded hx (serreHomotopy_zero_mem_gradedPiece ha)))
    have h₂ := SetLike.mul_mem_graded hx (serreDifferential_one_mem_gradedPiece ha)
    rw [← coe_serreEquiv_symm_apply_fst ha, LinearEquiv.symm_apply_apply] at h₀
    rw [← coe_serreEquiv_symm_apply_snd ha, LinearEquiv.symm_apply_apply] at h₂
    simpa only [sub_eq_add_neg] using And.intro h₀ h₂
  · rintro ⟨h₀, h₂⟩
    rw [coe_serreEquiv_apply]
    have h := (gradedPiece P 3 _).add_mem
      (SetLike.mul_mem_graded h₀ (serreDifferential_zero_mem_gradedPiece ha))
      ((gradedPiece P 3 _).smul_mem (↑(P.t i j (A.ne_of_cartan_eq_neg_one ha))⁻¹ : k)
        (SetLike.mul_mem_graded h₂ (serreHomotopy_one_mem_gradedPiece ha)))
    simpa only [sub_add_cancel] using h

section Homogeneous

variable [Fact P.IsHomogeneous]

variable (P i j) in
/-- The normalized graded Serre projectives: `R E₀⟨dᵢ⟩`, `R E₁`, `R E₂⟨dᵢ⟩`. -/
abbrev serreProjective (r : Fin 3) : GradedModuleCat (gradedPiece P 3) :=
  (GradedModuleCat.ofIdeal (gradedPiece P 3) (Ideal.span {serreIdempotent P i j r})
    (Ideal.isHomogeneous_span_singleton _ ⟨0, serreIdempotent_mem_gradedPiece i j r⟩)).shiftObj
      (if r = 1 then 0 else (A.symmetrizer i : ℤ))

/-- Each normalized Serre projective is a projective object of the graded module category. -/
instance instProjectiveSerreProjective (r : Fin 3) :
    Projective (serreProjective P i j r) := by
  have := GradedModuleCat.projective_ofIdeal_span_singleton
    (isIdempotentElem_serreIdempotent (P := P) i j r)
    (Ideal.isHomogeneous_span_singleton _ ⟨0, serreIdempotent_mem_gradedPiece i j r⟩)
  exact GradedModuleCat.projective_shiftObj _ _

/-- The degree of an element in a normalized Serre projective, in terms of its degree
in the algebra. -/
@[simp]
theorem mem_serreProjective_piece_iff (r : Fin 3) (d : ℤ) (x : serreProjective P i j r) :
    x ∈ (serreProjective P i j r).grading.piece d ↔
      (x : QuiverHeckeAlgebra P 3) ∈
        gradedPiece P 3 (d - if r = 1 then 0 else (A.symmetrizer i : ℤ)) := by
  rw [GradedModuleCat.mem_shiftObj_piece_iff, GradedModuleCat.mem_ofIdeal_piece_iff]

variable (P) in
/-- **The graded Serre decomposition for `a_ij = -1`.** The normalized outer projectives
sum to the middle one, with no further shifts. The underlying maps are the existing
Serre splitting and its inverse. -/
def serreGradedIso (ha : A.cartan i j = -1) :
    GradedModuleCat.directSumObj ![serreProjective P i j 0, serreProjective P i j 2] ≅
      serreProjective P i j 1 :=
  GradedModuleCat.isoMk
    (((DirectSum.linearEquivFunOnFintype (QuiverHeckeAlgebra P 3) (Fin 2)
      (fun r => (![serreProjective P i j 0, serreProjective P i j 2] r))).trans
        (LinearEquiv.piFinTwo (QuiverHeckeAlgebra P 3) _)).trans (serreEquiv P ha)) (by
      intro d x
      -- Expose the two coordinates of the finite direct sum. The bundled ideal
      -- carriers otherwise obstruct rewriting under the equivalence's dependent types.
      change x ∈ (GradedModuleCat.directSumObj
        ![serreProjective P i j 0, serreProjective P i j 2]).grading.piece d ↔
          serreEquiv P ha (x 0, x 1) ∈ (serreProjective P i j 1).grading.piece d
      exact (GradedModuleCat.mem_productFan_pt_piece_iff
        (M := ![serreProjective P i j 0, serreProjective P i j 2]) (x := x)).trans (by
          rw [Fin.forall_fin_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          have h₁ := mem_serreProjective_piece_iff (P := P) 1 d (serreEquiv P ha (x 0, x 1))
          simp only [ite_true, sub_zero] at h₁
          exact ((mem_serreProjective_piece_iff 0 d (x 0)).and
            (mem_serreProjective_piece_iff 2 d (x 1))).trans
              ((serreEquiv_mem_gradedPiece_iff ha d (x 0, x 1)).symm.trans h₁.symm)))

/-- The graded Serre splitting acts by the original splitting on the two summands. -/
@[simp]
theorem serreGradedIso_hom_apply (ha : A.cartan i j = -1)
    (x : GradedModuleCat.directSumObj ![serreProjective P i j 0, serreProjective P i j 2]) :
    (serreGradedIso P ha).hom.hom x = serreEquiv P ha (x 0, x 1) := (rfl)

/-- The first component of the inverse graded splitting is the original inverse component. -/
@[simp]
theorem serreGradedIso_inv_apply_zero (ha : A.cartan i j = -1) (y : serreProjective P i j 1) :
    (serreGradedIso P ha).inv.hom y 0 = ((serreEquiv P ha).symm y).1 := (rfl)

/-- The second component of the inverse graded splitting is the original inverse component. -/
@[simp]
theorem serreGradedIso_inv_apply_one (ha : A.cartan i j = -1) (y : serreProjective P i j 1) :
    (serreGradedIso P ha).inv.hom y 1 = ((serreEquiv P ha).symm y).2 := (rfl)

end Homogeneous

end TauCeti.KLR.QuiverHeckeAlgebra
