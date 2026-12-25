/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Serre.Basic
public import TauCeti.RepresentationTheory.KLR.Concatenation.Grading
public import TauCeti.RepresentationTheory.KLR.DividedPower.Grading
public import TauCeti.Algebra.Category.GradedModuleCat.Coproducts.Iso
public import TauCeti.Algebra.Category.GradedModuleCat.Ideal

/-!
# Degrees in the Serre decomposition

Let `i ≠ j` be colours with `a_ij = 1 - m`. The Serre decomposition
`TauCeti.KLR.QuiverHeckeAlgebra.serreEquiv` relates the left ideals `R E_l` of the idempotents
`E_l = e(i^(l) j i^(m-l))`, `0 ≤ l ≤ m`, in the quiver Hecke algebra `R` on `m + 1` strands. The
idempotents have degree zero, the differential `d_l` has degree `dᵢ(m - 1 - 2l)`, and the homotopy
`η_l` has the opposite degree. With the divided-power normalization

`P_l = R E_l⟨dᵢ(l choose 2 + (m-l) choose 2)⟩`

(`TauCeti.KLR.QuiverHeckeAlgebra.serreProjective`) they become maps of degree zero, so the Serre
decomposition is an isomorphism of graded modules `⨁_(l even) P_l ≅ ⨁_(l odd) P_l`, with no
further shifts (`TauCeti.KLR.QuiverHeckeAlgebra.serreGradedIso`). These are the graded projective
relations used in categorification.

The degree calculations hold for all parameters; homogeneous parameters make the word spans an
actual grading.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups II*,
  Proposition 6.
* R. Rouquier, *2-Kac–Moody algebras*, Lemma 3.13.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.KLR.QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {m : ℕ} {i j : I}

/-- The Serre idempotents have degree zero. -/
theorem serreIdempotent_mem_gradedPiece (i j : I) (l : ℕ) :
    serreIdempotent P m i j l ∈ gradedPiece P (m + 1) 0 := by
  rcases le_or_gt l m with h | h
  · rw [serreIdempotent_of_le P i j h]
    simpa using SetLike.mul_mem_graded (SetLike.mul_mem_graded
      (blockMap_mem_gradedPiece _ (dividedPowerIdempotent_mem_gradedPiece P l i))
      (blockMap_mem_gradedPiece _ (dividedPowerIdempotent_mem_gradedPiece P (m - l) i)))
      (e_mem_gradedPiece P (serreSequence m i j l))
  · rw [serreIdempotent_of_lt P i j h]
    exact zero_mem _

/-- A crossing of two strands of colour `i` has degree `-2dᵢ`. -/
private theorem crossingAt_mul_e_mem_gradedPiece {l s : ℕ} (hs : s < m) (h₀ : s ≠ l)
    (h₁ : s + 1 ≠ l) :
    crossingAt P m s * e (serreSequence m i j l) ∈
      gradedPiece P (m + 1) (-2 * (A.symmetrizer i : ℤ)) := by
  rw [crossingAt_of_lt P hs]
  have h := psi_mul_e_mem_gradedPiece P (n := m + 1) ⟨s, hs⟩ (serreSequence m i j l)
  simp only [serreSequence_apply, h₀, h₁, ite_false, SymmetrizableDatum.crossingDegree_self] at h
  simpa using h

private theorem crossingAt_mul_e_succ_mem_gradedPiece (ha : A.cartan i j = 1 - m) {l : ℕ}
    (hl : l < m) :
    crossingAt P m l * e (serreSequence m i j (l + 1)) ∈
      gradedPiece P (m + 1) ((A.symmetrizer i : ℤ) * (m - 1)) := by
  rw [crossingAt_of_lt P hl]
  have h := psi_mul_e_mem_gradedPiece P (n := m + 1) ⟨l, hl⟩ (serreSequence m i j (l + 1))
  have hd : A.crossingDegree i j = (A.symmetrizer i : ℤ) * (m - 1) := by
    rw [A.crossingDegree_eq_neg_symmetrizer_mul_cartan, ha]
    ring
  simpa [hd] using h

private theorem crossingAt_mul_e_self_mem_gradedPiece (ha : A.cartan i j = 1 - m) {l : ℕ}
    (hl : l < m) :
    crossingAt P m l * e (serreSequence m i j l) ∈
      gradedPiece P (m + 1) ((A.symmetrizer i : ℤ) * (m - 1)) := by
  rw [crossingAt_of_lt P hl]
  have h := psi_mul_e_mem_gradedPiece P (n := m + 1) ⟨l, hl⟩ (serreSequence m i j l)
  have hd : A.crossingDegree j i = (A.symmetrizer i : ℤ) * (m - 1) := by
    rw [A.crossingDegree_comm, A.crossingDegree_eq_neg_symmetrizer_mul_cartan, ha]
    ring
  simpa [hd] using h

/-- A descending product of crossings which commute with an idempotent and have the same degree on
it is homogeneous on the idempotent. -/
private theorem descendingProd_mul_mem_gradedPiece {p : ℕ → QuiverHeckeAlgebra P (m + 1)}
    {l : Fin (m + 1) → I} {c : ℤ} {t : ℕ} (hc : ∀ s < t, Commute (p s) (e l))
    (hp : ∀ s < t, p s * e l ∈ gradedPiece P (m + 1) c) :
    descendingProd p t * e l ∈ gradedPiece P (m + 1) (t * c) := by
  induction t with
  | zero => simpa using e_mem_gradedPiece P l
  | succ t ih =>
    have ht := ih (fun s hs => hc s (by omega)) fun s hs => hp s (by omega)
    have hcomm : Commute (descendingProd p t) (e l) :=
      (commute_descendingProd fun s hs => (hc s (by omega)).symm).symm
    have h := SetLike.mul_mem_graded (hp t (Nat.lt_succ_self t)) ht
    have heq : p t * e l * (descendingProd p t * e l) = descendingProd p (t + 1) * e l := by
      rw [hcomm.eq, mul_assoc, ← mul_assoc (e l), (isIdempotentElem_e P _ l).eq, ← hcomm.eq,
        descendingProd_succ, mul_assoc]
    rw [heq] at h
    convert h using 2
    push_cast
    ring

private theorem commute_crossingAt_e {l s : ℕ} (hs : s < m) (h₀ : s ≠ l) (h₁ : s + 1 ≠ l) :
    Commute (crossingAt P m s) (e (serreSequence m i j l)) := by
  rw [crossingAt_of_lt P hs]
  exact commute_psi_e_of_eq _ (by simp [h₀, h₁])

/-- The Serre differential `d_l` has degree `dᵢ(m - 1 - 2l)`. -/
theorem serreDifferential_mem_gradedPiece (ha : A.cartan i j = 1 - m) (l : ℕ) :
    serreDifferential P m i j l ∈
      gradedPiece P (m + 1) ((A.symmetrizer i : ℤ) * (m - 1 - 2 * l)) := by
  rcases Nat.lt_or_ge l m with hl | hl
  · have h₁ := descendingProd_mul_mem_gradedPiece (P := P) (m := m) (t := l)
      (p := crossingAt P m)
      (fun s hs => commute_crossingAt_e (P := P) (i := i) (j := j) (l := l + 1)
        (by omega) (by omega) (by omega))
      (fun s hs => crossingAt_mul_e_mem_gradedPiece (by omega) (by omega) (by omega))
    have h₂ := SetLike.mul_mem_graded (serreIdempotent_mem_gradedPiece i j l)
      (SetLike.mul_mem_graded (crossingAt_mul_e_succ_mem_gradedPiece (P := P) ha hl) h₁)
    have hc : Commute (descendingProd (crossingAt P m) l) (e (serreSequence m i j (l + 1))) :=
      (commute_descendingProd fun s hs =>
        (commute_crossingAt_e (by omega) (by omega) (by omega)).symm).symm
    have h₃ := SetLike.mul_mem_graded h₂ (serreIdempotent_mem_gradedPiece (P := P) i j (l + 1))
    convert h₃ using 1
    · congr 1
      ring
    · rw [serreDifferential_def, descendingProd_succ, hc.eq, mul_assoc (crossingAt P m l),
        ← mul_assoc (e _) (e _), (isIdempotentElem_e P _ _).eq, ← hc.eq]
      simp only [mul_assoc, e_mul_serreIdempotent]
  · rw [serreDifferential_of_le i j hl]
    exact zero_mem _

/-- The Serre homotopy `η_l` has degree `-dᵢ(m - 1 - 2l)`. -/
theorem serreHomotopy_mem_gradedPiece (ha : A.cartan i j = 1 - m) (l : ℕ) :
    serreHomotopy P m i j l ∈
      gradedPiece P (m + 1) (-((A.symmetrizer i : ℤ) * (m - 1 - 2 * l))) := by
  rcases Nat.lt_or_ge l m with hl | hl
  · have h₁ := descendingProd_mul_mem_gradedPiece (t := m - (l + 1))
      (p := fun s => crossingAt P m (m - 1 - s))
      (fun s hs => commute_crossingAt_e (P := P) (i := i) (j := j) (l := l)
        (by omega) (by omega) (by omega))
      (fun s hs => crossingAt_mul_e_mem_gradedPiece (by omega) (by omega) (by omega))
    rw [← ascendingProd_def] at h₁
    have h₂ := SetLike.mul_mem_graded (serreIdempotent_mem_gradedPiece i j (l + 1))
      (SetLike.mul_mem_graded (crossingAt_mul_e_self_mem_gradedPiece (P := P) ha hl) h₁)
    have hc : Commute (ascendingProd (crossingAt P m) m (l + 1)) (e (serreSequence m i j l)) :=
      (commute_ascendingProd fun s hs hls =>
        (commute_crossingAt_e hs (by omega) (by omega)).symm).symm
    have h₃ := SetLike.mul_mem_graded h₂ (serreIdempotent_mem_gradedPiece (P := P) i j l)
    convert h₃ using 1
    · congr 1
      push_cast [Nat.cast_sub hl]
      ring
    · rw [serreHomotopy_def, ascendingProd_of_lt _ hl, hc.eq, mul_assoc (crossingAt P m l),
        ← mul_assoc (e _) (e _), (isIdempotentElem_e P _ _).eq, ← hc.eq]
      simp only [mul_assoc, e_mul_serreIdempotent]
  · rw [serreHomotopy_of_le i j hl]
    exact zero_mem _

/-! ### The normalizing shifts -/

variable (A m i) in
/-- The shift `dᵢ(l choose 2 + (m-l) choose 2)` normalizing the left ideal of
`e(i^(l) j i^(m-l))`. -/
def serreShift (l : ℕ) : ℤ := A.symmetrizer i * (l.choose 2 + (m - l).choose 2)

omit [Fintype I] [DecidableEq I] in
theorem serreShift_def (l : ℕ) :
    serreShift A m i l = A.symmetrizer i * (l.choose 2 + (m - l).choose 2) := (rfl)

omit [Fintype I] [DecidableEq I] in
/-- Consecutive normalizing shifts differ by the degree of the Serre differential. -/
theorem serreShift_sub_serreShift_succ {l : ℕ} (hl : l < m) :
    serreShift A m i l - serreShift A m i (l + 1) =
      (A.symmetrizer i : ℤ) * (m - 1 - 2 * l) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hl
  have h₁ : (l + 1).choose 2 = l + l.choose 2 := by
    rw [Nat.choose_succ_succ' l 1, Nat.choose_one_right]
  have h₂ : (r + 1).choose 2 = r + r.choose 2 := by
    rw [Nat.choose_succ_succ' r 1, Nat.choose_one_right]
  rw [serreShift, serreShift, show l + r + 1 - l = r + 1 by omega,
    show l + r + 1 - (l + 1) = r by omega, h₁, h₂]
  push_cast
  ring

/-- The matrix entries of the Serre decomposition have degree zero for the normalized gradings. -/
private theorem splitComplexEntry_serre_mem_gradedPiece (ha : A.cartan i j = 1 - m) {a b : ℕ}
    (ham : a ≤ m) (hbm : b ≤ m) :
    splitComplexEntry (serreDifferential P m i j)
        (serreNormalizedHomotopy P m (A.ne_of_cartan_eq_one_sub ha)) a b ∈
      gradedPiece P (m + 1) (serreShift A m i a - serreShift A m i b) := by
  by_cases h₁ : b = a + 1
  · subst h₁
    rw [splitComplexEntry_succ_right, serreShift_sub_serreShift_succ hbm]
    exact serreDifferential_mem_gradedPiece ha a
  by_cases h₂ : a = b + 1
  · subst h₂
    rw [splitComplexEntry_succ_left, ← neg_sub, serreShift_sub_serreShift_succ ham,
      serreNormalizedHomotopy_def]
    exact Submodule.smul_mem _ _ (serreHomotopy_mem_gradedPiece ha b)
  · rw [splitComplexEntry_eq_zero _ _ h₁ h₂]
    exact zero_mem _

/-- **The Serre decomposition preserves and reflects normalized degrees.** This also holds for the
word spans when the parameters are not homogeneous. -/
theorem serreEquiv_mem_gradedPiece_iff (ha : A.cartan i j = 1 - m) (d : ℤ)
    (x : ∀ a : {a : Fin (m + 1) // Even (a : ℕ)},
      (Ideal.span {serreIdempotent P m i j a} : Ideal (QuiverHeckeAlgebra P (m + 1)))) :
    (∀ b : {b : Fin (m + 1) // Odd (b : ℕ)},
      (serreEquiv P m ha x b : QuiverHeckeAlgebra P (m + 1)) ∈
        gradedPiece P (m + 1) (d - serreShift A m i b)) ↔
      ∀ a : {a : Fin (m + 1) // Even (a : ℕ)}, (x a : QuiverHeckeAlgebra P (m + 1)) ∈
        gradedPiece P (m + 1) (d - serreShift A m i a) := by
  constructor
  · intro h a
    rw [← (serreEquiv P m ha).symm_apply_apply x, coe_serreEquiv_symm_apply]
    refine Submodule.sum_mem _ fun b _ => ?_
    have := SetLike.mul_mem_graded (h b) (splitComplexEntry_serre_mem_gradedPiece (P := P) ha
      (a := b) (b := a) (by omega) (by omega))
    rwa [sub_add_sub_cancel] at this
  · intro h b
    rw [coe_serreEquiv_apply]
    refine Submodule.sum_mem _ fun a _ => ?_
    have := SetLike.mul_mem_graded (h a) (splitComplexEntry_serre_mem_gradedPiece (P := P) ha
      (a := a) (b := b) (by omega) (by omega))
    rwa [sub_add_sub_cancel] at this

section Homogeneous

variable [Fact P.IsHomogeneous]

variable (P m i j) in
/-- The normalized graded Serre projective `R E_l⟨dᵢ(l choose 2 + (m-l) choose 2)⟩`. -/
abbrev serreProjective (l : ℕ) : GradedModuleCat (gradedPiece P (m + 1)) :=
  (GradedModuleCat.ofIdeal (gradedPiece P (m + 1)) (Ideal.span {serreIdempotent P m i j l})
    (Ideal.isHomogeneous_span_singleton _ ⟨0, serreIdempotent_mem_gradedPiece i j l⟩)).shiftObj
      (serreShift A m i l)

/-- Each normalized Serre projective is a projective object of the graded module category. -/
instance instProjectiveSerreProjective (l : ℕ) : Projective (serreProjective P m i j l) := by
  have := GradedModuleCat.projective_ofIdeal_span_singleton
    (isIdempotentElem_serreIdempotent (P := P) (m := m) i j l)
    (Ideal.isHomogeneous_span_singleton _ ⟨0, serreIdempotent_mem_gradedPiece i j l⟩)
  exact GradedModuleCat.projective_shiftObj _ _

/-- The degree of an element in a normalized Serre projective, in terms of its degree in the
algebra. -/
@[simp]
theorem mem_serreProjective_piece_iff (l : ℕ) (d : ℤ) (x : serreProjective P m i j l) :
    x ∈ (serreProjective P m i j l).grading.piece d ↔
      (x : QuiverHeckeAlgebra P (m + 1)) ∈ gradedPiece P (m + 1) (d - serreShift A m i l) := by
  rw [GradedModuleCat.mem_shiftObj_piece_iff, GradedModuleCat.mem_ofIdeal_piece_iff]

variable (P m) in
/-- **The graded Serre decomposition.** For `a_ij = 1 - m` the normalized projectives `P_l` of the
idempotents `e(i^(l) j i^(m-l))` satisfy `⨁_(l even) P_l ≅ ⨁_(l odd) P_l`, with no further shifts.
The underlying map is `TauCeti.KLR.QuiverHeckeAlgebra.serreEquiv`. -/
def serreGradedIso (ha : A.cartan i j = 1 - m) :
    GradedModuleCat.directSumObj
        (fun a : {a : Fin (m + 1) // Even (a : ℕ)} => serreProjective P m i j a) ≅
      GradedModuleCat.directSumObj
        (fun b : {b : Fin (m + 1) // Odd (b : ℕ)} => serreProjective P m i j b) :=
  GradedModuleCat.directSumIsoMk (serreEquiv P m ha) fun d x =>
    ((forall_congr' fun a => mem_serreProjective_piece_iff _ d (x a)).trans
      (serreEquiv_mem_gradedPiece_iff ha d x).symm).trans
        (forall_congr' fun b => (mem_serreProjective_piece_iff _ d (serreEquiv P m ha x b)).symm)

/-- The graded Serre isomorphism acts by the ungraded one. -/
@[simp]
theorem serreGradedIso_hom_apply (ha : A.cartan i j = 1 - m)
    (x : GradedModuleCat.directSumObj
      (fun a : {a : Fin (m + 1) // Even (a : ℕ)} => serreProjective P m i j a))
    (b : {b : Fin (m + 1) // Odd (b : ℕ)}) :
    (serreGradedIso P m ha).hom.hom x b = serreEquiv P m ha (fun a => x a) b :=
  GradedModuleCat.directSumIsoMk_hom_apply _ _ x b

/-- The inverse of the graded Serre isomorphism acts by the ungraded one. -/
@[simp]
theorem serreGradedIso_inv_apply (ha : A.cartan i j = 1 - m)
    (y : GradedModuleCat.directSumObj
      (fun b : {b : Fin (m + 1) // Odd (b : ℕ)} => serreProjective P m i j b))
    (a : {a : Fin (m + 1) // Even (a : ℕ)}) :
    (serreGradedIso P m ha).inv.hom y a = (serreEquiv P m ha).symm (fun b => y b) a :=
  GradedModuleCat.directSumIsoMk_inv_apply _ _ y a

end Homogeneous

end TauCeti.KLR.QuiverHeckeAlgebra
