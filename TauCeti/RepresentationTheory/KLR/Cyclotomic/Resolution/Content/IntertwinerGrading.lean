/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.MapGrading
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Content.Grading
import TauCeti.RepresentationTheory.KLR.Sequence

/-!
# The fixed-content degree of the reverse cyclotomic resolution map

The reverse map sends the presenting term with right content `(β,c)` to the term with
right content `(c,β)`. Its degree is constant on this summand: it is the sum of the local
resolution intertwiner degrees, counted with the multiplicities in `β`. Equal colours
contribute `2d_c`, rather than the crossing degree `-2d_c`.

We express this degree using the simple-coroot pairing and prove homogeneity on the entire
selected partial quotient, not only on individual sequence representatives. The sum of this
shift and the differential shift is the degree of the scalar in their composite. These
formulas provide the grading shifts for the two maps of the cyclotomic induction resolution.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.3, (4.14), Proposition 4.14 and Theorem 4.15.
-/

public section

noncomputable section

namespace TauCeti.KLR.BlockCyclotomicModule

open QuiverHeckeAlgebra

variable {I : Type*} [DecidableEq I] (A : SymmetrizableDatum I)

/-- The degree of the reverse cyclotomic resolution map on right content `(β,c)`. -/
def resolutionIntertwinerMapDegree (β : I →₀ ℕ) (c : I) : ℤ :=
  Finsupp.weight (A.resolutionIntertwinerDegree c) β

/-- The reverse-map degree counts the local intertwiner degrees with content multiplicities. -/
theorem resolutionIntertwinerMapDegree_def (β : I →₀ ℕ) (c : I) :
    resolutionIntertwinerMapDegree A β c =
      Finsupp.weight (A.resolutionIntertwinerDegree c) β := (rfl)

/-- The equal-colour contributions correct the crossing weight by `4d_c β_c`. -/
theorem resolutionIntertwinerMapDegree_eq_weight_add (β : I →₀ ℕ) (c : I) :
    resolutionIntertwinerMapDegree A β c =
      Finsupp.weight (fun j => A.crossingDegree j c) β +
        4 * (A.symmetrizer c : ℤ) * β c := by
  classical
  induction β using Finsupp.induction_linear with
  | zero => simp [resolutionIntertwinerMapDegree_def]
  | add β γ hβ hγ =>
    simp only [resolutionIntertwinerMapDegree_def, map_add, add_apply,
      Nat.cast_add] at hβ hγ ⊢
    rw [hβ, hγ]
    ring
  | single j m =>
    by_cases hj : j = c
    · subst j
      simp [resolutionIntertwinerMapDegree_def, Finsupp.weight_single]
      ring
    · simp [resolutionIntertwinerMapDegree_def, Finsupp.weight_single,
        A.resolutionIntertwinerDegree_of_ne (Ne.symm hj), A.crossingDegree_comm c j, hj]

/-- The two resolution shifts add to the degree of their polynomial scalar composite. -/
theorem resolutionDifferentialDegree_add_resolutionIntertwinerMapDegree
    (Λ : I → ℕ) (β : I →₀ ℕ) (c : I) :
    resolutionDifferentialDegree A Λ β c + resolutionIntertwinerMapDegree A β c =
      2 * (A.symmetrizer c : ℤ) * (A.corootPairing Λ β c + 2 * β c) := by
  rw [resolutionIntertwinerMapDegree_eq_weight_add,
    resolutionDifferentialDegree_eq_symmetrizer_mul]
  have h := resolutionDifferentialDegree_eq_symmetrizer_mul (A := A) Λ β c
  rw [resolutionDifferentialDegree_def] at h
  simp only [nsmul_eq_mul] at h
  linarith

variable {A} {k : Type*} [Fintype I] [CommRing k] (P : Parameters A k) (Λ : I → ℕ)

private theorem selected_intertwiner_mem (β : I →₀ ℕ) (c : I) :
    blockMap P β.degree 1 (β.degree + 1) (by omega) (contentIdempotent (Finsupp.single c 1)) *
        blockMap P 0 β.degree (β.degree + 1) (by omega) (contentIdempotent β) *
        resolutionIntertwinerWord P β.degree (by omega) ∈
      gradedPiece P (β.degree + 1) (resolutionIntertwinerMapDegree A β c) := by
  classical
  have hsum :
      blockMap P β.degree 1 (β.degree + 1) (by omega) (contentIdempotent (Finsupp.single c 1)) *
          blockMap P 0 β.degree (β.degree + 1) (by omega) (contentIdempotent β) =
        ∑ i : Fin β.degree → I with content i = β,
          ∑ j : Fin 1 → I with content j = Finsupp.single c 1,
            e (P := P) (Fin.append i j) := by
    rw [← (commute_blockMap (P := P) (a := 0) (b := β.degree)
      (n := β.degree) (n' := 1) (m := β.degree + 1) (by omega) (by omega)
      (by omega) _ _).eq]
    simpa only [concatIdempotent_def, concat_tmul] using
      concatIdempotent_eq_sum P β.degree 1 β (Finsupp.single c 1)
  rw [hsum, Finset.sum_mul]
  apply Submodule.sum_mem
  intro i hi
  rw [Finset.sum_mul]
  apply Submodule.sum_mem
  intro j hj
  have hj0 : j 0 = c := apply_eq_of_content_eq_single (Finset.mem_filter.mp hj).2 0
  let s : Seq β := Seq.ofCounts i (fun t => by
    simpa only [content_apply] using
      congrArg (fun v : I →₀ ℕ => v t) (Finset.mem_filter.mp hi).2)
  have hs : (∑ r : Fin β.degree, A.resolutionIntertwinerDegree c (i r)) =
      Finsupp.weight (A.resolutionIntertwinerDegree c) β := by
    simpa only [s, Seq.ofCounts_apply, Finsupp.weight_apply] using
      s.sum_comp (A.resolutionIntertwinerDegree c)
  simpa only [Fin.append_right_eq_snoc, Fin.snoc_last, Fin.snoc_castSucc, hj0, hs,
    resolutionIntertwinerMapDegree_def] using
    e_mul_resolutionIntertwinerWord_mem_gradedPiece P (Fin.append i j)

variable [Fact P.IsHomogeneous]

/-- On a homogeneous element, cutting to right content `(β,c)` and applying the reverse
resolution map adds the content-dependent reverse-map degree. -/
theorem resolutionIntertwinerMap_blockContentProjection_mem_grading_piece
    (β : I →₀ ℕ) (c : I) {d : ℤ}
    {x : BlockCyclotomicModule P Λ 0 β.degree (β.degree + 1) (by omega)}
    (hx : x ∈ (grading P Λ 0 β.degree (β.degree + 1) (by omega)).piece d) :
    resolutionIntertwinerMap P Λ β.degree
        (blockContentProjection P Λ 0 β.degree (β.degree + 1) (by omega) β
          (b := β.degree) (l := 1) (by omega) (.inl (by omega)) (Finsupp.single c 1) x) ∈
      (grading P Λ 1 β.degree (β.degree + 1) (by omega)).piece
        (d + resolutionIntertwinerMapDegree A β c) := by
  obtain ⟨z, hz, rfl⟩ := (mem_grading_piece_iff P Λ _ _ _ _).mp hx
  rw [blockContentProjection_mk, resolutionIntertwinerMap_mk]
  simpa only [mul_assoc] using mk_mem_grading_piece P Λ 1 β.degree (β.degree + 1) _
    (SetLike.mul_mem_graded hz (selected_intertwiner_mem P β c))

end TauCeti.KLR.BlockCyclotomicModule
