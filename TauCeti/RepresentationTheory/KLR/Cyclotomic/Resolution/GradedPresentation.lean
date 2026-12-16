/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Content
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.MapGrading
import TauCeti.RepresentationTheory.KLR.Content.Grading
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.RepresentationTheory.KLR.Sequence

/-!
# Degreewise exactness of the cyclotomic induction presentation

On the content summands with block colours `(c, β)` and `(β, c)`, the differential of the
cyclotomic induction presentation has the constant degree
`2 d_c Λ_c - (α_c, β)`. Homogeneous elements in its image therefore have homogeneous
preimages with this degree subtracted. The projection onto the induction module is
surjective in each degree, so the right exact presentation can be used with graded modules.
These statements do not assert injectivity of the differential.

All coefficient rings are commutative rings, and the parameters are homogeneous.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.3, (4.11)–(4.15).
-/

public section

noncomputable section

namespace TauCeti.KLR.BlockCyclotomicModule

open QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ)

/-- The degree of the cyclotomic differential on the summand with first colour `c` and
remaining content `β`: the cyclotomic dot power followed by crossing `c` past `β`. -/
def resolutionDifferentialDegree (β : I →₀ ℕ) (c : I) : ℤ :=
  Λ c • (2 * (A.symmetrizer c : ℤ)) + β.sum (fun j m => m • A.crossingDegree j c)

omit [Fintype I] [DecidableEq I] in
/-- The differential degree is the cyclotomic dot degree plus the crossing degree of `β`. -/
theorem resolutionDifferentialDegree_def (β : I →₀ ℕ) (c : I) :
    resolutionDifferentialDegree (A := A) Λ β c =
      Λ c • (2 * (A.symmetrizer c : ℤ)) + β.sum (fun j m => m • A.crossingDegree j c) := (rfl)

private theorem selected_differential_mem (β : I →₀ ℕ) (c : I) :
    blockMap P 0 1 (β.degree + 1) (by omega) (contentIdempotent (Finsupp.single c 1)) *
        blockMap P 1 β.degree (β.degree + 1) (by omega) (contentIdempotent β) *
        (cyclotomicFactor P Λ β.degree * resolutionCrossingWord P β.degree) ∈
      gradedPiece P (β.degree + 1) (resolutionDifferentialDegree (A := A) Λ β c) := by
  classical
  rw [← one_mul (blockMap P 0 1 (β.degree + 1) (by omega) _), ← sum_e,
    Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  apply Submodule.sum_mem
  intro i _
  rw [e_mul_blockMap_contentIdempotent]
  split_ifs with hc
  · rw [e_mul_blockMap_contentIdempotent]
    split_ifs with hβ
    · have hi0 : i 0 = c := by
        have h := apply_eq_of_content_eq_single hc (0 : Fin 1)
        simpa using h
      let s : Seq β := Seq.ofCounts (fun r => i r.succ) (fun j => by
        simpa only [content_apply, Nat.add_comm 1, Fin.succ] using
          congrArg (fun v : I →₀ ℕ => v j) hβ)
      have hs : (∑ r : Fin β.degree, A.crossingDegree (i r.succ) c) =
          β.sum (fun j m => m • A.crossingDegree j c) := by
        simpa only [s, Seq.ofCounts_apply] using s.sum_comp (fun j => A.crossingDegree j c)
      simpa only [resolutionDifferentialDegree, hi0, hs] using
        e_mul_cyclotomicFactor_mul_resolutionCrossingWord_mem_gradedPiece P Λ i
    · simp
  · simp

variable [Fact P.IsHomogeneous]

/-- The content projector preserves homogeneous degree on any partial cyclotomic module. -/
theorem blockContentProjection_mem_grading_piece (a n m : ℕ) (h : a + n ≤ m)
    (β : I →₀ ℕ) {b l : ℕ} (h' : b + l ≤ m) (hab : a + n ≤ b ∨ b + l ≤ a)
    (ν : I →₀ ℕ) {d : ℤ} {x : BlockCyclotomicModule P Λ a n m h}
    (hx : x ∈ (grading P Λ a n m h).piece d) :
    blockContentProjection P Λ a n m h β h' hab ν x ∈
      (grading P Λ a n m h).piece d := by
  simpa only [blockContentProjection_def, mul_apply_eq_comp, rightAction_apply, add_zero] using
    op_smul_mem_grading_piece P Λ a n m h
      (CyclotomicQuiverHeckeAlgebra.mkAlgHom_mem_gradedPiece
        (contentIdempotent_mem_gradedPiece P β))
      (disjointBlockRight_mem_grading_piece P Λ a n m h h' hab
        (contentIdempotent_mem_gradedPiece P ν) hx)

/-- On a homogeneous source element, first projecting to `(c, β)` and applying the
resolution differential raises degree by `resolutionDifferentialDegree (A := A) Λ β c`. -/
theorem resolutionDifferential_blockContentProjection_mem_grading_piece
    (β : I →₀ ℕ) (c : I) {d : ℤ}
    {x : BlockCyclotomicModule P Λ 1 β.degree (β.degree + 1) (by omega)}
    (hx : x ∈ (grading P Λ 1 β.degree (β.degree + 1) (by omega)).piece d) :
    resolutionDifferential P Λ β.degree
        (blockContentProjection P Λ 1 β.degree (β.degree + 1) (by omega) β
          (b := 0) (l := 1) (by omega) (.inr (by omega)) (Finsupp.single c 1) x) ∈
      (grading P Λ 0 β.degree (β.degree + 1) (by omega)).piece
        (d + resolutionDifferentialDegree (A := A) Λ β c) := by
  obtain ⟨z, hz, rfl⟩ := (mem_grading_piece_iff P Λ _ _ _ _).mp hx
  rw [blockContentProjection_mk, resolutionDifferential_mk]
  simpa only [mul_assoc] using mk_mem_grading_piece P Λ 0 β.degree (β.degree + 1) _
    (SetLike.mul_mem_graded hz (selected_differential_mem P Λ β c))

/-- Degreewise exactness on the induction summand. A homogeneous element of `K₀ e(β,c)`
is killed by the cyclotomic projection exactly when it is the differential of a homogeneous
element of `K₁ e(c,β)`, with the differential degree subtracted. -/
theorem exists_homogeneous_resolutionDifferential_eq_iff (β : I →₀ ℕ) (c : I) {d : ℤ}
    (x : BlockCyclotomicModule P Λ 0 β.degree (β.degree + 1) (by omega))
    (hx : x ∈ (grading P Λ 0 β.degree (β.degree + 1) (by omega)).piece d)
    (hproj : blockContentProjection P Λ 0 β.degree (β.degree + 1) (by omega) β
      (b := β.degree) (l := 1) (by omega) (.inl (by omega)) (Finsupp.single c 1) x = x) :
    (∃ y : BlockCyclotomicModule P Λ 1 β.degree (β.degree + 1) (by omega),
      y ∈ (grading P Λ 1 β.degree (β.degree + 1) (by omega)).piece
        (d - resolutionDifferentialDegree (A := A) Λ β c) ∧
      blockContentProjection P Λ 1 β.degree (β.degree + 1) (by omega) β
        (b := 0) (l := 1) (by omega) (.inr (by omega)) (Finsupp.single c 1) y = y ∧
      resolutionDifferential P Λ β.degree y = x) ↔
      toCyclotomic P Λ (by omega) x = 0 := by
  constructor
  · rintro ⟨y, -, -, rfl⟩
    exact toCyclotomic_resolutionDifferential P Λ β.degree y
  · intro hπ
    obtain ⟨y, hy, hxy⟩ := (exists_resolutionDifferential_eq_iff P Λ β.degree β
      (Finsupp.single c 1) x hproj).mpr hπ
    let E := blockContentProjection P Λ 1 β.degree (β.degree + 1) (by omega) β
      (b := 0) (l := 1) (by omega) (.inr (by omega)) (Finsupp.single c 1)
    let f := (resolutionDifferential P Λ β.degree).comp E
    have hfy : f y = x := by simp only [f, LinearMap.comp_apply, E, hy, hxy]
    let q := d - resolutionDifferentialDegree (A := A) Λ β c
    let z := (DirectSum.decompose
      (grading P Λ 1 β.degree (β.degree + 1) (by omega)).piece y q :
        BlockCyclotomicModule P Λ 1 β.degree (β.degree + 1) (by omega))
    refine ⟨E z, blockContentProjection_mem_grading_piece P Λ _ _ _ _ _ _ _ _
      (DirectSum.decompose _ y q).property,
      blockContentProjection_blockContentProjection P Λ _ _ _ _ _ _ _ _ _, ?_⟩
    have h := DirectSum.map_decompose_shift
      (grading P Λ 1 β.degree (β.degree + 1) _).piece
      (grading P Λ 0 β.degree (β.degree + 1) _).piece f.toAddMonoidHom
      (fun p => p + resolutionDifferentialDegree (A := A) Λ β c)
      (fun _ _ h => add_right_cancel h)
      (fun _ _ hz => resolutionDifferential_blockContentProjection_mem_grading_piece P Λ β c hz)
      q y
    simp only [LinearMap.toAddMonoidHom_coe, hfy] at h
    have hq : q + resolutionDifferentialDegree (A := A) Λ β c = d := sub_add_cancel _ _
    rw [hq, DirectSum.decompose_of_mem_same _ hx] at h
    exact h

/-- Every homogeneous element of the cyclotomic induction module `R^Λ e(β,ν)` has a
homogeneous lift of the same degree in the selected partial cyclotomic module. -/
theorem exists_homogeneous_toCyclotomic_eq_iff (n l : ℕ) (β ν : I →₀ ℕ) {d : ℤ}
    (z : CyclotomicQuiverHeckeAlgebra P (n + l) Λ)
    (hz : z ∈ CyclotomicQuiverHeckeAlgebra.gradedPiece P (n + l) Λ d) :
    (∃ x : BlockCyclotomicModule P Λ 0 n (n + l) (by omega),
      x ∈ (grading P Λ 0 n (n + l) (by omega)).piece d ∧
      blockContentProjection P Λ 0 n (n + l) (by omega) β
        (b := n) (l := l) (by omega) (.inl (by omega)) ν x = x ∧
      toCyclotomic P Λ (by omega) x = z) ↔
      z * CyclotomicQuiverHeckeAlgebra.concatIdempotent P Λ n l β ν = z := by
  constructor
  · rintro ⟨x, -, hx, rfl⟩
    rw [← toCyclotomic_blockContentProjection, hx]
  · intro hproj
    obtain ⟨x, hx, rfl⟩ :=
      exists_homogeneous_toCyclotomic_eq P Λ (n := n) (m := n + l) (by omega) hz
    refine ⟨blockContentProjection P Λ 0 n (n + l) (by omega) β
      (b := n) (l := l) (by omega) (.inl (by omega)) ν x,
      blockContentProjection_mem_grading_piece P Λ _ _ _ _ _ _ _ _ hx,
      blockContentProjection_blockContentProjection P Λ _ _ _ _ _ _ _ _ _, ?_⟩
    rw [toCyclotomic_blockContentProjection, hproj]

end TauCeti.KLR.BlockCyclotomicModule
