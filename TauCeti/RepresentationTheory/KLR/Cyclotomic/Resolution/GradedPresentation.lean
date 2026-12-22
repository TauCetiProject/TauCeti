/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Content.Grading
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.MapGrading

/-!
# Degreewise exactness of the cyclotomic induction presentation

This file proves degreewise exactness on the content summands `(c, β) → (β, c)`:
every homogeneous element in the kernel of the cyclotomic projection has a homogeneous
differential preimage with the differential degree subtracted.

`Resolution.MapGrading` supplies the constant differential degree `2 d_c Λ_c - (α_c, β)`
and its homogeneity formula. `Resolution.Content.Grading` supplies degreewise surjectivity
of the projection onto the induction module. Together these results give a graded right
exact presentation; they do not assert injectivity of the differential.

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

variable [Fact P.IsHomogeneous]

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
        (d - resolutionDifferentialDegree A Λ β c) ∧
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
    let q := d - resolutionDifferentialDegree A Λ β c
    have hf : LinearMap.IsHomogeneous (f.restrictScalars k)
        (grading P Λ 1 β.degree (β.degree + 1) _).piece
        (grading P Λ 0 β.degree (β.degree + 1) _).piece
        (resolutionDifferentialDegree A Λ β c) :=
      LinearMap.isHomogeneous_def.mpr fun _ _ hz =>
        resolutionDifferential_blockContentProjection_mem_grading_piece P Λ β c hz
    have himage := hf.map_piece_eq_inf_range q
    have hq : q + resolutionDifferentialDegree A Λ β c = d := sub_add_cancel _ _
    rw [hq] at himage
    have hmem : x ∈ (grading P Λ 0 β.degree (β.degree + 1) _).piece d ⊓
        LinearMap.range (f.restrictScalars k) := ⟨hx, y, hfy⟩
    rw [← himage] at hmem
    obtain ⟨z, hz, hfz⟩ := hmem
    exact ⟨E z, blockContentProjection_mem_grading_piece P Λ _ _ _ _ _ _ _ _ hz,
      blockContentProjection_blockContentProjection P Λ _ _ _ _ _ _ _ _ _, hfz⟩


end TauCeti.KLR.BlockCyclotomicModule
