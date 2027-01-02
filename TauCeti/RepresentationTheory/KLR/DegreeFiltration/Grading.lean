/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.DegreeFiltration.Basic
public import TauCeti.RepresentationTheory.KLR.Grading
import TauCeti.Algebra.DirectSum.Supported
import TauCeti.Algebra.DirectSum.DegreeTail

/-!
# Coloured word spans and the degree filtration

For every parameter family, the degree filtration is the sum of coloured word spans whose
assigned degrees are at most the filtration bound. This identifies the filtration defined
by closure rules with the filtration defined by generator words, even when the parameters
are not homogeneous and the word spans need not form a direct sum.

Whenever the word spans form a direct-sum decomposition (in particular for homogeneous
parameters), filtration membership is equivalent to vanishing of all homogeneous components
above the bound. In particular the filtration is separated.

These descriptions give the homogeneous case of the degree filtration used in the
associated-graded comparison for filtered quiver Hecke algebras.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2, for the presentation and
  reduced-crossing normal forms.
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (n : ℕ)

/-- The span of coloured words of degree `d` lies in filtration degree `d`, for every
parameter family. -/
theorem gradedPiece_le_degreeFiltration (d : ℤ) :
    gradedPiece P n d ≤ degreeFiltration P n d := by
  intro z hz
  rw [gradedPiece_def] at hz
  refine TauCeti.GradedAlgebra.map_mem_of_mem_wordSpan
    (AlgHom.id k (QuiverHeckeAlgebra P n)) (AddMonoidHom.id ℤ) (e := coloredGenerator P)
    (deg := generatorDegree A n) ?_ hz
  intro s
  obtain ⟨g, i⟩ := s
  cases g with
  | idempotent j =>
    simp only [coloredGenerator_idempotent, generatorDegree_idempotent]
    by_cases h : j = i
    · simpa [h] using e_mem_degreeFiltration (P := P) i
    · simp [e_mul_e, h]
  | dot r => simpa using y_mul_e_mem_degreeFiltration (P := P) r i
  | crossing r => simpa using psi_mul_e_mem_degreeFiltration (P := P) r i

/-- A coloured generator belongs to the filtration piece indexed by its assigned degree. -/
theorem coloredGenerator_mem_degreeFiltration (s : Generator I n × (Fin n → I)) :
    coloredGenerator P s ∈ degreeFiltration P n (generatorDegree A n s) :=
  gradedPiece_le_degreeFiltration P n _ (coloredGenerator_mem_gradedPiece P s)

/-- The degree filtration is exactly the sum of the coloured word spans whose assigned degrees
are at most `d`.
No filteredness or homogeneity hypothesis is needed. -/
theorem degreeFiltration_eq_iSup_gradedPiece (d : ℤ) :
    degreeFiltration P n d = ⨆ c : Set.Iic d, gradedPiece P n c := by
  let F : ℤ → Submodule k (QuiverHeckeAlgebra P n) :=
    fun d => ⨆ c : Set.Iic d, gradedPiece P n c
  have hF : Monotone F := by
    intro d f h
    dsimp only [F]
    simp_rw [iSup_subtype'']
    exact iSup_le_iSup_of_subset (Set.Iic_subset_Iic.mpr h)
  let : SetLike.GradedMonoid F :=
    { one_mem := Submodule.mem_iSup_of_mem ⟨0, by simp⟩ (SetLike.one_mem_graded _)
      mul_mem := by
        intro d f a b ha hb
        exact TauCeti.DirectSum.mul_mem_iSup
          (S := Set.Iic d) (T := Set.Iic f) (U := Set.Iic (d + f))
          (fun _ hi _ hj => Set.mem_Iic.mpr (add_le_add
            (Set.mem_Iic.mp hi) (Set.mem_Iic.mp hj))) ha hb }
  apply le_antisymm
  · apply (degreeFiltration_le_iff F hF).mpr ?_ d
    exact ⟨fun i => Submodule.mem_iSup_of_mem ⟨0, by simp⟩ (e_mem_gradedPiece P i),
      fun r i => Submodule.mem_iSup_of_mem ⟨_, by simp⟩ (y_mul_e_mem_gradedPiece P r i),
      fun r i => Submodule.mem_iSup_of_mem ⟨_, by simp⟩ (psi_mul_e_mem_gradedPiece P r i)⟩
  · exact iSup_le fun c => (gradedPiece_le_degreeFiltration P n c).trans
      (degreeFiltration_mono P n c.property)

/-- A filtration stage lies in a submodule exactly when that submodule contains every coloured word
whose total assigned degree is at most the stage bound. This holds for arbitrary parameters. -/
theorem degreeFiltration_le_iff_words (d : ℤ) (M : Submodule k (QuiverHeckeAlgebra P n)) :
    degreeFiltration P n d ≤ M ↔
      ∀ l : List (Generator I n × (Fin n → I)),
        (l.map (generatorDegree A n)).sum ≤ d → (l.map (coloredGenerator P)).prod ∈ M := by
  rw [degreeFiltration_eq_iSup_gradedPiece, iSup_le_iff]
  simp_rw [gradedPiece_le_iff]
  constructor
  · intro h l hl
    exact h ⟨_, hl⟩ l rfl
  · intro h c l hl
    exact h l (hl ▸ c.property)

section Decomposition

variable [DirectSum.Decomposition (gradedPiece P n)]

/-- When the word spans form a decomposition, the degree filtration cuts off precisely the
components above its bound. -/
theorem mem_degreeFiltration_iff_decompose {d : ℤ} {z : QuiverHeckeAlgebra P n} :
    z ∈ degreeFiltration P n d ↔
      ∀ c, d < c → (DirectSum.decompose (gradedPiece P n) z c : QuiverHeckeAlgebra P n) = 0 := by
  rw [degreeFiltration_eq_iSup_gradedPiece,
    TauCeti.DirectSum.mem_iSup_iff_decompose_eq_zero]
  simp

/-- When the word spans form a decomposition, the intersection of all filtration stages is zero.
Negative crossing degrees cause no failure of separatedness. -/
@[simp]
theorem iInf_degreeFiltration : ⨅ d, degreeFiltration P n d = ⊥ := by
  have htail (m : ℕ) : degreeFiltration P n (-(m : ℤ)) =
      TauCeti.DirectSum.degreeTail (gradedPiece P n) (fun c => -c) m := by
    rw [degreeFiltration_eq_iSup_gradedPiece, iSup_subtype'',
      TauCeti.DirectSum.degreeTail_def]
    have hc (c : ℤ) : c ∈ Set.Iic (-(m : ℤ)) ↔ (m : ℤ) ≤ -c := by
      simp only [Set.mem_Iic]
      omega
    simp_rw [hc]
  apply le_antisymm _ bot_le
  rw [← TauCeti.DirectSum.iInf_degreeTail_eq_bot (gradedPiece P n) (fun c => -c)]
  exact le_iInf fun m => htail m ▸ iInf_le (degreeFiltration P n) (-(m : ℤ))

end Decomposition

end TauCeti.KLR.QuiverHeckeAlgebra
