/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.DegreeFiltration.Basic
public import TauCeti.RepresentationTheory.KLR.GradedFinite
import TauCeti.Algebra.DirectSum.Supported

/-!
# Coloured word spans and the degree filtration

For every parameter family, the degree filtration is the sum of coloured word spans whose
assigned degrees are at most the filtration bound. This identifies the filtration defined
by closure rules with the filtration defined by generator words, even when the parameters
are not homogeneous and the word spans need not form a direct sum.

For homogeneous parameters, filtration membership is equivalent to vanishing of all
homogeneous components above the bound. In particular the filtration is separated. Combining
the grading with reduced-crossing spanning gives degree straightening: the degree-bounded
normal forms span exactly the corresponding filtration stage. Independence of normal forms
and faithfulness of the polynomial action are not required.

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
  apply (gradedPiece_le_iff P d _).mpr
  intro l hl
  subst d
  have hg (s : Generator I n × (Fin n → I)) :
      coloredGenerator P s ∈ degreeFiltration P n (generatorDegree A n s) := by
    obtain ⟨g, i⟩ := s
    cases g with
    | idempotent j =>
      simp only [coloredGenerator_idempotent, generatorDegree_idempotent]
      by_cases h : j = i
      · simpa [h] using e_mem_degreeFiltration (P := P) i
      · simp [e_mul_e, h]
    | dot r => simpa using y_mul_e_mem_degreeFiltration (P := P) r i
    | crossing r => simpa using psi_mul_e_mem_degreeFiltration (P := P) r i
  exact SetLike.list_prod_map_mem_graded l (generatorDegree A n) (coloredGenerator P)
    (fun s _ => hg s)

/-- The degree filtration is exactly the sum of the coloured word spans below its bound.
No filteredness or homogeneity hypothesis is needed. -/
theorem degreeFiltration_eq_iSup_gradedPiece (d : ℤ) :
    degreeFiltration P n d = ⨆ c : Set.Iic d, gradedPiece P n c := by
  let F : ℤ → Submodule k (QuiverHeckeAlgebra P n) :=
    fun d => ⨆ c : Set.Iic d, gradedPiece P n c
  have hF : Monotone F := fun d f h =>
    iSup_mono' fun c => ⟨⟨c, c.property.trans h⟩, le_rfl⟩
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

section Homogeneous

variable [Fact P.IsHomogeneous]

/-- For homogeneous parameters, the degree filtration cuts off precisely the homogeneous
components above its bound. -/
theorem mem_degreeFiltration_iff {d : ℤ} {z : QuiverHeckeAlgebra P n} :
    z ∈ degreeFiltration P n d ↔
      ∀ c, d < c → (DirectSum.decompose (gradedPiece P n) z c : QuiverHeckeAlgebra P n) = 0 := by
  rw [degreeFiltration_eq_iSup_gradedPiece,
    TauCeti.DirectSum.mem_iSup_iff_decompose_eq_zero]
  simp

/-- For homogeneous parameters, the intersection of all degree-filtration stages is zero.
Negative crossing degrees cause no failure of separatedness. -/
@[simp]
theorem iInf_degreeFiltration : ⨅ d, degreeFiltration P n d = ⊥ := by
  apply le_antisymm _ bot_le
  intro z hz
  rw [Submodule.mem_bot]
  apply (DirectSum.decompose (gradedPiece P n)).injective
  apply DFinsupp.ext
  intro c
  apply Subtype.ext
  simpa using (mem_degreeFiltration_iff P n).mp
    ((Submodule.mem_iInf _).mp hz (c - 1)) c (by omega)

/-- **Degree straightening for homogeneous parameters.** The degree filtration is spanned by
reduced-crossing normal forms of degree at most its bound. -/
theorem degreeFiltration_eq_span_psi_mul_monomial_mul_e
    (ω : Equiv.Perm (Fin n) → List (Fin (n - 1)))
    (hω : ∀ w, (permCoxeterSystem n).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem n).wordProd (ω w) = w) (d : ℤ) :
    degreeFiltration P n d = Submodule.span k {z | ∃ (w : Equiv.Perm (Fin n))
      (a : Fin n →₀ ℕ) (i : Fin n → I),
      A.permutationDegree w i + Finsupp.weight (fun r => 2 * A.symmetrizer (i r)) a ≤ d ∧
      ((ω w).map psi).prod * orderedProdEval y (MvPolynomial.monomial a (1 : k)) * e i = z} := by
  rw [degreeFiltration_eq_iSup_gradedPiece]
  simp_rw [gradedPiece_eq_span P ω hω hprod,
    Submodule.iSup_span]
  congr 1
  ext z
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Subtype.exists, Set.mem_Iic]
  constructor
  · rintro ⟨c, hc, w, a, i, hd, rfl⟩
    exact ⟨w, a, i, hd ▸ hc, rfl⟩
  · rintro ⟨w, a, i, hd, rfl⟩
    exact ⟨_, hd, w, a, i, rfl, rfl⟩

end Homogeneous

end TauCeti.KLR.QuiverHeckeAlgebra
