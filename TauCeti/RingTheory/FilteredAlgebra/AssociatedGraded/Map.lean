/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FilteredAlgebra.AssociatedGraded.Rees
public import Mathlib.RingTheory.GradedAlgebra.AlgHom

/-!
# Maps on associated graded algebras

A filtration-preserving algebra homomorphism acts coefficientwise on the Rees algebra
(`AlgHom.mapRees`) and therefore induces a homomorphism of associated graded algebras. It
sends symbols to symbols of the same degree, so it is a graded algebra homomorphism for the
symbol gradings. If it maps each filtration piece onto the corresponding target piece, the
induced map is surjective. This applies in particular to the image filtration on a quotient
algebra.

## References

* N. Bourbaki, *Commutative Algebra*, Chapter III, §2.3.
-/

public section

noncomputable section

namespace AlgHom

open TauCeti TauCeti.laurentCoeffSubalgebra

variable {R B C D : Type*} [CommRing R] [Ring B] [Ring C] [Ring D]
  [Algebra R B] [Algebra R C] [Algebra R D]
  {F : ℤ → Submodule R B} {G : ℤ → Submodule R C} {H : ℤ → Submodule R D}
  [SetLike.GradedMonoid F] [SetLike.GradedMonoid G] [SetLike.GradedMonoid H]
  (f : B →ₐ[R] C) (hf : ∀ p, ∀ b ∈ F p, f b ∈ G p)
  (hF : (1 : B) ∈ F 1) (hG : (1 : C) ∈ G 1) (hH : (1 : D) ∈ H 1)

/-- A filtration-preserving map induces a map of associated graded algebras. -/
def mapAssociatedGraded : AssociatedGraded F hF →ₐ[R] AssociatedGraded G hG :=
  Ideal.quotientMapₐ (Ideal.span {T G hG}) (f.mapRees hf) <| by
    rw [Ideal.span_le]
    rintro x (rfl : x = T F hF)
    exact (f.mapRees_T hf hF hG).symm ▸ Ideal.subset_span (Set.mem_singleton _)

/-- The associated graded map is induced by the Rees map on representatives. -/
@[simp]
theorem mapAssociatedGraded_mk (x : laurentCoeffSubalgebra F) :
    f.mapAssociatedGraded hf hF hG (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (f.mapRees hf x) :=
  (rfl)

/-- The associated graded map sends a symbol to the symbol of its image in the same degree. -/
@[simp]
theorem mapAssociatedGraded_symbol (p : ℤ) (b : F p) :
    f.mapAssociatedGraded hf hF hG (symbol F hF p b) =
      symbol G hG p ⟨f b, hf p b b.property⟩ := by
  rw [symbol_apply, mapAssociatedGraded_mk, mapRees_single, symbol_apply]

/-- The identity induces the identity on associated graded algebras. -/
@[simp]
theorem mapAssociatedGraded_id :
    (AlgHom.id R B).mapAssociatedGraded (fun _ _ hb ↦ hb) hF hF = AlgHom.id R _ := by
  refine AlgHom.ext fun x ↦ ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (mapAssociatedGraded_mk _ _ hF hF x).trans (by simp)

/-- Associated graded maps are compatible with composition. -/
theorem mapAssociatedGraded_comp (g : C →ₐ[R] D) (hg : ∀ p, ∀ c ∈ G p, g c ∈ H p) :
    (g.comp f).mapAssociatedGraded (fun p b hb ↦ hg p (f b) (hf p b hb)) hF hH =
      (g.mapAssociatedGraded hg hG hH).comp (f.mapAssociatedGraded hf hF hG) := by
  refine AlgHom.ext fun x ↦ ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [AlgHom.comp_apply, mapAssociatedGraded_mk, mapAssociatedGraded_mk, ← AlgHom.comp_apply,
    ← mapRees_comp]
  exact mapAssociatedGraded_mk _ _ hF hH x

/-- The associated graded map preserves the symbol degree. -/
theorem mapAssociatedGraded_mem_gradedPiece {p : ℤ} {x : AssociatedGraded F hF}
    (hx : x ∈ gradedPiece F hF p) :
    f.mapAssociatedGraded hf hF hG x ∈ gradedPiece G hG p := by
  obtain ⟨b, rfl⟩ := (mem_gradedPiece_iff hF).mp hx
  rw [mapAssociatedGraded_symbol]
  exact (mem_gradedPiece_iff hG).mpr ⟨_, rfl⟩

/-- The associated graded map, bundled as a homomorphism of graded algebras for the symbol
gradings. -/
def mapAssociatedGradedHom : gradedPiece F hF →ₐᵍ[R] gradedPiece G hG where
  __ := f.mapAssociatedGraded hf hF hG
  map_mem := f.mapAssociatedGraded_mem_gradedPiece hf hF hG

/-- Forgetting the grading recovers the associated graded map. -/
@[simp]
theorem mapAssociatedGradedHom_toAlgHom :
    (f.mapAssociatedGradedHom hf hF hG).toAlgHom = f.mapAssociatedGraded hf hF hG := (rfl)

/-- The bundled graded map has the same values as the associated graded map. -/
@[simp]
theorem mapAssociatedGradedHom_apply (x : AssociatedGraded F hF) :
    f.mapAssociatedGradedHom hf hF hG x = f.mapAssociatedGraded hf hF hG x := (rfl)

/-- A map that is surjective in every filtration degree is surjective on associated gradeds. -/
theorem mapAssociatedGraded_surjective
    (hs : ∀ p, (F p).map f.toLinearMap = G p) :
    Function.Surjective (f.mapAssociatedGraded hf hF hG) := by
  have hr : (⨆ p, LinearMap.range (symbol G hG p)) ≤
      (f.mapAssociatedGraded hf hF hG).range.toSubmodule := by
    refine iSup_le fun p ↦ ?_
    rintro _ ⟨c, rfl⟩
    have hc : (c : C) ∈ (F p).map f.toLinearMap := (hs p).ge c.property
    obtain ⟨b, hb, hbc⟩ := Submodule.mem_map.mp hc
    refine (AlgHom.mem_range _).mpr ⟨symbol F hF p ⟨b, hb⟩, ?_⟩
    · rw [mapAssociatedGraded_symbol]
      congr 1
      exact Subtype.ext hbc
  intro x
  exact hr (iSup_range_symbol hG ▸ Submodule.mem_top)

end AlgHom
