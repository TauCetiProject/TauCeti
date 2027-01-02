/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FilteredAlgebra.AssociatedGraded.Rees
public import Mathlib.RingTheory.GradedAlgebra.AlgHom
import TauCeti.RingTheory.Ideal.Quotient.Operations

/-!
# Maps on associated graded algebras

A filtration-preserving algebra homomorphism acts coefficientwise on the Rees algebra
(`AlgHom.mapRees`) and therefore induces a homomorphism of associated graded algebras. It
sends symbols to symbols of the same degree, so it is a graded algebra homomorphism for the
symbol gradings. If every target filtration piece is the image of the corresponding source
piece modulo the previous target piece, the induced map is surjective. This applies in particular
to the image filtration on a quotient algebra. The induced map is injective exactly when an element
of a source piece whose image lies in the previous target piece lies in the previous source piece.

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
  simp only [mapAssociatedGraded, Ideal.quotientMapₐ_comp, ← mapRees_comp]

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

/-- A map surjective in each degree modulo the previous filtration piece is surjective on
associated gradeds. -/
theorem mapAssociatedGraded_surjective
    (hs : ∀ p, G p ≤ (F p).map f.toLinearMap ⊔ G (p - 1)) :
    Function.Surjective (f.mapAssociatedGraded hf hF hG) := by
  intro x
  rw [← AlgHom.mem_range]
  induction x using AssociatedGraded.induction with
  | add x y hx hy => exact add_mem hx hy
  | symbol p c =>
    obtain ⟨a, ha, z, hz, hac⟩ := Submodule.mem_sup.mp (hs p c.property)
    obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.mp ha
    refine (AlgHom.mem_range _).mpr ⟨symbol F hF p ⟨b, hb⟩, ?_⟩
    rw [mapAssociatedGraded_symbol, symbol_eq_symbol_iff]
    simpa [← hac] using (G (p - 1)).neg_mem hz

/-- The associated graded map is injective exactly when an element of `F p` whose image drops one
step in the target filtration already drops one step in the source filtration. -/
theorem mapAssociatedGraded_injective_iff :
    Function.Injective (f.mapAssociatedGraded hf hF hG) ↔
      ∀ p, ∀ b ∈ F p, f b ∈ G (p - 1) → b ∈ F (p - 1) := by
  rw [injective_iff_map_eq_zero]
  refine ⟨fun h p b hb hfb ↦ ?_, fun h x hx ↦ ?_⟩
  · refine (symbol_eq_zero_iff hF ⟨b, hb⟩).1 (h _ ?_)
    rwa [mapAssociatedGraded_symbol, symbol_eq_zero_iff]
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [mapAssociatedGraded_mk, mk_eq_zero_iff] at hx
    refine (mk_eq_zero_iff hF x).2 fun p ↦ h p _ (mem_laurentCoeffSubalgebra_iff.1 x.property p) ?_
    simpa using hx p

end AlgHom
