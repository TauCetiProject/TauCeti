/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FilteredAlgebra.AssociatedGraded.Rees

/-!
# Maps on Rees and associated graded algebras

A filtration-preserving algebra homomorphism acts coefficientwise on the Rees algebra
and therefore induces a homomorphism of associated graded algebras. If it maps each
filtration piece onto the corresponding target piece, the induced map is surjective.
This applies in particular to the image filtration on a quotient algebra.

## References

* N. Bourbaki, *Commutative Algebra*, Chapter III, §2.3.
-/

public section

noncomputable section

namespace TauCeti.laurentCoeffSubalgebra

section Semiring

variable {R B C : Type*} [CommSemiring R] [Semiring B] [Semiring C] [Algebra R B] [Algebra R C]
  {F : ℤ → Submodule R B} {G : ℤ → Submodule R C}
  [SetLike.GradedMonoid F] [SetLike.GradedMonoid G]
  (f : B →ₐ[R] C) (hf : ∀ p, ∀ b ∈ F p, f b ∈ G p)

/-- Apply a filtration-preserving algebra homomorphism to every Rees coefficient. -/
def mapRees : laurentCoeffSubalgebra F →ₐ[R] laurentCoeffSubalgebra G :=
  ((AddMonoidAlgebra.mapAlgHom ℤ f).comp (laurentCoeffSubalgebra F).val).codRestrict
    (laurentCoeffSubalgebra G) fun x ↦ mem_laurentCoeffSubalgebra_iff.mpr fun p ↦ by
      simpa only [AlgHom.comp_apply, Subalgebra.val_apply, AddMonoidAlgebra.coeff_mapAlgHom]
        using hf p _ (mem_laurentCoeffSubalgebra_iff.mp x.property p)

/-- The induced Rees map applies the original map coefficientwise. -/
@[simp]
theorem coeff_mapRees (x : laurentCoeffSubalgebra F) (p : ℤ) :
    (mapRees f hf x : AddMonoidAlgebra C ℤ).coeff p =
      f ((x : AddMonoidAlgebra B ℤ).coeff p) := by
  simp [mapRees]

/-- The induced Rees map preserves monomials and their degrees. -/
@[simp]
theorem mapRees_single (p : ℤ) (b : F p) :
    mapRees f hf (single F p b) = single G p ⟨f b, hf p b b.property⟩ := by
  apply Subtype.ext
  apply AddMonoidAlgebra.coeff_injective
  ext q
  simp only [coeff_mapRees, coe_single, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, apply_ite f, map_zero]

variable (hF : (1 : B) ∈ F 1) (hG : (1 : C) ∈ G 1)

/-- The induced Rees map preserves the central parameter. -/
@[simp]
theorem mapRees_T : mapRees f hf (T F hF) = T G hG := by
  apply Subtype.ext
  apply AddMonoidAlgebra.coeff_injective
  ext q
  simp only [coeff_mapRees, coe_T, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, apply_ite f, map_zero, map_one]

end Semiring

variable {R B C : Type*} [CommRing R] [Ring B] [Ring C] [Algebra R B] [Algebra R C]
  {F : ℤ → Submodule R B} {G : ℤ → Submodule R C}
  [SetLike.GradedMonoid F] [SetLike.GradedMonoid G]
  (f : B →ₐ[R] C) (hf : ∀ p, ∀ b ∈ F p, f b ∈ G p)
  (hF : (1 : B) ∈ F 1) (hG : (1 : C) ∈ G 1)

/-- A filtration-preserving map induces a map of associated graded algebras. -/
def mapAssociatedGraded : AssociatedGraded F hF →ₐ[R] AssociatedGraded G hG :=
  Ideal.quotientMapₐ (Ideal.span {T G hG}) (mapRees f hf) <| by
    rw [Ideal.span_le]
    rintro x (rfl : x = T F hF)
    exact (mapRees_T f hf hF hG).symm ▸ Ideal.subset_span (Set.mem_singleton _)

/-- The associated graded map sends a symbol to the symbol of its image in the same degree. -/
@[simp]
theorem mapAssociatedGraded_symbol (p : ℤ) (b : F p) :
    mapAssociatedGraded f hf hF hG (symbol F hF p b) =
      symbol G hG p ⟨f b, hf p b b.property⟩ := by
  simp only [mapAssociatedGraded, symbol_apply, Ideal.quotient_map_mkₐ, mapRees_single,
    Ideal.Quotient.mkₐ_eq_mk]

/-- A map that is surjective in every filtration degree is surjective on associated gradeds. -/
theorem mapAssociatedGraded_surjective
    (hs : ∀ p, (F p).map f.toLinearMap = G p) :
    Function.Surjective (mapAssociatedGraded f hf hF hG) := by
  have hr : (⨆ p, LinearMap.range (symbol G hG p)) ≤
      (mapAssociatedGraded f hf hF hG).range.toSubmodule := by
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

end TauCeti.laurentCoeffSubalgebra
