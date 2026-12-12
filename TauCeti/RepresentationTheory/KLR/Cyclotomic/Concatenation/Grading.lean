/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Concatenation.Basic
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Grading
public import TauCeti.RepresentationTheory.KLR.Concatenation.Grading

/-!
# Graded cyclotomic strand placement

The initial-block map between cyclotomic quiver Hecke algebras preserves degrees, since it is
induced by the degree-preserving block map before quotienting. Consequently mixed
concatenation adds the degrees of its cyclotomic initial block and its unrestricted final
block. These are the scalar maps for graded cyclotomic induction and restriction.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.
-/

public section

noncomputable section

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {Λ : I → ℕ} {n m : ℕ}

/-- Initial-block placement of cyclotomic elements preserves their coloured-word degree. -/
theorem initialBlockMap_mem_gradedPiece (h : n ≤ m) {d : ℤ}
    {x : CyclotomicQuiverHeckeAlgebra P n Λ} (hx : x ∈ gradedPiece P n Λ d) :
    initialBlockMap P Λ n m h x ∈ gradedPiece P m Λ d := by
  obtain ⟨a, ha, rfl⟩ := mem_gradedPiece_iff.mp hx
  rw [initialBlockMap_mkAlgHom]
  exact mkAlgHom_mem_gradedPiece (blockMap_mem_gradedPiece (by omega) ha)

/-- Initial-block placement between the graded cyclotomic algebras. -/
def initialBlockMapGraded [Fact P.IsHomogeneous] (h : n ≤ m) :
    gradedPiece P n Λ →ₐᵍ[k] gradedPiece P m Λ where
  __ := initialBlockMap P Λ n m h
  map_mem := initialBlockMap_mem_gradedPiece h

@[simp]
theorem initialBlockMapGraded_toAlgHom [Fact P.IsHomogeneous] (h : n ≤ m) :
    (initialBlockMapGraded (P := P) (Λ := Λ) h).toAlgHom = initialBlockMap P Λ n m h := (rfl)

@[simp]
theorem initialBlockMapGraded_apply [Fact P.IsHomogeneous] (h : n ≤ m)
    (x : CyclotomicQuiverHeckeAlgebra P n Λ) :
    initialBlockMapGraded (P := P) (Λ := Λ) h x = initialBlockMap P Λ n m h x := (rfl)

/-- The graded initial-block map agrees with block placement on representatives. -/
@[simp]
theorem initialBlockMapGraded_comp_mkGradedAlgHom [Fact P.IsHomogeneous] (h : n ≤ m) :
    (initialBlockMapGraded (P := P) (Λ := Λ) h).comp mkGradedAlgHom =
      mkGradedAlgHom.comp (blockMapGraded (P := P) (by omega : 0 + n ≤ m)) := by
  apply GradedAlgHom.coe_toAlgHom_injective
  simp only [GradedAlgHom.comp_toAlgHom, initialBlockMapGraded_toAlgHom,
    mkGradedAlgHom_toAlgHom, blockMapGraded_toAlgHom, initialBlockMap_comp_mkAlgHom]

/-- Mixed cyclotomic concatenation adds degrees, using the ordinary unsigned tensor product. -/
theorem concat_tmul_mem_gradedPiece {d d' : ℤ}
    {x : CyclotomicQuiverHeckeAlgebra P n Λ} {z : QuiverHeckeAlgebra P m}
    (hx : x ∈ gradedPiece P n Λ d) (hz : z ∈ QuiverHeckeAlgebra.gradedPiece P m d') :
    concat P Λ n m (x ⊗ₜ[k] z) ∈ gradedPiece P (n + m) Λ (d + d') := by
  rw [concat_tmul, finalBlockMap_apply]
  exact SetLike.mul_mem_graded (initialBlockMap_mem_gradedPiece (by omega) hx)
    (mkAlgHom_mem_gradedPiece (blockMap_mem_gradedPiece le_rfl hz))

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
