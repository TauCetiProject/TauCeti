/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Grading
public import TauCeti.RepresentationTheory.KLR.DegreeFiltration.AssociatedGraded
public import TauCeti.RingTheory.FilteredAlgebra.AssociatedGraded.Map

/-!
# The degree filtration on cyclotomic quiver Hecke algebras

The image of the degree filtration of the quiver Hecke algebra gives an exhaustive,
multiplicative filtration on its cyclotomic quotient. For filtered parameters, the
homogeneous cyclotomic algebra surjects onto the associated graded of this filtration.
The comparison takes each coloured generator to its principal symbol. This is the
quotient comparison used to compare filtered cyclotomic algebras with their homogeneous
counterparts; no flatness or basis theorem is assumed here.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §3 and §4.
* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.
-/

public section

noncomputable section

open TauCeti.laurentCoeffSubalgebra

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (n : ℕ) (Λ : I → ℕ)

/-- The quotient degree filtration: an element has degree at most `d` if it has a lift
of degree at most `d` in the ordinary quiver Hecke algebra. -/
def degreeFiltration (d : ℤ) : Submodule k (CyclotomicQuiverHeckeAlgebra P n Λ) :=
  (QuiverHeckeAlgebra.degreeFiltration P n d).map mkAlgHom.toLinearMap

/-- The cyclotomic degree filtration is the image of the ordinary degree filtration. -/
theorem degreeFiltration_def (d : ℤ) : degreeFiltration P n Λ d =
    (QuiverHeckeAlgebra.degreeFiltration P n d).map mkAlgHom.toLinearMap := (rfl)

/-- Membership in the quotient filtration is equivalent to the existence of a filtered lift. -/
theorem mem_degreeFiltration_iff {d : ℤ} {x : CyclotomicQuiverHeckeAlgebra P n Λ} :
    x ∈ degreeFiltration P n Λ d ↔ ∃ a ∈ QuiverHeckeAlgebra.degreeFiltration P n d,
      mkAlgHom a = x := by
  rw [degreeFiltration_def, Submodule.mem_map]
  rfl

/-- The quotient map preserves the degree filtration. -/
theorem mkAlgHom_mem_degreeFiltration {d : ℤ} {a : QuiverHeckeAlgebra P n}
    (ha : a ∈ QuiverHeckeAlgebra.degreeFiltration P n d) :
    mkAlgHom a ∈ degreeFiltration P n Λ d :=
  (mem_degreeFiltration_iff P n Λ).mpr ⟨a, ha, rfl⟩

/-- The degree filtration of the cyclotomic quotient is increasing. -/
theorem degreeFiltration_mono : Monotone (degreeFiltration P n Λ) :=
  fun _ _ h ↦ Submodule.map_mono (QuiverHeckeAlgebra.degreeFiltration_mono P n h)

/-- The quotient degree filtration is multiplicative and contains the unit in degree zero. -/
instance : SetLike.GradedMonoid (degreeFiltration P n Λ) where
  one_mem := by
    simpa only [map_one] using mkAlgHom_mem_degreeFiltration P n Λ
      (SetLike.one_mem_graded (QuiverHeckeAlgebra.degreeFiltration P n))
  mul_mem _ _ _ _ ha hb := by
    obtain ⟨a, ha, hax⟩ := (mem_degreeFiltration_iff P n Λ).mp ha
    obtain ⟨b, hb, hby⟩ := (mem_degreeFiltration_iff P n Λ).mp hb
    rw [← hax, ← hby, ← map_mul]
    exact mkAlgHom_mem_degreeFiltration P n Λ (SetLike.mul_mem_graded ha hb)

/-- Every element of the cyclotomic quotient has finite filtration degree. -/
theorem exists_mem_degreeFiltration (x : CyclotomicQuiverHeckeAlgebra P n Λ) :
    ∃ d, x ∈ degreeFiltration P n Λ d := by
  obtain ⟨a, rfl⟩ := mkAlgHom_surjective x
  obtain ⟨d, hd⟩ := QuiverHeckeAlgebra.exists_mem_degreeFiltration a
  exact ⟨d, mkAlgHom_mem_degreeFiltration P n Λ hd⟩

/-- The quotient degree filtration exhausts the cyclotomic algebra. -/
@[simp]
theorem iSup_degreeFiltration : ⨆ d, degreeFiltration P n Λ d = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨d, hd⟩ := exists_mem_degreeFiltration P n Λ x
  exact Submodule.mem_iSup_of_mem d hd

/-- The unit lies in degree one, so the Rees algebra contains its central parameter. -/
theorem one_mem_degreeFiltration_one :
    (1 : CyclotomicQuiverHeckeAlgebra P n Λ) ∈ degreeFiltration P n Λ 1 :=
  degreeFiltration_mono P n Λ zero_le_one (SetLike.one_mem_graded _)

/-- The associated graded algebra of the degree filtration on the cyclotomic quotient. -/
abbrev DegreeAssociatedGraded :=
  AssociatedGraded (degreeFiltration P n Λ) (one_mem_degreeFiltration_one P n Λ)

/-- The quotient map on degree-associated-graded algebras. -/
def mkDegreeAssociatedGraded :
    QuiverHeckeAlgebra.DegreeAssociatedGraded P n →ₐ[k] DegreeAssociatedGraded P n Λ :=
  mapAssociatedGraded (F := QuiverHeckeAlgebra.degreeFiltration P n)
    (G := degreeFiltration P n Λ) mkAlgHom
    (fun _ _ ha ↦ mkAlgHom_mem_degreeFiltration P n Λ ha)
    (QuiverHeckeAlgebra.one_mem_degreeFiltration_one P n)
    (one_mem_degreeFiltration_one P n Λ)

/-- On a symbol, the graded quotient map applies the cyclotomic quotient to its representative. -/
@[simp]
theorem mkDegreeAssociatedGraded_symbol (d : ℤ)
    (a : QuiverHeckeAlgebra.degreeFiltration P n d) :
    mkDegreeAssociatedGraded P n Λ
        (symbol _ (QuiverHeckeAlgebra.one_mem_degreeFiltration_one P n) d a) =
      symbol _ (one_mem_degreeFiltration_one P n Λ) d
        ⟨mkAlgHom a, mkAlgHom_mem_degreeFiltration P n Λ a.property⟩ := by
  rw [mkDegreeAssociatedGraded, mapAssociatedGraded_symbol]

/-- The graded quotient map is surjective, since the quotient filtration is an image filtration. -/
theorem mkDegreeAssociatedGraded_surjective :
    Function.Surjective (mkDegreeAssociatedGraded P n Λ) := by
  apply mapAssociatedGraded_surjective
  exact fun _ ↦ (degreeFiltration_def P n Λ _).symm

variable {P n Λ} (hP : P.IsFiltered)

private theorem comparison_cyclotomic (r : Fin n) (hr : (r : ℕ) = 0) (i : Fin n → I) :
    ((mkDegreeAssociatedGraded P n Λ).comp
      (QuiverHeckeAlgebra.toDegreeAssociatedGraded n hP)) (QuiverHeckeAlgebra.y r) ^ Λ (i r) *
      ((mkDegreeAssociatedGraded P n Λ).comp
        (QuiverHeckeAlgebra.toDegreeAssociatedGraded n hP)) (QuiverHeckeAlgebra.e i) = 0 := by
  rw [← map_pow, ← map_mul, AlgHom.comp_apply,
    QuiverHeckeAlgebra.toDegreeAssociatedGraded_y_pow_mul_e,
    totalSymbol_of_mem _ (QuiverHeckeAlgebra.gradedPiece_le_degreeFiltration P n _
      (QuiverHeckeAlgebra.y_pow_mul_e_mem_gradedPiece P r i _)),
    mkDegreeAssociatedGraded_symbol, symbol_eq_zero_iff]
  simpa only [map_mul, map_pow, mkAlgHom_y_pow_mul_mkAlgHom_e r hr i] using
    (zero_mem (degreeFiltration P n Λ ((Λ (i r)) • (2 * A.symmetrizer (i r) : ℤ) - 1)))

variable (n Λ) in
/-- For filtered parameters, the homogeneous cyclotomic algebra maps to the associated
graded of the filtered cyclotomic algebra by taking principal symbols. -/
def toDegreeAssociatedGraded :
    CyclotomicQuiverHeckeAlgebra P.homogeneousPart n Λ →ₐ[k] DegreeAssociatedGraded P n Λ :=
  lift ((mkDegreeAssociatedGraded P n Λ).comp
    (QuiverHeckeAlgebra.toDegreeAssociatedGraded n hP)) (comparison_cyclotomic hP)

/-- The cyclotomic comparison on an ordinary KLR representative is the ordinary comparison
followed by the graded quotient map. -/
@[simp]
theorem toDegreeAssociatedGraded_mkAlgHom (a : QuiverHeckeAlgebra P.homogeneousPart n) :
    toDegreeAssociatedGraded n Λ hP (mkAlgHom a) =
      mkDegreeAssociatedGraded P n Λ (QuiverHeckeAlgebra.toDegreeAssociatedGraded n hP a) :=
  lift_mkAlgHom _ _ a

/-- The cyclotomic comparison intertwines the ordinary quotient and associated graded maps. -/
@[simp]
theorem toDegreeAssociatedGraded_comp_mkAlgHom :
    (toDegreeAssociatedGraded n Λ hP).comp mkAlgHom =
      (mkDegreeAssociatedGraded P n Λ).comp
        (QuiverHeckeAlgebra.toDegreeAssociatedGraded n hP) :=
  AlgHom.ext (toDegreeAssociatedGraded_mkAlgHom hP)

/-- The homogeneous cyclotomic algebra surjects onto the associated graded of the filtered
cyclotomic algebra. This does not assert injectivity or constancy of ranks. -/
theorem toDegreeAssociatedGraded_surjective :
    Function.Surjective (toDegreeAssociatedGraded n Λ hP) := by
  have h := (mkDegreeAssociatedGraded_surjective P n Λ).comp
    (QuiverHeckeAlgebra.toDegreeAssociatedGraded_surjective hP)
  rw [← AlgHom.coe_comp, ← toDegreeAssociatedGraded_comp_mkAlgHom hP] at h
  exact Function.Surjective.of_comp h

/-- The comparison preserves degrees for the homogeneous grading on its source and the
principal-symbol grading on its target. -/
theorem toDegreeAssociatedGraded_mem_gradedPiece {d : ℤ}
    {x : CyclotomicQuiverHeckeAlgebra P.homogeneousPart n Λ}
    (hx : x ∈ gradedPiece P.homogeneousPart n Λ d) :
    toDegreeAssociatedGraded n Λ hP x ∈
      laurentCoeffSubalgebra.gradedPiece (degreeFiltration P n Λ)
        (one_mem_degreeFiltration_one P n Λ) d := by
  obtain ⟨a, ha, rfl⟩ := mem_gradedPiece_iff.mp hx
  obtain ⟨b, hb⟩ := QuiverHeckeAlgebra.toDegreeAssociatedGraded_mem_range_symbol hP ha
  rw [toDegreeAssociatedGraded_mkAlgHom, ← hb, mkDegreeAssociatedGraded_symbol]
  exact (laurentCoeffSubalgebra.mem_gradedPiece_iff _).mpr ⟨_, rfl⟩

variable (n Λ) in
/-- The cyclotomic comparison bundled as a graded algebra homomorphism. -/
def toDegreeAssociatedGradedHom : gradedPiece P.homogeneousPart n Λ →ₐᵍ[k]
    laurentCoeffSubalgebra.gradedPiece (degreeFiltration P n Λ)
      (one_mem_degreeFiltration_one P n Λ) where
  __ := toDegreeAssociatedGraded n Λ hP
  map_mem := toDegreeAssociatedGraded_mem_gradedPiece hP

/-- Forgetting the grading recovers the cyclotomic comparison map. -/
@[simp]
theorem toDegreeAssociatedGradedHom_toAlgHom :
    (toDegreeAssociatedGradedHom n Λ hP).toAlgHom = toDegreeAssociatedGraded n Λ hP := (rfl)

/-- The bundled graded comparison has the same values as the comparison map. -/
@[simp]
theorem toDegreeAssociatedGradedHom_apply
    (x : CyclotomicQuiverHeckeAlgebra P.homogeneousPart n Λ) :
    toDegreeAssociatedGradedHom n Λ hP x = toDegreeAssociatedGraded n Λ hP x := (rfl)

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
