/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Grading
public import TauCeti.RepresentationTheory.KLR.DegreeFiltration.AssociatedGraded
public import TauCeti.RepresentationTheory.KLR.DegreeFiltration.Finite
public import TauCeti.RingTheory.FilteredAlgebra.AssociatedGraded.Map
import TauCeti.RingTheory.GradedAlgebra.Basic

/-!
# The degree filtration on cyclotomic quiver Hecke algebras

The image of the degree filtration of the quiver Hecke algebra gives an exhaustive,
multiplicative filtration on its cyclotomic quotient. For filtered parameters, the
homogeneous cyclotomic algebra surjects onto the associated graded of this filtration.
The comparison takes each coloured generator to its principal symbol. This is the
quotient comparison used to compare filtered cyclotomic algebras with their homogeneous
counterparts; no flatness or basis theorem is assumed here. For filtered parameters, each
filtration stage is finite over the coefficient ring and all sufficiently negative stages
vanish, uniformly in the cyclotomic weight. In particular this filtration is separated.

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
instance : SetLike.GradedMonoid (degreeFiltration P n Λ) :=
  TauCeti.GradedAlgebra.gradedMonoid_map _ mkAlgHom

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
  mkAlgHom.mapAssociatedGraded (F := QuiverHeckeAlgebra.degreeFiltration P n)
    (G := degreeFiltration P n Λ) (fun _ _ ha ↦ mkAlgHom_mem_degreeFiltration P n Λ ha)
    (QuiverHeckeAlgebra.one_mem_degreeFiltration_one P n)
    (one_mem_degreeFiltration_one P n Λ)

/-- The graded quotient map is the associated graded map induced by the cyclotomic quotient. -/
theorem mkDegreeAssociatedGraded_def :
    mkDegreeAssociatedGraded P n Λ =
      mkAlgHom.mapAssociatedGraded (F := QuiverHeckeAlgebra.degreeFiltration P n)
        (G := degreeFiltration P n Λ) (fun _ _ ha ↦ mkAlgHom_mem_degreeFiltration P n Λ ha)
        (QuiverHeckeAlgebra.one_mem_degreeFiltration_one P n)
        (one_mem_degreeFiltration_one P n Λ) := (rfl)

/-- On a symbol, the graded quotient map applies the cyclotomic quotient to its representative. -/
@[simp]
theorem mkDegreeAssociatedGraded_symbol (d : ℤ)
    (a : QuiverHeckeAlgebra.degreeFiltration P n d) :
    mkDegreeAssociatedGraded P n Λ
        (symbol _ (QuiverHeckeAlgebra.one_mem_degreeFiltration_one P n) d a) =
      symbol _ (one_mem_degreeFiltration_one P n Λ) d
        ⟨mkAlgHom a, mkAlgHom_mem_degreeFiltration P n Λ a.property⟩ := by
  rw [mkDegreeAssociatedGraded, AlgHom.mapAssociatedGraded_symbol]

/-- The graded quotient map is surjective, since the quotient filtration is an image filtration. -/
theorem mkDegreeAssociatedGraded_surjective :
    Function.Surjective (mkDegreeAssociatedGraded P n Λ) := by
  apply AlgHom.mapAssociatedGraded_surjective
  exact fun _ ↦ (degreeFiltration_def P n Λ _).le.trans le_sup_left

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
  lift_comp_mkAlgHom _ _

/-- The homogeneous cyclotomic algebra surjects onto the associated graded of the filtered
cyclotomic algebra. This does not assert injectivity or constancy of ranks. -/
theorem toDegreeAssociatedGraded_surjective :
    Function.Surjective (toDegreeAssociatedGraded n Λ hP) := by
  have h := (mkDegreeAssociatedGraded_surjective P n Λ).comp
    (QuiverHeckeAlgebra.toDegreeAssociatedGraded_surjective hP)
  rw [← AlgHom.coe_comp, ← toDegreeAssociatedGraded_comp_mkAlgHom hP] at h
  exact Function.Surjective.of_comp h

variable (n Λ) in
/-- The cyclotomic comparison bundled as a graded algebra homomorphism: it is the descent of
the graded ordinary comparison followed by the graded quotient map. -/
def toDegreeAssociatedGradedHom : gradedPiece P.homogeneousPart n Λ →ₐᵍ[k]
    laurentCoeffSubalgebra.gradedPiece (degreeFiltration P n Λ)
      (one_mem_degreeFiltration_one P n Λ) :=
  liftGraded (Λ := Λ) ((mkAlgHom.mapAssociatedGradedHom
    (F := QuiverHeckeAlgebra.degreeFiltration P n) (G := degreeFiltration P n Λ)
    (fun _ _ ha ↦ mkAlgHom_mem_degreeFiltration P n Λ ha)
    (QuiverHeckeAlgebra.one_mem_degreeFiltration_one P n)
    (one_mem_degreeFiltration_one P n Λ)).comp
      (QuiverHeckeAlgebra.toDegreeAssociatedGradedHom n hP)) fun r hr i ↦ by
    simpa only [GradedAlgHom.comp_apply, AlgHom.mapAssociatedGradedHom_apply,
      QuiverHeckeAlgebra.toDegreeAssociatedGradedHom_apply, AlgHom.comp_apply,
      mkDegreeAssociatedGraded] using comparison_cyclotomic hP r hr i

/-- Forgetting the grading recovers the cyclotomic comparison map. -/
@[simp]
theorem toDegreeAssociatedGradedHom_toAlgHom :
    (toDegreeAssociatedGradedHom n Λ hP).toAlgHom = toDegreeAssociatedGraded n Λ hP := by
  apply hom_ext
  rw [toDegreeAssociatedGradedHom, liftGraded_toAlgHom, lift_comp_mkAlgHom,
    toDegreeAssociatedGraded_comp_mkAlgHom, GradedAlgHom.comp_toAlgHom,
    AlgHom.mapAssociatedGradedHom_toAlgHom, QuiverHeckeAlgebra.toDegreeAssociatedGradedHom_toAlgHom]
  rfl

/-- The bundled graded comparison has the same values as the comparison map. -/
@[simp]
theorem toDegreeAssociatedGradedHom_apply
    (x : CyclotomicQuiverHeckeAlgebra P.homogeneousPart n Λ) :
    toDegreeAssociatedGradedHom n Λ hP x = toDegreeAssociatedGraded n Λ hP x :=
  DFunLike.congr_fun (toDegreeAssociatedGradedHom_toAlgHom hP) x

/-- The comparison preserves degrees for the homogeneous grading on its source and the
principal-symbol grading on its target. -/
theorem toDegreeAssociatedGraded_mem_gradedPiece {d : ℤ}
    {x : CyclotomicQuiverHeckeAlgebra P.homogeneousPart n Λ}
    (hx : x ∈ gradedPiece P.homogeneousPart n Λ d) :
    toDegreeAssociatedGraded n Λ hP x ∈
      laurentCoeffSubalgebra.gradedPiece (degreeFiltration P n Λ)
        (one_mem_degreeFiltration_one P n Λ) d :=
  toDegreeAssociatedGradedHom_apply hP x ▸ GradedFunLike.map_mem _ hx

variable (P n)

omit Λ in
/-- For filtered parameters, every stage of the cyclotomic degree filtration is finite over
the coefficient ring. -/
theorem finite_degreeFiltration_of_isFiltered (hP : P.IsFiltered) (Λ : I → ℕ) (d : ℤ) :
    Module.Finite k (degreeFiltration P n Λ d) := by
  have := QuiverHeckeAlgebra.finite_degreeFiltration_of_isFiltered P hP (n := n) d
  rw [degreeFiltration_def]
  exact Module.Finite.map _ _

omit Λ in
/-- For filtered parameters, a single lower bound makes the degree filtration vanish for
every cyclotomic weight. -/
theorem exists_forall_lt_degreeFiltration_eq_bot_of_isFiltered (hP : P.IsFiltered) :
    ∃ N : ℤ, ∀ Λ : I → ℕ, ∀ d < N, degreeFiltration P n Λ d = ⊥ := by
  obtain ⟨N, hN⟩ :=
    QuiverHeckeAlgebra.exists_forall_lt_degreeFiltration_eq_bot_of_isFiltered P hP (n := n)
  exact ⟨N, fun Λ d hd => by rw [degreeFiltration_def, hN d hd, Submodule.map_bot]⟩

omit Λ in
/-- The cyclotomic degree filtration is separated for filtered parameters. -/
@[simp]
theorem iInf_degreeFiltration_of_isFiltered (hP : P.IsFiltered) (Λ : I → ℕ) :
    ⨅ d, degreeFiltration P n Λ d = ⊥ := by
  obtain ⟨N, hN⟩ := exists_forall_lt_degreeFiltration_eq_bot_of_isFiltered P n hP
  exact le_antisymm ((iInf_le _ (N - 1)).trans (by rw [hN Λ _ (by omega)])) bot_le

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
