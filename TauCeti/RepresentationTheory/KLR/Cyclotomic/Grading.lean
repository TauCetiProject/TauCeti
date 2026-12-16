/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Basic
public import TauCeti.RepresentationTheory.KLR.Grading
import TauCeti.RingTheory.TwoSidedIdeal.Homogeneous
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

/-!
# Grading of cyclotomic quiver Hecke algebras

For homogeneous parameters, the cyclotomic ideal is homogeneous: its generators
`y₁ ^ Λ(i₁) e(i)` have degree `2 Λ(i₁) d_(i₁)`. Thus the images of the homogeneous pieces
of the quiver Hecke algebra give an integer grading of its cyclotomic quotient over every
commutative coefficient ring. The weight `Λ : I → ℕ` is arbitrary.

The quotient map is a graded algebra map, and any graded representation satisfying the
cyclotomic relations factors uniquely through it as a graded algebra map. In particular,
the sequence idempotents retain degree zero and the coloured dots and crossings retain
their degrees. This grading supplies the coefficient algebra for graded cyclotomic modules
and their shifts.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.
* The grading descends using `TwoSidedIdeal.homogeneous_span` and
  `TauCeti.GradedAlgebra.isInternal_map`.
-/

public section

noncomputable section

open scoped DirectSum

namespace TauCeti.KLR

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n : ℕ} {Λ : I → ℕ}

namespace QuiverHeckeAlgebra

/-- For homogeneous parameters, the cyclotomic ideal is homogeneous for the coloured grading.
The weight need not be constant on the colours. -/
theorem isHomogeneous_cyclotomicIdeal [Fact P.IsHomogeneous] :
    (cyclotomicIdeal P n Λ).asIdeal.IsHomogeneous (gradedPiece P n) := by
  rw [cyclotomicIdeal_def]
  refine TwoSidedIdeal.homogeneous_span _ ?_
  rintro _ ⟨r, _, i, rfl⟩
  exact ⟨_, y_pow_mul_e_mem_gradedPiece P r i _⟩

end QuiverHeckeAlgebra

namespace CyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra

variable (P n Λ)

/-- The degree-`d` piece of the cyclotomic quotient, defined as the image of the corresponding
piece of the quiver Hecke algebra. For homogeneous parameters these pieces form a grading. -/
def gradedPiece (d : ℤ) : Submodule k (CyclotomicQuiverHeckeAlgebra P n Λ) :=
  (QuiverHeckeAlgebra.gradedPiece P n d).map mkAlgHom.toLinearMap

variable {P n Λ}

/-- The cyclotomic homogeneous piece is the image of the ambient homogeneous piece. -/
theorem gradedPiece_def (d : ℤ) :
    gradedPiece P n Λ d =
      (QuiverHeckeAlgebra.gradedPiece P n d).map mkAlgHom.toLinearMap := (rfl)

/-- A homogeneous cyclotomic element has a homogeneous quiver Hecke representative of the
same degree. -/
@[simp]
theorem mem_gradedPiece_iff {d : ℤ} {x : CyclotomicQuiverHeckeAlgebra P n Λ} :
    x ∈ gradedPiece P n Λ d ↔
      ∃ a ∈ QuiverHeckeAlgebra.gradedPiece P n d, mkAlgHom a = x :=
  Submodule.mem_map

/-- The quotient map preserves the degree of homogeneous elements. -/
theorem mkAlgHom_mem_gradedPiece {d : ℤ} {a : QuiverHeckeAlgebra P n}
    (ha : a ∈ QuiverHeckeAlgebra.gradedPiece P n d) :
    mkAlgHom (Λ := Λ) a ∈ gradedPiece P n Λ d :=
  Submodule.mem_map.mpr ⟨a, ha, rfl⟩

/-- Multiplication in the cyclotomic quotient adds degrees. -/
instance : SetLike.GradedMonoid (gradedPiece P n Λ) where
  one_mem := by
    simpa using mkAlgHom_mem_gradedPiece (Λ := Λ)
      (SetLike.one_mem_graded (QuiverHeckeAlgebra.gradedPiece P n))
  mul_mem _ _ _ _ hx hy := by
    obtain ⟨a, ha, rfl⟩ := mem_gradedPiece_iff.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_gradedPiece_iff.mp hy
    simpa only [← map_mul] using mkAlgHom_mem_gradedPiece (Λ := Λ)
      (SetLike.mul_mem_graded ha hb)

/-- The images of the quiver Hecke homogeneous pieces decompose the cyclotomic quotient. -/
theorem isInternal_gradedPiece (hP : P.IsHomogeneous) :
    DirectSum.IsInternal (gradedPiece P n Λ) := by
  let : Fact P.IsHomogeneous := ⟨hP⟩
  have hker : RingHom.ker (mkAlgHom (P := P) (n := n) (Λ := Λ) :
      QuiverHeckeAlgebra P n →+* CyclotomicQuiverHeckeAlgebra P n Λ) =
      (cyclotomicIdeal P n Λ).asIdeal := by
    ext a
    simp only [RingHom.mem_ker, RingHom.coe_coe, mkAlgHom_eq_zero_iff, TwoSidedIdeal.mem_asIdeal]
  exact TauCeti.GradedAlgebra.isInternal_map (QuiverHeckeAlgebra.gradedPiece P n)
    mkAlgHom mkAlgHom_surjective (hker ▸ isHomogeneous_cyclotomicIdeal)

/-- For homogeneous parameters the cyclotomic quotient inherits the integer grading. -/
instance instGradedAlgebra [Fact P.IsHomogeneous] : GradedAlgebra (gradedPiece P n Λ) :=
  (isInternal_gradedPiece (Fact.out)).gradedAlgebra

/-- Sequence idempotents have degree zero in the cyclotomic quotient. -/
theorem mkAlgHom_e_mem_gradedPiece (i : Fin n → I) :
    mkAlgHom (Λ := Λ) (e (P := P) i) ∈ gradedPiece P n Λ 0 :=
  mkAlgHom_mem_gradedPiece (e_mem_gradedPiece P i)

/-- A coloured cyclotomic dot has degree `2d_(iᵣ)`. -/
theorem mkAlgHom_y_mul_mkAlgHom_e_mem_gradedPiece (r : Fin n) (i : Fin n → I) :
    mkAlgHom (Λ := Λ) (y (P := P) r) * mkAlgHom (e i) ∈
      gradedPiece P n Λ (2 * A.symmetrizer (i r)) := by
  rw [← map_mul]
  exact mkAlgHom_mem_gradedPiece (y_mul_e_mem_gradedPiece P r i)

/-- A coloured cyclotomic crossing has the same degree as its ambient crossing. -/
theorem mkAlgHom_psi_mul_mkAlgHom_e_mem_gradedPiece (r : Fin (n - 1)) (i : Fin n → I) :
    mkAlgHom (Λ := Λ) (psi (P := P) r) * mkAlgHom (e i) ∈
      gradedPiece P n Λ (A.crossingDegree (i ⟨r, by omega⟩) (i ⟨r + 1, by omega⟩)) := by
  rw [← map_mul]
  exact mkAlgHom_mem_gradedPiece (psi_mul_e_mem_gradedPiece P r i)

variable [Fact P.IsHomogeneous]

/-- The canonical graded quotient map to the cyclotomic algebra. -/
def mkGradedAlgHom : QuiverHeckeAlgebra.gradedPiece P n →ₐᵍ[k] gradedPiece P n Λ where
  __ := mkAlgHom
  map_mem := mkAlgHom_mem_gradedPiece

@[simp]
theorem mkGradedAlgHom_toAlgHom :
    (mkGradedAlgHom (P := P) (n := n) (Λ := Λ)).toAlgHom = mkAlgHom := (rfl)

@[simp]
theorem mkGradedAlgHom_apply (a : QuiverHeckeAlgebra P n) :
    mkGradedAlgHom (Λ := Λ) a = mkAlgHom a := (rfl)

section Lift

variable {B : Type*} [Semiring B] [Algebra k B] {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ]

/-- Graded maps out of a cyclotomic quotient are determined by their composites with the
quotient map. -/
@[ext high]
theorem gradedAlgHom_ext {f g : gradedPiece P n Λ →ₐᵍ[k] ℬ}
    (h : f.comp mkGradedAlgHom = g.comp mkGradedAlgHom) : f = g := by
  apply GradedAlgHom.coe_toAlgHom_injective
  apply hom_ext
  simpa only [GradedAlgHom.comp_toAlgHom, mkGradedAlgHom_toAlgHom] using
    congrArg GradedAlgHom.toAlgHom h

variable (f : QuiverHeckeAlgebra.gradedPiece P n →ₐᵍ[k] ℬ)
  (h : ∀ (r : Fin n) (_ : (r : ℕ) = 0) (i : Fin n → I),
    f (y r) ^ Λ (i r) * f (e i) = 0)

/-- A graded representation satisfying the cyclotomic relations descends to a graded
representation of the cyclotomic quotient. -/
def liftGraded : gradedPiece P n Λ →ₐᵍ[k] ℬ where
  __ := lift f.toAlgHom h
  map_mem := by
    intro d x hx
    obtain ⟨a, ha, rfl⟩ := mem_gradedPiece_iff.mp hx
    simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, lift_mkAlgHom,
      GradedAlgHom.coe_toAlgHom] using f.map_mem ha

@[simp]
theorem liftGraded_toAlgHom : (liftGraded f h).toAlgHom = lift f.toAlgHom h := (rfl)

/-- The descended graded representation agrees with the original on representatives. -/
@[simp]
theorem liftGraded_mkAlgHom (a : QuiverHeckeAlgebra P n) :
    liftGraded f h (mkAlgHom a) = f a :=
  lift_mkAlgHom f.toAlgHom h a

/-- Composing the graded factorization with the quotient map recovers the given representation. -/
@[simp]
theorem liftGraded_comp_mkGradedAlgHom : (liftGraded f h).comp mkGradedAlgHom = f := by
  apply GradedAlgHom.coe_toAlgHom_injective
  rw [GradedAlgHom.comp_toAlgHom, liftGraded_toAlgHom, mkGradedAlgHom_toAlgHom]
  exact lift_comp_mkAlgHom f.toAlgHom h

/-- The graded factorization through the cyclotomic quotient is unique. -/
theorem liftGraded_unique (g : gradedPiece P n Λ →ₐᵍ[k] ℬ)
    (hg : g.comp mkGradedAlgHom = f) : g = liftGraded f h :=
  gradedAlgHom_ext (hg.trans (liftGraded_comp_mkGradedAlgHom f h).symm)

end Lift

end CyclotomicQuiverHeckeAlgebra

end TauCeti.KLR
