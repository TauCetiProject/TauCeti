/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Polynomial.Representation
public import TauCeti.RepresentationTheory.KLR.Polynomial.Grading
public import TauCeti.RepresentationTheory.KLR.Grading
public import TauCeti.Algebra.Category.GradedModuleCat.Basic

/-!
# The graded polynomial module of a quiver Hecke algebra

For homogeneous parameters and finitely many linearly ordered colours, the polynomial
representation respects the integer grading of
the presented quiver Hecke algebra. Each colour sequence has its own weighted polynomial
grading and its ordered-factor shift. Taking these pieces componentwise gives a grading
of the polynomial families; a homogeneous algebra element of degree `d` raises this grading
by `d`.

`gradedPolynomialModule` packages the representation as a graded module. Its action is the
existing polynomial representation with ordered crossing factors. The component formula
also identifies the action of a homogeneous operator on arbitrary polynomial families.
The coefficient ring is any commutative ring, and zero strands and empty colour sets are allowed.

The assembly follows the uncoloured construction in
`TauCeti.Algebra.NilHecke.Polynomial.Grading`, using the coloured generator degrees and
the shifted summands of `TauCeti.KLR.polynomialGrade`.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2–3.2.3.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.3.
-/

public section

noncomputable section

namespace TauCeti.KLR

open _root_.MvPolynomial BraidGroup

variable {I k : Type*} [LinearOrder I] {A : SymmetrizableDatum I} {n : ℕ}


variable [CommRing k]

namespace QuiverHeckeAlgebra

variable [Fintype I] (P : Parameters A k)

private theorem coloredGenerator_action_mem_polynomialFamilyGrade (hP : P.IsHomogeneous)
    (s : Generator I n × (Fin n → I)) {d : ℤ}
    {f : (Fin n → I) → MvPolynomial (Fin n) k}
    (hf : f ∈ polynomialFamilyGrade A (Fin n) d) :
    polynomialRepresentation P n P.crossingFactor (fun i j _ ↦ P.crossingFactor_mul_rename_swap i j)
        (coloredGenerator P s) f ∈ polynomialFamilyGrade A (Fin n) (generatorDegree A n s + d) := by
  classical
  obtain ⟨g, i⟩ := s
  have hfi := mem_polynomialFamilyGrade.mp hf i
  cases g with
  | idempotent j =>
    simp only [coloredGenerator_idempotent, map_mul, mul_apply_eq_comp,
      polynomialRepresentation_e_apply, generatorDegree_idempotent, zero_add]
    by_cases h : i = j
    · subst j
      simpa only [Pi.single_eq_same, single_mem_polynomialFamilyGrade] using hfi
    · simp only [Pi.single_eq_of_ne (Ne.symm h), Pi.single_zero]
      exact (polynomialFamilyGrade A (Fin n) d).zero_mem
  | dot r =>
    simp only [coloredGenerator_dot, map_mul, mul_apply_eq_comp,
      polynomialRepresentation_e_apply, polynomialRepresentation_y_apply, generatorDegree_dot]
    rw [← Pi.single_smul, smul_eq_mul, single_mem_polynomialFamilyGrade]
    simpa only [add_comm] using X_mul_mem_polynomialGrade A i r hfi
  | crossing r =>
    simp only [coloredGenerator_crossing, map_mul, mul_apply_eq_comp,
      polynomialRepresentation_e_apply, polynomialRepresentation_psi_single,
      single_mem_polynomialFamilyGrade, generatorDegree_crossing]
    have hab : strand r ⋖ strandSucc r := Fin.covBy_of_val_add_one_eq (by simp)
    simpa only [transposition_eq_swap, mk_eq_strand, mk_eq_strandSucc,
      SymmetrizableDatum.crossingDegree_eq_neg_symmetrizer_mul_cartan, sub_eq_add_neg,
      neg_mul, add_comm] using hP.polynomialCrossing_mem_polynomialGrade i hab hfi

private theorem word_action_mem_polynomialFamilyGrade (hP : P.IsHomogeneous)
    (l : List (Generator I n × (Fin n → I))) {d : ℤ}
    {f : (Fin n → I) → MvPolynomial (Fin n) k}
    (hf : f ∈ polynomialFamilyGrade A (Fin n) d) :
    polynomialRepresentation P n P.crossingFactor (fun i j _ ↦ P.crossingFactor_mul_rename_swap i j)
        (l.map (coloredGenerator P)).prod f ∈
      polynomialFamilyGrade A (Fin n) ((l.map (generatorDegree A n)).sum + d) := by
  induction l generalizing d f with
  | nil => simpa using hf
  | cons s l ih =>
    simpa only [List.map_cons, List.prod_cons, List.sum_cons, map_mul,
      mul_apply_eq_comp, add_assoc] using
      coloredGenerator_action_mem_polynomialFamilyGrade P hP s (ih hf)

/-- A homogeneous element of the quiver Hecke algebra acts on polynomial families with
its assigned degree. The crossing factors are those of the order on the colours. -/
theorem polynomialRepresentation_mem_polynomialFamilyGrade (hP : P.IsHomogeneous)
    {a : QuiverHeckeAlgebra P n} {d e : ℤ} (ha : a ∈ gradedPiece P n d)
    {f : (Fin n → I) → MvPolynomial (Fin n) k}
    (hf : f ∈ polynomialFamilyGrade A (Fin n) e) :
    polynomialRepresentation P n P.crossingFactor (fun i j _ ↦ P.crossingFactor_mul_rename_swap i j)
      a f ∈ polynomialFamilyGrade A (Fin n) (d + e) := by
  rw [gradedPiece_def] at ha
  induction ha using TauCeti.GradedAlgebra.wordSpan_induction with
  | word l hl => simpa only [← hl] using word_action_mem_polynomialFamilyGrade P hP l hf
  | zero => simp
  | add a b _ _ ha hb => simpa using (polynomialFamilyGrade A (Fin n) (d + e)).add_mem ha hb
  | smul r a _ ha => simpa using (polynomialFamilyGrade A (Fin n) (d + e)).smul_mem r ha

/-- Homogeneous components commute with a homogeneous polynomial operator, with the
operator's degree subtracted from the input component. Each component uses its own colour
weights and summand shift. -/
theorem weightedHomogeneousComponent_polynomialRepresentation (hP : P.IsHomogeneous)
    {a : QuiverHeckeAlgebra P n} {d : ℤ} (ha : a ∈ gradedPiece P n d)
    (e : ℤ) (f : (Fin n → I) → MvPolynomial (Fin n) k) (i : Fin n → I) :
    weightedHomogeneousComponent (fun t ↦ (2 * A.symmetrizer (i t) : ℤ))
        (e - polynomialShift A i)
        (polynomialRepresentation P n P.crossingFactor
          (fun i j _ ↦ P.crossingFactor_mul_rename_swap i j) a f i) =
      polynomialRepresentation P n P.crossingFactor
        (fun i j _ ↦ P.crossingFactor_mul_rename_swap i j) a
        (fun j ↦ weightedHomogeneousComponent (fun t ↦ (2 * A.symmetrizer (j t) : ℤ))
          (e - d - polynomialShift A j) (f j)) i := by
  let ρ := polynomialRepresentation P n P.crossingFactor
    (fun i j _ ↦ P.crossingFactor_mul_rename_swap i j)
  have h := DirectSum.map_decompose_shift (polynomialFamilyGrade A (Fin n))
    (polynomialFamilyGrade A (Fin n)) (ρ a).toAddMonoidHom (d + ·) (add_right_injective d)
    (fun _ _ hf ↦ polynomialRepresentation_mem_polynomialFamilyGrade P hP ha hf) (e - d) f
  have he : ((DirectSum.decompose (polynomialFamilyGrade A (Fin n)) f (e - d) :
      (Fin n → I) → MvPolynomial (Fin n) k)) =
      fun j ↦ weightedHomogeneousComponent (fun t ↦ (2 * A.symmetrizer (j t) : ℤ))
        (e - d - polynomialShift A j) (f j) :=
    funext (coe_decompose_polynomialFamilyGrade f (e - d))
  simpa only [add_sub_cancel, coe_decompose_polynomialFamilyGrade,
    LinearMap.toAddMonoidHom_coe, he] using congrFun h.symm i

/-- The polynomial action raises the family degree by the degree of the algebra element. -/
instance instPolynomialGradedSMul [Fact P.IsHomogeneous] :
    SetLike.GradedSMul (gradedPiece P n) (polynomialFamilyGrade (k := k) A (Fin n)) where
  smul_mem _ _ _ _ ha hf := by
    rw [smul_eq_polynomialRepresentation]
    exact polynomialRepresentation_mem_polynomialFamilyGrade P Fact.out ha hf

/-- The ordered-factor polynomial representation, as a graded module over the presented
quiver Hecke algebra. Each colour summand carries its shifted weighted polynomial grading. -/
abbrev gradedPolynomialModule (P : Parameters A k) (n : ℕ) [Fact P.IsHomogeneous] :
    GradedModuleCat (gradedPiece P n) :=
  { carrier := (Fin n → I) → MvPolynomial (Fin n) k
    grading := InternalGrading.ofDecomposition (polynomialFamilyGrade A (Fin n)) }

/-- The homogeneous pieces of the bundled polynomial module are the componentwise
shifted polynomial pieces. -/
theorem gradedPolynomialModule_grading_piece [Fact P.IsHomogeneous] (d : ℤ) :
    (gradedPolynomialModule P n).grading.piece d = polynomialFamilyGrade A (Fin n) d :=
  congrFun (InternalGrading.ofDecomposition_piece (polynomialFamilyGrade A (Fin n))) d

/-- Homogeneous components of the bundled polynomial module are the shifted weighted
components at each colour sequence. -/
theorem coe_decompose_gradedPolynomialModule [Fact P.IsHomogeneous]
    (f : (Fin n → I) → MvPolynomial (Fin n) k) (d : ℤ) (i : Fin n → I) :
    (DirectSum.decompose (gradedPolynomialModule P n).grading.piece f d :
      (Fin n → I) → MvPolynomial (Fin n) k) i =
      weightedHomogeneousComponent (fun a ↦ (2 * A.symmetrizer (i a) : ℤ))
        (d - polynomialShift A i) (f i) :=
  (congrFun (InternalGrading.coe_decompose_ofDecomposition_piece_apply
    (polynomialFamilyGrade A (Fin n)) f d) i).trans
    (coe_decompose_polynomialFamilyGrade f d i)

end QuiverHeckeAlgebra

end TauCeti.KLR
