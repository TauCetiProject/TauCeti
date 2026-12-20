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
public import TauCeti.Algebra.DirectSum.DecompositionPi

/-!
# The graded polynomial module of a quiver Hecke algebra

For homogeneous parameters the polynomial representation respects the integer grading of
the presented quiver Hecke algebra. Each colour sequence has its own weighted polynomial
grading and its ordered-factor shift. Taking these pieces componentwise gives a grading
of the polynomial families; a homogeneous algebra element of degree `d` raises this grading
by `d`.

`gradedPolynomialModule` packages the representation as a graded module. Its action is the
existing polynomial representation with ordered crossing factors. The component formula
also identifies the action of a homogeneous operator on arbitrary polynomial families.
The coefficient ring is arbitrary, and zero strands and empty colour sets are allowed.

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

section Semiring

variable [CommSemiring k]

/-- The homogeneous polynomial families: the component at each colour sequence has its
weighted polynomial degree, including the ordered-factor summand shift. -/
def polynomialFamilyGrade (A : SymmetrizableDatum I) (n : ℕ) (d : ℤ) :
    Submodule k ((Fin n → I) → MvPolynomial (Fin n) k) :=
  Submodule.pi Set.univ fun i ↦ polynomialGrade A i d

/-- The polynomial-family pieces are products of the shifted summand pieces. -/
theorem polynomialFamilyGrade_def :
    polynomialFamilyGrade (k := k) A n =
      fun d ↦ Submodule.pi Set.univ (fun i ↦ polynomialGrade A i d) := (rfl)

/-- Homogeneity of a polynomial family is homogeneity at every colour sequence. -/
@[simp]
theorem mem_polynomialFamilyGrade {d : ℤ} {f : (Fin n → I) → MvPolynomial (Fin n) k} :
    f ∈ polynomialFamilyGrade A n d ↔ ∀ i, f i ∈ polynomialGrade A i d := by
  rw [polynomialFamilyGrade_def]
  simp only [Submodule.mem_pi, Set.mem_univ, forall_const]

/-- A family supported at one sequence is homogeneous exactly when its polynomial is. -/
@[simp high]
theorem single_mem_polynomialFamilyGrade (i : Fin n → I) (d : ℤ)
    (p : MvPolynomial (Fin n) k) :
    Pi.single i p ∈ polynomialFamilyGrade A n d ↔ p ∈ polynomialGrade A i d := by
  classical
  constructor
  · intro h
    simpa only [Pi.single_eq_same] using mem_polynomialFamilyGrade.mp h i
  · intro hp
    rw [polynomialFamilyGrade_def]
    exact Submodule.le_comap_single_pi (fun j ↦ polynomialGrade A j d) hp

/-- For finitely many colours, the polynomial families are the internal direct sum of
their homogeneous pieces. -/
instance polynomialFamilyGradeDecomposition [Finite I] :
    DirectSum.Decomposition (polynomialFamilyGrade (k := k) A n) := by
  rw [polynomialFamilyGrade_def]
  exact TauCeti.DirectSum.Decomposition.pi (fun i ↦ polynomialGrade A i)

/-- Homogeneous components of polynomial families are computed componentwise, with the
weight and shift of the selected colour sequence. -/
@[simp]
theorem coe_decompose_polynomialFamilyGrade [Finite I]
    (f : (Fin n → I) → MvPolynomial (Fin n) k) (d : ℤ) (i : Fin n → I) :
    (DirectSum.decompose (polynomialFamilyGrade A n) f d :
      (Fin n → I) → MvPolynomial (Fin n) k) i =
      weightedHomogeneousComponent (fun a ↦ (2 * A.symmetrizer (i a) : ℤ))
        (d - polynomialShift A i) (f i) := by
  have h := DirectSum.map_decompose_shift (polynomialFamilyGrade A n) (polynomialGrade A i)
    (Pi.evalAddMonoidHom (fun _ : Fin n → I ↦ MvPolynomial (Fin n) k) i)
    id Function.injective_id (fun _ _ hx ↦ mem_polynomialFamilyGrade.mp hx i) d f
  exact h.trans (coe_decompose_polynomialGrade A i (f i) d)

end Semiring

variable [CommRing k]

namespace QuiverHeckeAlgebra

variable [Fintype I] (P : Parameters A k)

private theorem coloredGenerator_action_mem_polynomialFamilyGrade (hP : P.IsHomogeneous)
    (s : Generator I n × (Fin n → I)) {d : ℤ}
    {f : (Fin n → I) → MvPolynomial (Fin n) k}
    (hf : f ∈ polynomialFamilyGrade A n d) :
    polynomialRepresentation P n P.crossingFactor (fun i j _ ↦ P.crossingFactor_mul_rename_swap i j)
        (coloredGenerator P s) f ∈ polynomialFamilyGrade A n (generatorDegree A n s + d) := by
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
      exact (polynomialFamilyGrade A n d).zero_mem
  | dot r =>
    simp only [coloredGenerator_dot, map_mul, mul_apply_eq_comp,
      polynomialRepresentation_e_apply, polynomialRepresentation_y_apply, generatorDegree_dot]
    rw [← Pi.single_smul, smul_eq_mul, single_mem_polynomialFamilyGrade]
    simpa only [add_comm] using X_mul_mem_polynomialGrade A i r hfi
  | crossing r =>
    simp only [coloredGenerator_crossing, map_mul, mul_apply_eq_comp,
      polynomialRepresentation_e_apply, polynomialRepresentation_psi_single,
      single_mem_polynomialFamilyGrade, generatorDegree_crossing]
    have hab : strand r ⋖ strandSucc r := by
      rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
      simp only [val_strand, val_strandSucc]
    simpa only [transposition_eq_swap, mk_eq_strand, mk_eq_strandSucc,
      SymmetrizableDatum.crossingDegree_eq_neg_symmetrizer_mul_cartan, sub_eq_add_neg,
      neg_mul, add_comm] using hP.polynomialCrossing_mem_polynomialGrade i hab hfi

private theorem word_action_mem_polynomialFamilyGrade (hP : P.IsHomogeneous)
    (l : List (Generator I n × (Fin n → I))) {d : ℤ}
    {f : (Fin n → I) → MvPolynomial (Fin n) k}
    (hf : f ∈ polynomialFamilyGrade A n d) :
    polynomialRepresentation P n P.crossingFactor (fun i j _ ↦ P.crossingFactor_mul_rename_swap i j)
        (l.map (coloredGenerator P)).prod f ∈
      polynomialFamilyGrade A n ((l.map (generatorDegree A n)).sum + d) := by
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
    (hf : f ∈ polynomialFamilyGrade A n e) :
    polynomialRepresentation P n P.crossingFactor (fun i j _ ↦ P.crossingFactor_mul_rename_swap i j)
      a f ∈ polynomialFamilyGrade A n (d + e) := by
  rw [gradedPiece_def] at ha
  induction ha using TauCeti.GradedAlgebra.wordSpan_induction with
  | word l hl => simpa only [← hl] using word_action_mem_polynomialFamilyGrade P hP l hf
  | zero => simp
  | add a b _ _ ha hb => simpa using (polynomialFamilyGrade A n (d + e)).add_mem ha hb
  | smul r a _ ha => simpa using (polynomialFamilyGrade A n (d + e)).smul_mem r ha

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
  have h := DirectSum.map_decompose_shift (polynomialFamilyGrade A n)
    (polynomialFamilyGrade A n) (ρ a).toAddMonoidHom (d + ·) (add_right_injective d)
    (fun _ _ hf ↦ polynomialRepresentation_mem_polynomialFamilyGrade P hP ha hf) (e - d) f
  have he : ((DirectSum.decompose (polynomialFamilyGrade A n) f (e - d) :
      (Fin n → I) → MvPolynomial (Fin n) k)) =
      fun j ↦ weightedHomogeneousComponent (fun t ↦ (2 * A.symmetrizer (j t) : ℤ))
        (e - d - polynomialShift A j) (f j) :=
    funext (coe_decompose_polynomialFamilyGrade f (e - d))
  simpa only [add_sub_cancel, coe_decompose_polynomialFamilyGrade,
    LinearMap.toAddMonoidHom_coe, he] using congrFun h.symm i

/-- The polynomial action with ordered crossing factors on finite-colour polynomial families. -/
instance instPolynomialModule :
    Module (QuiverHeckeAlgebra P n) ((Fin n → I) → MvPolynomial (Fin n) k) :=
  Module.compHom _ (polynomialRepresentation P n P.crossingFactor
    (fun i j _ ↦ P.crossingFactor_mul_rename_swap i j)).toRingHom

/-- Scalar multiplication is the polynomial representation with ordered crossing factors. -/
@[simp]
theorem smul_eq_polynomialRepresentation (a : QuiverHeckeAlgebra P n)
    (f : (Fin n → I) → MvPolynomial (Fin n) k) :
    a • f = polynomialRepresentation P n P.crossingFactor
      (fun i j _ ↦ P.crossingFactor_mul_rename_swap i j) a f := (rfl)

/-- The polynomial action agrees with multiplication by coefficient-ring scalars. -/
instance instPolynomialIsScalarTower :
    IsScalarTower k (QuiverHeckeAlgebra P n) ((Fin n → I) → MvPolynomial (Fin n) k) :=
  IsScalarTower.of_algebraMap_smul fun r f ↦ by
    rw [smul_eq_polynomialRepresentation, AlgHom.commutes]
    rfl

/-- The polynomial action raises the family degree by the degree of the algebra element. -/
instance instPolynomialGradedSMul [Fact P.IsHomogeneous] :
    SetLike.GradedSMul (gradedPiece P n) (polynomialFamilyGrade (k := k) A n) where
  smul_mem _ _ _ _ ha hf := by
    rw [smul_eq_polynomialRepresentation]
    exact polynomialRepresentation_mem_polynomialFamilyGrade P Fact.out ha hf

/-- The ordered-factor polynomial representation, as a graded module over the presented
quiver Hecke algebra. Each colour summand carries its shifted weighted polynomial grading. -/
abbrev gradedPolynomialModule (P : Parameters A k) (n : ℕ) [Fact P.IsHomogeneous] :
    GradedModuleCat (gradedPiece P n) :=
  { carrier := (Fin n → I) → MvPolynomial (Fin n) k
    grading := InternalGrading.ofDecomposition (polynomialFamilyGrade A n)
    gradedSMul := by rw [InternalGrading.ofDecomposition_piece]; infer_instance }

/-- The homogeneous pieces of the bundled polynomial module are the componentwise
shifted polynomial pieces. -/
theorem gradedPolynomialModule_grading_piece [Fact P.IsHomogeneous] (d : ℤ) :
    (gradedPolynomialModule P n).grading.piece d = polynomialFamilyGrade A n d :=
  congrFun (InternalGrading.ofDecomposition_piece (polynomialFamilyGrade A n)) d

end QuiverHeckeAlgebra

end TauCeti.KLR
