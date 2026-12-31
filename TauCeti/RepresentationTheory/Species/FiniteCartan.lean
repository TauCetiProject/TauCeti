/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Species.TitsForm
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Basic
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.LinearAlgebra.QuadraticForm.Basic
import TauCeti.LinearAlgebra.RootSystem.Coxeter.Geometric

/-!
# Positive definiteness of the Tits form of a field species

The vertex weights symmetrize the Cartan matrix, whereas finite Cartan type only
asks for the existence of suitable weights. The geometric Gram matrix of the
Coxeter diagram compares the two choices, even for a disconnected diagram.
This identifies the positive definite Tits forms without choosing an orientation
or assuming looplessness. At a loop the corresponding diagonal entry of the
polar matrix is nonpositive.

The coordinates of the form can lie in any linearly ordered field, independently
of the ground field of the species. In particular the real and rational tests agree.

## Reference

J. Lemay, *Valued Graphs and the Representation Theory of Lie Algebras*,
Definition 7.7 and Theorem 7.17(a), for the form and the finite type criterion.
-/

public section

open Module Matrix

namespace TauCeti.FieldSpecies

variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι] (S : FieldSpecies k ι)

private theorem titsForm_posDef_iff_rat {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    (S.titsForm (R := R)).PosDef ↔ (S.titsForm (R := ℚ)).PosDef := by
  let b := (Pi.basisFun ℚ ι).baseChange R
  have hM : LinearMap.BilinForm.toMatrix b ((S.eulerForm (R := ℚ)).baseChange R) =
      LinearMap.BilinForm.toMatrix' (S.eulerForm (R := R)) := by
    rw [LinearMap.BilinForm.toMatrix_baseChange, LinearMap.BilinForm.toMatrix_basisFun,
      toMatrix'_eulerForm, toMatrix'_eulerForm]
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [titsForm_eq, titsForm_eq,
    ← LinearMap.BilinForm.posDef_toQuadraticMap_baseChange_iff (K := R) (S.eulerForm (R := ℚ)),
    LinearMap.BilinForm.posDef_toQuadraticMap_iff, LinearMap.BilinForm.posDef_toQuadraticMap_iff,
    b.equivFun.symm.surjective.forall]
  refine forall_congr' fun x ↦ ?_
  rw [b.equivFun.symm.map_ne_zero_iff, ← LinearMap.BilinForm.dotProduct_toMatrix_mulVec, hM,
    ← Matrix.toBilin'_apply', Matrix.toBilin'_toMatrix']

/-- The Tits form is positive definite exactly when the Cartan matrix is of finite
type. This also covers the empty species and allows loops in the input. -/
theorem titsForm_posDef_iff_isFiniteType {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    (S.titsForm (R := R)).PosDef ↔ IsFiniteType S.cartanMatrix := by
  let d : ι → ℚ := fun i ↦ finrank k (S.D i)
  have hd (i : ι) : 0 < d i := Nat.cast_pos.mpr Module.finrank_pos
  have hM : LinearMap.BilinForm.toMatrix (Pi.basisFun ℚ ι) (S.titsForm (R := ℚ)).polarBilin =
      Matrix.of fun i j ↦ d i * (S.cartanMatrix i j : ℚ) := by
    rw [LinearMap.BilinForm.toMatrix_basisFun, toMatrix'_polarBilin_titsForm]
    ext i j
    simp [diagonal_mul, d]
  have hp := LinearMap.BilinForm.posDef_toQuadraticMap_iff_matrix (Pi.basisFun ℚ ι) _
    (S.titsForm (R := ℚ)).isSymm_polarBilin
  rw [hM, QuadraticMap.toQuadraticMap_polarBilin, ← Nat.cast_smul_eq_nsmul ℚ,
    Nat.cast_ofNat, QuadraticMap.posDef_smul_iff_of_pos _ zero_lt_two] at hp
  rw [titsForm_posDef_iff_rat, hp]
  constructor
  · intro h
    suffices hC : S.cartanMatrix.IsGeneralizedCartan from
      isFiniteType_of hC.diag hC.offDiag_nonpos hd h
    apply S.toSpecies.isGeneralizedCartan_cartanMatrix_iff.mpr
    intro i
    have hi : 0 < (S.cartanMatrix i i : ℚ) :=
      (mul_pos_iff_of_pos_left (hd i)).mp (h.diag_pos (i := i))
    have hpos : 0 < S.cartanMatrix i i := Int.cast_pos.mp hi
    by_contra! hloop
    have h₁ : 0 < finrank (S.D i)ᵐᵒᵖ (S.M i i) := Module.finrank_pos
    have h₂ : 0 < finrank (S.D i) (S.M i i) := Module.finrank_pos
    simp only [Species.cartanMatrix_apply, Species.valuation_fst, Species.valuation_snd] at hpos
    omega
  · intro h
    refine (h.isGeneralizedCartan.posDef_symmetrization_iff_posDef_geometricGram hd
      ?_ ?_).mpr h.posDef_geometricGram
    · intro i j
      dsimp only [d]
      exact_mod_cast S.finrank_mul_cartanMatrix j i
    · exact fun _ _ hij ↦ (mem_zero_one_two_three_iff.mp (h.apply_mul_apply_mem_of_ne hij)).2

end TauCeti.FieldSpecies
