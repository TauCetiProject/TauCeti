/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.ClebschGordan.Coupling
public import TauCeti.RepresentationTheory.SU2.MatrixElement.Basic
import TauCeti.Analysis.Calculus.Deriv.Matrix
import TauCeti.RepresentationTheory.SU2.ClebschGordan.Recursion
import TauCeti.RepresentationTheory.SU2.ClebschGordan.SpecialValues
import TauCeti.RepresentationTheory.SU2.ClebschGordan.Symmetry
import TauCeti.RepresentationTheory.SU2.MatrixElement.Infinitesimal
import TauCeti.RepresentationTheory.SU2.MatrixElement.Orthogonality

/-!
# The coupled vectors transform as the standard basis

The coupled vectors `w_{jm} = Σ (j₁ m₁ j₂ m₂ | j m) e_{m₁} ⊗ e_{m₂}` of the tensor product of
the unitary models of spins `j₁` and `j₂` transform under `SU(2)` as the standard basis vectors
`e_m` of the unitary model of spin `j`, and the phase conventions of Edmonds single them out
among all families with this property.

## Main results

* `TauCeti.SU2.tprod_coupledVector`: the intertwining property
  `(T^{j₁} ⊗ T^{j₂})(g) w_{jm} = Σ_{m'} D^j_{m'm}(g) w_{jm'}` [Edmonds, (3.5.1); VK, §8.1.2].
  For an inadmissible triple both sides are `0`.
* `TauCeti.SU2.eq_coupledVector_of_tprod`: uniqueness of the coupled basis. A family that
  transforms as the standard basis of a spin `j ≤ j₁ + j₂`, whose top vector has norm `1` and a
  positive component along `e_{j₁} ⊗ e_{j - j₁}`, is the family of coupled vectors
  [Edmonds, (3.4.1)–(3.4.2)]; for an inadmissible `j` there is no such family.

## Implementation notes

In the product basis the intertwining property says that the matrix `C` of Clebsch–Gordan
coefficients satisfies `(D^{j₁}(g) ⊗ D^{j₂}(g)) C = C D^j(g)`. This identity is closed under
products, so by the Euler angles it suffices to check it on the torus, where it is the selection
rule `m = m₁ + m₂`, and on the middle Euler factor `exp(iβJ_y)`. The raising recursion says
that `C` intertwines the raising operators `J₊ ⊗ 1 + 1 ⊗ J₊` and `J₊`, and by the reflection
symmetry `m ↦ -m` the same holds for the lowering operators, hence for `i J_y = (J₊ - J₋) / 2`.
Then `β ↦ D(β) C D(-β)` has derivative `0` and equals `C` at `β = 0`.

Uniqueness follows from the orthogonality of the matrix elements: averaging
`⟪w, v⟫ = ⟪T(g) w, T(g) v⟫` over the group shows that the components of the family along the
coupled vectors form a scalar matrix, and the scalar is `1` by the normalization and the
Condon–Shortley phase.

## References

* A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press, 1957,
  (3.4.1)–(3.4.2), pp. 36–37, and (3.5.1)–(3.5.10), pp. 37–40.
* [VK] N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*,
  Vol. 1, Kluwer, 1991, §8.1.2, p. 500.
-/

noncomputable section

public section

open scoped TensorProduct InnerProductSpace Kronecker ComplexConjugate ComplexOrder
open Finset Matrix MeasureTheory

namespace TauCeti.SU2

/-! ### The matrices of the representations and of the coefficients -/

/-- The matrix `D^j(g)` of the matrix elements of the unitary model of spin `d / 2`. -/
private def repMatrix (d : ℕ) (g : SU2) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  Matrix.of fun i k ↦ matrixElement d i k g

private theorem repMatrix_apply (d : ℕ) (g : SU2) (i k : Fin (d + 1)) :
    repMatrix d g i k = matrixElement d i k g := by
  rw [repMatrix, Matrix.of_apply]

private theorem repMatrix_mul (d : ℕ) (g h : SU2) :
    repMatrix d (g * h) = repMatrix d g * repMatrix d h := by
  ext i k
  simp only [repMatrix_apply, Matrix.mul_apply, matrixElement_mul]

private theorem repMatrix_one (d : ℕ) : repMatrix d 1 = 1 := by
  ext i k
  rw [repMatrix_apply, matrixElement_one, Matrix.one_apply]

/-- The matrix of Clebsch–Gordan coefficients: rows indexed by the product basis, columns by the
magnetic index of the coupled spin. -/
private def cgMatrix (d₁ d₂ d : ℕ) : Matrix (Fin (d₁ + 1) × Fin (d₂ + 1)) (Fin (d + 1)) ℂ :=
  Matrix.of fun p i ↦ (clebschGordan d₁ d₂ d p.1 p.2 i : ℂ)

private theorem cgMatrix_apply (d₁ d₂ d : ℕ) (p : Fin (d₁ + 1) × Fin (d₂ + 1)) (i : Fin (d + 1)) :
    cgMatrix d₁ d₂ d p i = clebschGordan d₁ d₂ d p.1 p.2 i := by
  rw [cgMatrix, Matrix.of_apply]

/-! ### The ladder operators -/

/-- The reflection symmetry `m ↦ -m` of the Clebsch–Gordan coefficients. -/
private theorem cgMatrix_submatrix_rev (d₁ d₂ d : ℕ) :
    (cgMatrix d₁ d₂ d).submatrix (Fin.revPerm.prodCongr Fin.revPerm) Fin.revPerm =
      ((-1 : ℂ) ^ ((d₁ + d₂ - d) / 2)) • cgMatrix d₁ d₂ d := by
  ext ⟨i₁, i₂⟩ i
  have h₁ := i₁.isLt
  have h₂ := i₂.isLt
  have h := i.isLt
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map, Fin.revPerm_apply,
    cgMatrix_apply, Fin.val_rev, Matrix.smul_apply, smul_eq_mul]
  rw [clebschGordan_reflect (by omega) (by omega) (by omega),
    show d₁ - (d₁ + 1 - (i₁ + 1)) = i₁ by omega, show d₂ - (d₂ + 1 - (i₂ + 1)) = i₂ by omega,
    show d - (d + 1 - (i + 1)) = i by omega]
  push_cast
  ring

/-- The raising recursion with both magnetic indices of the factors shifted down by one, in the
form valid also when one of them is `-j₁` or `-j₂`. -/
private theorem clebschGordan_raising_pred (d₁ d₂ d i₁ i₂ i : ℕ) :
    Real.sqrt ((i₁ * (d₁ + 1 - i₁) : ℕ) : ℝ) * clebschGordan d₁ d₂ d (i₁ - 1) i₂ i +
        Real.sqrt ((i₂ * (d₂ + 1 - i₂) : ℕ) : ℝ) * clebschGordan d₁ d₂ d i₁ (i₂ - 1) i =
      Real.sqrt (((i + 1) * (d - i) : ℕ) : ℝ) * clebschGordan d₁ d₂ d i₁ i₂ (i + 1) := by
  rcases i₁ with _ | a <;> rcases i₂ with _ | b <;>
    simp only [zero_mul, Nat.cast_zero, Real.sqrt_zero, zero_add, add_zero, Nat.add_sub_add_right,
      Nat.add_sub_cancel]
  · by_cases h : IsTriad d₁ d₂ d
    · rw [clebschGordan_eq_zero_of_ne (by have := (isTriad_iff.1 h).1; omega), mul_zero]
    · rw [clebschGordan_eq_zero_of_not_isTriad h, mul_zero]
  · exact (clebschGordan_raising_zero_left d₁ d₂ d b i).symm
  · exact (clebschGordan_raising_zero_right d₁ d₂ d a i).symm
  · exact (clebschGordan_raising d₁ d₂ d a b i).symm

/-- The raising operators: `(J₊ ⊗ 1 + 1 ⊗ J₊) C = C J₊`. -/
private theorem raising_mul_cgMatrix (d₁ d₂ d : ℕ) :
    (raisingMatrix d₁ ⊗ₖ 1 + 1 ⊗ₖ raisingMatrix d₂) * cgMatrix d₁ d₂ d =
      cgMatrix d₁ d₂ d * raisingMatrix d := by
  ext ⟨i₁, i₂⟩ i
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.kroneckerMap_apply, add_mul,
    Finset.sum_add_distrib, Fintype.sum_prod_type, Matrix.one_apply, cgMatrix_apply, mul_ite,
    ite_mul, mul_one, one_mul, zero_mul, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [sum_raisingMatrix_mul d₁ (fun a ↦ (clebschGordan d₁ d₂ d a i₂ i : ℂ)),
    sum_raisingMatrix_mul d₂ (fun b ↦ (clebschGordan d₁ d₂ d i₁ b i : ℂ)),
    sum_mul_raisingMatrix d (fun k ↦ (clebschGordan d₁ d₂ d i₁ i₂ k : ℂ))]
  exact_mod_cast clebschGordan_raising_pred d₁ d₂ d i₁ i₂ i

/-- The lowering operators: `(J₋ ⊗ 1 + 1 ⊗ J₋) C = C J₋`. -/
private theorem lowering_mul_cgMatrix (d₁ d₂ d : ℕ) :
    (loweringMatrix d₁ ⊗ₖ 1 + 1 ⊗ₖ loweringMatrix d₂) * cgMatrix d₁ d₂ d =
      cgMatrix d₁ d₂ d * loweringMatrix d := by
  have hL : loweringMatrix d₁ ⊗ₖ 1 + 1 ⊗ₖ loweringMatrix d₂ =
      (raisingMatrix d₁ ⊗ₖ 1 + 1 ⊗ₖ raisingMatrix d₂).submatrix
        (Fin.revPerm.prodCongr Fin.revPerm) (Fin.revPerm.prodCongr Fin.revPerm) := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp [loweringMatrix_eq_submatrix, Matrix.one_apply]
  set s := (-1 : ℂ) ^ ((d₁ + d₂ - d) / 2)
  have hC : cgMatrix d₁ d₂ d =
      s • (cgMatrix d₁ d₂ d).submatrix (Fin.revPerm.prodCongr Fin.revPerm) Fin.revPerm := by
    rw [cgMatrix_submatrix_rev, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  rw [hL, loweringMatrix_eq_submatrix d, hC, Matrix.mul_smul, Matrix.smul_mul,
    submatrix_mul_equiv, submatrix_mul_equiv, raising_mul_cgMatrix]

/-- The infinitesimal operators of `exp(itJ_y)`: `(i J_y ⊗ 1 + 1 ⊗ i J_y) C = C (i J_y)`. -/
private theorem lieMatrixY_mul_cgMatrix (d₁ d₂ d : ℕ) :
    (lieMatrixY d₁ ⊗ₖ 1 + 1 ⊗ₖ lieMatrixY d₂) * cgMatrix d₁ d₂ d =
      cgMatrix d₁ d₂ d * lieMatrixY d := by
  have h : lieMatrixY d₁ ⊗ₖ 1 + 1 ⊗ₖ lieMatrixY d₂ = (1 / 2 : ℂ) •
      ((raisingMatrix d₁ ⊗ₖ 1 + 1 ⊗ₖ raisingMatrix d₂) -
        (loweringMatrix d₁ ⊗ₖ 1 + 1 ⊗ₖ loweringMatrix d₂)) := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [lieMatrixY_eq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.kroneckerMap_apply, smul_eq_mul]
    ring
  rw [h, lieMatrixY_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
    raising_mul_cgMatrix, lowering_mul_cgMatrix]

/-! ### The intertwining property in matrix form -/

private theorem repMatrix_torusExp (d : ℕ) (θ : ℝ) :
    repMatrix d (torusExp θ) =
      Matrix.diagonal fun i : Fin (d + 1) ↦
        Complex.exp (2 * magneticWeight d i * θ * Complex.I) := by
  ext i k
  rw [repMatrix_apply, matrixElement_torusExp, Matrix.diagonal_apply]

private theorem intertwines_torusExp (d₁ d₂ d : ℕ) (θ : ℝ) :
    (repMatrix d₁ (torusExp θ) ⊗ₖ repMatrix d₂ (torusExp θ)) * cgMatrix d₁ d₂ d =
      cgMatrix d₁ d₂ d * repMatrix d (torusExp θ) := by
  simp only [repMatrix_torusExp, diagonal_kronecker_diagonal]
  ext ⟨i₁, i₂⟩ i
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, cgMatrix_apply]
  by_cases hm : 2 * (i : ℕ) + d₁ + d₂ = 2 * (i₁ : ℕ) + 2 * i₂ + d
  · have hm' : (2 * i + d₁ + d₂ : ℂ) = 2 * i₁ + 2 * i₂ + d := by exact_mod_cast hm
    rw [← Complex.exp_add, mul_comm]
    congr 2
    simp only [magneticWeight_def]
    push_cast
    linear_combination (-θ * Complex.I) * hm'
  · rw [clebschGordan_eq_zero_of_ne hm, Complex.ofReal_zero, mul_zero, zero_mul]

private theorem intertwines_eulerMiddle (d₁ d₂ d : ℕ) (β : ℝ) :
    (repMatrix d₁ (eulerMiddle β) ⊗ₖ repMatrix d₂ (eulerMiddle β)) * cgMatrix d₁ d₂ d =
      cgMatrix d₁ d₂ d * repMatrix d (eulerMiddle β) := by
  set A : ℝ → Matrix (Fin (d₁ + 1) × Fin (d₂ + 1)) (Fin (d₁ + 1) × Fin (d₂ + 1)) ℂ :=
    fun t ↦ repMatrix d₁ (eulerMiddle t) ⊗ₖ repMatrix d₂ (eulerMiddle t) with hA_def
  set B : ℝ → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := fun t ↦ repMatrix d (eulerMiddle (-t))
    with hB_def
  set Y : Matrix (Fin (d₁ + 1) × Fin (d₂ + 1)) (Fin (d₁ + 1) × Fin (d₂ + 1)) ℂ :=
    lieMatrixY d₁ ⊗ₖ 1 + 1 ⊗ₖ lieMatrixY d₂ with hY
  have hA (s : ℝ) (p q : Fin (d₁ + 1) × Fin (d₂ + 1)) : HasDerivWithinAt (fun t ↦ A t p q)
      ((A s * Y) p q) Set.univ s := by
    rw [hasDerivWithinAt_univ]
    convert (hasDerivAt_matrixElement_eulerMiddle_eq_sum_mul d₁ p.1 q.1 s).mul
      (hasDerivAt_matrixElement_eulerMiddle_eq_sum_mul d₂ p.2 q.2 s) using 1
    · ext t
      simp only [hA_def, Pi.mul_apply, Matrix.kroneckerMap_apply, repMatrix_apply]
    · rw [hA_def, hY, Matrix.mul_add, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, Matrix.mul_one, Matrix.add_apply, Matrix.kroneckerMap_apply,
        Matrix.kroneckerMap_apply]
      simp only [Matrix.mul_apply, repMatrix_apply]
  have hB (s : ℝ) (k i : Fin (d + 1)) : HasDerivWithinAt (fun t ↦ B t k i)
      ((-(lieMatrixY d * B s)) k i) Set.univ s := by
    rw [hasDerivWithinAt_univ]
    convert (hasDerivAt_matrixElement_eulerMiddle_eq_sum_mul' d k i (-s)).scomp s
      (hasDerivAt_neg s) using 1
    · ext t
      simp only [hB_def, Function.comp_apply, repMatrix_apply]
    · simp only [hB_def, Matrix.neg_apply, Matrix.mul_apply, repMatrix_apply, neg_one_smul]
  have hC (s : ℝ) (p : Fin (d₁ + 1) × Fin (d₂ + 1)) (k : Fin (d + 1)) :
      HasDerivWithinAt (fun _ ↦ cgMatrix d₁ d₂ d p k) ((0 : Matrix _ (Fin (d + 1)) ℂ) p k)
        Set.univ s :=
    hasDerivWithinAt_const _ _ _
  have hF (s : ℝ) (p : Fin (d₁ + 1) × Fin (d₂ + 1)) (i : Fin (d + 1)) :
      HasDerivAt (fun t ↦ (A t * cgMatrix d₁ d₂ d * B t) p i) 0 s := by
    have h := Matrix.hasDerivWithinAt_mul_of_entries
      (Matrix.hasDerivWithinAt_mul_of_entries (hA s) (hC s)) (hB s) p i
    rw [hasDerivWithinAt_univ] at h
    convert h using 1
    rw [Matrix.mul_zero, add_zero, Matrix.mul_assoc (A s), hY, lieMatrixY_mul_cgMatrix]
    simp only [Matrix.mul_assoc, Matrix.mul_neg, add_neg_cancel, Matrix.zero_apply]
  have hconst : A β * cgMatrix d₁ d₂ d * B β = cgMatrix d₁ d₂ d := by
    ext p i
    rw [is_const_of_deriv_eq_zero (fun t ↦ (hF t p i).differentiableAt) (fun t ↦ (hF t p i).deriv)
      β 0]
    simp only [hA_def, hB_def, neg_zero, eulerMiddle_zero, repMatrix_one, one_kronecker_one,
      Matrix.one_mul, Matrix.mul_one]
  calc A β * cgMatrix d₁ d₂ d = A β * cgMatrix d₁ d₂ d * (B β * repMatrix d (eulerMiddle β)) := by
        rw [hB_def, ← repMatrix_mul, ← eulerMiddle_add, neg_add_cancel, eulerMiddle_zero,
          repMatrix_one, Matrix.mul_one]
    _ = cgMatrix d₁ d₂ d * repMatrix d (eulerMiddle β) := by rw [← Matrix.mul_assoc, hconst]

private theorem intertwines (d₁ d₂ d : ℕ) (g : SU2) :
    (repMatrix d₁ g ⊗ₖ repMatrix d₂ g) * cgMatrix d₁ d₂ d = cgMatrix d₁ d₂ d * repMatrix d g := by
  have hmul : ∀ g h : SU2,
      (repMatrix d₁ g ⊗ₖ repMatrix d₂ g) * cgMatrix d₁ d₂ d = cgMatrix d₁ d₂ d * repMatrix d g →
      (repMatrix d₁ h ⊗ₖ repMatrix d₂ h) * cgMatrix d₁ d₂ d = cgMatrix d₁ d₂ d * repMatrix d h →
      (repMatrix d₁ (g * h) ⊗ₖ repMatrix d₂ (g * h)) * cgMatrix d₁ d₂ d =
        cgMatrix d₁ d₂ d * repMatrix d (g * h) := by
    intro g h hg hh
    rw [repMatrix_mul, repMatrix_mul, repMatrix_mul, Matrix.mul_kronecker_mul,
      Matrix.mul_assoc, hh, ← Matrix.mul_assoc, hg, Matrix.mul_assoc]
  obtain ⟨α, β, γ, -, -, -, rfl⟩ := exists_euler_eq g
  rw [euler_def]
  exact hmul _ _ (hmul _ _ (intertwines_torusExp _ _ _ _) (intertwines_eulerMiddle _ _ _ _))
    (intertwines_torusExp _ _ _ _)

/-! ### The intertwining property -/

/-- **The coupled vectors transform as the standard basis of spin `j`**:
`(T^{j₁} ⊗ T^{j₂})(g) w_{jm} = Σ_{m'} D^j_{m'm}(g) w_{jm'}` [Edmonds, (3.5.1)]. For an
inadmissible triple both sides are `0`. -/
theorem tprod_coupledVector {d₁ d₂ d : ℕ} (g : SU2) (i : Fin (d + 1)) :
    ContRepresentation.tprod (unitaryModel d₁) (unitaryModel d₂) g (coupledVector d₁ d₂ d i) =
      ∑ k : Fin (d + 1), matrixElement d k i g • coupledVector d₁ d₂ d k := by
  refine InnerProductSpace.ext_inner_left_basis
    ((EuclideanSpace.basisFun (Fin (d₁ + 1)) ℂ).toBasis.tensorProduct
    (EuclideanSpace.basisFun (Fin (d₂ + 1)) ℂ).toBasis) fun p ↦ ?_
  have h := congrFun (congrFun (intertwines d₁ d₂ d g) p) i
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, repMatrix_apply,
    cgMatrix_apply] at h
  rw [coupledVector_def d₁ d₂ d i]
  simp only [Module.Basis.tensorProduct_apply', OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply, map_sum, map_smul, ContRepresentation.tprod_apply,
    TensorProduct.mapL_tmul, inner_sum, inner_smul_right, TensorProduct.inner_tmul,
    ← matrixElement_def, inner_tmul_coupledVector]
  simp_rw [mul_comm (matrixElement d _ i g), mul_comm (clebschGordan d₁ d₂ d _ _ i : ℂ)]
  exact h

/-! ### Uniqueness of the coupled basis -/

/-- The components of a family transforming as the standard basis of spin `d / 2` along the
coupled vectors of spin `d' / 2` form a scalar matrix, which is zero unless `d' = d`. -/
private theorem inner_coupledVector_of_tprod {d₁ d₂ d d' : ℕ}
    (v : Fin (d + 1) → EuclideanSpace ℂ (Fin (d₁ + 1)) ⊗[ℂ] EuclideanSpace ℂ (Fin (d₂ + 1)))
    (hv : ∀ (g : SU2) (k : Fin (d + 1)),
      ContRepresentation.tprod (unitaryModel d₁) (unitaryModel d₂) g (v k) =
        ∑ k' : Fin (d + 1), matrixElement d k' k g • v k')
    (i' : Fin (d' + 1)) (k : Fin (d + 1)) :
    ⟪coupledVector d₁ d₂ d' i', v k⟫_ℂ =
      if d = d' ∧ (k : ℕ) = i' then
        ((d + 1 : ℕ) : ℂ)⁻¹ * ∑ a : Fin (d + 1), ⟪coupledVector d₁ d₂ d a, v a⟫_ℂ
      else 0 := by
  have hg (g : SU2) : ⟪coupledVector d₁ d₂ d' i', v k⟫_ℂ =
      ∑ a : Fin (d' + 1), ∑ b : Fin (d + 1), ⟪coupledVector d₁ d₂ d' a, v b⟫_ℂ *
        (matrixElement d b k g * conj (matrixElement d' a i' g)) := by
    rw [← ((isUnitary_unitaryModel d₁).tprod (isUnitary_unitaryModel d₂)).inner_map_map g,
      tprod_coupledVector, hv]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring
  calc ⟪coupledVector d₁ d₂ d' i', v k⟫_ℂ
      = ∫ _, ⟪coupledVector d₁ d₂ d' i', v k⟫_ℂ ∂haarProb SU2 := by simp
    _ = ∫ g, ∑ a : Fin (d' + 1), ∑ b : Fin (d + 1), ⟪coupledVector d₁ d₂ d' a, v b⟫_ℂ *
          (matrixElement d b k g * conj (matrixElement d' a i' g)) ∂haarProb SU2 :=
        integral_congr_ae (Filter.Eventually.of_forall hg)
    _ = ∑ a : Fin (d' + 1), ∑ b : Fin (d + 1), ⟪coupledVector d₁ d₂ d' a, v b⟫_ℂ *
          ∫ g, matrixElement d b k g * conj (matrixElement d' a i' g) ∂haarProb SU2 := by
        rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
          (integrable_matrixElement_mul_conj d d' b k a i' _).const_mul _]
        exact sum_congr rfl fun a _ ↦ (integral_finsetSum _ fun b _ ↦
          (integrable_matrixElement_mul_conj d d' b k a i' _).const_mul _).trans
          (sum_congr rfl fun b _ ↦ integral_const_mul _ _)
    _ = _ := by
      simp only [integral_matrixElement_mul_conj]
      by_cases hd : d = d'
      · subst hd
        by_cases hk : (k : ℕ) = i'
        · simp only [hk, and_true, true_and, Fin.val_inj, mul_ite, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ite_true, Finset.mul_sum]
          exact sum_congr rfl fun a _ ↦ mul_comm _ _
        · simp [hk]
      · simp [hd]

/-- **Uniqueness of the coupled basis** [Edmonds, (3.4.1)–(3.4.2)]. A family that transforms as
the standard basis of spin `j ≤ j₁ + j₂`, whose top vector has norm `1` and a positive component
along `e_{j₁} ⊗ e_{j - j₁}`, is the family of coupled vectors. For an inadmissible spin `j` no such
family exists. -/
theorem eq_coupledVector_of_tprod {d₁ d₂ d : ℕ} (hd : d ≤ d₁ + d₂)
    (v : Fin (d + 1) → EuclideanSpace ℂ (Fin (d₁ + 1)) ⊗[ℂ] EuclideanSpace ℂ (Fin (d₂ + 1)))
    (hv : ∀ (g : SU2) (k : Fin (d + 1)),
      ContRepresentation.tprod (unitaryModel d₁) (unitaryModel d₂) g (v k) =
        ∑ k' : Fin (d + 1), matrixElement d k' k g • v k')
    (hn : ‖v (Fin.last d)‖ = 1)
    (hp : 0 < ⟪EuclideanSpace.single (Fin.last d₁) (1 : ℂ) ⊗ₜ[ℂ]
        EuclideanSpace.single (⟨(d + d₂ - d₁) / 2, by omega⟩ : Fin (d₂ + 1)) 1,
      v (Fin.last d)⟫_ℂ) (k : Fin (d + 1)) :
    v k = coupledVector d₁ d₂ d k := by
  set c := ((d + 1 : ℕ) : ℂ)⁻¹ * ∑ a : Fin (d + 1), ⟪coupledVector d₁ d₂ d a, v a⟫_ℂ
  have hvc (k : Fin (d + 1)) : v k = c • coupledVector d₁ d₂ d k := by
    refine InnerProductSpace.ext_inner_left_basis (coupledBasis d₁ d₂).toBasis fun p ↦ ?_
    rw [OrthonormalBasis.coe_toBasis, coupledBasis_apply, inner_coupledVector_of_tprod v hv,
      inner_smul_right (𝕜 := ℂ)
        (E := EuclideanSpace ℂ (Fin (d₁ + 1)) ⊗[ℂ] EuclideanSpace ℂ (Fin (d₂ + 1))),
      inner_coupledVector (isTriad_sub_two_mul p.1) (Nat.lt_succ_iff.1 p.2.isLt), mul_ite,
      mul_one, mul_zero]
    exact if_congr (and_congr eq_comm eq_comm) rfl rfl
  by_cases h : IsTriad d₁ d₂ d
  swap
  · rw [hvc, coupledVector_eq_zero_of_not_isTriad h, smul_zero, norm_zero] at hn
    exact absurd hn zero_ne_one
  have hw : ‖coupledVector d₁ d₂ d (Fin.last d)‖ = 1 := by
    have h1 := inner_coupledVector h (le_refl d) (d' := d) (i' := d)
    rw [ite_eq_left ⟨rfl, rfl⟩, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)
      (E := EuclideanSpace ℂ (Fin (d₁ + 1)) ⊗[ℂ] EuclideanSpace ℂ (Fin (d₂ + 1)))] at h1
    rw [← RCLike.ofReal_pow, ← RCLike.ofReal_one, RCLike.ofReal_inj] at h1
    simpa using (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
  have hc : c = 1 := by
    rw [hvc, norm_smul, hw, mul_one] at hn
    rw [hvc, inner_smul_right (𝕜 := ℂ)
      (E := EuclideanSpace ℂ (Fin (d₁ + 1)) ⊗[ℂ] EuclideanSpace ℂ (Fin (d₂ + 1))),
      inner_tmul_coupledVector] at hp
    have hC : (0 : ℂ) < (clebschGordan d₁ d₂ d d₁ ((d + d₂ - d₁) / 2) d : ℂ) :=
      Complex.zero_lt_real.2 (clebschGordan_pos h)
    obtain ⟨x, hx, hxc⟩ := RCLike.pos_iff_exists_ofReal.1 (by
      simpa [hC.ne'] using div_pos hp hC)
    rw [← hxc, RCLike.norm_ofReal, abs_of_pos hx] at hn
    rw [← hxc, hn, RCLike.ofReal_one]
  rw [hvc, hc, one_smul]

end TauCeti.SU2
