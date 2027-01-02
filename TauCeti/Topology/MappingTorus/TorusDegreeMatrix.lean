/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.AlgebraicTopology.Singular.Torus.FirstHomology

/-!
# The degree matrix of a torus map

Let `T² = Fin 2 → AddCircle 1`. Under the identification
`torusFirstHomologyEquiv : H₁(T²; ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ)`, every continuous map `f : T² → T²`
induces an integer `2 × 2` matrix, its **degree matrix** `torusH1Matrix f`: the `j`-th column is
the image of the `j`-th basis vector of `H₁(T²; ℤ)`.

The matrix computes the induced map on first homology (`torusH1Matrix_mulVec`), is multiplicative
under composition, sends the identity to the identity matrix, and is invariant under homotopy.
For a homeomorphism `h` of the torus, its degree matrix is invertible, yielding
`torusH1GL h : GL(Fin 2, ℤ)` (`torusH1GL_val`).

This is the degree-matrix interface for the classification of torus homeomorphisms up to
homotopy: a homeomorphism homotopic to a linear map must have degree matrix equal to that linear
map's matrix. The classification statement itself (that every torus homeomorphism is homotopic to
a linear map) is not proved here.

## Main definitions

* `TauCeti.MappingTorus.torusH1EquivDegree`: the identification `H₁(T²; ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ)`.
* `TauCeti.MappingTorus.torusH1Matrix`: the degree matrix of a continuous map `T² → T²`.
* `TauCeti.MappingTorus.torusH1GL`: the degree matrix of a torus homeomorphism as `GL(Fin 2, ℤ)`.

## Main results

* `TauCeti.MappingTorus.torusH1Matrix_mulVec`: `torusH1Matrix f *ᵥ v` is the induced map on `H₁`.
* `TauCeti.MappingTorus.torusH1Matrix_comp`: multiplicativity under composition.
* `TauCeti.MappingTorus.torusH1Matrix_homotopic`: invariance under homotopy.
* `TauCeti.MappingTorus.torusH1GL_val`: the underlying matrix of `torusH1GL h` is
  `torusH1Matrix h.toContinuousMap`.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology HomologicalComplex
open scoped Matrix

namespace TauCeti

namespace MappingTorus

/-- The identification `H₁(T²; ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ)` used to read off degree matrices. -/
def torusH1EquivDegree :
    ((singularChains ℤ).obj (TopCat.of (Fin 2 → AddCircle (1 : ℝ)))).homology 1 ≃ₗ[ℤ]
      (Fin 2 → ℤ) :=
  torusFirstHomologyEquiv (fun _ : Fin 2 => (1 : ℝ)) (fun _ => one_ne_zero)

/-- The **degree matrix** of a continuous map `f : T² → T²`: its `j`-th column is the image under
`f_*` of the `j`-th basis vector of `H₁(T²; ℤ) ≅ Fin 2 → ℤ`. -/
def torusH1Matrix
    (f : C(Fin 2 → AddCircle (1 : ℝ), Fin 2 → AddCircle (1 : ℝ))) :
    Matrix (Fin 2) (Fin 2) ℤ :=
  fun i j => torusH1EquivDegree
    (ContinuousMap.singularHomologyMap ℤ 1 f
      (torusH1EquivDegree.symm (Pi.single j (1 : ℤ)))) i

/-- The degree matrix computes the induced map on `H₁(T²; ℤ)`. -/
theorem torusH1Matrix_mulVec
    (f : C(Fin 2 → AddCircle (1 : ℝ), Fin 2 → AddCircle (1 : ℝ))) (v : Fin 2 → ℤ) :
    torusH1Matrix f *ᵥ v =
      torusH1EquivDegree
        (ContinuousMap.singularHomologyMap ℤ 1 f (torusH1EquivDegree.symm v)) := by
  have hv : v = ∑ j, v j • Pi.single j (1 : ℤ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  have hsymm : torusH1EquivDegree.symm v =
      ∑ j, v j • torusH1EquivDegree.symm (Pi.single j (1 : ℤ)) := by
    conv_lhs => rw [hv]
    simp only [map_sum]
    exact Finset.sum_congr rfl fun x _ => map_zsmul _ _ _
  have hf : ContinuousMap.singularHomologyMap ℤ 1 f (torusH1EquivDegree.symm v) =
      ∑ j, v j • ContinuousMap.singularHomologyMap ℤ 1 f
        (torusH1EquivDegree.symm (Pi.single j (1 : ℤ))) := by
    rw [hsymm]
    simp only [map_sum]
    exact Finset.sum_congr rfl fun x _ => map_zsmul _ _ _
  rw [hf]
  rw [map_sum]
  ext i
  simp [torusH1Matrix, Matrix.mulVec, dotProduct, Finset.sum_apply, zsmul_eq_mul, mul_comm]

/-- The degree matrix is multiplicative under composition. -/
theorem torusH1Matrix_comp
    (f g : C(Fin 2 → AddCircle (1 : ℝ), Fin 2 → AddCircle (1 : ℝ))) :
    torusH1Matrix (f.comp g) = torusH1Matrix f * torusH1Matrix g := by
  ext i j
  have hL := congrArg (fun v : Fin 2 → ℤ => v i)
    (torusH1Matrix_mulVec (f.comp g) (Pi.single j (1 : ℤ)))
  have hR := congrArg (fun v : Fin 2 → ℤ => v i)
    (torusH1Matrix_mulVec f (torusH1Matrix g *ᵥ Pi.single j (1 : ℤ)))
  have hR' : torusH1Matrix f *ᵥ (torusH1Matrix g *ᵥ Pi.single j (1 : ℤ)) =
      (torusH1Matrix f * torusH1Matrix g) *ᵥ Pi.single j (1 : ℤ) :=
    Matrix.mulVec_mulVec (Pi.single j (1 : ℤ)) (torusH1Matrix f) (torusH1Matrix g)
  have hL' : torusH1Matrix (f.comp g) i j =
      torusH1EquivDegree
        ((ContinuousMap.singularHomologyMap ℤ 1 (f.comp g))
          (torusH1EquivDegree.symm (Pi.single j (1 : ℤ)))) i := by
    simpa [Matrix.mulVec_single_one, Matrix.col_apply] using hL
  have hAB' : (torusH1Matrix f * torusH1Matrix g) i j =
      torusH1EquivDegree
        ((ContinuousMap.singularHomologyMap ℤ 1 f)
          (torusH1EquivDegree.symm (torusH1Matrix g *ᵥ Pi.single j (1 : ℤ)))) i := by
    have h := hR
    rw [hR'] at h
    simpa [Matrix.mulVec_single_one, Matrix.col_apply] using h
  have hB := torusH1Matrix_mulVec g (Pi.single j (1 : ℤ))
  rw [hL', hAB', hB]
  simp only [ContinuousMap.singularHomologyMap_comp, torusH1EquivDegree.symm_apply_apply]

/-- The degree matrix of the identity is the identity matrix. -/
theorem torusH1Matrix_id :
    torusH1Matrix (ContinuousMap.id (Fin 2 → AddCircle (1 : ℝ))) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [torusH1Matrix, h, Matrix.one_apply]

/-- Homotopic maps have equal degree matrices. -/
theorem torusH1Matrix_homotopic
    {f g : C(Fin 2 → AddCircle (1 : ℝ), Fin 2 → AddCircle (1 : ℝ))}
    (H : f.Homotopic g) : torusH1Matrix f = torusH1Matrix g := by
  have hH := ContinuousMap.singularHomologyMap_eq_of_homotopic (k := ℤ) (n := 1) H
  ext i j
  simp [torusH1Matrix, hH]

/-- The degree matrix of a torus homeomorphism, as an element of `GL(Fin 2, ℤ)`. -/
def torusH1GL (h : (Fin 2 → AddCircle (1 : ℝ)) ≃ₜ (Fin 2 → AddCircle (1 : ℝ))) :
    GL (Fin 2) ℤ :=
  Matrix.GeneralLinearGroup.mk'' (torusH1Matrix h.toContinuousMap)
    (by
      have hleft : h.toContinuousMap.comp h.symm.toContinuousMap =
          ContinuousMap.id (Fin 2 → AddCircle (1 : ℝ)) := by
        ext x
        simp
      have hmat : torusH1Matrix h.toContinuousMap * torusH1Matrix h.symm.toContinuousMap = 1 := by
        rw [← torusH1Matrix_comp, hleft, torusH1Matrix_id]
      exact IsUnit.of_mul_eq_one (torusH1Matrix h.symm.toContinuousMap).det
        (by rw [← Matrix.det_mul, hmat, Matrix.det_one]))

/-- The underlying matrix of `torusH1GL h` is the degree matrix of `h`. -/
@[simp]
theorem torusH1GL_val (h : (Fin 2 → AddCircle (1 : ℝ)) ≃ₜ (Fin 2 → AddCircle (1 : ℝ))) :
    (torusH1GL h : Matrix (Fin 2) (Fin 2) ℤ) = torusH1Matrix h.toContinuousMap :=
  Matrix.GeneralLinearGroup.val_mk'' _ _

end MappingTorus

end TauCeti
