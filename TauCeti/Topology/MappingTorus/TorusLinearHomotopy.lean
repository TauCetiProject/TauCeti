/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.AlgebraicTopology.Singular.Torus.FirstHomology
public import TauCeti.Topology.Instances.AddCircle.Torus

/-!
# Homotopy classification of linear torus maps

Let `T² = Fin 2 → AddCircle 1`. An invertible integer matrix `A : GL(Fin 2, ℤ)` induces the
linear torus map `L_A : T² → T²`, `x ↦ A • x` (`Matrix.smulVecHom A (AddCircle 1)`). This file
proves that two such linear maps are homotopic exactly when their matrices agree:

`(torusLinearMap A).Homotopic (torusLinearMap B) ↔ A = B`.

The forward implication uses homotopy invariance of singular homology: a homotopy `L_A ~ L_B`
induces the same map on `H₁(T²; ℤ)`, and under `torusFirstHomologyEquiv : H₁(T²; ℤ) ≃ₗ[ℤ]
(Fin 2 → ℤ)` the induced map is multiplication by the matrix (`torusFirstHomologyEquiv_-
homologyMap_smulVecHom`). Comparing the images of the basis vectors gives equality of columns,
hence `A = B`. The converse is immediate.

This is the linear-representative uniqueness step for the torus mapping class group: a linear
representative of a torus homotopy class is unique. It does not prove that every torus
homeomorphism is homotopic to some `L_A`.

## Main results

* `TauCeti.MappingTorus.torusLinearMap`: the linear torus map induced by `A : GL(Fin 2, ℤ)`.
* `TauCeti.MappingTorus.torusLinearMap_homotopic_iff`:
  `(torusLinearMap A).Homotopic (torusLinearMap B) ↔ A = B`.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology HomologicalComplex

namespace TauCeti

namespace MappingTorus

/-- The linear torus map `L_A : T² → T²`, `x ↦ A • x`, induced by `A : GL(Fin 2, ℤ)`. -/
def torusLinearMap (A : GL (Fin 2) ℤ) :
    C(Fin 2 → AddCircle (1 : ℝ), Fin 2 → AddCircle (1 : ℝ)) :=
  (A.val.smulVecHom (AddCircle (1 : ℝ))).toContinuousMap

/-- The action of the linear torus map on `H₁(T²; ℤ) ≅ Fin 2 → ℤ` is multiplication by `A`. -/
private theorem torusFirstHomologyEquiv_torusLinearMap
    (A : GL (Fin 2) ℤ)
    (x : ((singularChains ℤ).obj (TopCat.of (Fin 2 → AddCircle (1 : ℝ)))).homology 1) :
    torusFirstHomologyEquiv (fun _ : Fin 2 => (1 : ℝ)) (fun _ => one_ne_zero)
        ((ContinuousMap.singularHomologyMap ℤ 1 (torusLinearMap A)) x) =
      A.val.mulVec
        (torusFirstHomologyEquiv (fun _ : Fin 2 => (1 : ℝ)) (fun _ => one_ne_zero) x) := by
  let e := torusFirstHomologyEquiv (fun _ : Fin 2 => (1 : ℝ)) (fun _ => one_ne_zero)
  have h := torusFirstHomologyEquiv_conj_singularHomologyMap_smulVecHom
    (A := A.val) (p := (1 : ℝ)) one_ne_zero
  have hx := DFunLike.congr_fun h (e x)
  simpa [torusLinearMap, e, LinearEquiv.conj_apply, Matrix.toLin'_apply'] using hx

/-- **Linear torus maps are classified up to homotopy by their matrices.** -/
theorem torusLinearMap_homotopic_iff (A B : GL (Fin 2) ℤ) :
    (torusLinearMap A).Homotopic (torusLinearMap B) ↔ A = B := by
  constructor
  · intro H
    let e := torusFirstHomologyEquiv (fun _ : Fin 2 => (1 : ℝ)) (fun _ => one_ne_zero)
    have hH := ContinuousMap.singularHomologyMap_eq_of_homotopic (k := ℤ) (n := 1) H
    apply Units.ext
    apply Matrix.ext
    intro i j
    let x : ((singularChains ℤ).obj (TopCat.of (Fin 2 → AddCircle (1 : ℝ)))).homology 1 :=
      e.symm (Pi.single j (1 : ℤ))
    have hx : e x = Pi.single j (1 : ℤ) := e.apply_symm_apply _
    have h1 := torusFirstHomologyEquiv_torusLinearMap A x
    have h2 := torusFirstHomologyEquiv_torusLinearMap B x
    have hEq : e ((ContinuousMap.singularHomologyMap ℤ 1 (torusLinearMap A)) x) =
        e ((ContinuousMap.singularHomologyMap ℤ 1 (torusLinearMap B)) x) := by
      rw [hH]
    have hcol : A.val.mulVec (e x) = B.val.mulVec (e x) := by
      rw [← h1, ← h2, hEq]
    have hcol' : A.val.mulVec (Pi.single j (1 : ℤ)) =
        B.val.mulVec (Pi.single j (1 : ℤ)) := by
      simpa [hx] using hcol
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun hcol' i
  · rintro rfl
    exact ContinuousMap.Homotopic.refl (torusLinearMap A)

end MappingTorus

end TauCeti
