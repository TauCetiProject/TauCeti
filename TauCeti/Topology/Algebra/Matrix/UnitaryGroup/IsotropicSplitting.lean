/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic

/-!
# Continuity of the Levi and unipotent elements of an isotropic splitting

Over a commutative ring `R` with continuous addition, separately continuous multiplication, and
continuous involution, the Levi element `m(a, g₀)` (`TauCeti.IsotropicSplitting.levi`) of an
isotropic splitting depends continuously on `(a, g₀)`. Over a topological commutative ring with
continuous involution `R`, the unipotent element `n(c, b)` (`TauCeti.IsotropicSplitting.unipotent`)
depends continuously on `(c, b)`.

## Main results

* `TauCeti.IsotropicSplitting.continuous_levi`: the Levi element `m(a, g₀)` depends continuously
  on `(a, g₀)`.
* `TauCeti.IsotropicSplitting.continuous_unipotent`: the unipotent element `n(c, b)` depends
  continuously on `(c, b)`.
-/

public section

open Matrix

namespace TauCeti.IsotropicSplitting

variable {R : Type*} [CommRing R] [StarRing R] [TopologicalSpace R] [ContinuousStar R]
  {n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {A : Matrix n n R} {A₀ : Matrix n₀ n₀ R} (D : IsotropicSplitting A A₀ p)

private theorem continuous_const_mul_matrix_mul_const {R X n m₁ m₂ : Type*}
    [Semiring R] [TopologicalSpace R] [ContinuousAdd R] [SeparatelyContinuousMul R]
    [TopologicalSpace X] [Fintype m₁] [Fintype m₂]
    (L : Matrix n m₁ R) (M : Matrix m₂ n R) {f : X → Matrix m₁ m₂ R} (hf : Continuous f) :
    Continuous fun x ↦ L * f x * M := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [Matrix.mul_apply]
  fun_prop

/-- The Levi element `m(a, g₀)` of a splitting over a commutative ring with continuous addition,
separately continuous multiplication, and continuous involution depends continuously on
`(a, g₀)`. -/
@[fun_prop]
theorem continuous_levi [ContinuousAdd R] [SeparatelyContinuousMul R] :
    Continuous fun x : GL p R × unitaryGroupOf A₀ ↦ D.levi x := by
  have h1 : Continuous fun x : GL p R × unitaryGroupOf A₀ ↦ (x.1 : Matrix p p R) :=
    Units.continuous_val.comp continuous_fst
  have h1inv : Continuous fun x : GL p R × unitaryGroupOf A₀ ↦
      ((x.1⁻¹ : GL p R) : Matrix p p R) :=
    Units.continuous_coe_inv.comp continuous_fst
  have h2 : Continuous fun x : GL p R × unitaryGroupOf A₀ ↦
      ((x.2 : GL n₀ R) : Matrix n₀ n₀ R) :=
    unitaryGroupOf.continuous_val.comp continuous_snd
  have h2inv : Continuous fun x : GL p R × unitaryGroupOf A₀ ↦
      (((x.2⁻¹ : unitaryGroupOf A₀) : GL n₀ R) : Matrix n₀ n₀ R) :=
    Units.continuous_coe_inv.comp (continuous_subtypeVal.comp continuous_snd)
  refine Continuous.subtype_mk (Units.continuous_iff.2 ⟨?_, ?_⟩) _
  · refine (((continuous_const_mul_matrix_mul_const D.k D.kCoord h1).add
        (continuous_const_mul_matrix_mul_const D.ι D.ιCoord h2)).add
        (continuous_const_mul_matrix_mul_const D.l D.lCoord h1inv.matrix_conjTranspose)).congr
      fun x ↦ (by
        rw [D.val_levi, ← GeneralLinearGroup.coe_inv]
        simp only [Pi.add_apply] :
        ((D.levi x : GL n R) : Matrix n n R) = _).symm
  · refine (((continuous_const_mul_matrix_mul_const D.k D.kCoord h1inv).add
        (continuous_const_mul_matrix_mul_const D.ι D.ιCoord h2inv)).add
        (continuous_const_mul_matrix_mul_const D.l D.lCoord h1.matrix_conjTranspose)).congr
      fun x ↦ (by
        rw [Units.inv_eq_val_inv, ← Subgroup.coe_inv, ← map_inv, D.val_levi,
          Prod.fst_inv, Prod.snd_inv, ← GeneralLinearGroup.coe_inv, inv_inv]
        simp only [Pi.add_apply] :
        ((D.levi x : GL n R).inv : Matrix n n R) = _).symm

variable [IsTopologicalRing R] [Invertible (2 : R)] {j : Rˣ} (hj : star (j : R) = -j)

/-- The unipotent element `n(c, b)` of a splitting over a topological ring depends continuously on
`(c, b)`. -/
@[fun_prop]
theorem continuous_unipotent :
    Continuous fun x : Matrix n₀ p R × Matrix p p R ↦ D.unipotent hj x.1 x.2 := by
  refine Continuous.subtype_mk (Units.continuous_iff.2 ⟨?_, ?_⟩) _
  · simp only [Function.comp_def, val_unipotent]
    fun_prop
  · simp only [← Subgroup.coe_inv, unipotent_inv, val_unipotent]
    fun_prop

end TauCeti.IsotropicSplitting
