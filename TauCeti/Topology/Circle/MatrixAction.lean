/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Swap
public import TauCeti.Topology.Circle.Loop

/-!
# Integral matrices acting on the torus

An invertible integral `2 × 2` matrix `A` acts on the torus `S¹ × S¹` by the monomial
homeomorphism `(a, b) ↦ (a ^ A₀₀ * b ^ A₀₁, a ^ A₁₀ * b ^ A₁₁)`. These are the linear
homeomorphisms of the torus `ℝ² / ℤ²` read in the coordinates `S¹ = ℝ / ℤ`: the map carries the
`(p, q)` curve `TauCeti.torusCurve p q` to the `A (p, q)` curve, so it acts on the first homology
of the torus by `A`. Every homeomorphism of the torus is isotopic to exactly one of them, which is
why gluings of solid tori along their boundary tori, as in Dehn filling, are normally given by such
a matrix. Up to homotopy rather than isotopy, this is
`Homeomorph.existsUnique_homotopic_torusHomeomorph`.

## Main definitions

* `Matrix.torusMap M`: the monomial self-map of `S¹ × S¹` induced by any integral matrix `M`.
* `Matrix.torusContinuousMap M`: the same map, as a continuous map.
* `Matrix.GeneralLinearGroup.torusHomeomorph A`: the homeomorphism of `S¹ × S¹` induced by `A`.
* `Matrix.GeneralLinearGroup.torusHomeomorphHom`: `A ↦ torusHomeomorph A` as a homomorphism
  `GL₂(ℤ) →* (S¹ × S¹ ≃ₜ S¹ × S¹)`.

## Main results

* `Matrix.torusMap_torusMap`, `Matrix.torusMap_one`: the integral matrices act on the torus
  through a monoid action.
* `Matrix.torusContinuousMap_comp`, `Matrix.torusContinuousMap_one`: the same for the continuous
  maps.
* `Matrix.GeneralLinearGroup.torusHomeomorph_one`,
  `Matrix.GeneralLinearGroup.torusHomeomorph_mul`,
  `Matrix.GeneralLinearGroup.symm_torusHomeomorph`: the matrices act through a group action.
* `Matrix.GeneralLinearGroup.torusHomeomorph_torusCurve`: the `(p, q)` curve goes to the
  `A (p, q)` curve.
* `Matrix.GeneralLinearGroup.torusHomeomorph_swap`: the matrix exchanging the coordinates acts by
  exchanging the circle factors.
* `TauCeti.exists_torusHomeomorph_eq_torusGluing`: the determinant-one gluing
  `TauCeti.torusGluing p q s t` is induced by the matrix `[[p, -t], [q, s]]`.
-/

public section

noncomputable section

open TauCeti

namespace Matrix

/-- The **monomial self-map of the torus** `S¹ × S¹` defined by an integral `2 × 2` matrix `M`,
invertible or not: `(a, b) ↦ (a ^ M₀₀ * b ^ M₀₁, a ^ M₁₀ * b ^ M₁₁)`. For invertible `M` it is
the homeomorphism `Matrix.GeneralLinearGroup.torusHomeomorph`. -/
def torusMap (M : Matrix (Fin 2) (Fin 2) ℤ) (q : Circle × Circle) : Circle × Circle :=
  (q.1 ^ M 0 0 * q.2 ^ M 0 1, q.1 ^ M 1 0 * q.2 ^ M 1 1)

/-- The formula for the self-map of the torus induced by a matrix. -/
@[simp]
theorem torusMap_apply (M : Matrix (Fin 2) (Fin 2) ℤ) (q : Circle × Circle) :
    M.torusMap q = (q.1 ^ M 0 0 * q.2 ^ M 0 1, q.1 ^ M 1 0 * q.2 ^ M 1 1) :=
  (rfl)

/-- The self-map of the torus induced by a product of matrices is the composite of their
self-maps. -/
theorem torusMap_torusMap (M N : Matrix (Fin 2) (Fin 2) ℤ) (q : Circle × Circle) :
    M.torusMap (N.torusMap q) = (M * N).torusMap q := by
  simp only [torusMap, Matrix.mul_apply, Fin.sum_univ_two, mul_zpow, ← _root_.zpow_mul',
    _root_.zpow_add]
  exact Prod.ext (mul_mul_mul_comm _ _ _ _) (mul_mul_mul_comm _ _ _ _)

/-- The identity matrix induces the identity of the torus. -/
theorem torusMap_one (q : Circle × Circle) : torusMap 1 q = q := by
  simp [torusMap]

/-- The self-map of the torus induced by a matrix is continuous. -/
@[fun_prop]
theorem continuous_torusMap (M : Matrix (Fin 2) (Fin 2) ℤ) : Continuous M.torusMap := by
  unfold torusMap
  fun_prop

/-- The monomial self-map `Matrix.torusMap M` of the torus, as a continuous map. -/
def torusContinuousMap (M : Matrix (Fin 2) (Fin 2) ℤ) : C(Circle × Circle, Circle × Circle) :=
  ⟨M.torusMap, M.continuous_torusMap⟩

@[simp]
theorem coe_torusContinuousMap (M : Matrix (Fin 2) (Fin 2) ℤ) :
    ⇑M.torusContinuousMap = M.torusMap :=
  (rfl)

/-- The continuous self-map of the torus induced by a product of matrices is the composite of
their continuous self-maps. -/
theorem torusContinuousMap_comp (M N : Matrix (Fin 2) (Fin 2) ℤ) :
    M.torusContinuousMap.comp N.torusContinuousMap = (M * N).torusContinuousMap :=
  ContinuousMap.ext (torusMap_torusMap M N)

/-- The identity matrix induces the identity map of the torus. -/
@[simp]
theorem torusContinuousMap_one : torusContinuousMap 1 = ContinuousMap.id (Circle × Circle) :=
  ContinuousMap.ext torusMap_one

namespace GeneralLinearGroup

/-- The **homeomorphism of the torus** `S¹ × S¹` induced by an invertible integral `2 × 2` matrix
`A`, `(a, b) ↦ (a ^ A₀₀ * b ^ A₀₁, a ^ A₁₀ * b ^ A₁₁)`
(`Matrix.GeneralLinearGroup.torusHomeomorph_apply`). It carries the `(p, q)` curve to the
`A (p, q)` curve (`Matrix.GeneralLinearGroup.torusHomeomorph_torusCurve`). -/
def torusHomeomorph (A : GL (Fin 2) ℤ) : Circle × Circle ≃ₜ Circle × Circle where
  toFun := Matrix.torusMap A
  invFun := Matrix.torusMap ↑A⁻¹
  left_inv q := by rw [torusMap_torusMap, Units.inv_mul, torusMap_one]
  right_inv q := by rw [torusMap_torusMap, Units.mul_inv, torusMap_one]
  continuous_toFun := continuous_torusMap _
  continuous_invFun := continuous_torusMap _

/-- The formula for the homeomorphism of the torus induced by a matrix. -/
@[simp]
theorem torusHomeomorph_apply (A : GL (Fin 2) ℤ) (q : Circle × Circle) :
    A.torusHomeomorph q = (q.1 ^ A 0 0 * q.2 ^ A 0 1, q.1 ^ A 1 0 * q.2 ^ A 1 1) :=
  (rfl)

/-- The homeomorphism of the torus induced by an invertible matrix is its monomial self-map. -/
theorem coe_torusHomeomorph (A : GL (Fin 2) ℤ) : ⇑A.torusHomeomorph = Matrix.torusMap A :=
  (rfl)

/-- The homeomorphism of the torus induced by an invertible matrix, as a continuous map, is the
continuous monomial self-map of the matrix. -/
@[simp]
theorem toContinuousMap_torusHomeomorph (A : GL (Fin 2) ℤ) :
    (A.torusHomeomorph : C(Circle × Circle, Circle × Circle)) =
      (A : Matrix (Fin 2) (Fin 2) ℤ).torusContinuousMap :=
  (rfl)

/-- The identity matrix acts on the torus by the identity. -/
@[simp]
theorem torusHomeomorph_one : (1 : GL (Fin 2) ℤ).torusHomeomorph = Homeomorph.refl _ :=
  Homeomorph.ext torusMap_one

/-- The action of a product of matrices is the composite of their actions. -/
theorem torusHomeomorph_mul (A B : GL (Fin 2) ℤ) :
    (A * B).torusHomeomorph = B.torusHomeomorph.trans A.torusHomeomorph :=
  Homeomorph.ext fun q ↦ (torusMap_torusMap A B q).symm

/-- **`A ↦ torusHomeomorph A` is a homomorphism** `GL₂(ℤ) →* (S¹ × S¹ ≃ₜ S¹ × S¹)`. -/
def torusHomeomorphHom : GL (Fin 2) ℤ →* (Circle × Circle ≃ₜ Circle × Circle) where
  toFun := torusHomeomorph
  map_one' := torusHomeomorph_one
  map_mul' A B := torusHomeomorph_mul A B

@[simp]
theorem torusHomeomorphHom_apply (A : GL (Fin 2) ℤ) : torusHomeomorphHom A = A.torusHomeomorph :=
  (rfl)

/-- The inverse of the action of a matrix is the action of the inverse matrix. -/
@[simp]
theorem symm_torusHomeomorph (A : GL (Fin 2) ℤ) : A.torusHomeomorph.symm = A⁻¹.torusHomeomorph :=
  (rfl)

/-- **The action on curves.** The homeomorphism of the torus induced by `A` carries the `(p, q)`
curve `t ↦ (exp (2πipt), exp (2πiqt))` to the `(A₀₀ p + A₀₁ q, A₁₀ p + A₁₁ q)` curve. -/
theorem torusHomeomorph_torusCurve (A : GL (Fin 2) ℤ) (p q : ℤ) (t : unitInterval) :
    A.torusHomeomorph (torusCurve p q t) =
      torusCurve (A 0 0 * p + A 0 1 * q) (A 1 0 * p + A 1 1 * q) t := by
  simp only [torusHomeomorph_apply, torusCurve_apply, ← Circle.exp_zsmul, ← Circle.exp_add,
    zsmul_eq_mul]
  push_cast
  exact Prod.ext (congrArg Circle.exp (by ring)) (congrArg Circle.exp (by ring))

/-- The matrix exchanging the two coordinates acts on the torus by exchanging the two circle
factors. -/
@[simp]
theorem torusHomeomorph_swap :
    (swap ℤ (0 : Fin 2) 1).torusHomeomorph = Homeomorph.prodComm Circle Circle :=
  Homeomorph.ext fun q ↦ Prod.ext (by simp [Matrix.swap]) (by simp [Matrix.swap])

end GeneralLinearGroup

end Matrix

namespace TauCeti

/-- The determinant-one gluing `(a, b) ↦ (a ^ p b ^ (-t), a ^ q b ^ s)` is the homeomorphism of the
torus induced by the invertible matrix `[[p, -t], [q, s]]`. -/
theorem exists_torusHomeomorph_eq_torusGluing (p q s t : ℤ) (h : s * p + t * q = 1) :
    ∃ A : GL (Fin 2) ℤ, (A : Matrix (Fin 2) (Fin 2) ℤ) = !![p, -t; q, s] ∧
      A.torusHomeomorph = torusGluing p q s t h := by
  let M : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    .mk !![p, -t; q, s] (by rw [Matrix.det_fin_two_of]; linear_combination h)
  refine ⟨Matrix.SpecialLinearGroup.toGL M, rfl, Homeomorph.ext fun x ↦ ?_⟩
  rw [Matrix.GeneralLinearGroup.torusHomeomorph_apply, Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
    Matrix.SpecialLinearGroup.coe_mk, torusGluing_apply]
  simp

end TauCeti
