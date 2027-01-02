/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Covering.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Topology.Covering.Quotient

public import TauCeti.GroupTheory.GroupExtension.Of.Surjective
public import TauCeti.LinearAlgebra.Matrix.Pauli
public import TauCeti.RepresentationTheory.SU2.Basic
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
import TauCeti.GroupTheory.Commutator.Basic
import TauCeti.LinearAlgebra.Matrix.CrossProduct
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Real.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Real.Three
import TauCeti.LinearAlgebra.QuadraticForm.SpecialOrthogonal.WeightedSumSquares
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Algebra.Order.Star.Real

/-!
# The double cover `SU(2) → SO(3)`

A unitary `2 × 2` matrix `U` acts on the traceless Hermitian matrices by conjugation,
`A ↦ U A U*`. Through the Pauli map `TauCeti.pauli : ℝ³ ≃ {traceless Hermitian}` this is a linear
map of `ℝ³`, the matrix `TauCeti.pauliRotation U`, characterized by

`pauli (pauliRotation U *ᵥ x) = U * pauli x * U*`

(`TauCeti.pauli_pauliRotation_mulVec`). Conjugation preserves the trace form and the commutator,
which the Pauli map turns into the dot product and the cross product of `ℝ³`
(`TauCeti.trace_pauli_mul_pauli`, `TauCeti.pauli_mul_sub_mul_pauli`). So `pauliRotation U` is
orthogonal and preserves the cross product, hence has determinant one: it is a rotation, and
`U ↦ pauliRotation U` is a group homomorphism `U(2) → SO(3)` (`TauCeti.pauliRotationHom`). Its
kernel consists of the scalar unitary matrices (`TauCeti.pauliRotation_eq_one_iff`).

The rotation `pauliRotation U` moves the north pole `e₂ = (0, 0, 1)` to the point of the unit
sphere attached to the first column `u` of `U` by the Pauli map: `U σ₃ U*` is `2 u u* - 1`, the
reflection fixing the complex line `ℂ u`, so

`pauliRotation U *ᵥ e₂ = (2 Re (u₁ conj u₀), 2 Im (u₁ conj u₀), 2 |u₀|² - 1)`

(`TauCeti.pauliRotation_mulVec_single_two`). This is the point `√2 (P - 1 / 2)` of the round
sphere of traceless Hermitian matrices, where `P = u u*` is the orthogonal projection onto the
line `ℂ u`, read in the orthonormal basis `σᵢ / √2`.

Restricted to `SU(2)` the homomorphism is the **double cover** `TauCeti.SU2.toSO3`. Up to the
factor `-i` and a fixed rotation of coordinates, the Pauli map is the matrix of the pure quaternion
attached to a vector by `TauCeti.realCliffordThreeZeroPureQuaternionEquiv`, so `toSO3` is the
vector action of `Spin(3) ≅ SU(2)` (`TauCeti.realSpinThreeEquivSpecialUnitary_action`); it is
therefore surjective (`TauCeti.SU2.toSO3_surjective`). Its kernel is `{1, -1}`
(`TauCeti.SU2.toSO3_eq_one_iff`), the center of `SU(2)` (`TauCeti.SU2.ker_toSO3`), and since
`SU(2)` is compact and `SO(3)` is Hausdorff, it induces an isomorphism of topological groups
`SU(2) ⧸ {±1} ≃ₜ* SO(3)` (`TauCeti.SU2.quotientKerToSO3`).
The Pauli map is a covering map (`TauCeti.SU2.isCoveringMap_toSO3`).

## Main definitions

* `TauCeti.pauliRotation`: the matrix of the action of a unitary matrix on `ℝ³` through the Pauli
  map.
* `TauCeti.pauliRotationHom`: the homomorphism `U(2) →* SO(3)`.
* `TauCeti.SU2.toSO3`: its restriction `SU(2) →* SO(3)`, the double cover.
* `TauCeti.SU2.toSO3Extension`: the double cover as a central extension of `SO(3)` by the center
  `{1, -1}` of `SU(2)`.
* `TauCeti.SU2.quotientKerToSO3`: the induced isomorphism `SU(2) ⧸ {±1} ≃ₜ* SO(3)`.

## Main results

* `TauCeti.pauliRotation_eq_iff`: `pauliRotation U` is the only matrix `R` with
  `pauli (R *ᵥ x) = U * pauli x * U*` for all `x`.
* `TauCeti.dotProduct_pauliRotation_mulVec` and `TauCeti.pauliRotation_mulVec_cross`: the action
  preserves the dot product and the cross product.
* `TauCeti.pauliRotation_mem_specialOrthogonalGroup`: `pauliRotation U` is a rotation.
* `TauCeti.pauliRotation_mulVec_single_two`: the image of the north pole.
* `TauCeti.pauliRotation_mulVec_eq_self_iff`: `pauliRotation U` fixes `x` exactly when `U`
  commutes with `pauli x`.
* `TauCeti.pauliRotation_eq_one_iff`: the kernel of `U(2) → SO(3)` is the scalar matrices.
* `TauCeti.SU2.toSO3_eq_one_iff`: the kernel of `SU(2) → SO(3)` is `{1, -1}`.
* `TauCeti.SU2.ker_toSO3`: the kernel of `SU(2) → SO(3)` is the center of `SU(2)`.
* `TauCeti.SU2.toSO3_eq_toSO3_iff`: two elements of `SU(2)` have the same rotation exactly when
  they differ by a central factor.
* `TauCeti.SU2.commutatorElement_mem_center_iff`: the commutator of two elements of `SU(2)` is
  central exactly when their rotations commute.
* `TauCeti.SU2.mem_center_iff`: the center of `SU(2)` is `{1, -1}`.
* `TauCeti.SU2.coe_center`: the center of `SU(2)` as a set is `{1, torusHom (-1)}`.
* `TauCeti.SU2.natCard_center`: the center of `SU(2)` has two elements.
* `TauCeti.SU2.exists_injective_range_eq_ker_toSO3`: the kernel of `SU(2) → SO(3)` is a copy of
  `ℤ/2`.
* `TauCeti.SU2.sq_eq_one_iff_mem_center`: the elements of `SU(2)` squaring to `1` are `1` and `-1`.
* `TauCeti.SU2.center_ne_top`: `SU(2)` is not commutative.
* `TauCeti.SU2.coe_toSO3_torusHom`: the maximal torus `diag (z, z⁻¹)` maps to the rotations about
  the axis `(0, 0, 1)`.
* `TauCeti.SU2.toSO3_mulVec_eq_self_iff`: the rotation `toSO3 g` fixes `x` exactly when `g`
  commutes with `pauli x`.
* `TauCeti.SU2.toSO3_mulVec_single_two_eq_self_iff`: the rotation `toSO3 g` fixes the north pole
  `(0, 0, 1)` exactly when `g` lies in the maximal torus.
* `TauCeti.SU2.toSO3_surjective`: `SU(2) → SO(3)` is surjective.
* `TauCeti.SU2.exists_toSO3_mulVec_eq_smul_single_two`: every nonzero vector is carried to a
  positive multiple of `e₃` by the rotation of some element of `SU(2)`.
* `TauCeti.SU2.isCoveringMap_toSO3`: the Pauli map is a covering map.

## References

* A. Kirillov Jr., *An Introduction to Lie Groups and Lie Algebras*, Cambridge Studies in
  Advanced Mathematics 113 (2008), Example 2.5(5) and Exercises 2.8–2.11.

* W. Fulton and J. Harris, *Representation Theory: A First Course*, Graduate Texts in Mathematics
  129, Springer, 1991, §7.3 and §10.1.
* J. Stillwell, *Naive Lie Theory*, Undergraduate Texts in Mathematics, Springer, 2008, §1.5
  and §2.3.
-/

public section

open Matrix Complex
open scoped ComplexConjugate Quaternion commutatorElement

namespace TauCeti

variable (U V : Matrix.unitaryGroup (Fin 2) ℂ)

/-! ### Conjugation of traceless Hermitian matrices -/

/-- Conjugating `pauli x` by a unitary matrix gives a Hermitian matrix. -/
private theorem isHermitian_mul_pauli_mul_star (x : Fin 3 → ℝ) :
    ((U : Matrix (Fin 2) (Fin 2) ℂ) * pauli x * star (U : Matrix (Fin 2) (Fin 2) ℂ)).IsHermitian :=
  isHermitian_mul_mul_conjTranspose _ (isHermitian_pauli x)

/-- Conjugation by a unitary matrix preserves the trace. -/
private theorem trace_mul_mul_star (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ((U : Matrix (Fin 2) (Fin 2) ℂ) * A * star (U : Matrix (Fin 2) (Fin 2) ℂ)).trace = A.trace := by
  rw [trace_mul_cycle, mem_unitaryGroup_iff'.mp U.property, one_mul]

/-- Conjugating `pauli x` by a unitary matrix gives a traceless matrix. -/
private theorem trace_mul_pauli_mul_star (x : Fin 3 → ℝ) :
    ((U : Matrix (Fin 2) (Fin 2) ℂ) * pauli x * star (U : Matrix (Fin 2) (Fin 2) ℂ)).trace = 0 := by
  rw [trace_mul_mul_star, trace_pauli]

/-! ### The rotation attached to a unitary matrix -/

/-- The matrix of the action of a unitary `2 × 2` matrix `U` on `ℝ³` by conjugation through the
Pauli map: the unique matrix `R` with `pauli (R *ᵥ x) = U * pauli x * U*` for all `x`
(`TauCeti.pauliRotation_eq_iff`). It is a rotation
(`TauCeti.pauliRotation_mem_specialOrthogonalGroup`). -/
noncomputable def pauliRotation : Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toMatrix' (pauliCoord ∘ₗ LinearMap.mulLeft ℝ (U : Matrix (Fin 2) (Fin 2) ℂ) ∘ₗ
    LinearMap.mulRight ℝ (star (U : Matrix (Fin 2) (Fin 2) ℂ)) ∘ₗ pauli)

/-- `pauliRotation U` sends `x` to the Pauli coordinates of `U * pauli x * U*`. -/
theorem pauliRotation_mulVec (x : Fin 3 → ℝ) :
    pauliRotation U *ᵥ x = pauliCoord
      ((U : Matrix (Fin 2) (Fin 2) ℂ) * pauli x * star (U : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [pauliRotation, LinearMap.toMatrix'_mulVec]
  simp [mul_assoc]

/-- The defining property of `pauliRotation U`: the Pauli map intertwines it with conjugation
by `U`. -/
theorem pauli_pauliRotation_mulVec (x : Fin 3 → ℝ) :
    pauli (pauliRotation U *ᵥ x) =
      (U : Matrix (Fin 2) (Fin 2) ℂ) * pauli x * star (U : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [pauliRotation_mulVec]
  exact pauli_pauliCoord (isHermitian_mul_pauli_mul_star U x) (trace_mul_pauli_mul_star U x)

/-- `pauliRotation U` is the only matrix intertwined by the Pauli map with conjugation by `U`. -/
theorem pauliRotation_eq_iff {R : Matrix (Fin 3) (Fin 3) ℝ} :
    pauliRotation U = R ↔ ∀ x, pauli (R *ᵥ x) =
      (U : Matrix (Fin 2) (Fin 2) ℂ) * pauli x * star (U : Matrix (Fin 2) (Fin 2) ℂ) := by
  refine ⟨fun h x => h ▸ pauli_pauliRotation_mulVec U x, fun h => ?_⟩
  refine ext_iff_mulVec.mpr fun x => pauli_injective ?_
  rw [pauli_pauliRotation_mulVec, h]

/-- The identity matrix acts on `ℝ³` by the identity. -/
@[simp]
theorem pauliRotation_one : pauliRotation 1 = 1 :=
  (pauliRotation_eq_iff 1).mpr fun x => by simp

/-- The action on `ℝ³` is multiplicative. -/
@[simp]
theorem pauliRotation_mul : pauliRotation (U * V) = pauliRotation U * pauliRotation V := by
  refine (pauliRotation_eq_iff _).mpr fun x => ?_
  rw [← mulVec_mulVec, pauli_pauliRotation_mulVec, pauli_pauliRotation_mulVec]
  simp [Submonoid.coe_mul, star_mul, mul_assoc]

/-- Conjugation by a unitary matrix is multiplicative. -/
private theorem mul_mul_mul_star (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (U : Matrix (Fin 2) (Fin 2) ℂ) * (A * B) * star (U : Matrix (Fin 2) (Fin 2) ℂ) =
      (U : Matrix (Fin 2) (Fin 2) ℂ) * A * star (U : Matrix (Fin 2) (Fin 2) ℂ) *
        ((U : Matrix (Fin 2) (Fin 2) ℂ) * B * star (U : Matrix (Fin 2) (Fin 2) ℂ)) := by
  simpa using map_mul (Unitary.conjStarAlgAut ℝ (Matrix (Fin 2) (Fin 2) ℂ) U) A B

/-- Conjugation by a unitary matrix preserves the dot product of Pauli coordinates. -/
theorem dotProduct_pauliRotation_mulVec (x y : Fin 3 → ℝ) :
    (pauliRotation U *ᵥ x) ⬝ᵥ (pauliRotation U *ᵥ y) = x ⬝ᵥ y := by
  have h := trace_pauli_mul_pauli (pauliRotation U *ᵥ x) (pauliRotation U *ᵥ y)
  rw [pauli_pauliRotation_mulVec, pauli_pauliRotation_mulVec, ← mul_mul_mul_star,
    trace_mul_mul_star, trace_pauli_mul_pauli] at h
  simpa using h.symm

/-- Conjugation by a unitary matrix preserves the cross product of Pauli coordinates. -/
theorem pauliRotation_mulVec_cross (x y : Fin 3 → ℝ) :
    pauliRotation U *ᵥ (x ⨯₃ y) = (pauliRotation U *ᵥ x) ⨯₃ (pauliRotation U *ᵥ y) := by
  refine pauli_injective (smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) ?_)
  simp only [← pauli_mul_sub_mul_pauli, pauli_pauliRotation_mulVec]
  rw [← mul_mul_mul_star, ← mul_mul_mul_star, ← sub_mul, ← mul_sub, pauli_mul_sub_mul_pauli]
  simp

/-- `pauliRotation U` is an orthogonal matrix. -/
theorem pauliRotation_mem_orthogonalGroup : pauliRotation U ∈ orthogonalGroup (Fin 3) ℝ :=
  mem_orthogonalGroup_iff_dotProduct_mulVec.mpr (dotProduct_pauliRotation_mulVec U)

/-- `pauliRotation U` has determinant one, since it is orthogonal and preserves the cross
product. -/
theorem det_pauliRotation : (pauliRotation U).det = 1 :=
  Matrix.det_eq_one_of_mulVec_cross
    (UnitaryGroup.det_isUnit ⟨_, pauliRotation_mem_orthogonalGroup U⟩)
    (pauliRotation_mulVec_cross U)

/-- `pauliRotation U` is a rotation. -/
theorem pauliRotation_mem_specialOrthogonalGroup :
    pauliRotation U ∈ specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨pauliRotation_mem_orthogonalGroup U, det_pauliRotation U⟩

/-- The group homomorphism `U(2) →* SO(3)` through which a unitary `2 × 2` matrix acts on `ℝ³` by
conjugation of traceless Hermitian matrices. -/
noncomputable def pauliRotationHom :
    Matrix.unitaryGroup (Fin 2) ℂ →* specialOrthogonalGroup (Fin 3) ℝ where
  toFun U := ⟨pauliRotation U, pauliRotation_mem_specialOrthogonalGroup U⟩
  map_one' := Subtype.ext pauliRotation_one
  map_mul' U V := Subtype.ext (pauliRotation_mul U V)

/-- The matrix of `pauliRotationHom U` is `pauliRotation U`. -/
@[simp]
theorem coe_pauliRotationHom :
    (pauliRotationHom U : Matrix (Fin 3) (Fin 3) ℝ) = pauliRotation U :=
  (rfl)

/-! ### The image of the north pole -/

/-- For a unitary matrix `A`, conjugating `σ₃` by `A` gives `2 u u* - 1`, where `u` is the first
column of `A`. -/
private theorem mul_pauli_single_two_mul_star {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A * star A = 1) :
    (A * pauli (Pi.single 2 1) * star A) 1 0 = 2 * (A 1 0 * conj (A 0 0)) ∧
      (A * pauli (Pi.single 2 1) * star A) 0 0 = 2 * (A 0 0 * conj (A 0 0)) - 1 := by
  have h00 := Matrix.ext_iff.mpr hA 0 0
  have h10 := Matrix.ext_iff.mpr hA 1 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h00 h10
  simp only [Matrix.mul_apply, Fin.sum_univ_two, pauli_apply]
  simp only [star_apply, RCLike.star_def, one_apply_eq, one_apply_ne one_ne_zero] at h00 h10
  constructor
  · simp
    linear_combination -h10
  · simp
    linear_combination -h00

/-- The rotation `pauliRotation U` moves the north pole `(0, 0, 1)` to the point of the unit
sphere attached by the Pauli map to the first column `u` of `U`, namely
`(2 Re (u₁ conj u₀), 2 Im (u₁ conj u₀), 2 |u₀|² - 1)`. -/
theorem pauliRotation_mulVec_single_two :
    pauliRotation U *ᵥ Pi.single 2 1 =
      ![2 * ((U : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * conj ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0)).re,
        2 * ((U : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * conj ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0)).im,
        2 * normSq ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0) - 1] := by
  obtain ⟨h10, h00⟩ := mul_pauli_single_two_mul_star (mem_unitaryGroup_iff.mp U.property)
  rw [pauliRotation_mulVec, pauliCoord_apply, h10, h00, mul_conj]
  ext i
  fin_cases i <;> simp

/-! ### The kernel -/

/-- **The fixed vectors of `pauliRotation U`**: the rotation fixes `x ∈ ℝ³` exactly when `U`
commutes with the traceless Hermitian matrix `pauli x`. -/
theorem pauliRotation_mulVec_eq_self_iff {x : Fin 3 → ℝ} :
    pauliRotation U *ᵥ x = x ↔ Commute (U : Matrix (Fin 2) (Fin 2) ℂ) (pauli x) := by
  have hU := mem_unitaryGroup_iff'.mp U.property
  have hU' := mem_unitaryGroup_iff.mp U.property
  -- Through the Pauli map, `pauliRotation U` is the conjugation `P ↦ U P U*`.
  rw [← pauli_injective.eq_iff, pauli_pauliRotation_mulVec]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h.eq, mul_assoc, hU', mul_one]⟩
  calc (U : Matrix (Fin 2) (Fin 2) ℂ) * pauli x
      = U * pauli x * (star (U : Matrix (Fin 2) (Fin 2) ℂ) * U) := by rw [hU, mul_one]
    _ = pauli x * U := by rw [← mul_assoc, h]

/-- A `2 × 2` matrix commuting with `σ₃` and `σ₁` is scalar. -/
private theorem eq_smul_one_of_commute_pauli {A : Matrix (Fin 2) (Fin 2) ℂ}
    (h3 : A * pauli (Pi.single 2 1) = pauli (Pi.single 2 1) * A)
    (h1 : A * pauli (Pi.single 0 1) = pauli (Pi.single 0 1) * A) : A = A 0 0 • 1 := by
  have hd := isDiag_of_commute_pauli_single_two h3
  have h11 : A 0 0 = A 1 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, pauli_apply] using Matrix.ext_iff.mpr h1 0 1
  have h01' : A 0 1 = 0 := hd (by decide)
  have h10' : A 1 0 = 0 := hd (by decide)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h01', h10', h11]

/-- `pauliRotation U` is the identity exactly when `U` is a scalar matrix: the kernel of
`U(2) → SO(3)` is the center of `U(2)`. -/
theorem pauliRotation_eq_one_iff :
    pauliRotation U = 1 ↔ ∃ c : ℂ, (U : Matrix (Fin 2) (Fin 2) ℂ) = c • 1 := by
  constructor
  · intro h
    -- `U` commutes with every `pauli x`.
    have hcomm : ∀ x, (U : Matrix (Fin 2) (Fin 2) ℂ) * pauli x =
        pauli x * (U : Matrix (Fin 2) (Fin 2) ℂ) := fun x =>
      ((pauliRotation_mulVec_eq_self_iff U).mp (by rw [h, one_mulVec])).eq
    exact ⟨_, eq_smul_one_of_commute_pauli (hcomm _) (hcomm _)⟩
  · rintro ⟨c, hc⟩
    refine (pauliRotation_eq_iff U).mpr fun x => ?_
    have hcc : conj c * c = 1 := by
      have := Matrix.ext_iff.mpr (mem_unitaryGroup_iff.mp U.property) 0 0
      rw [hc] at this
      simpa [mul_comm] using this
    simp [hc, smul_smul, hcc]

/-! ### The double cover `SU(2) → SO(3)` -/

namespace SU2

/-- The **double cover** `SU(2) →* SO(3)`: an element of `SU(2)` acts on `ℝ³` by conjugation of
traceless Hermitian matrices through the Pauli map. It is surjective
(`TauCeti.SU2.toSO3_surjective`) with kernel `{1, -1}` (`TauCeti.SU2.toSO3_eq_one_iff`). -/
noncomputable def toSO3 : SU2 →* specialOrthogonalGroup (Fin 3) ℝ :=
  pauliRotationHom.comp (Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup)

/-- The matrix of `toSO3 g` is `pauliRotation g`. -/
@[simp]
theorem coe_toSO3 (g : SU2) :
    (toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) =
      pauliRotation (Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup g) :=
  (rfl)

/-- The kernel of `SU(2) → SO(3)` is `{1, -1}`. -/
theorem toSO3_eq_one_iff (g : SU2) :
    toSO3 g = 1 ↔ (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 ∨ (g : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  rw [← Subtype.coe_inj, coe_toSO3, OneMemClass.coe_one, pauliRotation_eq_one_iff]
  simp only [Submonoid.coe_inclusion]
  constructor
  · rintro ⟨c, hc⟩
    have hdet := (mem_specialUnitaryGroup_iff.mp g.property).2
    rw [hc, det_smul, Fintype.card_fin, det_one, mul_one] at hdet
    rcases sq_eq_one_iff.mp hdet with rfl | rfl
    · exact Or.inl (by rw [hc, one_smul])
    · exact Or.inr (by rw [hc, neg_one_smul])
  · rintro (h | h)
    · exact ⟨1, by rw [h, one_smul]⟩
    · exact ⟨-1, by rw [h, neg_one_smul]⟩

/-- `i σ(x)` lies in `SU(2)` for a unit vector `x`. -/
private theorem smul_pauli_mem_specialUnitaryGroup {x : Fin 3 → ℝ} (hx : x ⬝ᵥ x = 1) :
    I • pauli x ∈ specialUnitaryGroup (Fin 2) ℂ := by
  refine mem_specialUnitaryGroup_iff.mpr ⟨mem_unitaryGroup_iff.mpr ?_, ?_⟩
  · rw [star_smul, star_eq_conjTranspose, (isHermitian_pauli x).eq, smul_mul_smul_comm,
      pauli_mul_self, hx]
    simp
  · simp [det_pauli, hx]

/-- The kernel of `SU(2) → SO(3)` is the center of `SU(2)`. -/
theorem ker_toSO3 : toSO3.ker = Subgroup.center SU2 := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_center_iff]
  constructor
  · intro hg h
    rcases (toSO3_eq_one_iff g).mp hg with hg | hg <;> exact Subtype.ext (by simp [hg])
  · intro hg
    rw [← Subtype.coe_inj, coe_toSO3, OneMemClass.coe_one, pauliRotation_eq_one_iff,
      Submonoid.coe_inclusion]
    -- `g` commutes with `i σ₃` and `i σ₁`, hence with `σ₃` and `σ₁`.
    have hcomm (k : Fin 3) : (g : Matrix (Fin 2) (Fin 2) ℂ) * pauli (Pi.single k 1) =
        pauli (Pi.single k 1) * g := by
      have h := congrArg Subtype.val
        (hg ⟨_, smul_pauli_mem_specialUnitaryGroup (x := Pi.single k 1) (by simp)⟩)
      rw [Submonoid.coe_mul, Submonoid.coe_mul, smul_mul_assoc, mul_smul_comm] at h
      exact (smul_right_injective _ I_ne_zero h).symm
    exact ⟨_, eq_smul_one_of_commute_pauli (hcomm 2) (hcomm 0)⟩

/-- Two elements of `SU(2)` have the same rotation exactly when they differ by a central factor,
that is, by `±1`. -/
theorem toSO3_eq_toSO3_iff {a b : SU2} : toSO3 a = toSO3 b ↔ b * a⁻¹ ∈ Subgroup.center SU2 := by
  rw [← ker_toSO3, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one, eq_comm]

/-- The commutator of two elements of `SU(2)` is central, that is `±1`, exactly when their
rotations commute. -/
theorem commutatorElement_mem_center_iff {a b : SU2} :
    ⁅a, b⁆ ∈ Subgroup.center SU2 ↔ Commute (toSO3 a) (toSO3 b) := by
  rw [← ker_toSO3, MonoidHom.commutatorElement_mem_ker_iff]

/-- **The center of `SU(2)` is `{1, -1}`.** -/
theorem mem_center_iff {g : SU2} :
    g ∈ Subgroup.center SU2 ↔
      (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 ∨ (g : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  rw [← ker_toSO3, MonoidHom.mem_ker, toSO3_eq_one_iff]

/-- The center of `SU(2)` as a set is `{1, -1}`, where `-1 = torusHom (-1)` is the
diagonal matrix `diag (-1, -1)` (`TauCeti.SU2.coe_torusHom_neg_one`). -/
theorem coe_center : (Subgroup.center SU2 : Set SU2) = {1, torusHom (-1)} := by
  ext z
  rw [SetLike.mem_coe, mem_center_iff, ← coe_torusHom_neg_one, Subtype.val_inj]
  simp

/-- **The center `{1, -1}` of `SU(2)` has two elements**, so the double cover `SU(2) → SO(3)`
is two-to-one (`TauCeti.SU2.ker_toSO3`). -/
theorem natCard_center : Nat.card (Subgroup.center SU2) = 2 := by
  rw [← SetLike.coe_sort_coe, coe_center, Nat.card_coe_set_eq, Set.ncard_pair negOne_ne_one.symm]

/-- **The kernel of the double cover is `ℤ/2`**: it is the image of an injective homomorphism
`Multiplicative (ZMod 2) →* SU(2)`. -/
theorem exists_injective_range_eq_ker_toSO3 :
    ∃ χ : Multiplicative (ZMod 2) →* SU2, Function.Injective χ ∧ χ.range = toSO3.ker := by
  have hcard : Nat.card (Multiplicative (ZMod 2)) = 2 := by simp
  let e := mulEquivOfPrimeCardEq hcard natCard_center
  refine ⟨(Subgroup.center SU2).subtype.comp e.toMonoidHom,
    Subtype.val_injective.comp e.injective, ?_⟩
  rw [ker_toSO3, MonoidHom.range_comp, MonoidHom.range_eq_top.2 e.surjective,
    ← MonoidHom.range_eq_map, Subgroup.range_subtype]

/-- An element of `SU(2)` squares to `1` exactly when it is central, that is, `1` or `-1`
(`TauCeti.SU2.mem_center_iff`). -/
theorem sq_eq_one_iff_mem_center {g : SU2} : g ^ 2 = 1 ↔ g ∈ Subgroup.center SU2 := by
  refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
  · have hstar : star (g : Matrix (Fin 2) (Fin 2) ℂ) = g := by
      rw [← specialUnitaryGroup.coe_star, star_eq_inv, inv_eq_of_mul_eq_one_right (by rwa [← sq])]
    -- So `g = (tr g / 2) • 1` is a scalar matrix, and commutes with everything.
    have hscalar : (g : Matrix (Fin 2) (Fin 2) ℂ) =
        ((2 : ℂ)⁻¹ * trace (g : Matrix (Fin 2) (Fin 2) ℂ)) • 1 := by
      rw [mul_smul, ← coe_add_star, hstar]
      module
    refine Subgroup.mem_center_iff.mpr fun h ↦ Subtype.ext ?_
    rw [Submonoid.coe_mul, Submonoid.coe_mul, hscalar, mul_smul_one, smul_one_mul]
  · rcases mem_center_iff.mp hg with h | h <;> exact Subtype.ext (by simp [sq, h])

/-- Conjugation by the torus element `diag (z, z⁻¹)` acts on `ℝ³` by the rotation about the axis
`(0, 0, 1)` by the angle `-2 arg z`. -/
private theorem pauliCoord_torusMatrix_mul_pauli_mul_star (z : Circle) (x : Fin 3 → ℝ) :
    pauliCoord (torusMatrix z * pauli x * star (torusMatrix z)) =
      !![((z : ℂ) ^ 2).re, ((z : ℂ) ^ 2).im, 0; -((z : ℂ) ^ 2).im, ((z : ℂ) ^ 2).re, 0;
        0, 0, 1] *ᵥ x := by
  have hre : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    simpa [normSq_apply, sq] using Circle.normSq_coe z
  simp only [pauliCoord_apply, Matrix.mul_apply, Fin.sum_univ_two, star_apply, pauli_apply]
  ext i
  fin_cases i
  · simp [mulVec, dotProduct, Fin.sum_univ_three, sq]
    ring
  · simp [mulVec, dotProduct, Fin.sum_univ_three, sq]
    ring
  · simp [mulVec, dotProduct, Fin.sum_univ_three, sq]
    linear_combination x 2 * hre

/-- The rotation attached to the torus element `diag (z, z⁻¹)`: the rotation about the axis
`(0, 0, 1)` by the angle `-2 arg z`. -/
theorem coe_toSO3_torusHom (z : Circle) :
    (toSO3 (torusHom z) : Matrix (Fin 3) (Fin 3) ℝ) =
      !![((z : ℂ) ^ 2).re, ((z : ℂ) ^ 2).im, 0; -((z : ℂ) ^ 2).im, ((z : ℂ) ^ 2).re, 0;
        0, 0, 1] := by
  refine ext_iff_mulVec.mpr fun x => ?_
  rw [coe_toSO3, pauliRotation_mulVec, Submonoid.coe_inclusion, coe_torusHom,
    pauliCoord_torusMatrix_mul_pauli_mul_star]

/-- **The fixed vectors of a rotation `toSO3 g`**: the rotation fixes `x ∈ ℝ³` exactly when `g`
commutes with the traceless Hermitian matrix `pauli x`. -/
theorem toSO3_mulVec_eq_self_iff {g : SU2} {x : Fin 3 → ℝ} :
    (toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x = x ↔
      Commute (g : Matrix (Fin 2) (Fin 2) ℂ) (pauli x) := by
  rw [coe_toSO3, pauliRotation_mulVec_eq_self_iff, Submonoid.coe_inclusion]

/-- **The stabilizer of the north pole `e₃` is the maximal torus**: the rotation induced by
`g ∈ SU(2)` fixes the vector `e₃` exactly when `g` is diagonal. -/
theorem toSO3_mulVec_single_two_eq_self_iff {g : SU2} :
    (toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single 2 1 = Pi.single 2 1 ↔ g ∈ torus := by
  constructor
  · -- The rotation fixes `e₃`, so `g` commutes with `σ₃ = diag(1, -1)`.
    intro hg
    exact mem_torus_iff.mpr (isDiag_of_commute_pauli_single_two (toSO3_mulVec_eq_self_iff.mp hg).eq)
  · intro hg
    obtain ⟨z, rfl⟩ := mem_torus_iff_exists_torusHom.mp hg
    rw [coe_toSO3_torusHom]
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three]

/-- The torus element `diag (e^{iθ}, e^{-iθ})` maps to the identity rotation exactly when `θ` is an
integer multiple of `π`: the rotation angle `-2θ` is a multiple of `2π`. -/
theorem toSO3_torusExp_eq_one_iff {θ : ℝ} : toSO3 (torusExp θ) = 1 ↔ ∃ n : ℤ, θ = n * Real.pi := by
  have hz : ((Circle.exp θ : ℂ) ^ 2) = Circle.exp (2 * θ) := by
    rw [two_mul, Circle.exp_add, Circle.coe_mul, sq]
  rw [← Subtype.coe_inj, torusExp_def, coe_toSO3_torusHom, OneMemClass.coe_one, one_fin_three, hz]
  -- The rotation is the identity exactly when its angle `e^{2iθ}` is `1`.
  have h : !![(Circle.exp (2 * θ) : ℂ).re, (Circle.exp (2 * θ) : ℂ).im, 0;
      -(Circle.exp (2 * θ) : ℂ).im, (Circle.exp (2 * θ) : ℂ).re, 0; 0, 0, 1] =
        !![(1 : ℝ), 0, 0; 0, 1, 0; 0, 0, 1] ↔ Circle.exp (2 * θ) = 1 := by
    refine ⟨fun h ↦ Circle.ext (Complex.ext ?_ ?_), fun h ↦ by simp [h]⟩
    · simpa using congrFun (congrFun h 0) 0
    · simpa using congrFun (congrFun h 0) 1
  rw [h, Circle.exp_eq_one]
  exact exists_congr fun n ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- The torus element `diag (i, -i) = torusExp (π / 2)` is not central, since its image in
`SO(3)`, the rotation by `π`, is not the identity. -/
theorem torusExp_pi_div_two_notMem_center : torusExp (Real.pi / 2) ∉ Subgroup.center SU2 := by
  intro hmem
  obtain ⟨n, hn⟩ := toSO3_torusExp_eq_one_iff.mp (MonoidHom.mem_ker.mp (ker_toSO3 ▸ hmem))
  -- `π / 2 = n π` forces `2 n = 1`, impossible in `ℤ`.
  have h2 : ((2 * n : ℤ) : ℝ) = 1 := by
    push_cast
    nlinarith [Real.pi_pos]
  have : 2 * n = 1 := by exact_mod_cast h2
  omega

/-- `SU(2)` is not commutative: its centre is not the whole group, since the torus element
`diag (i, -i)` is not central. -/
theorem center_ne_top : Subgroup.center SU2 ≠ ⊤ := fun h ↦
  torusExp_pi_div_two_notMem_center (h ▸ Subgroup.mem_top _)

/-- The fixed rotation of coordinates `x ↦ (x₁, -x₂, -x₀)` carrying the Pauli coordinates to the
coordinates of `TauCeti.realCliffordThreeZeroPureQuaternionEquiv`. -/
private def pauliQuaternionFrame : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0; 0, 0, -1; -1, 0, 0]

private theorem pauliQuaternionFrame_mem_specialOrthogonalGroup :
    pauliQuaternionFrame ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  refine ⟨(mem_orthogonalGroup_iff' _ _).mpr ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauliQuaternionFrame, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [pauliQuaternionFrame, det_fin_three]

/-- Up to the factor `-i` and the rotation of coordinates `pauliQuaternionFrame`, the Pauli map is
the matrix of the pure quaternion attached to a vector by
`TauCeti.realCliffordThreeZeroPureQuaternionEquiv`. -/
private theorem pauli_eq_smul_toComplexMatrix (x : Fin 3 → ℝ) :
    pauli x = (-I) • Quaternion.toComplexMatrix
      (realCliffordThreeZeroPureQuaternionEquiv (pauliQuaternionFrame *ᵥ x) : ℍ[ℝ]) := by
  rw [coe_realCliffordThreeZeroPureQuaternionEquiv_apply, Quaternion.toComplexMatrix_apply,
    pauli_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [pauliQuaternionFrame, mulVec, dotProduct, Fin.sum_univ_three]

/-- The double cover `SU(2) → SO(3)` is surjective. Through `pauli_eq_smul_toComplexMatrix` it is
the vector action of `Spin(3) ≅ SU(2)` (`TauCeti.realSpinThreeEquivSpecialUnitary_action`), which
is onto `SO(3)` (`CliffordAlgebra.spinToSpecialOrthogonal_surjective_of_posDef`). -/
theorem toSO3_surjective : Function.Surjective toSO3 := by
  intro S
  let F : specialOrthogonalGroup (Fin 3) ℝ :=
    ⟨pauliQuaternionFrame, pauliQuaternionFrame_mem_specialOrthogonalGroup⟩
  -- The rotation `F S F⁻¹` of the pure-quaternion coordinates is the action of a Spin element.
  let T := QuadraticMap.matrixSpecialOrthogonalEquivWeightedSumSquaresOne (Fin 3) (F * S * F⁻¹)
  have hT : (T : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) ∈
      QuadraticMap.specialOrthogonalGroup (realCliffordForm 3 0) := by
    rw [realCliffordForm_zero_eq_weightedSumSquares_one]
    exact T.property
  obtain ⟨s, hs⟩ := CliffordAlgebra.spinToSpecialOrthogonal_surjective_of_posDef _
    (posDef_realCliffordForm_zero 3) ⟨_, hT⟩
  have hsx (x : Fin 3 → ℝ) :
      s • (pauliQuaternionFrame *ᵥ x) = pauliQuaternionFrame *ᵥ (S *ᵥ x) := by
    rw [CliffordAlgebra.spinGroup_smul_apply,
      ← CliffordAlgebra.coe_spinToSpecialOrthogonal_apply, hs]
    -- By definition `⟨_, hT⟩` coerces to `T`, and the matrix of the `let`-bound `F` is
    -- `pauliQuaternionFrame`.
    change (T : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) ((F : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) = _
    rw [QuadraticMap.matrixSpecialOrthogonalEquivWeightedSumSquaresOne_apply, toLin'_apply',
      mulVecLin_apply,
      mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel_right, Submonoid.coe_mul, ← mulVec_mulVec]
  refine ⟨realSpinThreeEquivSpecialUnitary s,
    Subtype.ext ((pauliRotation_eq_iff _).mpr fun x => ?_)⟩
  rw [Submonoid.coe_inclusion, pauli_eq_smul_toComplexMatrix, pauli_eq_smul_toComplexMatrix,
    ← hsx, realSpinThreeEquivSpecialUnitary_action, mul_smul_comm, smul_mul_assoc]

/-- The double cover `SU(2) → SO(3)` as a group extension of `SO(3)` by the center `{1, -1}` of
`SU(2)`: its kernel is the center (`TauCeti.SU2.ker_toSO3`), so the extension is central
(`TauCeti.SU2.range_toSO3Extension_inl`). -/
noncomputable def toSO3Extension :
    GroupExtension (Subgroup.center SU2) SU2 (specialOrthogonalGroup (Fin 3) ℝ) :=
  GroupExtension.ofMulEquivKer toSO3_surjective (MulEquiv.subgroupCongr ker_toSO3.symm)

/-- The inclusion of the extension `SU(2) → SO(3)` is the inclusion of the center of `SU(2)`. -/
@[simp]
theorem toSO3Extension_inl_apply (c : Subgroup.center SU2) : toSO3Extension.inl c = c := by
  simp [toSO3Extension]

/-- The projection of the extension `SU(2) → SO(3)` is the double cover `toSO3`. -/
@[simp]
theorem toSO3Extension_rightHom : toSO3Extension.rightHom = toSO3 := by
  simp [toSO3Extension]

/-- The extension `SU(2) → SO(3)` is central: its kernel is the center of `SU(2)`. -/
theorem range_toSO3Extension_inl : toSO3Extension.inl.range = Subgroup.center SU2 := by
  ext g
  refine ⟨?_, fun hg => ⟨⟨g, hg⟩, toSO3Extension_inl_apply _⟩⟩
  rintro ⟨c, rfl⟩
  rw [toSO3Extension_inl_apply]
  exact c.property

/-- **`SU(2)` moves every axis to the axis `e₃`**: for a nonzero vector `v` of `ℝ³` there is
`u ∈ SU(2)` whose rotation sends `v` to a positive multiple of `e₃`. -/
theorem exists_toSO3_mulVec_eq_smul_single_two {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    ∃ u : SU2, ∃ c : ℝ, 0 < c ∧
      (toSO3 u : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v = c • Pi.single 2 1 := by
  have hpos : 0 < v ⬝ᵥ v := by simpa using dotProduct_star_self_pos_iff.mpr hv
  set c := Real.sqrt (v ⬝ᵥ v)
  -- A rotation of `ℝ³` carries `v` to the vector `c e₃` of the same length; lift it to `SU(2)`.
  obtain ⟨B, hB, hBv⟩ := Matrix.exists_mem_specialOrthogonalGroup_mulVec_eq
    (by simp : 2 ≤ Fintype.card (Fin 3)) (x := v) (y := c • Pi.single 2 1)
    (by simp [c, Real.mul_self_sqrt hpos.le])
  obtain ⟨u, hu⟩ := toSO3_surjective ⟨B, hB⟩
  exact ⟨u, c, Real.sqrt_pos.mpr hpos, by rw [hu]; exact hBv⟩

/-- The double cover `SU(2) → SO(3)` is continuous. -/
theorem continuous_toSO3 : Continuous toSO3 := by
  refine continuous_induced_rng.mpr (continuous_pi fun i => continuous_pi fun j => ?_)
  have h (g : SU2) : (toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) i j = pauliCoord
      ((g : Matrix (Fin 2) (Fin 2) ℂ) * pauli (Pi.single j 1) *
        star (g : Matrix (Fin 2) (Fin 2) ℂ)) i := by
    rw [coe_toSO3]
    exact congrFun ((mulVec_single_one _ j).symm.trans (pauliRotation_mulVec _ _)) i
  have hc : Continuous fun g : SU2 => (g : Matrix (Fin 2) (Fin 2) ℂ) * pauli (Pi.single j 1) *
      star (g : Matrix (Fin 2) (Fin 2) ℂ) :=
    (continuous_subtypeVal.mul continuous_const).mul continuous_subtypeVal.star
  simp only [Function.comp_def, h]
  exact (continuous_apply i).comp ((LinearMap.continuous_of_finiteDimensional pauliCoord).comp hc)

/-- The double cover induces an isomorphism of topological groups `SU(2) ⧸ {±1} ≃ₜ* SO(3)`:
`SU(2)` is compact and `SO(3)` is Hausdorff. The kernel `toSO3.ker` is `{1, -1}`
(`TauCeti.SU2.toSO3_eq_one_iff`), the center of `SU(2)` (`TauCeti.SU2.ker_toSO3`). -/
noncomputable def quotientKerToSO3 : SU2 ⧸ toSO3.ker ≃ₜ* specialOrthogonalGroup (Fin 3) ℝ :=
  ContinuousMonoidHom.quotientKerEquivOfSurjective ⟨toSO3, continuous_toSO3⟩ toSO3_surjective

/-- The isomorphism `SU(2) ⧸ {±1} ≃ₜ* SO(3)` sends the class of `g` to `toSO3 g`. -/
@[simp]
theorem quotientKerToSO3_mk (g : SU2) : quotientKerToSO3 (g : SU2 ⧸ toSO3.ker) = toSO3 g :=
  ContinuousMonoidHom.quotientKerEquivOfSurjective_apply_mk ⟨toSO3, continuous_toSO3⟩
    toSO3_surjective g

/-- The Pauli-map homomorphism from `SU(2)` onto `SO(3)` is a covering map. -/
theorem isCoveringMap_toSO3 : IsCoveringMap toSO3 := by
  have hfinite : (toSO3.ker : Set SU2).Finite := by
    have h := (Set.toFinite ({1, -1} : Set (Matrix (Fin 2) (Fin 2) ℂ))).preimage
      (f := fun g : SU2 ↦ (g : Matrix (Fin 2) (Fin 2) ℂ)) Subtype.val_injective.injOn
    refine h.subset fun g hg ↦ ?_
    simpa only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff] using
      (toSO3_eq_one_iff g).mp (MonoidHom.mem_ker.mp hg)
  have hquot : Topology.IsQuotientMap toSO3 :=
    Topology.IsQuotientMap.of_surjective_continuous toSO3_surjective continuous_toSO3
  exact (hquot.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom hfinite.isDiscrete).isCoveringMap

end SU2

end TauCeti
