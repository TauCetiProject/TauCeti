/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.LinearAlgebra.Projectivization.HermitianProjector
public import TauCeti.Topology.ComplexProjectiveSpace.Grassmannian
public import TauCeti.Topology.ComplexProjectiveSpace.Homogeneous
public import TauCeti.Topology.Grassmannian.StarProjection.Action
import TauCeti.Analysis.InnerProductSpace.Euclidean.Space

/-!
# The orthogonal projector of a line in complex projective space

A point `L` of complex projective space `CPⁿ` (`TauCeti.ComplexProjectiveSpace n`) is a complex
line in `ℂⁿ⁺¹`; this file identifies it with the orthogonal projector `Π_L` onto that line, a
Hermitian matrix, by transporting `Projectivization.hermitianProjector` along
`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization`.

Read as an operator of `ℂⁿ⁺¹ = EuclideanSpace ℂ (Fin (n + 1))`, the projector `Π_L` is a point of
the Grassmannian `G(ℂⁿ⁺¹, 1)` in projection form (`Euclidean.grassmannian`). The homeomorphism
`TauCeti.ComplexProjectiveSpace.homeomorphGrassmannian : CPⁿ ≃ₜ G(ℂⁿ⁺¹, 1)` is the composite of
`TauCeti.ComplexProjectiveSpace.homeomorphFiniteGrassmannian` with
`Euclidean.grassmannian.finiteGrassmannianHomeomorph`, and it sends `L` to `Π_L`
(`TauCeti.ComplexProjectiveSpace.coe_homeomorphGrassmannian`).

## Main definitions

* `TauCeti.ComplexProjectiveSpace.hermitianProjector`: the orthogonal projector `Π_L` of a line.
* `TauCeti.ComplexProjectiveSpace.homeomorphGrassmannian`: `CPⁿ` as the Grassmannian of lines in
  projection form.

## Main results

* `TauCeti.ComplexProjectiveSpace.hermitianProjector_injective`: distinct lines have distinct
  projectors.
* `TauCeti.ComplexProjectiveSpace.coe_hermitianProjector_mk`: for a unit vector `y`,
  `Π_[y] = y y*`.
* `TauCeti.ComplexProjectiveSpace.coe_hermitianProjector_smul`: the projector is unitarily
  equivariant, `Π_(A L) = A Π_L A*`.
* `TauCeti.ComplexProjectiveSpace.coe_homeomorphGrassmannian`: the point of `G(ℂⁿ⁺¹, 1)` of a line
  `L` is the operator of `Π_L`.
* `TauCeti.ComplexProjectiveSpace.range_homeomorphGrassmannian_mk`: the range of `Π_[x]` is the
  line `ℂ ∙ x`.
* `toEuclidean_homeomorphFiniteGrassmannian_homeomorphProjectivization_symm_mk`: the point of
  `CPⁿ` with homogeneous coordinates `v` is the line `ℂ ∙ v` of Euclidean space.
* `TauCeti.ComplexProjectiveSpace.homeomorphGrassmannian_smul`: the identification with
  `G(ℂⁿ⁺¹, 1)` is unitarily equivariant.
-/

public section

noncomputable section

open Function Matrix Metric WithLp

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ}

variable (n) in
/-- The **orthogonal projector** `Π_L` onto a line `L` of `ℂⁿ⁺¹`, as a Hermitian matrix: the
Hermitian projector `y y* / (y* y)` of any vector `y` spanning `L`
(`Projectivization.hermitianProjector`). -/
def hermitianProjector (x : ComplexProjectiveSpace n) :
    selfAdjoint.submodule ℝ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :=
  ⟨(homeomorphProjectivization n x).hermitianProjector,
    (mem_hermitianProjectorLocus.mp
      (Projectivization.hermitianProjector_mem_hermitianProjectorLocus _)).1.isSelfAdjoint⟩

theorem coe_hermitianProjector (x : ComplexProjectiveSpace n) :
    (hermitianProjector n x : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) =
      (homeomorphProjectivization n x).hermitianProjector :=
  (rfl)

/-- Distinct lines have distinct projectors. -/
theorem hermitianProjector_injective : Injective (hermitianProjector n) := fun _ _ h ↦
  (homeomorphProjectivization n).injective
    (Projectivization.hermitianProjector_injective (congrArg Subtype.val h))

/-- Two lines are equal exactly when their projectors are. -/
@[simp]
theorem hermitianProjector_inj {x y : ComplexProjectiveSpace n} :
    hermitianProjector n x = hermitianProjector n y ↔ x = y :=
  hermitianProjector_injective.eq_iff

/-- The projector onto the line spanned by a unit vector `y` is the Hermitian projector of `y`,
the matrix `y y*`. -/
@[simp]
theorem coe_hermitianProjector_mk (y : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    (hermitianProjector n (mk n y) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) =
      rankOneHermitianProjector (ofLp (y : EuclideanSpace ℂ (Fin (n + 1)))) := by
  rw [coe_hermitianProjector, homeomorphProjectivization_mk, Projectivization.hermitianProjector_mk]

/-- **The projector is unitarily equivariant**: moving a line by a unitary matrix `A` conjugates
its projector by `A`, `Π_(A L) = A Π_L A*`. -/
theorem coe_hermitianProjector_smul (A : unitaryGroup (Fin (n + 1)) ℂ)
    (x : ComplexProjectiveSpace n) :
    (hermitianProjector n (A • x) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) =
      A * hermitianProjector n x * star (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
  induction x using ComplexProjectiveSpace.inductionOn with
  | h y =>
    rw [smul_mk, coe_hermitianProjector_mk, coe_hermitianProjector_mk,
      LinearIsometryEquiv.coe_smul_unitSphere, UnitaryGroup.toLinearIsometryEquiv_apply, ofLp_toLp,
      rankOneHermitianProjector_unitary_mulVec A.property]

/-! ### Lines as points of the Grassmannian -/

variable (n) in
/-- **`CPⁿ` is the Grassmannian of lines in projection form**: the line `L` goes to the orthogonal
projection onto it, a point of `G(ℂⁿ⁺¹, 1)` (`Euclidean.grassmannian`). This is the composite of
the identification `TauCeti.ComplexProjectiveSpace.homeomorphFiniteGrassmannian` of `CPⁿ` with
the rank-one finite Grassmannian and of `Euclidean.grassmannian.finiteGrassmannianHomeomorph`. Its
value at `L` is the operator of the projector `Π_L`
(`TauCeti.ComplexProjectiveSpace.coe_homeomorphGrassmannian`). -/
def homeomorphGrassmannian :
    ComplexProjectiveSpace n ≃ₜ Euclidean.grassmannian ℂ (EuclideanSpace ℂ (Fin (n + 1))) 1 :=
  (homeomorphFiniteGrassmannian n).trans
    (Euclidean.grassmannian.finiteGrassmannianHomeomorph 1
      (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Fin (n + 1)))))

/-- The line of the class of a unit vector `x`, read in Euclidean space by
`TauCeti.finiteGrassmannian.toEuclidean`, is the line `ℂ ∙ x`. -/
theorem toEuclidean_homeomorphFiniteGrassmannian_mk
    (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    (homeomorphFiniteGrassmannian n (mk n x)).toEuclidean =
      ℂ ∙ (x : EuclideanSpace ℂ (Fin (n + 1))) := by
  ext v
  simp only [finiteGrassmannian.mem_toEuclidean, coe_homeomorphFiniteGrassmannian_mk,
    Submodule.mem_span_singleton]
  exact exists_congr fun a ↦ by rw [← ofLp_smul]; exact (ofLp_injective 2).eq_iff

/-- The line of the point `[v]` of `CPⁿ`, given in homogeneous coordinates through
`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization` and read in Euclidean space by
`TauCeti.finiteGrassmannian.toEuclidean`, is the line `ℂ ∙ v`. -/
@[simp]
theorem toEuclidean_homeomorphFiniteGrassmannian_homeomorphProjectivization_symm_mk
    (v : Fin (n + 1) → ℂ) (hv : v ≠ 0) :
    (homeomorphFiniteGrassmannian n
        ((homeomorphProjectivization n).symm (Projectivization.mk ℂ v hv))).toEuclidean =
      ℂ ∙ toLp 2 v := by
  ext w
  rw [finiteGrassmannian.mem_toEuclidean,
    coe_homeomorphFiniteGrassmannian_homeomorphProjectivization_symm,
    Projectivization.submodule_mk, Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  exact exists_congr fun a ↦ by
    rw [← toLp_smul, ← (ofLp_injective 2).eq_iff, ofLp_toLp]

/-- **The point of `G(ℂⁿ⁺¹, 1)` of a line is its projector**: `homeomorphGrassmannian n L` is the
operator of `ℂⁿ⁺¹` with matrix `Π_L`. -/
@[simp]
theorem coe_homeomorphGrassmannian (x : ComplexProjectiveSpace n) :
    (homeomorphGrassmannian n x :
        EuclideanSpace ℂ (Fin (n + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (n + 1))) =
      toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
        (hermitianProjector n x : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
  induction x using ComplexProjectiveSpace.inductionOn with
  | h y =>
    have hy : ‖(y : EuclideanSpace ℂ (Fin (n + 1)))‖ = 1 := norm_eq_of_mem_sphere y
    -- The projector of a unit vector `y` is the matrix of `v ↦ ⟪y, v⟫ y`.
    have hP : rankOneHermitianProjector (ofLp (y : EuclideanSpace ℂ (Fin (n + 1)))) =
        toEuclideanLin.symm (InnerProductSpace.rankOne ℂ (y : EuclideanSpace ℂ (Fin (n + 1)))
          (y : EuclideanSpace ℂ (Fin (n + 1)))) := by
      rw [InnerProductSpace.symm_toEuclideanLin_rankOne, rankOneHermitianProjector_def,
        EuclideanSpace.star_dotProduct_self_eq_norm_sq, hy]
      simp
    ext1 v
    simp [homeomorphGrassmannian, toEuclidean_homeomorphFiniteGrassmannian_mk, hP,
      Submodule.starProjection_singleton, hy, ← LinearIsometryEquiv.coe_symm_toLinearEquiv]

/-- The range of the projector `Π_L`, the point of `G(ℂⁿ⁺¹, 1)` of a line `L`, is the line `L`
itself, read in Euclidean space by `TauCeti.finiteGrassmannian.toEuclidean`. -/
theorem range_homeomorphGrassmannian (x : ComplexProjectiveSpace n) :
    (homeomorphGrassmannian n x :
        EuclideanSpace ℂ (Fin (n + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (n + 1))).range =
      (homeomorphFiniteGrassmannian n x).toEuclidean := by
  rw [homeomorphGrassmannian, Homeomorph.trans_apply,
    Euclidean.grassmannian.coe_finiteGrassmannianHomeomorph_apply,
    LinearIsometryEquiv.conjStarAlgEquiv_starProjection, Submodule.range_starProjection]
  simp

/-- The range of the projector `Π_L` of the class `L = [x]` of a unit vector `x` is the line
`ℂ ∙ x`. -/
theorem range_homeomorphGrassmannian_mk (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    (homeomorphGrassmannian n (mk n x) :
        EuclideanSpace ℂ (Fin (n + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (n + 1))).range =
      ℂ ∙ (x : EuclideanSpace ℂ (Fin (n + 1))) := by
  rw [range_homeomorphGrassmannian, toEuclidean_homeomorphFiniteGrassmannian_mk]

/-- Every line `U` of `ℂⁿ⁺¹` is the line of a point of `CPⁿ`, read in Euclidean space by
`TauCeti.finiteGrassmannian.toEuclidean`. -/
theorem exists_homeomorphFiniteGrassmannian_toEuclidean_eq
    {U : Submodule ℂ (EuclideanSpace ℂ (Fin (n + 1)))} (hU : Module.finrank ℂ U = 1) :
    ∃ x : ComplexProjectiveSpace n, (homeomorphFiniteGrassmannian n x).toEuclidean = U := by
  obtain ⟨V, hV⟩ := finiteGrassmannian.exists_toEuclidean_eq hU
  exact ⟨(homeomorphFiniteGrassmannian n).symm V, by simpa using hV⟩

/-- **The identification with the Grassmannian of lines is unitarily equivariant**: a unitary
matrix `A` acts on `G(ℂⁿ⁺¹, 1)` by conjugation with its unitary operator of `ℂⁿ⁺¹`. -/
@[simp]
theorem homeomorphGrassmannian_smul (A : unitaryGroup (Fin (n + 1)) ℂ)
    (x : ComplexProjectiveSpace n) :
    homeomorphGrassmannian n (A • x) =
      matrixUnitaryContinuousMulEquivEuclidean (Fin (n + 1)) ℂ A • homeomorphGrassmannian n x :=
  Subtype.ext <| by
    simp [Euclidean.grassmannian.coe_smul, coe_hermitianProjector_smul,
      coe_matrixUnitaryContinuousMulEquivEuclidean, map_star]

end TauCeti.ComplexProjectiveSpace
