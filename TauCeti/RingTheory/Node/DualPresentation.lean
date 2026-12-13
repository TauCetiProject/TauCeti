/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Node.IdealPresentation
public import Mathlib.LinearAlgebra.Dual.Defs

/-!
# The dual of the section ideal of a pointed node

Write `R = A[Y][X] ⧸ (q(X,Y) - q(s,t))` for `TauCeti.PointedNodeRing γ δ s t`,
where `q(X,Y) = X² + γXY + δY²`. With `u = [X]`, `v = [Y]`, set `c = u - s`, `d = v - t`,
`a = δv + δt + γu` and `b = u + s + γt`. The section ideal `J = (c,d)` has two distinguished
linear forms: the inclusion and `sectionDualGenerator`, the unique `ε` with `d ε(j) = b j`.
This describes multiplication by `b/d` without inverting `d`.

The matrix `Φ = !![a, b; -c, d]` presents the **dual** of `J`, whereas its adjugate `Ψ`
presents `J` itself. Indeed, sending `h : J →ₗ[R] R` to the column `(h(d), h(c))` embeds the
dual in the kernel of the ideal presentation. By `exact_adjugate_sectionIdealPresentation`
this kernel is the image of `Ψ`, whose columns correspond to the inclusion and **minus** `ε`.
Exactness of the node-section complex now identifies the relations with the image of `Φ`.

`sectionDualCokernelEquiv` gives the resulting comparison on the polynomial quotient,
over any commutative base, including in characteristic two and for degenerate quadratics.
The signs fix the augmentation for the periodic resolution of the dual.

## References

* F. F. Knudsen, *A closer look at the stacks of stable pointed curves*, arXiv:1106.1588v2
  (2012), §3, Key Example and Proposition 3.1.
-/

public section

noncomputable section

namespace TauCeti.PointedNodeRing

open Matrix

variable {A : Type*} [CommRing A] (γ δ s t : A)

local notation "R" => PointedNodeRing γ δ s t
local notation "J" => sectionIdeal γ δ s t
local notation "Φ" => sectionMatrix γ δ s t
local notation "a" => (algebraMap A R δ * coordY γ δ s t + algebraMap A R δ * algebraMap A R t +
  algebraMap A R γ * coordX γ δ s t)
local notation "b" => (coordX γ δ s t + algebraMap A R s + algebraMap A R γ * algebraMap A R t)
local notation "c" => (coordX γ δ s t - algebraMap A R s)
local notation "d" => (coordY γ δ s t - algebraMap A R t)
local notation "cJ" => (Subtype.mk c (coordX_sub_mem_sectionIdeal γ δ s t) : J)
local notation "dJ" => (Subtype.mk d (coordY_sub_mem_sectionIdeal γ δ s t) : J)

/-- The expanded determinant relation `cb + da = 0` of the pointed node. -/
theorem sectionCoord_relation : c * b + d * a = 0 := by
  have h := det_sectionMatrix γ δ s t
  simp [sectionMatrix_def, det_fin_two] at h
  linear_combination h

/-- Multiplying an element of the section ideal by `b` gives a multiple of `d`. -/
theorem coordY_sub_dvd_mul_sectionIdeal (j : J) : d ∣ b * (j : R) := by
  obtain ⟨z, rfl⟩ := sectionIdealPresentation_surjective γ δ s t j
  refine ⟨-(a * z 0 + b * z 1), ?_⟩
  rw [coe_sectionIdealPresentation]
  linear_combination z 0 * sectionCoord_relation γ δ s t

/-- Knudsen's second generator of `Hom_R(J,R)`, multiplication by `b/d` on `J`. -/
def sectionDualGenerator : Module.Dual R J :=
  LinearMap.codRestrictOfInjective (b • (J).subtype) (LinearMap.mulLeft R d)
    (isRegular_coordY_sub γ δ s t).left fun j ↦ by
      obtain ⟨z, hz⟩ := coordY_sub_dvd_mul_sectionIdeal γ δ s t j
      exact ⟨z, hz.symm⟩

/-- Denominator-free evaluation of the dual generator. -/
@[simp]
theorem coordY_sub_mul_sectionDualGenerator (j : J) :
    d * sectionDualGenerator γ δ s t j = b * (j : R) := by
  unfold sectionDualGenerator
  exact LinearMap.codRestrictOfInjective_comp_apply (b • (J).subtype) (LinearMap.mulLeft R d)
    (isRegular_coordY_sub γ δ s t).left _ j

/-- The denominator-free formula characterizes the dual generator uniquely. -/
theorem eq_sectionDualGenerator_iff (h : Module.Dual R J) :
    h = sectionDualGenerator γ δ s t ↔ ∀ j : J, d * h j = b * (j : R) := by
  refine ⟨fun e ↦ e.symm ▸ coordY_sub_mul_sectionDualGenerator γ δ s t, fun he ↦ ?_⟩
  exact LinearMap.ext fun j ↦ (isRegular_coordY_sub γ δ s t).left
    ((he j).trans (coordY_sub_mul_sectionDualGenerator γ δ s t j).symm)

/-- The dual generator takes `u - s` to `-a`. -/
@[simp]
theorem sectionDualGenerator_coordX_sub : sectionDualGenerator γ δ s t cJ = -a := by
  refine (isRegular_coordY_sub γ δ s t).left
    ((coordY_sub_mul_sectionDualGenerator γ δ s t cJ).trans ?_)
  linear_combination sectionCoord_relation γ δ s t

/-- The dual generator takes `v - t` to `b`. -/
@[simp]
theorem sectionDualGenerator_coordY_sub : sectionDualGenerator γ δ s t dJ = b :=
  (isRegular_coordY_sub γ δ s t).left
    ((coordY_sub_mul_sectionDualGenerator γ δ s t dJ).trans (mul_comm _ _))

/-- Clearing `d` expresses every value of a form on `J` in terms of its value on `d`. -/
theorem coordY_sub_mul_sectionDual_apply (h : Module.Dual R J) (j : J) :
    d * h j = (j : R) * h dJ := by
  have hj : d • j = (j : R) • dJ := Subtype.ext (mul_comm _ _)
  simpa only [map_smul, smul_eq_mul] using congrArg h hj

/-- A form on `J` is determined by its value on the regular element `d`. -/
theorem sectionDual_ext {h k : Module.Dual R J} (he : h dJ = k dJ) : h = k := by
  refine LinearMap.ext fun j ↦ (isRegular_coordY_sub γ δ s t).left ?_
  simp only [coordY_sub_mul_sectionDual_apply, he]

/-- The ordered presentation `P_D(z) = z₀ • incl - z₁ • ε` of the section dual. -/
def sectionDualPresentation : (Fin 2 → R) →ₗ[R] Module.Dual R J :=
  (LinearMap.proj 0).smulRight (J).subtype -
    (LinearMap.proj 1).smulRight (sectionDualGenerator γ δ s t)

theorem sectionDualPresentation_def (z : Fin 2 → R) :
    sectionDualPresentation γ δ s t z = z 0 • (J).subtype - z 1 • sectionDualGenerator γ δ s t :=
  (rfl)

@[simp]
theorem sectionDualPresentation_apply (z : Fin 2 → R) (j : J) :
    sectionDualPresentation γ δ s t z j = z 0 * (j : R) - z 1 * sectionDualGenerator γ δ s t j :=
  (rfl)

/-- Evaluating the ordered presentation at `d` and `c`, in that order, gives `Ψ z`. -/
theorem adjugate_sectionMatrix_mulVecLin (z : Fin 2 → R) :
    (Φ).adjugate.mulVecLin z =
      ![sectionDualPresentation γ δ s t z dJ, sectionDualPresentation γ δ s t z cJ] := by
  ext i
  fin_cases i <;>
    simp [sectionMatrix_def, BinaryQuadraticForm.adjugate_sectionMatrix, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two] <;> ring

/-- The dual presentation vanishes exactly when `dz₀ = bz₁`. -/
theorem sectionDualPresentation_eq_zero_iff (z : Fin 2 → R) :
    sectionDualPresentation γ δ s t z = 0 ↔ d * z 0 = b * z 1 := by
  have h : sectionDualPresentation γ δ s t z dJ = 0 ↔ d * z 0 = b * z 1 := by
    simp [sub_eq_zero, mul_comm]
  exact ⟨fun e ↦ h.mp (by simp [e]), fun e ↦ sectionDual_ext γ δ s t (h.mpr e)⟩

/-- The inclusion and `-ε` generate the dual over `R`. -/
theorem sectionDualPresentation_surjective :
    Function.Surjective (sectionDualPresentation γ δ s t) := by
  intro h
  have hker : sectionIdealPresentation γ δ s t ![h dJ, h cJ] = 0 := by
    rw [← Submodule.coe_eq_zero, coe_sectionIdealPresentation, sub_eq_zero]
    exact (coordY_sub_mul_sectionDual_apply γ δ s t h cJ).symm
  obtain ⟨z, hz⟩ := (exact_adjugate_sectionIdealPresentation γ δ s t _).mp hker
  rw [adjugate_sectionMatrix_mulVecLin] at hz
  exact ⟨z, sectionDual_ext γ δ s t (congrFun hz 0)⟩

/-- The relations of the dual presentation are precisely the columns of `Φ` and their
linear combinations. -/
theorem exact_sectionMatrix_sectionDualPresentation :
    Function.Exact (Φ).mulVecLin (sectionDualPresentation γ δ s t) := by
  intro z
  rw [← exact_sectionMatrix_adjugate γ δ s t z, adjugate_sectionMatrix_mulVecLin]
  constructor
  · intro h
    simp [h]
  · intro h
    exact sectionDual_ext γ δ s t (congrFun h 0)

/-- **The dual cokernel comparison** `R² ⧸ im Φ ≃ₗ[R] Hom_R(J,R)` of the pointed node. -/
def sectionDualCokernelEquiv :
    ((Fin 2 → R) ⧸ LinearMap.range (Φ).mulVecLin) ≃ₗ[R] Module.Dual R J :=
  (exact_sectionMatrix_sectionDualPresentation γ δ s t).linearEquivOfSurjective
    (sectionDualPresentation_surjective γ δ s t)

@[simp]
theorem sectionDualCokernelEquiv_symm_apply (z : Fin 2 → R) :
    (sectionDualCokernelEquiv γ δ s t).symm (sectionDualPresentation γ δ s t z) =
      Submodule.Quotient.mk z :=
  (exact_sectionMatrix_sectionDualPresentation γ δ s t).linearEquivOfSurjective_symm_apply
    (sectionDualPresentation_surjective γ δ s t) z

@[simp]
theorem sectionDualCokernelEquiv_mk (z : Fin 2 → R) :
    sectionDualCokernelEquiv γ δ s t (Submodule.Quotient.mk z) =
      sectionDualPresentation γ δ s t z := by
  rw [← LinearEquiv.eq_symm_apply, sectionDualCokernelEquiv_symm_apply]

/-- The first basis class acts as the inclusion of the section ideal. -/
@[simp]
theorem sectionDualPresentation_single_zero :
    sectionDualPresentation γ δ s t (Pi.single 0 1) = (J).subtype := by
  simp [sectionDualPresentation_def]

/-- The second basis class acts as the negative of Knudsen's generator. -/
@[simp]
theorem sectionDualPresentation_single_one :
    sectionDualPresentation γ δ s t (Pi.single 1 1) = -sectionDualGenerator γ δ s t := by
  simp [sectionDualPresentation_def]

/-- The action of a cokernel class on the ideal, with the denominator `d` cleared. -/
theorem coordY_sub_mul_sectionDualCokernelEquiv_mk (z : Fin 2 → R) (j : J) :
    d * sectionDualCokernelEquiv γ δ s t (Submodule.Quotient.mk z) j =
      (d * z 0 - b * z 1) * (j : R) := by
  rw [sectionDualCokernelEquiv_mk, sectionDualPresentation_apply]
  linear_combination -z 1 * coordY_sub_mul_sectionDualGenerator γ δ s t j

/-- The denominator-free evaluation formula uniquely specifies the cokernel comparison. -/
theorem eq_sectionDualCokernelEquiv_iff
    (e : ((Fin 2 → R) ⧸ LinearMap.range (Φ).mulVecLin) ≃ₗ[R] Module.Dual R J) :
    e = sectionDualCokernelEquiv γ δ s t ↔ ∀ (z : Fin 2 → R) (j : J),
      d * e (Submodule.Quotient.mk z) j = (d * z 0 - b * z 1) * (j : R) := by
  have h := coordY_sub_mul_sectionDualCokernelEquiv_mk γ δ s t
  refine ⟨fun he ↦ he.symm ▸ h, fun he ↦ ?_⟩
  ext x j
  induction x using Submodule.Quotient.induction_on with
  | _ z => exact (isRegular_coordY_sub γ δ s t).left ((he z j).trans (h z j).symm)

end TauCeti.PointedNodeRing
