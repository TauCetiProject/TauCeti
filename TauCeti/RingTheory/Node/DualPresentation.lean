/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Ideal.Dual
public import TauCeti.RingTheory.Node.IdealPresentation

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

Each presentation has the other module as its syzygy module. `sectionDualSyzygy`,
`h ↦ (h(d), h(c))`, embeds the dual onto the kernel of the ideal presentation, and
`sectionIdealSyzygy`, `j ↦ (-ε(j), -j)`, embeds `J` onto the kernel of the dual presentation
(`exact_sectionDualSyzygy_sectionIdealPresentation`,
`exact_sectionIdealSyzygy_sectionDualPresentation`). These give the short exact sequences
`0 → Hom_R(J,R) → R² → J → 0` and `0 → J → R² → Hom_R(J,R) → 0`, which splice to the
two-periodic free resolutions of `J` and its dual by `Φ` and `Ψ`.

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

/-- Multiplication on the section ideal, regarded as an element of its dual. -/
def sectionDualMul : R →ₗ[R] Module.Dual R J :=
  LinearMap.toSpanSingleton R (Module.Dual R J) (J).subtype

theorem sectionDualMul_eq (r : R) : sectionDualMul γ δ s t r = r • (J).subtype :=
  LinearMap.toSpanSingleton_apply _ _ _ _

@[simp]
theorem sectionDualMul_apply (r : R) (j : J) :
    sectionDualMul γ δ s t r j = r * (j : R) := by
  simp [sectionDualMul_eq]

@[simp]
theorem sectionDualMul_one : sectionDualMul γ δ s t 1 = (J).subtype := by
  simp [sectionDualMul_eq]

/-- Multiplication on the ideal detects elements of the node ring. -/
theorem sectionDualMul_injective : Function.Injective (sectionDualMul γ δ s t) := by
  intro r z h
  apply (isRegular_coordY_sub γ δ s t).right
  simpa only [sectionDualMul_apply] using
    LinearMap.congr_fun h dJ

/-- Knudsen's second generator of `Hom_R(J,R)`, multiplication by `b/d` on `J`. -/
def sectionDualGenerator : Module.Dual R J :=
  LinearMap.codRestrictOfInjective (b • (J).subtype) (LinearMap.mulLeft R d)
    (by simpa only [Function.Injective, LinearMap.mulLeft_apply, IsLeftRegular] using
      (isRegular_coordY_sub γ δ s t).left) fun j ↦ by
      obtain ⟨z, hz⟩ := coordY_sub_dvd_mul_sectionIdeal γ δ s t j
      refine ⟨z, ?_⟩
      simpa only [LinearMap.mulLeft_apply, LinearMap.smul_apply, Submodule.subtype_apply,
        smul_eq_mul] using hz.symm

/-- Denominator-free evaluation of the dual generator. -/
@[simp]
theorem coordY_sub_mul_sectionDualGenerator (j : J) :
    d * sectionDualGenerator γ δ s t j = b * (j : R) := by
  rw [← LinearMap.mulLeft_apply R, sectionDualGenerator,
    LinearMap.codRestrictOfInjective_comp_apply, LinearMap.smul_apply, Submodule.subtype_apply,
    smul_eq_mul]

/-- Clearing the denominator of Knudsen's generator gives `b` times the inclusion. -/
theorem coordY_sub_smul_sectionDualGenerator :
    d • sectionDualGenerator γ δ s t = b • (J).subtype := by
  ext j
  simp

/-- A form on `J` is determined by its value on the regular element `d`. -/
theorem sectionDual_ext {h k : Module.Dual R J} (he : h dJ = k dJ) : h = k :=
  (J).linearMap_ext_of_isSMulRegular (coordY_sub_mem_sectionIdeal γ δ s t)
    (isRegular_coordY_sub γ δ s t).left.isSMulRegular he

/-- The denominator-free formula characterizes the dual generator uniquely. -/
theorem eq_sectionDualGenerator_iff (h : Module.Dual R J) :
    h = sectionDualGenerator γ δ s t ↔ ∀ j : J, d * h j = b * (j : R) := by
  refine ⟨fun e ↦ e.symm ▸ coordY_sub_mul_sectionDualGenerator γ δ s t, fun he ↦ ?_⟩
  exact sectionDual_ext γ δ s t <| (isRegular_coordY_sub γ δ s t).left
    ((he dJ).trans (coordY_sub_mul_sectionDualGenerator γ δ s t dJ).symm)

/-- The dual generator takes `u - s` to `-a`. -/
@[simp]
theorem sectionDualGenerator_coordX_sub : sectionDualGenerator γ δ s t cJ = -a := by
  refine (isRegular_coordY_sub γ δ s t).left
    ((coordY_sub_mul_sectionDualGenerator γ δ s t cJ).trans ?_)
  linear_combination coordX_sub_mul_add_coordY_sub_mul_eq_zero γ δ s t

/-- The dual generator takes `v - t` to `b`. -/
@[simp]
theorem sectionDualGenerator_coordY_sub : sectionDualGenerator γ δ s t dJ = b :=
  (isRegular_coordY_sub γ δ s t).left
    ((coordY_sub_mul_sectionDualGenerator γ δ s t dJ).trans (mul_comm _ _))

/-- Clearing `d` expresses every value of a form on `J` in terms of its value on `d`. -/
theorem coordY_sub_mul_sectionDual_apply (h : Module.Dual R J) (j : J) :
    d * h j = (j : R) * h dJ := by
  simpa only [smul_eq_mul] using
    (J).smul_linearMap_apply h (coordY_sub_mem_sectionIdeal γ δ s t) j

/-- The ordered presentation `P_D(z) = z₀ • incl - z₁ • ε` of the section dual. -/
def sectionDualPresentation : (Fin 2 → R) →ₗ[R] Module.Dual R J :=
  Fintype.linearCombination R ![(J).subtype, -sectionDualGenerator γ δ s t]

theorem sectionDualPresentation_def (z : Fin 2 → R) :
    sectionDualPresentation γ δ s t z = z 0 • (J).subtype - z 1 • sectionDualGenerator γ δ s t := by
  simp [sectionDualPresentation, Fintype.linearCombination_apply, Fin.sum_univ_two, sub_eq_add_neg]

@[simp]
theorem sectionDualPresentation_apply (z : Fin 2 → R) (j : J) :
    sectionDualPresentation γ δ s t z j = z 0 * (j : R) - z 1 * sectionDualGenerator γ δ s t j := by
  simp [sectionDualPresentation_def]

/-- Evaluating the ideal presentation against `-ε` and the negative inclusion gives `Φ z`. -/
theorem sectionMatrix_mulVecLin (z : Fin 2 → R) :
    (Φ).mulVecLin z =
      ![-sectionDualGenerator γ δ s t (sectionIdealPresentation γ δ s t z),
        -(sectionIdealPresentation γ δ s t z : R)] := by
  rw [Matrix.mulVecLin_apply, sectionMatrix_def]
  ext i
  fin_cases i
  · rw [sectionIdealPresentation_eq, map_sub, map_smul, map_smul,
      sectionDualGenerator_coordX_sub, sectionDualGenerator_coordY_sub]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring

/-- Evaluating the ordered presentation at `d` and `c`, in that order, gives `Ψ z`. -/
theorem adjugate_sectionMatrix_mulVecLin (z : Fin 2 → R) :
    (Φ).adjugate.mulVecLin z =
      ![sectionDualPresentation γ δ s t z dJ, sectionDualPresentation γ δ s t z cJ] := by
  rw [Matrix.mulVecLin_apply, sectionMatrix_def, BinaryQuadraticForm.adjugate_sectionMatrix]
  simp [Matrix.cons_mulVec, Matrix.empty_mulVec, Matrix.cons_dotProduct,
    Matrix.dotProduct_of_isEmpty, Matrix.vecHead, Matrix.vecTail, Matrix.vecCons_inj]
  constructor <;> ring

/-- The dual presentation vanishes exactly when `dz₀ = bz₁`. -/
@[simp]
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

/-- The class of `z` maps to `z₀` times the inclusion minus `z₁` times Knudsen's generator. -/
@[simp]
theorem sectionDualCokernelEquiv_mk (z : Fin 2 → R) :
    sectionDualCokernelEquiv γ δ s t (Submodule.Quotient.mk z) =
      sectionDualPresentation γ δ s t z := by
  rw [← LinearEquiv.eq_symm_apply, sectionDualCokernelEquiv_symm_apply]

/-- The presentation sends the first standard basis vector of `R²` to the inclusion of `J`. -/
@[simp]
theorem sectionDualPresentation_single_zero :
    sectionDualPresentation γ δ s t (Pi.single 0 1) = (J).subtype := by
  simp [sectionDualPresentation, Fintype.linearCombination_apply_single]

/-- The presentation sends the second standard basis vector of `R²` to `-ε`. -/
@[simp]
theorem sectionDualPresentation_single_one :
    sectionDualPresentation γ δ s t (Pi.single 1 1) = -sectionDualGenerator γ δ s t := by
  simp [sectionDualPresentation, Fintype.linearCombination_apply_single]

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
  apply LinearEquiv.toLinearMap_injective
  refine Submodule.quot_hom_ext _ _ _ fun z ↦ sectionDual_ext γ δ s t ?_
  exact (isRegular_coordY_sub γ δ s t).left ((he z dJ).trans (h z dJ).symm)

/-! ### The syzygy embeddings -/

/-- The dual `D = Hom_R(J,R)` as the syzygy module of the ideal presentation:
`h ↦ (h(d), h(c))`. Its image is the kernel of `sectionIdealPresentation`. -/
def sectionDualSyzygy : Module.Dual R J →ₗ[R] (Fin 2 → R) :=
  LinearMap.pi ![Module.Dual.eval R J dJ, Module.Dual.eval R J cJ]

@[simp]
theorem sectionDualSyzygy_apply (h : Module.Dual R J) :
    sectionDualSyzygy γ δ s t h = ![h dJ, h cJ] := by
  ext i
  fin_cases i <;> simp [sectionDualSyzygy]

theorem sectionDualSyzygy_injective : Function.Injective (sectionDualSyzygy γ δ s t) :=
  fun h k hhk ↦ sectionDual_ext γ δ s t (by simpa using congrFun hhk 0)

/-- The syzygy embedding of the dual turns the dual presentation into `Ψ`. -/
theorem sectionDualSyzygy_sectionDualPresentation (z : Fin 2 → R) :
    sectionDualSyzygy γ δ s t (sectionDualPresentation γ δ s t z) = (Φ).adjugate.mulVecLin z := by
  rw [adjugate_sectionMatrix_mulVecLin, sectionDualSyzygy_apply]

/-- **The dual is the syzygy module of the section ideal**: `0 → D → R² → J → 0` is exact
in the middle, where the first map is `h ↦ (h(d), h(c))`. -/
theorem exact_sectionDualSyzygy_sectionIdealPresentation :
    Function.Exact (sectionDualSyzygy γ δ s t) (sectionIdealPresentation γ δ s t) := by
  refine (sectionDualPresentation_surjective γ δ s t).comp_exact_iff_exact.mp ?_
  rw [show sectionDualSyzygy γ δ s t ∘ₗ sectionDualPresentation γ δ s t = (Φ).adjugate.mulVecLin
    from LinearMap.ext (sectionDualSyzygy_sectionDualPresentation γ δ s t)]
  exact exact_adjugate_sectionIdealPresentation γ δ s t

/-- The section ideal as the syzygy module of the dual presentation: `j ↦ (-ε(j), -j)`.
Its image is the kernel of `sectionDualPresentation`. -/
def sectionIdealSyzygy : J →ₗ[R] (Fin 2 → R) :=
  -LinearMap.pi ![sectionDualGenerator γ δ s t, (J).subtype]

@[simp]
theorem sectionIdealSyzygy_apply (j : J) :
    sectionIdealSyzygy γ δ s t j = ![-sectionDualGenerator γ δ s t j, -(j : R)] := by
  ext i
  fin_cases i <;> simp [sectionIdealSyzygy]

theorem sectionIdealSyzygy_injective : Function.Injective (sectionIdealSyzygy γ δ s t) :=
  fun j k hjk ↦ Subtype.ext <| neg_injective (by simpa using congrFun hjk 1)

/-- The syzygy embedding of the ideal turns the ideal presentation into `Φ`. -/
theorem sectionIdealSyzygy_sectionIdealPresentation (z : Fin 2 → R) :
    sectionIdealSyzygy γ δ s t (sectionIdealPresentation γ δ s t z) = (Φ).mulVecLin z := by
  rw [sectionMatrix_mulVecLin, sectionIdealSyzygy_apply]

/-- **The section ideal is the syzygy module of the dual**: `0 → J → R² → D → 0` is exact
in the middle, where the first map is `j ↦ (-ε(j), -j)`. -/
theorem exact_sectionIdealSyzygy_sectionDualPresentation :
    Function.Exact (sectionIdealSyzygy γ δ s t) (sectionDualPresentation γ δ s t) := by
  refine (sectionIdealPresentation_surjective γ δ s t).comp_exact_iff_exact.mp ?_
  rw [show sectionIdealSyzygy γ δ s t ∘ₗ sectionIdealPresentation γ δ s t = (Φ).mulVecLin
    from LinearMap.ext (sectionIdealSyzygy_sectionIdealPresentation γ δ s t)]
  exact exact_sectionMatrix_sectionDualPresentation γ δ s t

end TauCeti.PointedNodeRing
