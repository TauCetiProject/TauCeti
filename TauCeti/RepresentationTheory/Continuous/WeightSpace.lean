/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.RepresentationTheory.Continuous.MatrixCoefficient.HilbertBasis
public import TauCeti.RepresentationTheory.LinearCharacter.Eigenspace
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.ZpowInjective
import TauCeti.Analysis.InnerProductSpace.LinearIsometry.PurePoint
import TauCeti.RepresentationTheory.Continuous.Char.Projector
import TauCeti.RepresentationTheory.Continuous.Integrated.Basic
import TauCeti.Topology.Circle.AddCircle

/-!
# Weight spaces of a circle subgroup

Let `U` be a continuous representation of a monoid `G` on a complex topological module `E`, and let
`κ : Circle →* G` be a circle subgroup. The **weight space** of weight `j : ℤ` is

`weightSpace U κ j = {v | U (κ u) v = u ^ j • v for every u : Circle}`,

the eigenspace of the character `u ↦ u ^ j` of the restriction of `U` along `κ`
(`Representation.charEigenspace`). It is closed when `E` is T₀ and multiplication by each fixed
scalar is continuous (`ContRepresentation.isClosed_weightSpace`).

On an inner product space `H` on which the circle subgroup acts unitarily (`U.restrict κ` is
unitary), the weight spaces of distinct weights are orthogonal. If moreover
`H` is complete and the orbits `u ↦ U (κ u) v` are continuous, the weight spaces span a dense
subspace, so `H` is the Hilbert sum of the weight spaces (`isHilbertSum_weightSpace`). Density
comes from Fourier analysis on the circle: for `t` in `AddCircle T`, the `n`-th Fourier
coefficient of the orbit `t ↦ U (κ (toCircle t)) v` is a vector of weight `n`
(`fourierCoeff_orbit_mem_weightSpace`), so a vector `v` orthogonal to every weight space gives a
continuous function `t ↦ ⟪v, U (κ (toCircle t)) v⟫` whose Fourier coefficients all vanish; the
function vanishes, and at `t = 0` its value is `‖v‖ ^ 2`.

The weights also govern matrix elements: if the basis vectors `e m` and `e n` have weights `jₘ`
and `jₙ`, then `D_{mn}(κ u₁ * g * κ u₂) = u₁ ^ jₘ * u₂ ^ jₙ * D_{mn}(g)`
(`matrixElement_weightSpace`), Edmonds's form `e^{i m' α} d_{m' m}(β) e^{i m γ}` of the matrix
elements in Euler angles.

## Main definitions

* `ContRepresentation.weightSpace`: the weight space of weight `j` of a circle subgroup.

## Main results

* `ContRepresentation.mem_weightSpace`: the defining property of a weight vector.
* `ContRepresentation.IsUnitary.inner_apply_of_mem_weightSpace`: if the circle subgroup acts
  unitarily, `⟪v, U (κ u) x⟫ = u ^ j * ⟪v, x⟫` for a weight vector `v` of weight `j`.
* `ContRepresentation.IsUnitary.orthogonalFamily_weightSpace`: weight spaces of distinct weights
  are orthogonal.
* `ContRepresentation.fourierCoeff_orbit_mem_weightSpace`: the Fourier coefficients of an orbit of
  the circle subgroup are weight vectors.
* `ContRepresentation.isHilbertSum_weightSpace`: **weight decomposition**, a representation on
  which the circle subgroup acts unitarily with continuous orbits is the Hilbert sum of its weight
  spaces.
* `ContRepresentation.matrixElement_weightSpace`: **weight law of matrix elements**.

## References

* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §6.5.1 (1)–(4), p. 311, and §6.5.2 (1)–(5), pp. 312–313.
* A. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel, 1984, §5.1
  (5.1.4)–(5.1.5), p. 209.
* A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press, 1957,
  (4.1.12), p. 55.
-/

public section

noncomputable section

open AddCircle MeasureTheory
open scoped InnerProductSpace

namespace ContRepresentation

section Basic

variable {G E : Type*} [Monoid G] [AddCommGroup E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [Module ℂ E]
  (U : ContRepresentation ℂ G E) (κ : Circle →* G)

/-- The **weight space** `{v | U (κ u) v = u ^ j • v for every u}` of weight `j` of the circle
subgroup `κ`: the eigenspace of the character `u ↦ u ^ j` of the restriction of `U` along `κ`. -/
def weightSpace (j : ℤ) : Submodule ℂ E :=
  Representation.charEigenspace (U.toRepresentation.comp κ) (Circle.toUnits.comp (zpowGroupHom j))

/-- Unfold a weight space to the eigenspace of the character `u ↦ u ^ j`. -/
theorem weightSpace_def (j : ℤ) :
    U.weightSpace κ j =
      Representation.charEigenspace (U.toRepresentation.comp κ)
        (Circle.toUnits.comp (zpowGroupHom j)) :=
  (rfl)

/-- Each weight space of the circle subgroup is closed. -/
theorem isClosed_weightSpace [T0Space E] [ContinuousConstSMul ℂ E] (j : ℤ) :
    IsClosed (U.weightSpace κ j : Set E) :=
  U.isClosed_charEigenspace κ _

variable {U κ}

/-- A vector has weight `j` exactly when `U (κ u)` acts on it by `u ^ j` for every `u`. -/
@[simp]
theorem mem_weightSpace {j : ℤ} {v : E} :
    v ∈ U.weightSpace κ j ↔ ∀ u : Circle, U (κ u) v = (u : ℂ) ^ j • v := by
  simp [weightSpace_def, toMonoidHom_apply]

end Basic

section Normed

variable {G E : Type*} [Monoid G] [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U : ContRepresentation ℂ G E} {κ : Circle →* G}

/-- The `n`-th Fourier coefficient `∫ e_{-n}(t) • U (κ (toCircle t)) v dt` of an orbit of the
circle subgroup, read on `AddCircle T`, is a weight vector of weight `n`.
The Bochner integral is zero if `E` is incomplete or the integrand is not integrable. -/
theorem fourierCoeff_orbit_mem_weightSpace {T : ℝ} [hT : Fact (0 < T)] (v : E) (n : ℤ) :
    AddCircle.fourierCoeff (fun t : AddCircle T ↦ U (κ (toCircle t)) v) n ∈ U.weightSpace κ n := by
  set F : AddCircle T → E := fun t ↦ U (κ (toCircle t)) v
  refine mem_weightSpace.mpr fun u ↦ ?_
  obtain ⟨s, rfl⟩ := surjective_toCircle hT.out.ne' u
  -- Acting by `κ (toCircle s)` translates the orbit by `s`.
  calc U (κ (toCircle s)) (AddCircle.fourierCoeff F n)
      = AddCircle.fourierCoeff (fun t ↦ F (t + s)) n := by
        have h := (U.restrict κ).integral_comp_comm (toCircle s) (μ := haarAddCircle)
          fun t ↦ AddCircle.fourier (-n) t • F t
        simp only [restrict_apply] at h
        rw [AddCircle.fourierCoeff, ← h, AddCircle.fourierCoeff]
        congr 1
        funext t
        simp only [F, map_smul, ← mul_apply_eq_comp, ← map_mul, ← toCircle_add, add_comm s]
    _ = (toCircle s : ℂ) ^ n • AddCircle.fourierCoeff F n := by
        rw [TauCeti.fourierCoeff_comp_add_right, TauCeti.fourier_apply_eq_coe_toCircle_zpow]

end Normed

section InnerProduct

variable {G H : Type*} [Monoid G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {U : ContRepresentation ℂ G H} {κ : Circle →* G}

/-- If the circle subgroup acts unitarily, a weight vector `v` of weight `j` satisfies
`⟪v, U (κ u) x⟫ = u ^ j * ⟪v, x⟫`: the adjoint of `U (κ u)` acts on `v` by `conj (u ^ j)`. -/
theorem IsUnitary.inner_apply_of_mem_weightSpace (hU : (U.restrict κ).IsUnitary) {j : ℤ} {v : H}
    (hv : v ∈ U.weightSpace κ j) (u : Circle) (x : H) :
    ⟪v, U (κ u) x⟫_ℂ = (u : ℂ) ^ j * ⟪v, x⟫_ℂ := by
  rw [← restrict_apply U κ u, hU.inner_map_right, restrict_apply,
    mem_weightSpace.mp hv u⁻¹, inner_smul_left, map_zpow₀ (starRingEnd ℂ), Circle.coe_inv_eq_conj,
    Complex.conj_conj]

/-- If the circle subgroup acts unitarily, weight spaces of distinct weights are orthogonal. -/
theorem IsUnitary.orthogonalFamily_weightSpace (hU : (U.restrict κ).IsUnitary) :
    OrthogonalFamily ℂ (fun j : ℤ ↦ U.weightSpace κ j) fun j ↦ (U.weightSpace κ j).subtypeₗᵢ := by
  refine orthogonalFamily_iff_pairwise.mpr fun i j hij ↦ ?_
  -- At `u = exp i` the two weights differ, since the integer powers of `exp i` are distinct.
  set u := Circle.exp 1
  have hu : (u : ℂ) ^ i ≠ (u : ℂ) ^ j :=
    fun h ↦ hij (Complex.exp_I_zpow_injective (by simpa [u, Circle.coe_exp] using h))
  -- The weight spaces lie in eigenspaces of the isometry `U (κ u)` for distinct eigenvalues.
  set T : H →ₗᵢ[ℂ] H := (U (κ u) : H →ₗ[ℂ] H).isometryOfInner (hU.inner_map_map u)
  have hle (k : ℤ) : U.weightSpace κ k ≤ Module.End.eigenspace T.toLinearMap ((u : ℂ) ^ k) :=
    fun v hv ↦ Module.End.mem_eigenspace_iff.mpr (mem_weightSpace.mp hv u)
  exact (T.orthogonalFamily_eigenspaces.isOrtho hu).mono (hle i) (hle j)

/-- **Weight decomposition.** A representation on a Hilbert space on which the circle subgroup
acts unitarily with continuous orbits `u ↦ U (κ u) v` is the Hilbert sum of its weight spaces. -/
theorem isHilbertSum_weightSpace [CompleteSpace H] (hU : (U.restrict κ).IsUnitary)
    (hκ : ∀ v, Continuous fun u ↦ U (κ u) v) :
    IsHilbertSum ℂ (fun j : ℤ ↦ U.weightSpace κ j) fun j ↦ (U.weightSpace κ j).subtypeₗᵢ := by
  have (j : ℤ) : CompleteSpace (U.weightSpace κ j) :=
    (U.isClosed_weightSpace κ j).completeSpace_coe
  refine .mkInternal _ hU.orthogonalFamily_weightSpace ?_
  rw [top_le_iff, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro v hv
  -- The Fourier coefficients of `t ↦ ⟪v, U (κ (toCircle t)) v⟫` are `⟪v, w⟫` for weight vectors
  -- `w`, hence vanish.
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  set F : AddCircle (1 : ℝ) → H := fun t ↦ U (κ (toCircle t)) v
  have hF : Continuous F := (hκ v).comp continuous_toCircle
  have hf : Continuous fun t ↦ ⟪v, F t⟫_ℂ := continuous_const.inner hF
  have hcoeff (n : ℤ) : AddCircle.fourierCoeff (fun t ↦ ⟪v, F t⟫_ℂ) n = 0 := by
    simp only [AddCircle.fourierCoeff, smul_eq_mul, ← inner_smul_right,
      integral_inner ((hF.integrable_of_hasCompactSupport (.of_compactSpace _)).fourier_smul _)]
    exact Submodule.inner_left_of_mem_orthogonal
      (Submodule.mem_iSup_of_mem n (fourierCoeff_orbit_mem_weightSpace v n)) hv
  have h0 := (ContinuousMap.eq_zero_iff_forall_fourierCoeff_eq_zero ⟨_, hf⟩).mpr hcoeff
  have h00 := DFunLike.congr_fun h0 0
  simp only [ContinuousMap.coe_mk, zero_apply, F, toCircle_zero, map_one,
    one_apply_eq_self] at h00
  exact inner_self_eq_zero.mp h00

/-- **Weight law of matrix elements.** If the basis vectors `e m` and `e n` are weight vectors of
weights `jm` and `jn` of a representation on which the circle subgroup acts unitarily, then
`D_{mn}(κ u₁ * g * κ u₂) = u₁ ^ jm * u₂ ^ jn * D_{mn}(g)`. -/
theorem matrixElement_weightSpace {ι : Type*} (hU : (U.restrict κ).IsUnitary)
    (e : HilbertBasis ι ℂ H)
    (m n : ι) (jm jn : ℤ) (hm : e m ∈ U.weightSpace κ jm) (hn : e n ∈ U.weightSpace κ jn)
    (u₁ u₂ : Circle) (g : G) :
    matrixElement U e m n (κ u₁ * g * κ u₂) =
      (u₁ : ℂ) ^ jm * (u₂ : ℂ) ^ jn * matrixElement U e m n g := by
  simp only [matrixElement_def, map_mul, mul_apply_eq_comp]
  rw [hU.inner_apply_of_mem_weightSpace hm, mem_weightSpace.mp hn, map_smul, inner_smul_right,
    mul_assoc]

end InnerProduct

end ContRepresentation
