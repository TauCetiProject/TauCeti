/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Semiparametric.InfluenceFunction
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Two calculus rules for pathwise derivatives

The **chain rule**: if `ψ'` is a pathwise derivative of the parameter values `value i t ∈ ℝᵏ`
along a path family, and `h : ℝᵏ → ℝᵐ` is differentiable at the common value `θ = value i 0` with
derivative `Dh`, then `Dh ∘ ψ'` is a pathwise derivative of `h ∘ value`, and the efficient
influence function of `h ∘ value` is `Dh` applied to that of `value`
(`TauCeti.hasPathwiseDerivative_comp`).

**Score operators**: for a path family indexed by a real Hilbert space `H` whose path in direction
`b` has score `A b`, for a continuous linear score operator `A : H →L L²(P)`, a real parameter
with derivative `⟪χ, b⟫` along `b` is pathwise differentiable iff `χ` is in the range of the
adjoint `A†`. Its efficient influence function `ψ*` then satisfies `A† ψ* = χ`; it is `A b₀` when
`χ = A† A b₀`, and `A (A† A)⁻¹ χ` when `A† A` is invertible
(`TauCeti.exists_hasPathwiseDerivative_iff_mem_range_adjoint`). A continuous functional on
`L²(P)` is `⟪r, ·⟫`, and `⟪r, A b⟫ = ⟪A† r, b⟫`; uniqueness holds because a vector of the tangent
space orthogonal to all scores vanishes.

## Main results

* `TauCeti.HasPathwiseDerivative.comp_hasFDerivAt`: the chain rule for pathwise derivatives.
* `TauCeti.efficientInfluence_comp`: the efficient influence function of `Dh ∘ ψ'`.
* `TauCeti.hasPathwiseDerivative_comp`: both together.
* `TauCeti.eq_zero_of_mem_tangentSpace_of_inner_score_eq_zero`: a tangent vector orthogonal to
  every score vanishes.
* `TauCeti.exists_hasPathwiseDerivative_iff_mem_range_adjoint`: the score-operator calculus.

## References

* P. J. Bickel, C. A. J. Klaassen, Y. Ritov, J. A. Wellner, *Efficient and Adaptive Estimation for
  Semiparametric Models*, Johns Hopkins University Press, 1993, §3.3, Corollary 2, p. 63.
* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Theorem 25.31,
  p. 373.
-/

public section

open MeasureTheory Set Submodule
open scoped InnerProductSpace

namespace TauCeti

variable {X ι : Type*} [MeasurableSpace X] {𝓜 : Set (Measure X)} {P ν : Measure X}
  [SigmaFinite ν] {F : PathFamily 𝓜 P ν ι}

/-- **Chain rule for pathwise derivatives.** Composing the parameter values with a map that is
differentiable at their common value at `0` composes the pathwise derivative. -/
theorem HasPathwiseDerivative.comp_hasFDerivAt {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {value : ι → ℝ → E}
    {ψ' : Lp ℝ 2 P →L[ℝ] E} (hψ : HasPathwiseDerivative F value ψ') {θ : E}
    (hval : ∀ i, value i 0 = θ) {h : E → G} {Dh : E →L[ℝ] G} (hh : HasFDerivAt h Dh θ) :
    HasPathwiseDerivative F (fun i t ↦ h (value i t)) (Dh ∘L ψ') :=
  hasPathwiseDerivative_iff.mpr fun i ↦
    ((hval i).symm ▸ hh).comp_hasDerivWithinAt 0 (hψ.hasDerivWithinAt i)

/-- The efficient influence function of `Dh ∘ ψ'` is `Dh` applied to that of `ψ'`:
`φ*_{Dh ∘ ψ'} j = ∑ l, Dh eₗ j • φ*_{ψ'} l`. -/
theorem efficientInfluence_comp {k m : Type*} [Fintype k] [DecidableEq k]
    (F : PathFamily 𝓜 P ν ι) (ψ' : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ k)
    (Dh : EuclideanSpace ℝ k →L[ℝ] EuclideanSpace ℝ m) (j : m) :
    efficientInfluence F (Dh ∘L ψ') j =
      ∑ l, Dh (EuclideanSpace.single l 1) j • efficientInfluence F ψ' l := by
  have hφ : IsInfluenceFunction F (Dh ∘L ψ')
      (fun j ↦ ∑ l, Dh (EuclideanSpace.single l 1) j • efficientInfluence F ψ' l) := by
    refine isInfluenceFunction_iff.mpr fun i j ↦ ?_
    have hv : ψ' (F.score i) = ∑ l, ψ' (F.score i) l • EuclideanSpace.single l (1 : ℝ) := by
      ext l'
      simp [Pi.single_apply]
    rw [sum_inner]
    simp only [real_inner_smul_left,
      ← isInfluenceFunction_iff.mp (isInfluenceFunction_efficientInfluence F ψ') i]
    rw [ContinuousLinearMap.comp_apply]
    conv_lhs => rw [hv, map_sum]
    simp [mul_comm]
  have hmem (j : m) : (∑ l, Dh (EuclideanSpace.single l 1) j • efficientInfluence F ψ' l) ∈
      F.tangentSpace :=
    F.tangentSpace.toSubmodule.sum_mem fun l _ ↦
      F.tangentSpace.toSubmodule.smul_mem _ (efficientInfluence_mem F ψ' l)
  exact congrFun (hφ.eq_efficientInfluence hmem).symm j

/-- **Chain rule** (Bickel–Klaassen–Ritov–Wellner, §3.3, Corollary 2): composing with a map
differentiable at the common value composes the pathwise derivative, and the efficient influence
function becomes `Dh φ*`. -/
theorem hasPathwiseDerivative_comp {k m : ℕ} (F : PathFamily 𝓜 P ν ι)
    (value : ι → ℝ → EuclideanSpace ℝ (Fin k)) (ψ' : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ (Fin k))
    (hψ : HasPathwiseDerivative F value ψ') (θ : EuclideanSpace ℝ (Fin k))
    (hval : ∀ i, value i 0 = θ) (h : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m))
    (Dh : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin m)) (hh : HasFDerivAt h Dh θ) :
    HasPathwiseDerivative F (fun i t ↦ h (value i t)) (Dh ∘L ψ') ∧
      ∀ j, efficientInfluence F (Dh ∘L ψ') j =
        ∑ l, Dh (EuclideanSpace.single l 1) j • efficientInfluence F ψ' l :=
  ⟨hψ.comp_hasFDerivAt hval hh, efficientInfluence_comp F ψ' Dh⟩

/-- A vector of the tangent space orthogonal to every score vanishes. -/
theorem eq_zero_of_mem_tangentSpace_of_inner_score_eq_zero {w : Lp ℝ 2 P}
    (hw : w ∈ F.tangentSpace) (h : ∀ i, ⟪F.score i, w⟫_ℝ = 0) : w = 0 := by
  have hperp : w ∈ F.tangentSpace.toSubmoduleᗮ := by
    rw [F.tangentSpace_def, Measure.mem_orthogonal_tangentSpace_iff]
    rintro g ⟨i, rfl⟩
    exact h i
  exact inner_self_eq_zero.1 (inner_right_of_mem_orthogonal hw hperp)

section ScoreOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Score operators** (van der Vaart, Theorem 25.31): for paths indexed by a Hilbert space `H`
with scores `A b`, a parameter with derivative `⟪χ, b⟫` along `b` is pathwise differentiable iff
`χ ∈ range A†`; then `A† ψ* = χ`, `ψ* = A b₀` when `χ = A† A b₀`, and `ψ* = A (A† A)⁻¹ χ` when
`A† A` is invertible. -/
theorem exists_hasPathwiseDerivative_iff_mem_range_adjoint (F : PathFamily 𝓜 P ν H)
    (A : H →L[ℝ] Lp ℝ 2 P) (hA : ∀ b, F.score b = A b)
    (value : H → ℝ → EuclideanSpace ℝ (Fin 1)) (χ : H)
    (hvalue : ∀ b, HasDerivWithinAt (value b) (WithLp.toLp 2 fun _ ↦ inner ℝ χ b) (Ici 0) 0) :
    ((∃ ψ' : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ (Fin 1), HasPathwiseDerivative F value ψ') ↔
        χ ∈ range (ContinuousLinearMap.adjoint A)) ∧
      ∀ ψ' : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ (Fin 1), HasPathwiseDerivative F value ψ' →
        ContinuousLinearMap.adjoint A (efficientInfluence F ψ' 0) = χ ∧
          (∀ b₀, χ = ContinuousLinearMap.adjoint A (A b₀) → efficientInfluence F ψ' 0 = A b₀) ∧
          (IsUnit (ContinuousLinearMap.adjoint A ∘L A) → efficientInfluence F ψ' 0 =
            A (Ring.inverse (ContinuousLinearMap.adjoint A ∘L A) χ)) := by
  -- Any pathwise derivative equals `⟪χ, b⟫` on the score `A b`.
  have hψA (ψ' : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ (Fin 1)) (hψ : HasPathwiseDerivative F value ψ')
      (b : H) : ψ' (A b) 0 = ⟪χ, b⟫_ℝ := by
    have := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ (hψ.hasDerivWithinAt b) (hvalue b)
    rw [hA] at this
    rw [this]
  -- The adjoint of the efficient influence function is `χ`.
  have hadj (ψ' : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ (Fin 1)) (hψ : HasPathwiseDerivative F value ψ') :
      ContinuousLinearMap.adjoint A (efficientInfluence F ψ' 0) = χ := by
    refine ext_inner_right ℝ fun b ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, ← hA, inner_efficientInfluence_of_mem
      (F.score_mem_tangentSpace b), hA, hψA ψ' hψ]
  -- The second conjunct.
  have hsnd (ψ' : Lp ℝ 2 P →L[ℝ] EuclideanSpace ℝ (Fin 1)) (hψ : HasPathwiseDerivative F value ψ')
      (b₀ : H) (hb₀ : χ = ContinuousLinearMap.adjoint A (A b₀)) :
      efficientInfluence F ψ' 0 = A b₀ := by
    refine sub_eq_zero.1 (eq_zero_of_mem_tangentSpace_of_inner_score_eq_zero
      (F.tangentSpace.toSubmodule.sub_mem (efficientInfluence_mem F ψ' 0)
        (hA b₀ ▸ F.score_mem_tangentSpace b₀)) fun b ↦ ?_)
    rw [hA, real_inner_comm, ← ContinuousLinearMap.adjoint_inner_left, map_sub, hadj ψ' hψ, ← hb₀,
      sub_self, inner_zero_left]
  refine ⟨⟨fun ⟨ψ', hψ⟩ ↦ ⟨_, hadj ψ' hψ⟩, ?_⟩, fun ψ' hψ ↦
    ⟨hadj ψ' hψ, hsnd ψ' hψ, fun hu ↦ hsnd ψ' hψ _ ?_⟩⟩
  · rintro ⟨r, rfl⟩
    refine ⟨(innerSL ℝ r).smulRight (EuclideanSpace.single 0 1),
      hasPathwiseDerivative_iff.mpr fun b ↦ ?_⟩
    convert hvalue b using 1
    ext j
    rw [Fin.fin_one_eq_zero j, hA, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      ContinuousLinearMap.adjoint_inner_left]
    simp
  · have := Ring.mul_inverse_cancel _ hu
    exact (congrArg (· χ) this).symm

end ScoreOperator

end TauCeti
