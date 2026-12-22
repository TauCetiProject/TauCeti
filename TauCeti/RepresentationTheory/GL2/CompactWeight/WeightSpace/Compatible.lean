/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Unitary.LieAlgebra
public import TauCeti.RepresentationTheory.GKModule.Compatible
public import TauCeti.RepresentationTheory.GL2.CompactWeight.WeightSpace.Basic
import TauCeti.RepresentationTheory.Compact.Commutative

/-!
# Compatible `(𝔤𝔩₂(ℂ), O(2))`-modules have compact weights

Let `M` be a `(𝔤𝔩₂(ℂ), O(2))`-module that is compatible with the differentiated inclusion
`ι : Lie O(2) → 𝔤𝔩₂(ℂ)` (`TauCeti.GKModule.IsCompatible`): the action of `O(2)` is smooth, and its
differential at `1` is the action of `Lie O(2)` through `ι`. Then `M` is spanned by its compact
weight spaces, and `H_c` acts on that of weight `ℓ` by `ℓ`, that is, `M.HasCompactWeights`.

* Every vector lies in a finite-dimensional `O(2)`-stable subspace. The circle `S¹` acts on it
  through the rotations, continuously, so it is a sum of characters `z ↦ z ^ ℓ` of `S¹`
  (`Representation.exists_basis_apply_eq_prod_zpow_smul_of_continuous`).
* On the compact weight space of `ℓ` the rotation `r_θ = exp(θJ)` acts by `e^{iℓθ}`. Its derivative
  at `θ = 0` is on the one hand `iℓ`, and on the other hand, by compatibility, the action of
  `J = i H_c`.

The map `ι` is specified by the hypothesis that it is the differential at `1` of the map
`g ↦ TauCeti.orthogonalComplexMatrix g` from `O(2)` to the complex matrices. This determines `ι`.

## Main results

* `TauCeti.contMDiff_orthogonalRotation`: `θ ↦ r_θ` is a smooth map `ℝ → O(2)`.
* `TauCeti.GKModule.IsCompatible.hasCompactWeights`: a compatible module has compact weights.

## References

* A. W. Knapp, *Local Langlands correspondence: the Archimedean case*, in *Motives*, Proc. Sympos.
  Pure Math. 55, part 2, Amer. Math. Soc., 1994, pp. 393–410, §2, pp. 398–400.
-/

public section

noncomputable section

open Complex Manifold Matrix
open scoped ContDiff Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

namespace TauCeti

/-- The rotation `!![x, y; -y, x]` of phase `x + iy`, as a homomorphism `S¹ → O(2)`. -/
private def circleRotation : Circle →* orthogonalGroup (Fin 2) ℝ where
  toFun z := orthogonalRotation (arg z)
  map_one' := by simp
  map_mul' z w := by
    rw [← orthogonalRotation_add]
    have h := Circle.exp_arg (z * w)
    have h' : Circle.exp (arg z + arg w) = z * w := by
      rw [Circle.exp_add, Circle.exp_arg, Circle.exp_arg]
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (h.trans h'.symm)
    rw [hm]
    refine Subtype.ext ?_
    simp

private theorem coe_circleRotation (z : Circle) :
    (circleRotation z : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(z : ℂ).re, (z : ℂ).im; -(z : ℂ).im, (z : ℂ).re] := by
  have h : (orthogonalRotation (arg z) : Matrix (Fin 2) (Fin 2) ℝ) = _ :=
    coe_orthogonalRotation _
  refine h.trans ?_
  have hz := Circle.norm_coe z
  rw [Complex.cos_arg (Circle.coe_ne_zero z), Complex.sin_arg, hz, div_one, div_one]

private theorem continuous_circleRotation : Continuous circleRotation := by
  refine continuous_induced_rng.2 ?_
  refine continuous_matrix fun i j ↦ ?_
  simp only [Function.comp_apply, coe_circleRotation]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one] <;> fun_prop

/-- Every rotation comes from the circle. -/
private theorem exists_circleRotation_eq {g : orthogonalGroup (Fin 2) ℝ}
    (hg : (g : Matrix (Fin 2) (Fin 2) ℝ).det = 1) :
    ∃ z : Circle, (z : ℂ) = orthogonalPhase g ∧ circleRotation z = g := by
  have hz : ‖orthogonalPhase g‖ = 1 := by
    have h := congrArg (fun w : ℂ ↦ ‖w‖) (orthogonalPhase_mul_conj g)
    simp only [norm_mul, RCLike.norm_conj, norm_one] at h
    nlinarith [norm_nonneg (orthogonalPhase g)]
  obtain ⟨z, hzg⟩ : ∃ z : Circle, (z : ℂ) = orthogonalPhase g :=
    ⟨⟨orthogonalPhase g, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩
  refine ⟨z, hzg, Subtype.ext ?_⟩
  rw [coe_circleRotation, hzg]
  have h01 := apply_zero_one_of_mem_orthogonalGroup_fin_two_of_det_eq_one g.property hg
  have h11 := apply_one_one_of_mem_orthogonalGroup_fin_two_of_det_eq_one g.property hg
  ext i j
  fin_cases i <;> fin_cases j <;> simp [orthogonalPhase_def, h01, h11]

/-- The one-parameter group of rotations is smooth. -/
theorem contMDiff_orthogonalRotation :
    ContMDiff 𝓘(ℝ, ℝ) (Unitary.model (Matrix (Fin 2) (Fin 2) ℝ)) ∞ orthogonalRotation := by
  rw [Unitary.contMDiff_iff]
  refine ContDiff.contMDiff ?_
  have h : (fun θ : ℝ ↦ (orthogonalRotation θ : Matrix (Fin 2) (Fin 2) ℝ)) = fun θ ↦
      Real.cos θ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin θ • !![0, 1; -1, 0] := by
    funext θ
    rw [coe_orthogonalRotation]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [h]
  exact (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

/-- The tangent vector at `1` of the one-parameter group of rotations. -/
private def rotationTangent :
    GroupLieAlgebra (Unitary.model (Matrix (Fin 2) (Fin 2) ℝ)) (orthogonalGroup (Fin 2) ℝ) :=
  mfderiv 𝓘(ℝ, ℝ) (Unitary.model (Matrix (Fin 2) (Fin 2) ℝ)) orthogonalRotation 0 (1 : ℝ)

/-- The differential at `1` along the rotations is the derivative at `θ = 0`. -/
private theorem hasDerivAt_comp_orthogonalRotation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : orthogonalGroup (Fin 2) ℝ → E}
    (hφ : MDifferentiableAt (Unitary.model (Matrix (Fin 2) (Fin 2) ℝ)) 𝓘(ℝ, E) φ 1) :
    HasDerivAt (fun θ ↦ φ (orthogonalRotation θ))
      (mfderiv (Unitary.model (Matrix (Fin 2) (Fin 2) ℝ)) 𝓘(ℝ, E) φ 1 rotationTangent) 0 := by
  have hr := (contMDiff_orthogonalRotation.mdifferentiable (by simp) 0).hasMFDerivAt
  have key (g : orthogonalGroup (Fin 2) ℝ) (hg : g = orthogonalRotation 0)
      (hφ : MDifferentiableAt (Unitary.model (Matrix (Fin 2) (Fin 2) ℝ)) 𝓘(ℝ, E) φ g) :
      HasDerivAt (fun θ ↦ φ (orthogonalRotation θ))
        (mfderiv (Unitary.model (Matrix (Fin 2) (Fin 2) ℝ)) 𝓘(ℝ, E) φ g rotationTangent) 0 := by
    subst hg
    have h : HasFDerivAt (fun θ ↦ φ (orthogonalRotation θ))
        ((mfderiv (Unitary.model (Matrix (Fin 2) (Fin 2) ℝ)) 𝓘(ℝ, E) φ
          (orthogonalRotation 0)).comp (mfderiv 𝓘(ℝ, ℝ)
            (Unitary.model (Matrix (Fin 2) (Fin 2) ℝ)) orthogonalRotation 0) : ℝ →L[ℝ] E) 0 :=
      hasMFDerivAt_iff_hasFDerivAt.1 (hφ.hasMFDerivAt.comp 0 hr)
    have h' := (hasFDerivAt_iff_hasDerivAt (𝕜 := ℝ) (F := E)).1 h
    exact h'
  exact key 1 orthogonalRotation_zero.symm hφ

namespace GKModule

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule (Matrix (Fin 2) (Fin 2) ℂ) V]
  [LieModule ℂ (Matrix (Fin 2) (Fin 2) ℂ) V] {M : GKModule (orthogonalAd (Fin 2)) V}
  {ι : GroupLieAlgebra (Unitary.model (Matrix (Fin 2) (Fin 2) ℝ)) (orthogonalGroup (Fin 2) ℝ) →ₗ[ℝ]
    Matrix (Fin 2) (Fin 2) ℂ}

/-- The differentiated inclusion `Lie O(2) → 𝔤𝔩₂(ℂ)` sends the tangent vector of the rotations to
`J`. -/
private theorem apply_rotationTangent
    (hι : ∀ X, ι X = mfderiv (Unitary.model (Matrix (Fin 2) (Fin 2) ℝ))
      𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
      (fun g : orthogonalGroup (Fin 2) ℝ ↦
        (orthogonalComplexMatrix g : Matrix (Fin 2) (Fin 2) ℂ)) 1 X) :
    ι rotationTangent = gl2RotationGenerator := by
  have hsm : MDifferentiableAt (Unitary.model (Matrix (Fin 2) (Fin 2) ℝ))
      𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (fun g : orthogonalGroup (Fin 2) ℝ ↦
        (orthogonalComplexMatrix g : Matrix (Fin 2) (Fin 2) ℂ)) 1 := by
    let L : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
      (Complex.ofRealAm.mapMatrix (m := Fin 2)).toLinearMap.toContinuousLinearMap
    have hL : (fun g : orthogonalGroup (Fin 2) ℝ ↦
        (orthogonalComplexMatrix g : Matrix (Fin 2) (Fin 2) ℂ)) = L ∘ Subtype.val :=
      funext coe_orthogonalComplexMatrix
    rw [hL]
    exact (L.contMDiff.comp Unitary.contMDiff_val).mdifferentiable (by simp) 1
  rw [hι]
  refine (hasDerivAt_comp_orthogonalRotation hsm).unique ?_
  have h : (fun θ : ℝ ↦ (orthogonalComplexMatrix (orthogonalRotation θ) :
      Matrix (Fin 2) (Fin 2) ℂ)) = fun θ ↦ (Real.cos θ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (Real.sin θ : ℂ) • gl2RotationGenerator := by
    funext θ
    rw [coe_orthogonalComplexMatrix, coe_orthogonalRotation, gl2RotationGenerator_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [h]
  simpa using ((Real.hasDerivAt_cos 0).ofReal_comp.smul_const
    (1 : Matrix (Fin 2) (Fin 2) ℂ)).fun_add
      ((Real.hasDerivAt_sin 0).ofReal_comp.smul_const gl2RotationGenerator)

/-- **Compatible modules have compact weights.** If `ι` is the differential at `1` of the inclusion
of `O(2)` in the complex matrices and `M` is compatible with `ι`, then `M` is spanned by its compact
weight spaces, and `H_c` acts on that of weight `ℓ` by `ℓ`. -/
theorem IsCompatible.hasCompactWeights (hM : M.IsCompatible ι)
    (hι : ∀ X, ι X = mfderiv (Unitary.model (Matrix (Fin 2) (Fin 2) ℝ))
      𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
      (fun g : orthogonalGroup (Fin 2) ℝ ↦
        (orthogonalComplexMatrix g : Matrix (Fin 2) (Fin 2) ℂ)) 1 X) :
    M.HasCompactWeights where
  lie_compactCartanH {ℓ v} hv := by
    have hJ : ⁅gl2RotationGenerator, v⁆ = (I * ℓ) • v := by
      refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 (fun f ↦ ?_) |> sub_eq_zero.1
      rw [map_sub, sub_eq_zero, ← apply_rotationTangent hι, ← hM.mfderiv_apply f v]
      refine (hasDerivAt_comp_orthogonalRotation
        ((hM.contMDiff f v).mdifferentiable (by simp) 1)).unique ?_
      simp only [ρ_orthogonalRotation_of_mem_compactWeightSpace hv, map_smul]
      have h1 : HasDerivAt (fun θ : ℝ ↦ (ℓ : ℂ) * (θ * I)) (ℓ * (1 * I)) 0 :=
        (ofRealCLM.hasDerivAt.mul_const I).const_mul _
      simpa [mul_comm] using h1.cexp.smul_const (f v)
    rw [compactCartanH_eq, smul_lie, hJ, smul_smul]
    congr 1
    linear_combination (-(ℓ : ℂ)) * I_sq
  iSup_compactWeightSpace_eq_top := by
    refine eq_top_iff.2 fun v _ ↦ ?_
    obtain ⟨σ, hσ, hv⟩ := (Representation.isGFinite_iff_exists_subrepresentation _ _).1
      (M.isGFinite v)
    let τ : Representation ℂ (Unit → Circle) σ.toSubmodule :=
      σ.toRepresentation.comp (circleRotation.comp (Pi.evalMonoidHom _ ()))
    have hτ (f : Module.Dual ℂ σ.toSubmodule) (w : σ.toSubmodule) :
        Continuous fun t ↦ f (τ t w) := by
      obtain ⟨F, hF⟩ := f.exists_extend
      have h : (fun t ↦ f (τ t w)) =
          (fun g ↦ F (M.ρ g w)) ∘ circleRotation ∘ fun t : Unit → Circle ↦ t () := by
        funext t
        rw [← hF]
        rfl
      rw [h]
      exact (hM.contMDiff F w).continuous.comp
        (continuous_circleRotation.comp (continuous_apply _))
    obtain ⟨b, a, hb⟩ :=
      Representation.exists_basis_apply_eq_prod_zpow_smul_of_continuous τ hτ
    have hmem (j) : (b j : V) ∈ M.compactWeightSpace (a j ()) := by
      refine mem_compactWeightSpace_iff.2 fun g hg ↦ ?_
      obtain ⟨z, hz, rfl⟩ := exists_circleRotation_eq hg
      have := congrArg (Subtype.val) (hb (fun _ ↦ z) j)
      simpa [τ, hz] using this
    have hspan : (⟨v, hv⟩ : σ.toSubmodule) ∈ Submodule.span ℂ (Set.range b) := by
      rw [b.span_eq]
      exact Submodule.mem_top
    have : Submodule.span ℂ (Set.range b) ≤
        (⨆ ℓ, M.compactWeightSpace ℓ).comap σ.toSubmodule.subtype := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact Submodule.mem_iSup_of_mem _ (hmem j)
    exact this hspan

end GKModule

end TauCeti
