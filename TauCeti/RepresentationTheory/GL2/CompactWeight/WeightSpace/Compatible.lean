/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Unitary.Orthogonal.Rotation
public import TauCeti.RepresentationTheory.GKModule.Compatible
public import TauCeti.RepresentationTheory.GL2.CompactWeight.WeightSpace.Basic
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.FinTwo.Circle
import TauCeti.RepresentationTheory.Compact.Commutative

/-!
# Compatible `(𝔤𝔩₂(ℂ), O(2))`-modules have compact weights

Let `M` be a `(𝔤𝔩₂(ℂ), O(2))`-module that is compatible with the differentiated inclusion
`ι : Lie O(2) → 𝔤𝔩₂(ℂ)` (`TauCeti.GKModule.IsCompatible`): the action of `O(2)` is smooth, and its
differential at `1` is the action of `Lie O(2)` through `ι`. Then `M` is spanned by its compact
weight spaces, and `H_c` acts on that of weight `ℓ` by `ℓ`, that is, `M.HasCompactWeights`.

* Every vector lies in a finite-dimensional `O(2)`-stable subspace. The circle `S¹` acts on it
  through the rotations (`TauCeti.circleRotation`), continuously, so it is a sum of characters
  `z ↦ z ^ ℓ` of `S¹` (`Representation.exists_basis_apply_eq_prod_zpow_smul_of_continuous`).
* On the compact weight space of `ℓ` the rotation `r_θ = exp(θJ)` acts by `e^{iℓθ}`. Its derivative
  at `θ = 0` is on the one hand `iℓ`, and on the other hand, by compatibility, the action of
  `J = i H_c`.

The map `ι` is specified by the hypothesis that it is the differential at `1` of the map
`g ↦ TauCeti.orthogonalComplexMatrix g` from `O(2)` to the complex matrices. This determines `ι`.

## Main results

* `TauCeti.GKModule.IsCompatible.iSup_compactWeightSpace_eq_top`: a compatible module is spanned
  by its compact weight spaces; this needs no hypothesis on `ι`.
* `TauCeti.GKModule.IsCompatible.lie_compactCartanH`: `H_c` acts on the compact weight space of
  weight `ℓ` by `ℓ`.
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

namespace GKModule

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule (Matrix (Fin 2) (Fin 2) ℂ) V]
  [LieModule ℂ (Matrix (Fin 2) (Fin 2) ℂ) V] {M : GKModule (orthogonalAd (Fin 2)) V}
  {ι : GroupLieAlgebra (Unitary.model (Matrix (Fin 2) (Fin 2) ℝ)) (orthogonalGroup (Fin 2) ℝ) →ₗ[ℝ]
    Matrix (Fin 2) (Fin 2) ℂ}

/-- The differentiated inclusion `Lie O(2) → 𝔤𝔩₂(ℂ)` sends the tangent vector of the rotations to
`J`. -/
private theorem apply_orthogonalRotationTangent
    (hι : ∀ X, ι X = mfderiv (Unitary.model (Matrix (Fin 2) (Fin 2) ℝ))
      𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
      (fun g : orthogonalGroup (Fin 2) ℝ ↦
        (orthogonalComplexMatrix g : Matrix (Fin 2) (Fin 2) ℂ)) 1 X) :
    ι orthogonalRotationTangent = gl2RotationGenerator := by
  have hsm : MDifferentiableAt (Unitary.model (Matrix (Fin 2) (Fin 2) ℝ))
      𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (fun g : orthogonalGroup (Fin 2) ℝ ↦
        (orthogonalComplexMatrix g : Matrix (Fin 2) (Fin 2) ℂ)) 1 := by
    let L : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
      (Complex.ofRealAm.mapMatrix (m := Fin 2)).toLinearMap.toContinuousLinearMap
    have hL : (fun g : orthogonalGroup (Fin 2) ℝ ↦
        (orthogonalComplexMatrix g : Matrix (Fin 2) (Fin 2) ℂ)) = L ∘ Subtype.val := by
      funext g
      simp [L, coe_orthogonalComplexMatrix]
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

/-- If `ι` is the differential at `1` of the inclusion of `O(2)` in the complex matrices and `M`
is compatible with `ι`, then `H_c` acts on the compact weight space of weight `ℓ` by `ℓ`. -/
theorem IsCompatible.lie_compactCartanH (hM : M.IsCompatible ι)
    (hι : ∀ X, ι X = mfderiv (Unitary.model (Matrix (Fin 2) (Fin 2) ℝ))
      𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
      (fun g : orthogonalGroup (Fin 2) ℝ ↦
        (orthogonalComplexMatrix g : Matrix (Fin 2) (Fin 2) ℂ)) 1 X)
    {ℓ : ℤ} {v : V} (hv : v ∈ M.compactWeightSpace ℓ) :
    ⁅compactCartanH, v⁆ = (ℓ : ℂ) • v := by
  have hJ : ⁅gl2RotationGenerator, v⁆ = (I * ℓ) • v := by
    refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 (fun f ↦ ?_) |> sub_eq_zero.1
    rw [map_sub, sub_eq_zero, ← apply_orthogonalRotationTangent hι, ← hM.mfderiv_apply f v]
    refine (hasDerivAt_comp_orthogonalRotation
      ((hM.contMDiff f v).mdifferentiable (by simp) 1)).unique ?_
    simp only [ρ_orthogonalRotation_of_mem_compactWeightSpace hv, map_smul]
    have h1 : HasDerivAt (fun θ : ℝ ↦ (ℓ : ℂ) * (θ * I)) (ℓ * (1 * I)) 0 :=
      (ofRealCLM.hasDerivAt.mul_const I).const_mul _
    simpa [mul_comm] using h1.cexp.smul_const (f v)
  rw [compactCartanH_eq, smul_lie, hJ, smul_smul]
  congr 1
  linear_combination (-(ℓ : ℂ)) * I_sq

/-- A `(𝔤𝔩₂(ℂ), O(2))`-module compatible with some `ι` is spanned by its compact weight spaces:
each vector lies in a finite-dimensional `O(2)`-stable subspace, on which the circle of rotations
acts continuously, hence as a sum of characters. -/
theorem IsCompatible.iSup_compactWeightSpace_eq_top (hM : M.IsCompatible ι) :
    ⨆ ℓ, M.compactWeightSpace ℓ = ⊤ := by
  refine eq_top_iff.2 fun v _ ↦ ?_
  obtain ⟨σ, hσ, hv⟩ := (Representation.isGFinite_iff_exists_subrepresentation _ _).1
    (M.isGFinite v)
  let τ : Representation ℂ (Unit → Circle) σ.toSubmodule :=
    σ.toRepresentation.comp (circleRotation.comp (Pi.evalMonoidHom _ ()))
  have hτv (t : Unit → Circle) (w : σ.toSubmodule) :
      (τ t w : V) = M.ρ (circleRotation (t ())) w := by
    simp only [τ, MonoidHom.coe_comp, Function.comp_apply, Pi.evalMonoidHom_apply]
    exact (Subrepresentation.toRepresentation_apply_coe.1 rfl).symm
  have hτ (f : Module.Dual ℂ σ.toSubmodule) (w : σ.toSubmodule) :
      Continuous fun t ↦ f (τ t w) := by
    obtain ⟨F, hF⟩ := f.exists_extend
    have h : (fun t ↦ f (τ t w)) =
        (fun g ↦ F (M.ρ g w)) ∘ circleRotation ∘ fun t : Unit → Circle ↦ t () := by
      funext t
      rw [← hF, LinearMap.comp_apply, Submodule.subtype_apply, hτv, Function.comp_apply,
        Function.comp_apply]
    rw [h]
    exact (hM.contMDiff F w).continuous.comp
      (continuous_circleRotation.comp (continuous_apply _))
  obtain ⟨b, a, hb⟩ :=
    Representation.exists_basis_apply_eq_prod_zpow_smul_of_continuous τ hτ
  have hmem (j) : (b j : V) ∈ M.compactWeightSpace (a j ()) := by
    refine mem_compactWeightSpace_iff.2 fun g hg ↦ ?_
    obtain ⟨z, hz, rfl⟩ := exists_circleRotation_eq hg
    rw [← hz]
    simpa [hτv] using congrArg Subtype.val (hb (fun _ ↦ z) j)
  have hspan : (⟨v, hv⟩ : σ.toSubmodule) ∈ Submodule.span ℂ (Set.range b) := by
    rw [b.span_eq]
    exact Submodule.mem_top
  have : Submodule.span ℂ (Set.range b) ≤
      (⨆ ℓ, M.compactWeightSpace ℓ).comap σ.toSubmodule.subtype := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact Submodule.mem_iSup_of_mem _ (hmem j)
  exact this hspan

/-- **Compatible modules have compact weights.** If `ι` is the differential at `1` of the inclusion
of `O(2)` in the complex matrices and `M` is compatible with `ι`, then `M` is spanned by its compact
weight spaces, and `H_c` acts on that of weight `ℓ` by `ℓ`. -/
theorem IsCompatible.hasCompactWeights (hM : M.IsCompatible ι)
    (hι : ∀ X, ι X = mfderiv (Unitary.model (Matrix (Fin 2) (Fin 2) ℝ))
      𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
      (fun g : orthogonalGroup (Fin 2) ℝ ↦
        (orthogonalComplexMatrix g : Matrix (Fin 2) (Fin 2) ℂ)) 1 X) :
    M.HasCompactWeights :=
  ⟨hM.lie_compactCartanH hι, hM.iSup_compactWeightSpace_eq_top⟩

end GKModule

end TauCeti
