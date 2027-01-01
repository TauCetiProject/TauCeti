/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Unitary.Orthogonal.Complex
public import TauCeti.Geometry.Lie.Subgroup.Unitary.Orthogonal.Rotation
public import TauCeti.RepresentationTheory.GKModule.Compatible
public import TauCeti.RepresentationTheory.GL2.CompactWeight.Compatible
public import TauCeti.RepresentationTheory.GL2.CompactWeight.WeightSpace.Basic
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.FinTwo.Circle
import TauCeti.RepresentationTheory.Compact.Commutative

/-!
# Compatible `(𝔤𝔩₂(ℂ), O(2))`-modules have compact weights

Let `M` be a `(𝔤𝔩₂(ℂ), O(2))`-module that is compatible with the differentiated inclusion
`Lie O(2) → 𝔤𝔩₂(ℂ)`, `TauCeti.orthogonalLieInclusion (Fin 2)` (`TauCeti.GKModule.IsCompatible`): the
action of `O(2)` is smooth, and its differential at `1` is the action of `Lie O(2) ⊆ 𝔤𝔩₂(ℂ)`. Then
`M` is spanned by its compact weight spaces, and `H_c` acts on that of weight `ℓ` by `ℓ`, that is,
`M.HasCompactWeights`.

* Every vector lies in a finite-dimensional `O(2)`-stable subspace. The circle `S¹` acts on it
  through the rotations (`TauCeti.circleRotation`), continuously, so it is a sum of characters
  `z ↦ z ^ ℓ` of `S¹` (`Representation.le_iSup_weightSpace_zpow_of_continuous`).
* On the compact weight space of `ℓ` the rotation `r_θ = exp(θJ)` acts by `e^{iℓθ}`. Its derivative
  at `θ = 0` is on the one hand `iℓ`, and on the other hand, by compatibility, the action of
  `J = i H_c`.

## Main results

* `TauCeti.GKModule.IsCompatible.iSup_compactWeightSpace_eq_top`: a compatible module is spanned
  by its compact weight spaces; this holds for every `ι : Lie O(2) → 𝔤𝔩₂(ℂ)`.
* `TauCeti.GKModule.IsCompatible.lie_compactCartanH`: `H_c` acts on the compact weight space of
  weight `ℓ` by `ℓ`.
* `TauCeti.GKModule.IsCompatible.hasCompactWeights`: a compatible module has compact weights.
* `TauCeti.GKModule.constr_orthogonalRep_weightVector`: if `w ℓ` has weight `ℓ` and
  `A w_ℓ = (-1) ^ δ w_{-ℓ}`, then the linear map `v_j ↦ w j` commutes with the action of `O(2)` at
  the vector `v_ℓ`, for the twist by `det ^ δ` of the action on the compact weights.
* `TauCeti.CompactWeightModule.weightVector_mem_compactWeightSpace`: in a module of compact weight
  vectors, `v_ℓ` has compact weight `ℓ`.
* `TauCeti.CompactWeightModule.finrank_compactWeightSpace`: in such a module the compact weights
  have multiplicity one.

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

/-- On a compatible `(𝔤𝔩₂(ℂ), O(2))`-module, `H_c` acts on the compact weight space of weight `ℓ`
by `ℓ`. -/
theorem IsCompatible.lie_compactCartanH (hM : M.IsCompatible (orthogonalLieInclusion (Fin 2)))
    {ℓ : ℤ} {v : V} (hv : v ∈ M.compactWeightSpace ℓ) :
    ⁅compactCartanH, v⁆ = (ℓ : ℂ) • v := by
  have hJ : ⁅gl2RotationGenerator, v⁆ = (I * ℓ) • v := by
    refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 (fun f ↦ ?_) |> sub_eq_zero.1
    rw [map_sub, sub_eq_zero, ← orthogonalLieInclusion_orthogonalRotationTangent,
      ← hM.mfderiv_apply f v]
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
  -- the circle acts through the rotations, and its weight spaces are the compact weight spaces
  let ρ : Representation ℂ Circle V := M.ρ.comp circleRotation
  have hW (z : Circle) : σ.toSubmodule ≤ σ.toSubmodule.comap (ρ z) :=
    fun _ hw ↦ σ.apply_mem_toSubmodule _ hw
  have hspace (ℓ : ℤ) : ρ.weightSpace (Circle.coeHom.comp (zpowGroupHom ℓ)) ≤
      M.compactWeightSpace ℓ := fun w hw ↦ mem_compactWeightSpace_iff.2 fun g hg ↦ by
    obtain ⟨z, hz, rfl⟩ := exists_circleRotation_eq hg
    simpa [ρ, ← hz] using Representation.mem_weightSpace_coeHom_comp_zpowGroupHom.1 hw z
  refine iSup_mono hspace (ρ.le_iSup_weightSpace_zpow_of_continuous hW (fun f w ↦ ?_) hv)
  obtain ⟨F, rfl⟩ := f.exists_extend
  refine ((hM.contMDiff F w).continuous.comp continuous_circleRotation).congr fun z ↦ ?_
  simp only [ρ, Function.comp_apply, Representation.subrepresentation_apply, LinearMap.comp_apply,
    Submodule.subtype_apply, LinearMap.coe_restrict_apply, MonoidHom.comp_apply]

/-- **Compatible modules have compact weights**: a compatible `(𝔤𝔩₂(ℂ), O(2))`-module is spanned by
its compact weight spaces, and `H_c` acts on that of weight `ℓ` by `ℓ`. -/
theorem IsCompatible.hasCompactWeights (hM : M.IsCompatible (orthogonalLieInclusion (Fin 2))) :
    M.HasCompactWeights :=
  ⟨hM.lie_compactCartanH, hM.iSup_compactWeightSpace_eq_top⟩

open CompactWeightModule in
/-- **Equivariance at a weight vector.** Let `w` be a family of vectors such that, for a given `ℓ`,
the vector `w ℓ` has weight `ℓ` and `A w_ℓ = (-1) ^ δ w_{-ℓ}`. Then the linear map sending each
weight vector `v_j` to `w j` carries the twist by `det ^ δ` of the action of `O(2)` on the compact
weights to its action on `M`, at the vector `v_ℓ`. -/
theorem constr_orthogonalRep_weightVector {k μ : ℂ} {δ : ZMod 2} {w : ℤ → V} {ℓ : ℤ}
    (hw : w ℓ ∈ M.compactWeightSpace ℓ)
    (hA : M.ρ (orthogonalDiagonalReflection ℝ 1) (w ℓ) = ((-1 : ℂ) ^ δ.val) • w (-ℓ))
    (g : orthogonalGroup (Fin 2) ℝ) :
    (weightBasis k μ).constr ℂ w (((orthogonalSign g : ℂ) ^ δ.val) •
        orthogonalRep k μ g (weightVector k μ ℓ)) = M.ρ g (w ℓ) := by
  simp only [constr_weightVector, map_smul, orthogonalRep_weightVector]
  rcases det_eq_one_or_neg_one_of_mem_orthogonalGroup g.property with hg | hg
  · rw [orthogonalSign_of_det_eq_one hg, mem_compactWeightSpace_iff.1 hw g hg]
    simp
  · obtain ⟨r, hr, rfl⟩ := exists_eq_mul_orthogonalDiagonalReflection hg 1
    rw [orthogonalSign_of_det_eq_neg_one hg, map_mul, mul_apply_eq_comp,
      mem_compactWeightSpace_iff.1 (ρ_orthogonalDiagonalReflection_mem_compactWeightSpace hw) r hr,
      hA, orthogonalPhase_mul, smul_comm]
    simp

end GKModule

namespace CompactWeightModule

/-- The weight vector `v_ℓ` has compact weight `ℓ` in every `(𝔤𝔩₂(ℂ), O(2))`-module `P` on a Lie
submodule of `TauCeti.CompactWeightModule k μ` on which `O(2)` acts by the twist by `det^δ` of
`TauCeti.CompactWeightModule.orthogonalRep k μ`. -/
theorem weightVector_mem_compactWeightSpace {k μ : ℂ} {δ : ZMod 2} {ℓ : ℤ}
    {N : LieSubmodule ℂ (Matrix (Fin 2) (Fin 2) ℂ) (CompactWeightModule k μ)}
    {P : GKModule (orthogonalAd (Fin 2)) N}
    (hP : ∀ g (v : N), (P.ρ g v : CompactWeightModule k μ) =
      ((orthogonalSign g : ℂ) ^ δ.val) • orthogonalRep k μ g v)
    (hℓ : weightVector k μ ℓ ∈ N) : ⟨weightVector k μ ℓ, hℓ⟩ ∈ P.compactWeightSpace ℓ := by
  refine GKModule.mem_compactWeightSpace_iff.2 fun g hg ↦ Subtype.ext ?_
  rw [hP, orthogonalRep_weightVector, orthogonalSign_of_det_eq_one hg]
  simp

/-- **The compact weights have multiplicity one** in every `(𝔤𝔩₂(ℂ), O(2))`-module `P` on a Lie
submodule `N` of `TauCeti.CompactWeightModule k μ` on which `O(2)` acts by the twist by `det^δ` of
`TauCeti.CompactWeightModule.orthogonalRep k μ`, and they are the `ℓ` with `v_ℓ ∈ N`. -/
theorem finrank_compactWeightSpace {k μ : ℂ} {δ : ZMod 2}
    {N : LieSubmodule ℂ (Matrix (Fin 2) (Fin 2) ℂ) (CompactWeightModule k μ)}
    {P : GKModule (orthogonalAd (Fin 2)) N}
    (hP : ∀ g (v : N), (P.ρ g v : CompactWeightModule k μ) =
      ((orthogonalSign g : ℂ) ^ δ.val) • orthogonalRep k μ g v)
    (ℓ : ℤ) [Decidable (weightVector k μ ℓ ∈ N)] :
    Module.finrank ℂ (P.compactWeightSpace ℓ) = if weightVector k μ ℓ ∈ N then 1 else 0 := by
  have hmul {v : N} (hv : v ∈ P.compactWeightSpace ℓ) :
      (v : CompactWeightModule k μ) = equivFinsupp k μ v ℓ • weightVector k μ ℓ := by
    refine eq_smul_weightVector_of_lie_compactCartanH ?_
    rw [← LieSubmodule.coe_bracket,
      (isCompatible_of_coe_ρ_apply_eq hP).lie_compactCartanH hv, LieSubmodule.coe_smul]
  split_ifs with h
  · have hspan : P.compactWeightSpace ℓ = ℂ ∙ (⟨weightVector k μ ℓ, h⟩ : N) :=
      le_antisymm
        (fun v hv ↦ Submodule.mem_span_singleton.2 ⟨_, Subtype.ext (hmul hv).symm⟩)
        ((Submodule.span_singleton_le_iff_mem _ _).2 (weightVector_mem_compactWeightSpace hP h))
    rw [hspan, finrank_span_singleton fun h0 ↦ weightVector_ne_zero ℓ (congrArg Subtype.val h0)]
  · have hbot : P.compactWeightSpace ℓ = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun v hv ↦ Subtype.ext ?_
      have hc : equivFinsupp k μ v ℓ = 0 := by
        by_contra hc
        exact h (weightVector_mem_of_mem v.property hc)
      rw [hmul hv, hc, zero_smul, LieSubmodule.coe_zero]
    rw [hbot, finrank_bot]

end CompactWeightModule

end TauCeti
