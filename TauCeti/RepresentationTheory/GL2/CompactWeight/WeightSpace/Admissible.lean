/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GL2.CompactWeight.WeightSpace.Compatible
import TauCeti.RepresentationTheory.Admissible.Quotient

/-!
# The compact weight spaces of an admissible module

The compact weight spaces of an admissible `(𝔤𝔩₂(ℂ), O(2))`-module are finite-dimensional. This is
Frobenius reciprocity for the subgroup `SO(2)` of `O(2)`, made explicit with the modules
`TauCeti.CompactWeightModule` of compact weights: a vector `v` of weight `ℓ` gives, for each sign
`(-1) ^ δ`, an `O(2)`-equivariant map from the twist by `det ^ δ` of the compact weights that sends
the weight vectors `v_ℓ` and `v_{-ℓ}` to `v` and `(-1) ^ δ A v`, where `A = diag(1, -1)`. The
sum of the two maps sends `v_ℓ` to `2 v`, also when `ℓ = 0`. The vector `v_ℓ` lies in a
finite-dimensional subrepresentation, on which the equivariant maps to an admissible module form a
finite-dimensional space.

## Main results

* `TauCeti.GKModule.constr_orthogonalRep_weightVector`: a family of weight vectors on which `A` acts
  as on the compact weights defines an `O(2)`-equivariant map.
* `Representation.HasFiniteMultiplicities.finiteDimensional_compactWeightSpace`: the compact weight
  spaces of an admissible module are finite-dimensional.

## References

* A. W. Knapp, *Local Langlands correspondence: the Archimedean case*, in *Motives*, Proc. Sympos.
  Pure Math. 55, part 2, Amer. Math. Soc., 1994, pp. 393–410, §2, pp. 398–400.
-/

public section

noncomputable section

open Complex Matrix Representation

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

namespace GKModule

open CompactWeightModule

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule (Matrix (Fin 2) (Fin 2) ℂ) V]
  [LieModule ℂ (Matrix (Fin 2) (Fin 2) ℂ) V] {M : GKModule (orthogonalAd (Fin 2)) V}

/-- **The `O(2)`-equivariant map given by a family of weight vectors.** Let `w` be a family of
vectors such that, for a given `ℓ`, the vector `w ℓ` has weight `ℓ` and `A w_ℓ = (-1) ^ δ w_{-ℓ}`.
Then the linear map sending each weight vector `v_j` to `w j` carries the twist by `det ^ δ` of the
action of `O(2)` on the compact weights to its action on `M`, at the vector `v_ℓ`. -/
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

/-- A vector `v` of weight `ℓ` is, up to the image of `A v` when `ℓ = 0`, the image of `v_ℓ` under
an equivariant map from the twist by `det ^ δ` of the compact weights. -/
private theorem exists_intertwiningMap_signTwist (M : GKModule (orthogonalAd (Fin 2)) V)
    (δ : ZMod 2) {ℓ : ℤ} {v : V} (hv : v ∈ M.compactWeightSpace ℓ) :
    ∃ f : IntertwiningMap (signTwist (⊤ : GKSubmodule (gkModule 0 0)) δ).ρ M.ρ,
      f ⟨weightVector 0 0 ℓ, GKSubmodule.mem_top _⟩ = v +
        ((-1 : ℂ) ^ δ.val) • if ℓ = -ℓ then M.ρ (orthogonalDiagonalReflection ℝ 1) v else 0 := by
  let A := M.ρ (orthogonalDiagonalReflection ℝ 1)
  let w (j : ℤ) : V := (if j = ℓ then v else 0) + ((-1 : ℂ) ^ δ.val) • if j = -ℓ then A v else 0
  have hw (j : ℤ) : w j ∈ M.compactWeightSpace j := by
    refine add_mem ?_ (Submodule.smul_mem _ _ ?_)
    · split_ifs with h
      exacts [h ▸ hv, zero_mem _]
    · split_ifs with h
      exacts [h ▸ ρ_orthogonalDiagonalReflection_mem_compactWeightSpace hv, zero_mem _]
  have hA (j : ℤ) : A (w j) = ((-1 : ℂ) ^ δ.val) • w (-j) := by
    have h1 : ((-1 : ℂ) ^ δ.val) * ((-1 : ℂ) ^ δ.val) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    simp only [w, map_add, map_smul, smul_add, smul_smul, h1, one_smul, apply_ite A, map_zero,
      neg_eq_iff_eq_neg, A, ρ_orthogonalDiagonalReflection_ρ_orthogonalDiagonalReflection]
    rw [add_comm, neg_neg]
  let P : GKSubmodule (gkModule 0 0) := ⊤
  let F := (weightBasis 0 0).constr ℂ w
  have hF (g : orthogonalGroup (Fin 2) ℝ) (x : CompactWeightModule 0 0) :
      F (((orthogonalSign g : ℂ) ^ δ.val) • orthogonalRep 0 0 g x) = M.ρ g (F x) := by
    refine LinearMap.congr_fun ((weightBasis 0 0).ext (f₁ := F ∘ₗ
      (((orthogonalSign g : ℂ) ^ δ.val) • orthogonalRep 0 0 g)) (f₂ := M.ρ g ∘ₗ F) fun j ↦ ?_) x
    simpa [F] using constr_orthogonalRep_weightVector (k := 0) (μ := 0) (hw j) (hA j) g
  refine ⟨⟨F ∘ₗ P.toLieSubmodule.toSubmodule.subtype, fun g ↦ LinearMap.ext fun x ↦ ?_⟩, ?_⟩
  · exact (congrArg F (signTwist_ρ_apply_coe P δ g x)).trans (hF g x)
  · refine (constr_weightVector w ℓ).trans ?_
    simp [w, A]

/-- **The compact weight spaces of an admissible module are finite-dimensional.** -/
theorem _root_.Representation.HasFiniteMultiplicities.finiteDimensional_compactWeightSpace
    (hM : M.ρ.HasFiniteMultiplicities) (ℓ : ℤ) : FiniteDimensional ℂ (M.compactWeightSpace ℓ) := by
  have key (δ : ZMod 2) : ∃ E : Submodule ℂ V, FiniteDimensional ℂ E ∧
      ∀ f : IntertwiningMap (signTwist (⊤ : GKSubmodule (gkModule 0 0)) δ).ρ M.ρ,
        f ⟨weightVector 0 0 ℓ, GKSubmodule.mem_top _⟩ ∈ E := by
    obtain ⟨U, hU, hℓU⟩ := exists_finiteDimensional_subrepresentation_of_finset
      {(⟨weightVector 0 0 ℓ, GKSubmodule.mem_top _⟩ :
        (⊤ : GKSubmodule (gkModule 0 0)).toLieSubmodule)}
      fun v _ ↦ (signTwist (⊤ : GKSubmodule (gkModule 0 0)) δ).isGFinite v
    obtain ⟨E, hE, hfE⟩ := hM.exists_finiteDimensional_forall_apply_mem U.toRepresentation
    exact ⟨E, hE, fun f ↦ by
      simpa using hfE (f.comp U.subtype) ⟨_, hℓU _ (Finset.mem_singleton_self _)⟩⟩
  obtain ⟨E₀, _, h₀⟩ := key 0
  obtain ⟨E₁, _, h₁⟩ := key 1
  refine Submodule.finiteDimensional_of_le (S₂ := E₀ ⊔ E₁) fun v hv ↦ ?_
  obtain ⟨f₀, hf₀⟩ := M.exists_intertwiningMap_signTwist 0 hv
  obtain ⟨f₁, hf₁⟩ := M.exists_intertwiningMap_signTwist 1 hv
  have h : (2 : ℂ) • v ∈ E₀ ⊔ E₁ := by
    convert Submodule.add_mem_sup (h₀ f₀) (h₁ f₁) using 1
    rw [hf₀, hf₁, ZMod.val_zero, ZMod.val_one]
    module
  exact ((E₀ ⊔ E₁).smul_mem_iff two_ne_zero).1 h

end GKModule

end TauCeti
