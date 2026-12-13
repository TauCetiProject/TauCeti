/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Torus
public import TauCeti.RepresentationTheory.SU2.LieGroup

/-!
# The maximal torus of the Lie group `SU(2)`

Let `G = SU(2)` be the Lie group `TauCeti.GLSpecialUnitary (Fin 2) ℂ`, with its native Lie
algebra of left-invariant derivations, and let `T` be its diagonal torus
`{diag(e^{is}, e^{-is})}` (`TauCeti.SU2.nativeTorus`), the image of the maximal torus
`TauCeti.SU2.torus` of the matrix group. This file proves that `T` is a maximal torus of the Lie
group `G` in the sense of `TauCeti.Lie.IsMaximalTorus`
(`TauCeti.SU2.isMaximalTorus_nativeTorus`).

`T` is the one-parameter subgroup of `X = diag(i, -i)` (`TauCeti.SU2.torusGenerator`): its
elements are the `exp(s X)` (`TauCeti.SU2.mem_nativeTorus_iff_exists_lieExp`). This one-parameter
subgroup is continuous and has period `2π`, so `T` is compact and connected. A commutative
subgroup of `G` containing `T` corresponds to a commutative subgroup of the matrix group containing
`TauCeti.SU2.torus`, which is its own centralizer (`TauCeti.SU2.eq_torus_of_isMulCommutative`), so
`T` is maximal. Finally `X` lies in the Lie algebra `𝔱` of `T`, and spans it: an element of `𝔱`
commutes with `X`, and the cross product with `X` vanishes only on its multiples, the vectors
linearly dependent with it.

## Main definitions

* `TauCeti.SU2.nativeTorus`: the diagonal torus of the Lie group `SU(2)`.

## Main results

* `TauCeti.SU2.mem_nativeTorus_iff_exists_lieExp`: the diagonal torus is the one-parameter
  subgroup of `X = diag(i, -i)`.
* `TauCeti.SU2.isMaximalTorus_nativeTorus`: the diagonal torus is a maximal torus.
* `TauCeti.SU2.torusGenerator_mem_lieSubalgebraOfSubgroup_nativeTorus`: `X = diag(i, -i)` lies in
  the Lie algebra `𝔱` of the torus.
* `TauCeti.SU2.toSubmodule_lieSubalgebraOfSubgroup_nativeTorus`: `𝔱` is the line through `X`.

## References

* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Springer GTM 98 (1985),
  Chapter IV, Section 1.
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold

namespace TauCeti

namespace SU2

-- Use the operator-norm topology under which `GL(2, ℂ)` and `SU(2)` are Lie groups, as in
-- `TauCeti.RepresentationTheory.SU2.LieGroup`.
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
  TauCeti.normedAlgebraRatOfReal
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

open scoped Matrix.Norms.Operator

open Lie

/-- The diagonal torus `{diag(z, z⁻¹) : |z| = 1}` of the Lie group `SU(2)`, the special unitary
subgroup of `GL(2, ℂ)`: the image of the maximal torus `TauCeti.SU2.torus` of the matrix group
`SU(2)` under the identification `TauCeti.GLSpecialUnitary.continuousMulEquiv`. -/
def nativeTorus : Subgroup (GLSpecialUnitary (Fin 2) ℂ) :=
  torus.map (GLSpecialUnitary.continuousMulEquiv (Fin 2) ℂ).symm.toMonoidHom

/-- The diagonal torus of the Lie group `SU(2)` is the image of the torus of the matrix group. -/
theorem nativeTorus_eq_map :
    nativeTorus = torus.map (GLSpecialUnitary.continuousMulEquiv (Fin 2) ℂ).symm.toMonoidHom :=
  (rfl)

/-- An element of the Lie group `SU(2)` lies in its diagonal torus exactly when the corresponding
element of the matrix group lies in `TauCeti.SU2.torus`. -/
@[simp]
theorem mem_nativeTorus_iff {g : GLSpecialUnitary (Fin 2) ℂ} :
    g ∈ nativeTorus ↔ GLSpecialUnitary.continuousMulEquiv (Fin 2) ℂ g ∈ torus :=
  Subgroup.mem_map_equiv

/-- The one-parameter subgroup of `diag(i, -i)` lies in the diagonal torus. -/
theorem lieExp_smul_torusGenerator_mem_nativeTorus (s : ℝ) :
    lieExp (s • torusGenerator) ∈ nativeTorus := by
  rw [lieExp_smul_torusGenerator, mem_nativeTorus_iff,
    ContinuousMulEquiv.apply_symm_apply]
  exact torusExp_mem_torus s

/-- **The diagonal torus is the one-parameter subgroup of `diag(i, -i)`**: its elements are the
`exp(s diag(i, -i)) = diag(e^{is}, e^{-is})`. -/
theorem mem_nativeTorus_iff_exists_lieExp {g : GLSpecialUnitary (Fin 2) ℂ} :
    g ∈ nativeTorus ↔ ∃ s : ℝ, lieExp (s • torusGenerator) = g := by
  refine ⟨fun hg ↦ ?_, ?_⟩
  · obtain ⟨θ, hθ⟩ := mem_torus_iff_exists_torusExp.mp (mem_nativeTorus_iff.mp hg)
    exact ⟨θ, by rw [lieExp_smul_torusGenerator, ← hθ, ContinuousMulEquiv.symm_apply_apply]⟩
  · rintro ⟨s, rfl⟩
    exact lieExp_smul_torusGenerator_mem_nativeTorus s

/-- The diagonal torus is the range of the one-parameter subgroup of `diag(i, -i)`. -/
theorem coe_nativeTorus :
    (nativeTorus : Set (GLSpecialUnitary (Fin 2) ℂ)) =
      range fun s : ℝ ↦ lieExp (s • torusGenerator) :=
  Set.ext fun _ ↦ mem_nativeTorus_iff_exists_lieExp

/-- The one-parameter subgroup of `diag(i, -i)` has period `2π`. -/
private theorem periodic_lieExp_smul_torusGenerator :
    Function.Periodic (fun s : ℝ ↦ lieExp (s • torusGenerator)) (2 * Real.pi) := fun s ↦ by
  have h2π : torusExp (2 * Real.pi) = 1 := torusExp_eq_one_iff.mpr ⟨1, by simp⟩
  simp only [lieExp_smul_torusGenerator, torusExp_add, h2π, mul_one]

/-- The diagonal torus is commutative, as the image of the commutative torus of the matrix group. -/
instance : IsMulCommutative nativeTorus := by
  rw [nativeTorus_eq_map]
  infer_instance

/-- The diagonal torus of the Lie group `SU(2)` is a torus: compact, connected and commutative. -/
theorem isTorus_nativeTorus : IsTorus nativeTorus where
  isCompact := by
    rw [coe_nativeTorus, ← periodic_lieExp_smul_torusGenerator.image_Icc Real.two_pi_pos 0]
    exact isCompact_Icc.image (continuous_lieExp_smul torusGenerator)
  isConnected := by
    rw [coe_nativeTorus]
    exact isConnected_range (continuous_lieExp_smul torusGenerator)
  isMulCommutative := inferInstance

/-- **The diagonal torus is a maximal torus of the Lie group `SU(2)`.** -/
theorem isMaximalTorus_nativeTorus : IsMaximalTorus nativeTorus := by
  -- A commutative subgroup containing the diagonal torus corresponds to a commutative subgroup of
  -- the matrix group containing `TauCeti.SU2.torus`, which is its own centralizer.
  rw [isMaximalTorus_iff]
  refine ⟨isTorus_nativeTorus, fun S hS hle g hg ↦ ?_⟩
  set e := GLSpecialUnitary.continuousMulEquiv (Fin 2) ℂ
  have := hS.isMulCommutative
  have hle' : torus ≤ S.map e.toMonoidHom := fun h hh ↦
    ⟨e.symm h, hle (Subgroup.mem_map_of_mem _ hh), e.apply_symm_apply h⟩
  rw [mem_nativeTorus_iff, ← eq_torus_of_isMulCommutative hle']
  exact Subgroup.mem_map_of_mem _ hg

/-- `X = diag(i, -i)` lies in the Lie algebra `𝔱` of the diagonal torus. -/
theorem torusGenerator_mem_lieSubalgebraOfSubgroup_nativeTorus :
    torusGenerator ∈ lieSubalgebraOfSubgroup nativeTorus :=
  mem_lieSubalgebraOfSubgroup_of_forall lieExp_smul_torusGenerator_mem_nativeTorus

/-- **The Lie algebra of the diagonal torus is the line through `X = diag(i, -i)`.** An element of
`𝔱` commutes with `X = -2 (-iσ₃/2)`, and the cross product with the third basis vector vanishes
only on its multiples. -/
theorem toSubmodule_lieSubalgebraOfSubgroup_nativeTorus :
    (lieSubalgebraOfSubgroup nativeTorus).toSubmodule = ℝ ∙ torusGenerator := by
  refine le_antisymm (fun X hX ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).2
    torusGenerator_mem_lieSubalgebraOfSubgroup_nativeTorus)
  have hlie := congrArg nativeLieEquiv (lie_eq_zero_of_mem_lieSubalgebraOfSubgroup
    (K := nativeTorus) ((LieSubalgebra.mem_toSubmodule _).1 hX)
    torusGenerator_mem_lieSubalgebraOfSubgroup_nativeTorus)
  rw [LieEquiv.map_lie, nativeLieEquiv_torusGenerator, map_zero, lie_smul] at hlie
  obtain ⟨x, hx⟩ := suTwoEquiv.surjective (nativeLieEquiv X)
  -- `x ⨯₃ e₂ = 0` exactly when `e₂, x` are linearly dependent, that is, `x` is a multiple of `e₂`.
  rw [← hx, lie_suTwoEquiv, ← map_smul, map_eq_zero_iff _ suTwoEquiv.injective,
    smul_eq_zero_iff_right (by norm_num), ← cross_anticomm, neg_eq_zero, ← not_ne_iff,
    crossProduct_ne_zero_iff_linearIndependent,
    LinearIndependent.pair_iff' (Pi.single_ne_zero_iff.2 one_ne_zero)] at hlie
  push Not at hlie
  obtain ⟨c, rfl⟩ := hlie
  refine Submodule.mem_span_singleton.2 ⟨-(c / 2), nativeLieEquiv.injective ?_⟩
  rw [map_smul, LieEquiv.coe_toLieHom, nativeLieEquiv_torusGenerator, ← hx, map_smul, smul_smul]
  congr 1
  ring

end SU2

end TauCeti
