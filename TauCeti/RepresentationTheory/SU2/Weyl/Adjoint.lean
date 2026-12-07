/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Torus
public import TauCeti.RepresentationTheory.SU2.LieGroup
public import TauCeti.RepresentationTheory.SU2.Weyl.Basic
import TauCeti.Geometry.Lie.Adjoint.Exponential.Basic
import TauCeti.Geometry.Lie.Exponential.Classification
import TauCeti.Geometry.Lie.Subgroup.Commutative

/-!
# The Weyl group of `SU(2)` on the Lie algebra of its maximal torus

Let `G = SU(2)` be the Lie group `TauCeti.GLSpecialUnitary (Fin 2) ℂ`, with its native Lie
algebra of left-invariant derivations and adjoint action `Ad`, and let `T` be its diagonal
torus `{diag(e^{is}, e^{-is})}` (`TauCeti.SU2.nativeTorus`), the image of the maximal torus
`TauCeti.SU2.torus` of the matrix group. This file proves that `T` is a maximal torus of the Lie
group `G` in the sense of `TauCeti.Lie.IsMaximalTorus`
(`TauCeti.SU2.isMaximalTorus_nativeTorus`), and computes how the two cosets of `T` in its
normalizer act on the Lie algebra `𝔱` of `T`.

* `T` is the one-parameter subgroup of `X = diag(i, -i)` (`TauCeti.SU2.torusGenerator`):
  its elements are the `exp(s X)` (`TauCeti.SU2.mem_nativeTorus_iff_exists_lieExp`), so `X ∈ 𝔱`.
* `Ad(T)` is trivial on `𝔱`, because `T` is commutative
  (`TauCeti.SU2.Ad_apply_eq_self_of_mem_nativeTorus`).
* The element `n = [[0, 1], [-1, 0]]`, the inverse of the quarter turn
  `TauCeti.SU2.weylElement`, normalizes `T` and conjugates every `t ∈ T` to `t⁻¹`. So it acts on
  `𝔱` by `-1` (`TauCeti.SU2.Ad_nativeWeylElement_apply_of_mem`): if `exp(s Y) ∈ T` for all `s`,
  then `exp(s Ad_n Y) = n exp(s Y) n⁻¹ = exp(-s Y)`, and a one-parameter subgroup determines its
  generator.

Hence `X` and `-X` are two elements of `𝔱` conjugate under `Ad`, by the element `n` of the
normalizer `N(T)` (`TauCeti.SU2.Ad_nativeWeylElement_torusGenerator`), but by no element of `T`
(`TauCeti.SU2.Ad_apply_torusGenerator_ne_neg_of_mem_nativeTorus`). This is the simplest instance
of `TauCeti.Lie.IsMaximalTorus.exists_mem_normalizer_Ad_eq`, which says that two elements of `𝔱`
conjugate under `Ad` are conjugate under the normalizer: its conclusion cannot be strengthened to
an element of the torus itself.

## Main definitions

* `TauCeti.SU2.nativeTorus`: the diagonal torus of the Lie group `SU(2)`.
* `TauCeti.SU2.nativeWeylElement`: the element `[[0, 1], [-1, 0]]` of the Lie group `SU(2)`.

## Main results

* `TauCeti.SU2.isMaximalTorus_nativeTorus`: the diagonal torus is a maximal torus.
* `TauCeti.SU2.torusGenerator_mem_lieSubalgebraOfSubgroup_nativeTorus`: `X = diag(i, -i)` lies in
  the Lie algebra `𝔱` of the torus.
* `TauCeti.SU2.nativeWeylElement_mem_normalizer`: `n` normalizes the torus.
* `TauCeti.SU2.Ad_nativeWeylElement_apply_of_mem`: `Ad_n` acts on `𝔱` by `-1`.
* `TauCeti.SU2.Ad_apply_torusGenerator_ne_neg_of_mem_nativeTorus`: no element of the torus
  conjugates `X` to `-X`.

## References

* A. Alexandrino and R. Bettiol, *Lie Groups and Geometric Aspects of Isometric Actions*,
  Springer, 2015, Section 4.3 (Weyl group orbits in the Lie algebra of a maximal torus).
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

/-! ### The maximal torus of the Lie group `SU(2)` -/

/-- The diagonal torus `{diag(z, z⁻¹) : |z| = 1}` of the Lie group `SU(2)`, the special unitary
subgroup of `GL(2, ℂ)`: the image of the maximal torus `TauCeti.SU2.torus` of the matrix group
`SU(2)` under the identification `TauCeti.GLSpecialUnitary.continuousMulEquiv`. -/
def nativeTorus : Subgroup (GLSpecialUnitary (Fin 2) ℂ) :=
  torus.map (GLSpecialUnitary.continuousMulEquiv (Fin 2) ℂ).symm.toMonoidHom

/-- An element of the Lie group `SU(2)` lies in its diagonal torus exactly when the corresponding
element of the matrix group lies in `TauCeti.SU2.torus`. -/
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

/-- The one-parameter subgroup of `diag(i, -i)` is continuous. -/
private theorem continuous_lieExp_smul_torusGenerator :
    Continuous fun s : ℝ ↦ lieExp (s • torusGenerator) := by
  refine ((oneParameterSubgroup torusGenerator).continuous.comp continuous_ofAdd).congr fun s ↦ ?_
  exact oneParameterSubgroup_apply torusGenerator s

/-- The one-parameter subgroup of `diag(i, -i)` has period `2π`. -/
private theorem periodic_lieExp_smul_torusGenerator :
    Function.Periodic (fun s : ℝ ↦ lieExp (s • torusGenerator)) (2 * Real.pi) := fun s ↦ by
  have h2π : torusExp (2 * Real.pi) = 1 := torusExp_eq_one_iff.mpr ⟨1, by simp⟩
  simp only [lieExp_smul_torusGenerator, torusExp_add, h2π, mul_one]

/-- The diagonal torus is commutative, as the image of the commutative torus of the matrix group. -/
instance : IsMulCommutative nativeTorus := by
  rw [nativeTorus]
  infer_instance

/-- The diagonal torus of the Lie group `SU(2)` is a torus: compact, connected and commutative. -/
theorem isTorus_nativeTorus : IsTorus nativeTorus where
  isCompact := by
    rw [coe_nativeTorus, ← periodic_lieExp_smul_torusGenerator.image_Icc Real.two_pi_pos 0]
    exact isCompact_Icc.image continuous_lieExp_smul_torusGenerator
  isConnected := by
    rw [coe_nativeTorus]
    exact isConnected_range continuous_lieExp_smul_torusGenerator
  isMulCommutative := inferInstance

/-- **The diagonal torus is a maximal torus of the Lie group `SU(2)`.** A commutative subgroup
containing it corresponds to a commutative subgroup of the matrix group containing
`TauCeti.SU2.torus`, which is its own centralizer (`TauCeti.SU2.eq_torus_of_isMulCommutative`). -/
theorem isMaximalTorus_nativeTorus : IsMaximalTorus nativeTorus := by
  rw [isMaximalTorus_iff]
  refine ⟨isTorus_nativeTorus, fun S hS hle g hg ↦ ?_⟩
  set e := GLSpecialUnitary.continuousMulEquiv (Fin 2) ℂ
  have := hS.isMulCommutative
  have hle' : torus ≤ S.map e.toMonoidHom := fun h hh ↦
    ⟨e.symm h, hle (Subgroup.mem_map_of_mem _ hh), e.apply_symm_apply h⟩
  rw [mem_nativeTorus_iff, ← eq_torus_of_isMulCommutative hle']
  exact Subgroup.mem_map_of_mem _ hg

/-- The diagonal torus is closed. -/
theorem isClosed_nativeTorus : IsClosed (nativeTorus : Set (GLSpecialUnitary (Fin 2) ℂ)) :=
  isTorus_nativeTorus.isClosed

/-! ### The Lie algebra of the maximal torus -/

/-- `X = diag(i, -i)` lies in the Lie algebra `𝔱` of the diagonal torus. -/
theorem torusGenerator_mem_lieSubalgebraOfSubgroup_nativeTorus :
    torusGenerator ∈ lieSubalgebraOfSubgroup nativeTorus :=
  mem_lieSubalgebraOfSubgroup_of_forall lieExp_smul_torusGenerator_mem_nativeTorus

/-- `X = diag(i, -i)` is nonzero. -/
theorem torusGenerator_ne_zero : torusGenerator ≠ 0 := by
  intro h
  have h' := toMatrix_nativeLieEquiv_torusGenerator
  rw [h, map_zero, map_zero] at h'
  exact Complex.I_ne_zero (by simpa using (congrFun (congrFun h' 0) 0).symm)

/-- **`Ad(T)` is trivial on `𝔱`**: since the diagonal torus is commutative, its elements fix every
element of its Lie algebra. -/
theorem Ad_apply_eq_self_of_mem_nativeTorus {t : GLSpecialUnitary (Fin 2) ℂ}
    (ht : t ∈ nativeTorus) {Y : LeftInvariantDerivation 𝓘(ℝ, lieAlgebra.toSubmodule)
      (GLSpecialUnitary (Fin 2) ℂ)} (hY : Y ∈ lieSubalgebraOfSubgroup nativeTorus) :
    Ad t Y = Y :=
  Ad_apply_eq_self_of_mem_lieSubalgebraOfSubgroup ht hY

/-! ### The nontrivial Weyl element -/

/-- The element `n = [[0, 1], [-1, 0]]` of the Lie group `SU(2)`: the inverse of the quarter turn
`TauCeti.SU2.weylElement`. It normalizes the diagonal torus and represents the nontrivial element
of the Weyl group. -/
def nativeWeylElement : GLSpecialUnitary (Fin 2) ℂ :=
  (GLSpecialUnitary.continuousMulEquiv (Fin 2) ℂ).symm weylElement⁻¹

/-- The matrix of `TauCeti.SU2.nativeWeylElement` is `[[0, 1], [-1, 0]]`. -/
theorem coe_nativeWeylElement :
    (((nativeWeylElement : GL (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 1; -1, 0] := by
  rw [nativeWeylElement, GLSpecialUnitary.coe_continuousMulEquiv_symm_apply,
    coe_weylElement_inv]

/-- **Conjugation by `n` inverts the diagonal torus**: `n t n⁻¹ = t⁻¹` for every `t ∈ T`. -/
theorem nativeWeylElement_conj_of_mem {t : GLSpecialUnitary (Fin 2) ℂ}
    (ht : t ∈ nativeTorus) : nativeWeylElement * t * nativeWeylElement⁻¹ = t⁻¹ := by
  obtain ⟨z, hz⟩ := mem_torus_iff_exists_torusHom.mp (mem_nativeTorus_iff.mp ht)
  apply (GLSpecialUnitary.continuousMulEquiv (Fin 2) ℂ).injective
  -- In the matrix group, `w⁻¹ t w = t⁻¹` is `w t⁻¹ w⁻¹ = t` read backwards.
  have hw : weylElement⁻¹ * torusHom z * weylElement = (torusHom z)⁻¹ := by
    have h := weylElement_conj_torusHom z⁻¹
    rw [inv_inv] at h
    rw [← map_inv, ← h]
    group
  rw [map_mul, map_mul, map_inv, map_inv, nativeWeylElement, ContinuousMulEquiv.apply_symm_apply,
    inv_inv, ← hz, hw]

/-- The element `n` normalizes the diagonal torus. -/
theorem nativeWeylElement_mem_normalizer :
    nativeWeylElement ∈ Subgroup.normalizer (nativeTorus : Set (GLSpecialUnitary (Fin 2) ℂ)) := by
  rw [nativeTorus, ← Subgroup.map_equiv_normalizer_eq]
  exact Subgroup.mem_map_of_mem _ (inv_mem weylElement_mem_normalizer)

/-- **`n` acts on `𝔱` by `-1`.** For `Y` in the Lie algebra of the diagonal torus, the one-parameter
subgroup of `Ad_n Y` is `s ↦ n exp(s Y) n⁻¹ = exp(-s Y)`, so `Ad_n Y = -Y`. -/
theorem Ad_nativeWeylElement_apply_of_mem
    {Y : LeftInvariantDerivation 𝓘(ℝ, lieAlgebra.toSubmodule) (GLSpecialUnitary (Fin 2) ℂ)}
    (hY : Y ∈ lieSubalgebraOfSubgroup nativeTorus) :
    Ad nativeWeylElement Y = -Y := by
  have hexp := (mem_lieSubalgebraOfSubgroup isClosed_nativeTorus).mp hY
  apply oneParameterSubgroup_injective
  refine ContinuousMonoidHom.ext fun s ↦ ?_
  rw [← ofAdd_toAdd s, oneParameterSubgroup_apply, oneParameterSubgroup_apply, ← map_smul,
    ← conj_lieExp, nativeWeylElement_conj_of_mem (hexp _), smul_neg, lieExp_neg]

/-- **`X` and `-X` are conjugate by the normalizer**: `Ad_n X = -X` for `X = diag(i, -i)`. -/
theorem Ad_nativeWeylElement_torusGenerator :
    Ad nativeWeylElement torusGenerator = -torusGenerator :=
  Ad_nativeWeylElement_apply_of_mem torusGenerator_mem_lieSubalgebraOfSubgroup_nativeTorus

/-- **No element of the torus conjugates `X` to `-X`**, since `Ad(T)` is trivial on `𝔱` and
`X ≠ 0`. So the conjugating element of `TauCeti.Lie.IsMaximalTorus.exists_mem_normalizer_Ad_eq`
cannot in general be taken in the torus. -/
theorem Ad_apply_torusGenerator_ne_neg_of_mem_nativeTorus {t : GLSpecialUnitary (Fin 2) ℂ}
    (ht : t ∈ nativeTorus) : Ad t torusGenerator ≠ -torusGenerator := by
  rw [Ad_apply_eq_self_of_mem_nativeTorus ht
    torusGenerator_mem_lieSubalgebraOfSubgroup_nativeTorus]
  intro h
  -- Over `ℝ`, `X = -X` forces `2 • X = 0`, hence `X = 0`.
  have h2 : (2 : ℝ) • torusGenerator = 0 := by
    rw [two_smul]
    nth_rw 1 [h]
    exact neg_add_cancel _
  exact torusGenerator_ne_zero ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

end SU2

end TauCeti
