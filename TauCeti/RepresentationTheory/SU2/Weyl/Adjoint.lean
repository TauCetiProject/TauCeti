/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.MaximalTorus
public import TauCeti.RepresentationTheory.SU2.Weyl.Basic
import TauCeti.Geometry.Lie.Adjoint.Exponential.Basic
import TauCeti.Geometry.Lie.Exponential.Classification

/-!
# The Weyl group of `SU(2)` on the Lie algebra of its maximal torus

Let `G = SU(2)` be the Lie group `TauCeti.GLSpecialUnitary (Fin 2) ℂ`, with its native Lie
algebra of left-invariant derivations and adjoint action `Ad`, and let `T` be its diagonal maximal
torus `{diag(e^{is}, e^{-is})}` (`TauCeti.SU2.nativeTorus`), with Lie algebra `𝔱`. This file
computes how the elements of `T` and the Weyl element `n` act on `𝔱`.

* `Ad(T)` is trivial on `𝔱`, because `T` is commutative
  (`TauCeti.Lie.Ad_apply_eq_self_of_mem_lieSubalgebraOfSubgroup`).
* The element `n = [[0, 1], [-1, 0]]`, the inverse of the quarter turn
  `TauCeti.SU2.weylElement`, normalizes `T` and conjugates every `t ∈ T` to `t⁻¹`. So it acts on
  `𝔱` by `-1` (`TauCeti.SU2.Ad_nativeWeylElement_apply_of_mem`): if `exp(s Y) ∈ T` for all `s`,
  then `exp(s Ad_n Y) = n exp(s Y) n⁻¹ = exp(-s Y)`, and a one-parameter subgroup determines its
  generator.

Hence `X = diag(i, -i)` (`TauCeti.SU2.torusGenerator`) and `-X` are two elements of `𝔱` conjugate
under `Ad`, by the element `n` of the normalizer `N(T)`
(`TauCeti.SU2.Ad_nativeWeylElement_torusGenerator`), but by no element of `T`
(`TauCeti.SU2.Ad_apply_torusGenerator_ne_neg_of_mem_nativeTorus`). This is the simplest instance
of `TauCeti.Lie.IsMaximalTorus.exists_mem_normalizer_Ad_eq`, which says that two elements of `𝔱`
conjugate under `Ad` are conjugate under the normalizer: its conclusion cannot be strengthened to
an element of the torus itself.

## Main definitions

* `TauCeti.SU2.nativeWeylElement`: the element `[[0, 1], [-1, 0]]` of the Lie group `SU(2)`.

## Main results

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

/-- The element `n = [[0, 1], [-1, 0]]` of the Lie group `SU(2)`: the inverse of the quarter turn
`TauCeti.SU2.weylElement`. It normalizes the diagonal torus and represents the nontrivial element
of the Weyl group. -/
def nativeWeylElement : GLSpecialUnitary (Fin 2) ℂ :=
  (GLSpecialUnitary.continuousMulEquiv (Fin 2) ℂ).symm weylElement⁻¹

/-- The matrix of `TauCeti.SU2.nativeWeylElement` is `[[0, 1], [-1, 0]]`. -/
@[simp]
theorem coe_nativeWeylElement :
    (((nativeWeylElement : GL (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 1; -1, 0] := by
  rw [nativeWeylElement, GLSpecialUnitary.coe_continuousMulEquiv_symm_apply,
    coe_weylElement_inv]

/-- **Conjugation by `n` inverts the diagonal torus**: `n t n⁻¹ = t⁻¹` for every `t ∈ T`. -/
theorem nativeWeylElement_conj_of_mem {t : GLSpecialUnitary (Fin 2) ℂ}
    (ht : t ∈ nativeTorus) : nativeWeylElement * t * nativeWeylElement⁻¹ = t⁻¹ := by
  obtain ⟨z, hz⟩ := mem_torus_iff_exists_torusHom.mp (mem_nativeTorus_iff.mp ht)
  apply (GLSpecialUnitary.continuousMulEquiv (Fin 2) ℂ).injective
  have hw : weylElement⁻¹ * torusHom z * weylElement = (torusHom z)⁻¹ := by
    rw [← map_inv, ← inv_mul_cancel_right (torusHom z⁻¹) weylElement,
      torusHom_mul_weylElement_inv, inv_inv]
  rw [map_mul, map_mul, map_inv, map_inv, nativeWeylElement, ContinuousMulEquiv.apply_symm_apply,
    inv_inv, ← hz, hw]

/-- The element `n` normalizes the diagonal torus. -/
theorem nativeWeylElement_mem_normalizer :
    nativeWeylElement ∈ Subgroup.normalizer (nativeTorus : Set (GLSpecialUnitary (Fin 2) ℂ)) := by
  rw [nativeTorus, ← Subgroup.map_equiv_normalizer_eq]
  exact Subgroup.mem_map_of_mem _ (inv_mem weylElement_mem_normalizer)

/-- **`n` acts on `𝔱` by `-1`**: `Ad_n Y = -Y` for every `Y` in the Lie algebra of the diagonal
torus. -/
theorem Ad_nativeWeylElement_apply_of_mem
    {Y : LeftInvariantDerivation 𝓘(ℝ, lieAlgebra.toSubmodule) (GLSpecialUnitary (Fin 2) ℂ)}
    (hY : Y ∈ lieSubalgebraOfSubgroup nativeTorus) :
    Ad nativeWeylElement Y = -Y := by
  have hexp := (mem_lieSubalgebraOfSubgroup isTorus_nativeTorus.isClosed).mp hY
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
  rw [Ad_apply_eq_self_of_mem_lieSubalgebraOfSubgroup ht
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
