/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import TauCeti.RepresentationTheory.Subrepresentation.ProjectedTranslate

/-!
# Pairing normalized translates against the projected subspace

For an orthogonal projector commuting with a group action, the pairing of a normalized
projected translate can be evaluated before projection, by translating the test vector back.
This allows period descriptions of maps into the ambient representation to be restricted to
the projected subrepresentation.
-/

public section

open scoped InnerProductSpace

namespace Representation.IntertwiningMap

/-- Pairing a normalized projected translate against its image subrepresentation removes the
orthogonal projector and moves the translation to the test vector as the inverse action.
Only the translating element needs to preserve the inner product. -/
theorem inner_normalizedProjectedTranslate {𝕜 G V U : Type*} [RCLike 𝕜] [Group G]
    [SeminormedAddCommGroup V] [InnerProductSpace 𝕜 V] [AddCommMonoid U] [Module 𝕜 U]
    {ρ : Representation 𝕜 G V} (p : ρ.IntertwiningMap ρ)
    (hp : p.toLinearMap.IsSymmetricProjection) (g : G)
    (hg : ∀ v w, ⟪ρ g v, ρ g w⟫_𝕜 = ⟪v, w⟫_𝕜)
    (P : U →ₗ[𝕜] V) (c : 𝕜) (s : U) (v : p.range.toSubmodule) :
    ⟪v, p.normalizedProjectedTranslate P c g s⟫_𝕜 = c * ⟪ρ g⁻¹ (v : V), P s⟫_𝕜 := by
  have hv : p.toLinearMap (v : V) = (v : V) :=
    (LinearMap.isProj_range_iff_isIdempotentElem _).mpr hp.isIdempotentElem |>.map_id _ v.property
  have hproj (w : V) : ⟪(v : V), p w⟫_𝕜 = ⟪(v : V), w⟫_𝕜 := by
    simpa only [hv, p.toLinearMap_apply] using (hp.isSymmetric (v : V) w).symm
  have htranslate : ⟪(v : V), ρ g (P s)⟫_𝕜 = ⟪ρ g⁻¹ (v : V), P s⟫_𝕜 := by
    simpa only [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
      using hg (ρ g⁻¹ (v : V)) (P s)
  rw [Submodule.coe_inner, coe_normalizedProjectedTranslate_apply, inner_smul_right,
    hproj, htranslate]

end Representation.IntertwiningMap
