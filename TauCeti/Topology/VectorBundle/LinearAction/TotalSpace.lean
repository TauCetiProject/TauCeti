/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.LinearAction

/-!
# The action of a linear bundle action on the total space

Let a group `G` act on a space `M`, and on a vector bundle `E → M` by the fibre maps
`Φ g y : E (g⁻¹ • y) ≃L[𝕜] E y` of a linear action (`TauCeti.LinearBundleAction`). Then `G` acts on
the total space `TotalSpace F E`: `g` sends a vector `v` over `y` to its image under the fibre map
of `g`, a vector over `g • y`. This file records that action as a `MulAction`
(`TauCeti.LinearBundleAction.totalSpaceMulAction`), to be used with `letI` where a `MulAction` on
the total space is needed, for instance to apply theorems about smooth actions on manifolds to the
total space of a vector bundle.

The fibre over `g • y` is the domain of `Φ g` only up to the equality `g⁻¹ • g • y = y`, so the
image of `v` is written as `(Φ g⁻¹ y)⁻¹ v`, a vector over `g⁻¹⁻¹ • y`
(`TauCeti.LinearBundleAction.totalSpaceMulAction_smul`). Equivalently, `g⁻¹` acts by
`a_g : v ↦ (Φ g (π v))⁻¹ v` (`TauCeti.LinearBundleAction.totalSpaceMk_symm_eq_inv_smul`), the form
in which the continuity of a linear action is required, and in which its smoothness and the
invariance of connections and forms are stated. Hence the action is continuous as soon as
inversion on `G` is (`TauCeti.LinearBundleAction.continuousSMul_totalSpaceMulAction`).

## Main definitions

* `TauCeti.LinearBundleAction.totalSpaceMulAction`: the action of `G` on the total space.

## Main results

* `TauCeti.LinearBundleAction.totalSpaceMulAction_smul`: `g • v = (Φ g⁻¹ y)⁻¹ v` over
  `g⁻¹⁻¹ • y`.
* `TauCeti.LinearBundleAction.totalSpaceMk_symm_eq_inv_smul`: `g⁻¹` acts by
  `v ↦ (Φ g (π v))⁻¹ v`.
* `TauCeti.LinearBundleAction.smul_totalSpaceMk`: `g` sends a vector `u` over `g⁻¹ • y` to
  `Φ g y u` over `y`.
* `TauCeti.LinearBundleAction.proj_smul_totalSpaceMulAction`: the action covers the action on
  the base.
* `TauCeti.LinearBundleAction.smul_zeroSection`: the action maps the zero section to itself.
* `TauCeti.LinearBundleAction.continuousSMul_totalSpaceMulAction`: the action is continuous.
-/

public section

noncomputable section

open Bundle

namespace TauCeti.LinearBundleAction

variable {𝕜 M F : Type*} [NontriviallyNormedField 𝕜]
  {E : M → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module 𝕜 (E x)] [∀ x, TopologicalSpace (E x)]
  {G : Type*} [Group G] [TopologicalSpace G] [MulAction G M] (Φ : LinearBundleAction 𝕜 F E G)

/-- The **action of `G` on the total space** of a vector bundle with a linear action `Φ`: `g`
sends a vector `v` over `y` to its image under the fibre maps of `g`, the vector `(Φ g⁻¹ y)⁻¹ v`
over `g⁻¹⁻¹ • y`. It is not an instance, since a bundle may carry several linear actions. -/
abbrev totalSpaceMulAction : MulAction G (TotalSpace F E) where
  smul g v := TotalSpace.mk' F (g⁻¹⁻¹ • v.proj) ((Φ g⁻¹ v.proj).symm v.snd)
  one_smul v := by
    -- The action of `1` unfolds to the inverse fibre map of `1⁻¹`.
    change TotalSpace.mk' F ((1 : G)⁻¹⁻¹ • v.proj) ((Φ (1 : G)⁻¹ v.proj).symm v.snd) = v
    rw [inv_one]
    exact Φ.totalSpaceMk_symm_one v.proj v.snd
  mul_smul g h v := by
    -- Both sides unfold to inverse fibre maps; the cocycle law relates them.
    change TotalSpace.mk' F ((g * h)⁻¹⁻¹ • v.proj) ((Φ (g * h)⁻¹ v.proj).symm v.snd) =
      TotalSpace.mk' F (g⁻¹⁻¹ • h⁻¹⁻¹ • v.proj)
        ((Φ g⁻¹ (h⁻¹⁻¹ • v.proj)).symm ((Φ h⁻¹ v.proj).symm v.snd))
    rw [mul_inv_rev]
    exact Φ.totalSpaceMk_symm_mul h⁻¹ g⁻¹ v.proj v.snd

/-- The action of `g` on a vector `v` over `y` is `(Φ g⁻¹ y)⁻¹ v`, over `g⁻¹⁻¹ • y`. -/
theorem totalSpaceMulAction_smul (g : G) (v : TotalSpace F E) :
    letI := Φ.totalSpaceMulAction
    g • v = TotalSpace.mk' F (g⁻¹⁻¹ • v.proj) ((Φ g⁻¹ v.proj).symm v.snd) :=
  (rfl)

/-- **The inverse of `g` acts by the inverse fibre maps of `g`:** `g⁻¹` sends a vector `v` over `y`
to `(Φ g y)⁻¹ v` over `g⁻¹ • y`. -/
theorem totalSpaceMk_symm_eq_inv_smul (g : G) (v : TotalSpace F E) :
    letI := Φ.totalSpaceMulAction
    TotalSpace.mk' F (g⁻¹ • v.proj) ((Φ g v.proj).symm v.snd) = g⁻¹ • v := by
  rw [totalSpaceMulAction_smul, inv_inv g]

/-- The action on the total space sends a vector `u` over `g⁻¹ • y` to `Φ g y u` over `y`. -/
@[simp]
theorem smul_totalSpaceMk (g : G) (y : M) (u : E (g⁻¹ • y)) :
    letI := Φ.totalSpaceMulAction
    g • TotalSpace.mk' F (g⁻¹ • y) u = TotalSpace.mk' F y (Φ g y u) :=
  (Φ.totalSpaceMk_apply g y u).symm

/-- The action on the total space covers the action on the base. -/
@[simp]
theorem proj_smul_totalSpaceMulAction (g : G) (v : TotalSpace F E) :
    letI := Φ.totalSpaceMulAction
    (g • v).proj = g • v.proj := by
  simp only [totalSpaceMulAction_smul, inv_inv]

/-- The action on the total space sends the zero vector over `y` to the zero vector over `g • y`,
since the fibre maps are linear. -/
@[simp]
theorem smul_zeroSection (g : G) (y : M) :
    letI := Φ.totalSpaceMulAction
    g • zeroSection F E y = zeroSection F E (g • y) := by
  rw [totalSpaceMulAction_smul, zeroSection_snd, map_zero, zeroSection_proj, inv_inv]
  rfl

/-- **The action on the total space is continuous** when inversion on `G` is, since `g⁻¹` acts by
the inverse fibre maps of `g`, which are jointly continuous. -/
theorem continuousSMul_totalSpaceMulAction [ContinuousInv G] :
    letI := Φ.totalSpaceMulAction
    ContinuousSMul G (TotalSpace F E) :=
  letI := Φ.totalSpaceMulAction
  ⟨Φ.continuous_symm.comp (continuous_fst.inv.prodMk continuous_snd)⟩

end TauCeti.LinearBundleAction
