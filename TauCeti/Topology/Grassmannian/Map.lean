/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Grassmannian.Basic

/-!
# Maps of finite Grassmannians

An injective linear map between coordinate spaces sends a plane to its image. These maps
preserve rank, are functorial, and are continuous for the frame-quotient topologies whenever
the original linear map is continuous. They provide the maps between finite ambient stages
without choosing bases of the planes. On frames the construction simply applies the linear
map to every vector.

Reindexing the coordinates along a bijection `e : Fin M ≃ Fin N`, `v ↦ v ∘ e.symm`, is a
homeomorphism of finite Grassmannians (`TauCeti.finiteGrassmannian.reindex`). It moves any `r`
chosen coordinates to the first `r` places, which is how the coordinate graph chart of the first
coordinate plane is moved to the other coordinate planes.
-/

public section

open Set

namespace TauCeti

variable {𝕜 : Type*} [Field 𝕜] {r N M L : ℕ}

namespace finiteFullRankFrame

/-- Apply an injective linear map to each vector of a frame. -/
def map (f : (Fin N → 𝕜) →ₗ[𝕜] (Fin M → 𝕜)) (hf : Function.Injective f)
    (v : finiteFullRankFrame 𝕜 r N) : finiteFullRankFrame 𝕜 r M :=
  ⟨f ∘ v.val, v.property.map' f (LinearMap.ker_eq_bot.2 hf)⟩

@[simp]
theorem coe_map (f : (Fin N → 𝕜) →ₗ[𝕜] (Fin M → 𝕜)) (hf : Function.Injective f)
    (v : finiteFullRankFrame 𝕜 r N) : (map f hf v).val = f ∘ v.val := (rfl)

/-- Applying a continuous linear map to all frame vectors is continuous. -/
@[fun_prop]
theorem continuous_map [TopologicalSpace 𝕜]
    (f : (Fin N → 𝕜) →ₗ[𝕜] (Fin M → 𝕜)) (hf : Function.Injective f)
    (hfc : Continuous f) : Continuous (map (r := r) f hf) :=
  (continuous_pi fun i ↦ hfc.comp ((continuous_apply i).comp continuous_subtypeVal)).subtype_mk _

/-- The blocks of a frame with coordinates reindexed along `e : Fin M ≃ Fin N` are the blocks of
the original frame in the reindexed columns. -/
theorem submatrix_map_funCongrLeft {s : ℕ} (e : Fin M ≃ Fin N) (f : finiteFullRankFrame 𝕜 r N)
    (g : Fin s → Fin M) :
    Matrix.submatrix (map (LinearEquiv.funCongrLeft 𝕜 𝕜 e).toLinearMap
      (LinearEquiv.injective _) f).val id g = Matrix.submatrix f.val id (e ∘ g) := by
  ext i j
  refine (Matrix.submatrix_apply _ _ _ i j).trans ((Matrix.submatrix_apply _ _ _ i j).trans ?_).symm
  simp only [coe_map, Function.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, id_eq]

end finiteFullRankFrame

namespace finiteGrassmannian

/-- The image of a plane under an injective linear map, retaining its dimension. -/
noncomputable def map (f : (Fin N → 𝕜) →ₗ[𝕜] (Fin M → 𝕜)) (hf : Function.Injective f)
    (V : finiteGrassmannian 𝕜 r N) : finiteGrassmannian 𝕜 r M :=
  ⟨V.val.map f, (Submodule.equivMapOfInjective f hf V.val).finrank_eq.symm.trans V.property⟩

@[simp]
theorem coe_map (f : (Fin N → 𝕜) →ₗ[𝕜] (Fin M → 𝕜)) (hf : Function.Injective f)
    (V : finiteGrassmannian 𝕜 r N) : (map f hf V).val = V.val.map f := (rfl)

/-- Taking spans commutes with applying an injective linear map to frame vectors. -/
@[simp]
theorem frameSpan_map (f : (Fin N → 𝕜) →ₗ[𝕜] (Fin M → 𝕜)) (hf : Function.Injective f)
    (v : finiteFullRankFrame 𝕜 r N) :
    frameSpan (finiteFullRankFrame.map f hf v) = map f hf (frameSpan v) := by
  apply Subtype.ext
  simp only [coe_frameSpan, finiteFullRankFrame.coe_map, coe_map, range_comp,
    Submodule.span_image]

@[simp]
theorem map_id (V : finiteGrassmannian 𝕜 r N) :
    map LinearMap.id Function.injective_id V = V :=
  Subtype.ext (Submodule.map_id _)

@[simp]
theorem map_comp (f : (Fin N → 𝕜) →ₗ[𝕜] (Fin M → 𝕜)) (hf : Function.Injective f)
    (g : (Fin M → 𝕜) →ₗ[𝕜] (Fin L → 𝕜)) (hg : Function.Injective g)
    (V : finiteGrassmannian 𝕜 r N) :
    map (g.comp f) (hg.comp hf) V = map g hg (map f hf V) :=
  Subtype.ext (Submodule.map_comp f g V.val)

/-- An injective linear map induces an injective map of Grassmannians. -/
theorem map_injective (f : (Fin N → 𝕜) →ₗ[𝕜] (Fin M → 𝕜)) (hf : Function.Injective f) :
    Function.Injective (map (r := r) f hf) := fun _ _ h ↦
  Subtype.ext (Submodule.map_injective_of_injective hf (congrArg Subtype.val h))

/-- A continuous injective linear map induces a continuous map of finite Grassmannians
for their frame-quotient topologies. -/
@[fun_prop]
theorem continuous_map [TopologicalSpace 𝕜]
    (f : (Fin N → 𝕜) →ₗ[𝕜] (Fin M → 𝕜)) (hf : Function.Injective f)
    (hfc : Continuous f) : Continuous (map (r := r) f hf) := by
  apply isQuotientMap_frameSpan.continuous_iff.2
  exact (continuous_frameSpan.comp (finiteFullRankFrame.continuous_map f hf hfc)).congr
    fun v ↦ frameSpan_map f hf v

/-- Mapping a plane by a linear equivalence and then by its inverse gives back the plane. -/
@[simp]
theorem map_symm_map (f : (Fin N → 𝕜) ≃ₗ[𝕜] (Fin M → 𝕜)) (V : finiteGrassmannian 𝕜 r N) :
    map f.symm.toLinearMap f.symm.injective (map f.toLinearMap f.injective V) = V := by
  rw [← map_comp]
  convert map_id V
  ext v
  simp

/-- Reindexing the coordinates along `e : Fin M ≃ Fin N`, `v ↦ v ∘ e.symm`, as a homeomorphism
of finite Grassmannians, in the direction of `Matrix.reindex`; its inverse reindexes along
`e.symm`. -/
noncomputable def reindex [TopologicalSpace 𝕜] (e : Fin M ≃ Fin N) :
    finiteGrassmannian 𝕜 r M ≃ₜ finiteGrassmannian 𝕜 r N where
  toFun := map (LinearEquiv.funCongrLeft 𝕜 𝕜 e.symm).toLinearMap (LinearEquiv.injective _)
  invFun := map (LinearEquiv.funCongrLeft 𝕜 𝕜 e).toLinearMap (LinearEquiv.injective _)
  left_inv V := by
    simpa only [LinearEquiv.funCongrLeft_symm, Equiv.symm_symm] using
      map_symm_map (LinearEquiv.funCongrLeft 𝕜 𝕜 e.symm) V
  right_inv V := by
    simpa only [LinearEquiv.funCongrLeft_symm] using
      map_symm_map (LinearEquiv.funCongrLeft 𝕜 𝕜 e) V
  continuous_toFun := continuous_map _ _ (continuous_pi fun i ↦ continuous_apply (e.symm i))
  continuous_invFun := continuous_map _ _ (continuous_pi fun i ↦ continuous_apply (e i))

@[simp]
theorem coe_reindex [TopologicalSpace 𝕜] (e : Fin M ≃ Fin N) (V : finiteGrassmannian 𝕜 r M) :
    (reindex e V).val = V.val.map (LinearEquiv.funCongrLeft 𝕜 𝕜 e.symm).toLinearMap := (rfl)

@[simp]
theorem reindex_symm [TopologicalSpace 𝕜] (e : Fin M ≃ Fin N) :
    (reindex (𝕜 := 𝕜) (r := r) e).symm = reindex e.symm := (rfl)

/-- Reindexing the span of a frame spans the frame whose vectors are reindexed. -/
@[simp]
theorem reindex_frameSpan [TopologicalSpace 𝕜] (e : Fin M ≃ Fin N)
    (f : finiteFullRankFrame 𝕜 r M) :
    reindex e (frameSpan f) = frameSpan (finiteFullRankFrame.map
      (LinearEquiv.funCongrLeft 𝕜 𝕜 e.symm).toLinearMap (LinearEquiv.injective _) f) :=
  (frameSpan_map _ _ f).symm

end finiteGrassmannian

end TauCeti
