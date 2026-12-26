/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Connected.SublevelSaturated
public import TauCeti.Topology.PathSpace.Moore

/-!
# Moore paths with values in a subset

A Moore path `γ` of a space `X` all of whose points lie in a subset `W` is a Moore path of the
subspace `W`, of the same length (`TauCeti.MoorePath.codRestrict`). Corestriction is compatible with
concatenation, and applied to a continuous family `e : Z → MoorePath X` of such paths it gives a
continuous family of Moore paths of `W` (`TauCeti.MoorePath.codRestrictFamily`).

A Moore path starting in a set `W` saturated for the sublevels of a function `f`
(`TauCeti.IsSublevelSaturated`), along which `f` is at most its value at the start, stays in `W`
(`TauCeti.MoorePath.apply_mem_of_isSublevelSaturated`). This is how the trajectories of a negative
pseudo-gradient of `f` are evaluated into the Moore paths of a sublevel, or of a union of path
components of a sublevel.

## Main definitions

* `TauCeti.MoorePath.codRestrict`: a Moore path with values in a subset, as a Moore path of it.
* `TauCeti.MoorePath.codRestrictFamily`: the same for a continuous family of Moore paths.

## Main results

* `TauCeti.MoorePath.map_subtypeVal_codRestrict`, `TauCeti.MoorePath.map_subtypeVal_injective`: a
  Moore path of a subspace is determined by its image in the ambient space, which for a
  corestriction is the given path.
* `TauCeti.MoorePath.codRestrict_trans`: corestriction takes concatenations to concatenations.
* `TauCeti.MoorePath.joinedIn_source_apply`: the points of a Moore path in `F` are joined to its
  source in `F`.
* `TauCeti.MoorePath.apply_mem_of_isSublevelSaturated`: a Moore path which does not rise above its
  source stays in every saturated set containing its source.
-/

public section

open Set
open scoped NNReal

namespace TauCeti

namespace MoorePath

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
  {W : Set X}

/-! ### Corestriction of a Moore path -/

/-- A Moore path all of whose points lie in `W`, as a Moore path of the subspace `W`. -/
def codRestrict (γ : MoorePath X) (W : Set X) (h : ∀ t, γ t ∈ W) : MoorePath W where
  toFun t := ⟨γ t, h t⟩
  continuous_toFun := γ.continuous.subtype_mk h
  length := γ.length
  apply_of_length_le' _ ht := Subtype.ext (γ.apply_of_length_le' _ ht)

/-- The points of a corestricted Moore path are those of the path. -/
@[simp]
theorem codRestrict_apply (γ : MoorePath X) (h : ∀ t, γ t ∈ W) (t : ℝ≥0) :
    γ.codRestrict W h t = ⟨γ t, h t⟩ :=
  (rfl)

@[simp]
theorem length_codRestrict (γ : MoorePath X) (h : ∀ t, γ t ∈ W) :
    (γ.codRestrict W h).length = γ.length :=
  (rfl)

@[simp]
theorem coe_source_codRestrict (γ : MoorePath X) (h : ∀ t, γ t ∈ W) :
    ((γ.codRestrict W h).source : X) = γ.source := by
  rw [source_def, source_def, codRestrict_apply]

@[simp]
theorem coe_target_codRestrict (γ : MoorePath X) (h : ∀ t, γ t ∈ W) :
    ((γ.codRestrict W h).target : X) = γ.target := by
  rw [target_def, target_def, codRestrict_apply, length_codRestrict]

/-- Mapping a corestricted Moore path back into `X` gives the path. -/
@[simp]
theorem map_subtypeVal_codRestrict (γ : MoorePath X) (h : ∀ t, γ t ∈ W) :
    (γ.codRestrict W h).map (.subtypeVal W) = γ :=
  ext (by simp) fun t ↦ by simp

/-- A Moore path of a subspace is determined by its image in the ambient space. -/
theorem map_subtypeVal_injective : Function.Injective (map (.subtypeVal W)) := fun γ δ h ↦
  ext (by simpa using congrArg length h) fun t ↦ Subtype.ext <| by
    simpa using congrArg (fun ε : MoorePath X ↦ ε t) h

/-- **Corestriction takes concatenations to concatenations.** -/
theorem codRestrict_trans (γ δ : MoorePath X) (hγδ : γ.target = δ.source)
    (hγ : ∀ t, γ t ∈ W) (hδ : ∀ t, δ t ∈ W) (h : ∀ t, γ.trans δ hγδ t ∈ W) :
    (γ.trans δ hγδ).codRestrict W h =
      (γ.codRestrict W hγ).trans (δ.codRestrict W hδ)
        (Subtype.ext <| by rw [coe_target_codRestrict, coe_source_codRestrict, hγδ]) :=
  ext (by simp) fun t ↦ Subtype.ext <| by
    simp only [codRestrict_apply, trans_apply, length_codRestrict]
    split_ifs <;> rfl

/-- **The corestriction of a continuous family of Moore paths** whose points all lie in `W`, as a
continuous family of Moore paths of `W`. -/
def codRestrictFamily (e : C(Z, MoorePath X)) (W : Set X) (h : ∀ z t, e z t ∈ W) :
    C(Z, MoorePath W) where
  toFun z := (e z).codRestrict W (h z)
  continuous_toFun := by
    obtain ⟨hl, he⟩ := continuous_iff.1 e.continuous
    exact continuous_iff.2 ⟨hl, he.subtype_mk fun p ↦ h p.1 p.2⟩

@[simp]
theorem codRestrictFamily_apply (e : C(Z, MoorePath X)) (h : ∀ z t, e z t ∈ W) (z : Z) :
    codRestrictFamily e W h z = (e z).codRestrict W (h z) :=
  (rfl)

/-! ### Moore paths in a set saturated for the sublevels of a function -/

/-- If a Moore path stays in `F`, its points are joined to its source in `F`. -/
theorem joinedIn_source_apply {F : Set X} (γ : MoorePath X) (h : ∀ t, γ t ∈ F) (t : ℝ≥0) :
    JoinedIn F γ.source (γ t) := by
  refine ⟨{ toFun := fun s ↦ γ (unitInterval.toNNReal s * t)
            continuous_toFun := γ.continuous.comp
              (unitInterval.toNNReal_continuous.mul continuous_const)
            source' := by simp [source_def]
            target' := by simp }, fun s ↦ h _⟩

/-- **A Moore path which does not rise above its source stays in every saturated set containing
its source**: if `f` is at most `f γ.source` along `γ`, and `W` is saturated for the sublevels of
`f`, then `γ` stays in `W` once it starts there. -/
theorem apply_mem_of_isSublevelSaturated {α : Type*} [Preorder α] {f : X → α}
    (hW : IsSublevelSaturated f W) {γ : MoorePath X} (hγ : γ.source ∈ W)
    (hf : ∀ t, f (γ t) ≤ f γ.source) (t : ℝ≥0) : γ t ∈ W :=
  hW.mem_of_joinedIn hγ (γ.joinedIn_source_apply hf t)

end MoorePath

end TauCeti
