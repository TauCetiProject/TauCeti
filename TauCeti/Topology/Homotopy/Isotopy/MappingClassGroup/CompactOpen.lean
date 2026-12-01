/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Connected.PathConnected
public import TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup.Ambient

/-!
# The compact-open topology on the homeomorphism group

Give the homeomorphism group `X ≃ₜ X` the topology induced by `f ↦ (f, f⁻¹)` into
`C(X, X) × C(X, X)`, with the compact-open topology on each factor. For locally compact `X` this
is a group topology (`TauCeti.instIsTopologicalGroupHomeomorph`): composition is continuous on
`C(X, X)` (`ContinuousMap.continuous_comp'`) and inversion swaps the two factors.

By the exponential law for locally compact `X`, a path `t ↦ f_t` in `X ≃ₜ X` uncurries to the
continuous maps `(t, x) ↦ f_t x` and `(t, x) ↦ f_t⁻¹ x`, which are the total map of an ambient
isotopy and its inverse; conversely the slices of an ambient isotopy form such a path. So
`Homeo₀(X)`, the final homeomorphisms of ambient isotopies, is the path component of the identity
(`TauCeti.pathComponent_one_homeomorph`).

## Main definitions

* `TauCeti.instTopologicalSpaceHomeomorph`: the topology on `X ≃ₜ X` induced by `f ↦ (f, f⁻¹)`.

## Main results

* `TauCeti.continuous_homeomorph_iff`: a map into `X ≃ₜ X` is continuous exactly when it and its
  pointwise inverse are continuous into `C(X, X)`.
* `TauCeti.instIsTopologicalGroupHomeomorph`: for locally compact `X`, `X ≃ₜ X` is a topological
  group.
* `TauCeti.AmbientIsotopy.pathHomeomorph`: the path of slices of an ambient isotopy.
* `TauCeti.AmbientIsotopy.ofPathHomeomorph`: the ambient isotopy of a path from `1` in `X ≃ₜ X`.
* `TauCeti.joined_one_iff_mem_ambientIsotopicToIdSubgroup`,
  `TauCeti.pathComponent_one_homeomorph`: for locally compact `X`, `Homeo₀(X)` is the path
  component of the identity.
-/

public section

noncomputable section

open unitInterval

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

/-- The **compact-open topology on the homeomorphism group** `X ≃ₜ X`: the topology induced by
`f ↦ (f, f⁻¹)` into `C(X, X) × C(X, X)`, each factor with the compact-open topology. -/
instance instTopologicalSpaceHomeomorph : TopologicalSpace (X ≃ₜ X) :=
  .induced (fun f ↦ ((f : C(X, X)), (f.symm : C(X, X)))) inferInstance

/-- The topology on `X ≃ₜ X` is induced by `f ↦ (f, f⁻¹)`. -/
theorem isInducing_homeomorph_toContinuousMap_prod :
    Topology.IsInducing fun f : X ≃ₜ X ↦ ((f : C(X, X)), (f.symm : C(X, X))) :=
  ⟨rfl⟩

/-- A map into `X ≃ₜ X` is continuous exactly when it and its pointwise inverse are continuous
into `C(X, X)`. -/
theorem continuous_homeomorph_iff {Z : Type*} [TopologicalSpace Z] {g : Z → X ≃ₜ X} :
    Continuous g ↔
      Continuous (fun z ↦ (g z : C(X, X))) ∧ Continuous (fun z ↦ ((g z).symm : C(X, X))) := by
  rw [isInducing_homeomorph_toContinuousMap_prod.continuous_iff, continuous_prodMk]
  rfl

/-- The inclusion `X ≃ₜ X → C(X, X)` is continuous. -/
@[fun_prop]
theorem continuous_homeomorph_toContinuousMap :
    Continuous fun f : X ≃ₜ X ↦ (f : C(X, X)) :=
  (continuous_homeomorph_iff.1 continuous_id).1

/-- Inversion followed by the inclusion `X ≃ₜ X → C(X, X)` is continuous. -/
@[fun_prop]
theorem continuous_homeomorph_symm_toContinuousMap :
    Continuous fun f : X ≃ₜ X ↦ (f.symm : C(X, X)) :=
  (continuous_homeomorph_iff.1 continuous_id).2

/-- **The homeomorphism group of a locally compact space is a topological group** for the
compact-open topology of `f ↦ (f, f⁻¹)`. -/
instance instIsTopologicalGroupHomeomorph [LocallyCompactSpace X] :
    IsTopologicalGroup (X ≃ₜ X) where
  continuous_mul := continuous_homeomorph_iff.2
    ⟨ContinuousMap.continuous_comp'.comp
        ((continuous_homeomorph_toContinuousMap.comp continuous_snd).prodMk
          (continuous_homeomorph_toContinuousMap.comp continuous_fst)),
      ContinuousMap.continuous_comp'.comp
        ((continuous_homeomorph_symm_toContinuousMap.comp continuous_fst).prodMk
          (continuous_homeomorph_symm_toContinuousMap.comp continuous_snd))⟩
  continuous_inv := continuous_homeomorph_iff.2
    ⟨continuous_homeomorph_symm_toContinuousMap, continuous_homeomorph_toContinuousMap⟩

namespace AmbientIsotopy

/-- The inverse of the time-`t` homeomorphism of an ambient isotopy is the time-`t` slice of the
inverse ambient isotopy. -/
theorem homeomorph_symm_apply (Φ : AmbientIsotopy X) (t : I) (y : X) :
    (Φ.homeomorph t).symm y = Φ.symm.toContinuousMap (t, y) := by
  rw [Homeomorph.symm_apply_eq, homeomorph_apply, apply_symm_apply_slice]

/-- The **path of slices** `t ↦ Φ_t` of an ambient isotopy, from the identity to its final
homeomorphism, in the homeomorphism group with the compact-open topology. -/
def pathHomeomorph (Φ : AmbientIsotopy X) : Path (1 : X ≃ₜ X) Φ.finalHomeomorph where
  toFun := Φ.homeomorph
  continuous_toFun := continuous_homeomorph_iff.2
    ⟨ContinuousMap.continuous_of_continuous_uncurry _ (by
        simpa [Function.uncurry_def] using Φ.toContinuousMap.continuous),
      ContinuousMap.continuous_of_continuous_uncurry _
        (Φ.symm.toContinuousMap.continuous.congr fun p ↦ (homeomorph_symm_apply Φ p.1 p.2).symm)⟩
  source' := Homeomorph.ext fun y ↦ by simp
  target' := Homeomorph.ext fun y ↦ by simp

@[simp]
theorem pathHomeomorph_apply (Φ : AmbientIsotopy X) (t : I) :
    Φ.pathHomeomorph t = Φ.homeomorph t := by
  simp [pathHomeomorph]

variable [LocallyCompactSpace X]

/-- The **ambient isotopy of a path** `γ` from the identity in the homeomorphism group of a
locally compact space: `(t, x) ↦ γ t x`, whose total map has the continuous inverse
`(t, x) ↦ (t, (γ t)⁻¹ x)` by the exponential law. -/
def ofPathHomeomorph {f : X ≃ₜ X} (γ : Path 1 f) : AmbientIsotopy X where
  toFun p := γ p.1 p.2
  continuous_toFun := ContinuousMap.continuous_uncurry_of_continuous
    ⟨fun t ↦ (γ t : C(X, X)), continuous_homeomorph_toContinuousMap.comp γ.continuous⟩
  isHomeomorph_total' :=
    (Homeomorph.mk
      { toFun := fun p : I × X ↦ (p.1, γ p.1 p.2)
        invFun := fun p ↦ (p.1, (γ p.1).symm p.2)
        left_inv := fun p ↦ by simp
        right_inv := fun p ↦ by simp }
      (continuous_fst.prodMk (ContinuousMap.continuous_uncurry_of_continuous
        ⟨fun t ↦ (γ t : C(X, X)), continuous_homeomorph_toContinuousMap.comp γ.continuous⟩))
      (continuous_fst.prodMk (ContinuousMap.continuous_uncurry_of_continuous
        ⟨fun t ↦ ((γ t).symm : C(X, X)),
          continuous_homeomorph_symm_toContinuousMap.comp γ.continuous⟩))).isHomeomorph
  map_zero_left' y := by simp

@[simp]
theorem ofPathHomeomorph_apply {f : X ≃ₜ X} (γ : Path 1 f) (p : I × X) :
    (ofPathHomeomorph γ).toContinuousMap p = γ p.1 p.2 :=
  (rfl)

/-- The final homeomorphism of the ambient isotopy of a path from `1` to `f` is `f`. -/
@[simp]
theorem finalHomeomorph_ofPathHomeomorph {f : X ≃ₜ X} (γ : Path 1 f) :
    (ofPathHomeomorph γ).finalHomeomorph = f :=
  Homeomorph.ext fun y ↦ by simp

end AmbientIsotopy

variable [LocallyCompactSpace X]

/-- **`Homeo₀(X)` is the path component of the identity.** For a locally compact space `X`, a
homeomorphism is joined to the identity in the compact-open topology exactly when it is the final
homeomorphism of an ambient isotopy. -/
theorem joined_one_iff_mem_ambientIsotopicToIdSubgroup {f : X ≃ₜ X} :
    Joined 1 f ↔ f ∈ ambientIsotopicToIdSubgroup X :=
  ⟨fun h ↦ mem_ambientIsotopicToIdSubgroup.2
      ⟨AmbientIsotopy.ofPathHomeomorph h.somePath,
        AmbientIsotopy.finalHomeomorph_ofPathHomeomorph _⟩,
    fun h ↦ by
      obtain ⟨Φ, rfl⟩ := mem_ambientIsotopicToIdSubgroup.1 h
      exact ⟨Φ.pathHomeomorph⟩⟩

/-- **`Homeo₀(X)` is the path component of the identity** of `X ≃ₜ X`, for locally compact
`X`. -/
theorem pathComponent_one_homeomorph :
    pathComponent (1 : X ≃ₜ X) = ambientIsotopicToIdSubgroup X := by
  ext f
  exact joined_one_iff_mem_ambientIsotopicToIdSubgroup

end TauCeti
