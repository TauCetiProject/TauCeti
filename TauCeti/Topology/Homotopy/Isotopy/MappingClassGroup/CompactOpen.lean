/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.PathConnected
public import TauCeti.Topology.Homeomorph.CompactOpen
public import TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup.Ambient

/-!
# The identity path component of the homeomorphism group

Give the homeomorphism group `X ≃ₜ X` the compact-open topology of
`TauCeti.instTopologicalSpaceHomeomorph`. By the exponential law for locally compact `X`, a path
`t ↦ f_t` in `X ≃ₜ X` uncurries to the continuous maps `(t, x) ↦ f_t x` and
`(t, x) ↦ f_t⁻¹ x`, which are the total map of an ambient isotopy and its inverse; conversely the
slices of an ambient isotopy form such a path. So `Homeo₀(X)`, the final homeomorphisms of ambient
isotopies, is the path component of the identity
(`TauCeti.pathComponent_one_eq_ambientIsotopicToIdSubgroup`).

## Main definitions

* `TauCeti.AmbientIsotopy.pathHomeomorph`: the path of slices of an ambient isotopy.
* `TauCeti.AmbientIsotopy.ofPathHomeomorph`: the ambient isotopy of a path from `1` in `X ≃ₜ X`.

## Main results

* `TauCeti.AmbientIsotopy.ofPathHomeomorph_pathHomeomorph`: the two constructions are inverse.
* `TauCeti.joined_one_iff_mem_ambientIsotopicToIdSubgroup`,
  `TauCeti.pathComponent_one_eq_ambientIsotopicToIdSubgroup`: for locally compact `X`,
  `Homeo₀(X)` is the path component of the identity.

## References

* B. Farb and D. Margalit, *A Primer on Mapping Class Groups*, Princeton University Press (2012),
  Ch. 1, §1.4.
-/

public section

noncomputable section

open unitInterval

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

namespace AmbientIsotopy

/-- The **path of slices** `t ↦ Φ_t` of an ambient isotopy, from the identity to its final
homeomorphism, in the homeomorphism group with the compact-open topology. -/
def pathHomeomorph (Φ : AmbientIsotopy X) : Path (1 : X ≃ₜ X) Φ.finalHomeomorph where
  toFun := Φ.homeomorph
  continuous_toFun := by
    have h (Ψ : AmbientIsotopy X) : Continuous fun t ↦ (Ψ.homeomorph t).toContinuousMap :=
      ContinuousMap.continuous_of_continuous_uncurry _ (by
        simpa [Function.uncurry_def] using Ψ.toContinuousMap.continuous)
    exact continuous_homeomorph_iff.2 ⟨h Φ, by simpa using h Φ.symm⟩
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
  continuous_toFun := (γ.continuous.comp continuous_fst).eval continuous_snd
  isHomeomorph_total' := Homeomorph.isHomeomorph <| .mk
    { toFun := fun p : I × X ↦ (p.1, γ p.1 p.2)
      invFun := fun p ↦ (p.1, (γ p.1).symm p.2)
      left_inv := fun p ↦ by simp
      right_inv := fun p ↦ by simp }
    (continuous_fst.prodMk ((γ.continuous.comp continuous_fst).eval continuous_snd))
    (continuous_fst.prodMk
      ((continuous_homeomorph_symm.comp (γ.continuous.comp continuous_fst)).eval continuous_snd))
  map_zero_left' y := by simp

@[simp]
theorem ofPathHomeomorph_apply {f : X ≃ₜ X} (γ : Path 1 f) (p : I × X) :
    (ofPathHomeomorph γ).toContinuousMap p = γ p.1 p.2 :=
  (rfl)

/-- The time-`t` slice of the ambient isotopy of a path `γ` is `γ t`. -/
@[simp]
theorem homeomorph_ofPathHomeomorph {f : X ≃ₜ X} (γ : Path 1 f) (t : I) :
    (ofPathHomeomorph γ).homeomorph t = γ t :=
  Homeomorph.ext fun y ↦ by simp

/-- The final homeomorphism of the ambient isotopy of a path from `1` to `f` is `f`. -/
@[simp]
theorem finalHomeomorph_ofPathHomeomorph {f : X ≃ₜ X} (γ : Path 1 f) :
    (ofPathHomeomorph γ).finalHomeomorph = f :=
  Homeomorph.ext fun y ↦ by simp

/-- The ambient isotopy of the path of slices of `Φ` is `Φ`. -/
@[simp]
theorem ofPathHomeomorph_pathHomeomorph (Φ : AmbientIsotopy X) :
    ofPathHomeomorph Φ.pathHomeomorph = Φ :=
  AmbientIsotopy.ext fun p ↦ by simp

/-- The path of slices of the ambient isotopy of a path `γ` is `γ`. -/
theorem coe_pathHomeomorph_ofPathHomeomorph {f : X ≃ₜ X} (γ : Path 1 f) :
    ⇑(ofPathHomeomorph γ).pathHomeomorph = ⇑γ :=
  funext fun t ↦ by simp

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
theorem pathComponent_one_eq_ambientIsotopicToIdSubgroup :
    pathComponent (1 : X ≃ₜ X) = ambientIsotopicToIdSubgroup X := by
  ext f
  exact joined_one_iff_mem_ambientIsotopicToIdSubgroup

end TauCeti
