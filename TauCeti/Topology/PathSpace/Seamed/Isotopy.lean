/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Isotopy.Basic
public import TauCeti.Topology.PathSpace.Seamed.Basic

/-!
# Seamed paths along an ambient isotopy

Let `Φ` be an ambient isotopy of `X` (`TauCeti.AmbientIsotopy`), a continuous family of
homeomorphisms `Φ_t`, `t ∈ [0, 1]`, starting at `Φ_0 = id`, and let `φ, ψ : X → X` with
`ψ = Φ_1 ∘ φ`. Moving each point of a `φ`-seamed path `γ` by the isotopy at its own time,

`γ ↦ (t ↦ Φ_t (γ t))`,

gives a `ψ`-seamed path: it starts at `Φ_0 (γ 0) = γ 0` and ends at
`Φ_1 (γ 1) = Φ_1 (φ (γ 0)) = ψ (γ 0)`. Undoing the isotopy pointwise is the inverse, so this is a
homeomorphism between the spaces of `φ`-seamed and of `ψ`-seamed paths
(`TauCeti.SeamedPath.isotopyHomeomorph`).

This is how the configuration space of the Floer theory of a symplectomorphism is transported
along a Hamiltonian deformation of the symplectomorphism. For `φ = id` the `φ`-seamed paths are the
free loops (`TauCeti.SeamedPath.idHomeomorph`), and the homeomorphism identifies free loops `v`
with `Φ_1`-seamed paths `t ↦ Φ_t (v t)`. For the flow `Φ_t = φ_H^t` of a Hamiltonian `H` this is
the dictionary `w(s, t) = φ_H^t (v(s, t))` between Hamiltonian Floer cylinders and the cylinders
of the fixed-point Floer theory of `φ_H^1`; the constant loop at a point `x` goes to the
trajectory `t ↦ φ_H^t x`.

## Main definitions

* `TauCeti.SeamedPath.isotopyHomeomorph Φ h`: the homeomorphism `γ ↦ (t ↦ Φ_t (γ t))` from the
  `φ`-seamed paths to the `ψ`-seamed paths, for `h : ∀ x, Φ_1 (φ x) = ψ x`.

## Main results

* `TauCeti.SeamedPath.isotopyHomeomorph_apply`, `TauCeti.SeamedPath.isotopyHomeomorph_symm_apply`:
  the homeomorphism and its inverse move each point by the isotopy, respectively its inverse, at
  its own time.
* `TauCeti.SeamedPath.isotopyHomeomorph_refl`: the constant isotopy gives the identity.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. 120 (1989),
  575–611.
* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), 221–311, §3.1.
-/

public section

noncomputable section

open unitInterval

namespace TauCeti.SeamedPath

variable {X : Type*} [TopologicalSpace X] (Φ : AmbientIsotopy X) {φ ψ : X → X}

/-- The seam relation of the path `t ↦ Φ_t (γ t)` for a `φ`-seamed path `γ`, when
`Φ_1 ∘ φ = ψ`. -/
private theorem apply_isotopy_seam (h : ∀ x, Φ.final (φ x) = ψ x) (γ : SeamedPath φ) :
    Φ.toContinuousMap (1, γ.val 1) = ψ (Φ.toContinuousMap (0, γ.val 0)) := by
  rw [Φ.map_zero_left, apply_one, ← h, AmbientIsotopy.final_apply]

/-- The map `γ ↦ (t ↦ Φ_t (γ t))` from `φ`-seamed paths to `ψ`-seamed paths, when
`Φ_1 ∘ φ = ψ`. -/
private def isotopyMap (h : ∀ x, Φ.final (φ x) = ψ x) : C(SeamedPath φ, SeamedPath ψ) :=
  continuousFamily (fun p : SeamedPath φ × I ↦ Φ.toContinuousMap (p.2, p.1.val p.2))
    (Φ.toContinuousMap.continuous.comp (continuous_snd.prodMk
      (continuous_eval.comp ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd))))
    (apply_isotopy_seam Φ h)

private theorem isotopyMap_apply (h : ∀ x, Φ.final (φ x) = ψ x) (γ : SeamedPath φ) (t : I) :
    (isotopyMap Φ h γ).val t = Φ.toContinuousMap (t, γ.val t) :=
  continuousFamily_apply _ _ _ γ t

/-- **Seamed paths along an ambient isotopy.** For an ambient isotopy `Φ` of `X` and maps
`φ, ψ : X → X` with `Φ_1 ∘ φ = ψ`, moving each point of a `φ`-seamed path by the isotopy at its own
time, `γ ↦ (t ↦ Φ_t (γ t))`, is a homeomorphism onto the `ψ`-seamed paths. Its inverse moves each
point by the inverse isotopy, `γ ↦ (t ↦ Φ_t⁻¹ (γ t))`. -/
def isotopyHomeomorph (h : ∀ x, Φ.final (φ x) = ψ x) : SeamedPath φ ≃ₜ SeamedPath ψ where
  toFun := isotopyMap Φ h
  invFun := isotopyMap Φ.symm fun x ↦ by rw [← h, Φ.symm_final_final]
  left_inv γ := ext fun t ↦ by rw [isotopyMap_apply, isotopyMap_apply,
    AmbientIsotopy.symm_apply_apply_slice]
  right_inv γ := ext fun t ↦ by rw [isotopyMap_apply, isotopyMap_apply,
    AmbientIsotopy.apply_symm_apply_slice]
  continuous_toFun := (isotopyMap Φ h).continuous
  continuous_invFun := (isotopyMap Φ.symm fun x ↦ by rw [← h, Φ.symm_final_final]).continuous

/-- The seamed path `isotopyHomeomorph Φ h γ` passes at time `t` through `Φ_t (γ t)`. -/
@[simp]
theorem isotopyHomeomorph_apply (h : ∀ x, Φ.final (φ x) = ψ x) (γ : SeamedPath φ) (t : I) :
    (isotopyHomeomorph Φ h γ).val t = Φ.toContinuousMap (t, γ.val t) :=
  isotopyMap_apply Φ h γ t

/-- The inverse of `isotopyHomeomorph Φ h` moves the point at time `t` by the inverse isotopy,
`Φ_t⁻¹`. -/
@[simp]
theorem isotopyHomeomorph_symm_apply (h : ∀ x, Φ.final (φ x) = ψ x) (γ : SeamedPath ψ) (t : I) :
    ((isotopyHomeomorph Φ h).symm γ).val t = Φ.symm.toContinuousMap (t, γ.val t) :=
  isotopyMap_apply Φ.symm _ γ t

/-- The constant isotopy moves no seamed path. -/
@[simp]
theorem isotopyHomeomorph_refl :
    isotopyHomeomorph (AmbientIsotopy.refl X) (fun x ↦ AmbientIsotopy.final_refl (φ x)) =
      Homeomorph.refl (SeamedPath φ) :=
  Homeomorph.ext fun _ ↦ ext fun _ ↦ by simp

end TauCeti.SeamedPath
