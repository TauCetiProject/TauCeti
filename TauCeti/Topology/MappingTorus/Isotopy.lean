/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MappingTorus.Interval
public import TauCeti.Topology.MappingTorus.Section
public import TauCeti.Topology.PathSpace.Seamed.Isotopy
import TauCeti.Topology.Instances.AddCircle.UnitInterval

/-!
# Mapping tori along an ambient isotopy

Let `Φ` be an ambient isotopy of `F` (`TauCeti.AmbientIsotopy`), with time-`t` homeomorphisms
`Φ_t` and `Φ_0 = id`, and let `φ, ψ : F ≃ₜ F` with `ψ = Φ_1 ∘ φ`. Then the mapping tori of `φ` and
of `ψ` are homeomorphic over the circle, by

`[x, t] ↦ [Φ_t x, t]`,  `t ∈ [0, 1]`

(`TauCeti.MappingTorus.isotopyHomeomorph`). On the closed-interval model
`(F × [0, 1]) / ((x, 0) ∼ (φ x, 1))` (`TauCeti.IntervalMappingTorus`) this is well defined because
the glued pair `(x, 0) ∼ (φ x, 1)` goes to `(x, 0)` and `(Φ_1 (φ x), 1) = (ψ x, 1)`, which are glued
in the mapping torus of `ψ`. The inverse moves `[y, t]` by the inverse isotopy.

The homeomorphism is the identity on the fibre over `0` and lies over the identity of the circle
(`TauCeti.MappingTorus.proj_isotopyHomeomorph`). It is the map of mapping tori under which the
section of a `φ`-seamed path `γ` goes to the section of the `ψ`-seamed path `t ↦ Φ_t (γ t)`
(`TauCeti.SeamedPath.isotopyHomeomorph`):
`TauCeti.SeamedPath.sectionHomeomorph_isotopyHomeomorph_apply`, and on free loops
`TauCeti.SeamedPath.sectionLoop_isotopyHomeomorph`. So a loop of `φ`-seamed paths and its
transport along the isotopy sweep out tori that correspond under this homeomorphism.

## Main definitions

* `TauCeti.MappingTorus.isotopyHomeomorph Φ h`: the homeomorphism `[x, t] ↦ [Φ_t x, t]` from the
  mapping torus of `φ` to that of `ψ`, for `h : ∀ x, Φ_1 (φ x) = ψ x`.

## Main results

* `TauCeti.MappingTorus.isotopyHomeomorph_mk`, `TauCeti.MappingTorus.isotopyHomeomorph_symm_mk`:
  the homeomorphism moves `[x, t]`, `t ∈ [0, 1]`, by the isotopy at time `t`, and its inverse by
  the inverse isotopy.
* `TauCeti.MappingTorus.proj_isotopyHomeomorph`: it lies over the identity of the circle.
* `TauCeti.SeamedPath.sectionHomeomorph_isotopyHomeomorph_apply`,
  `TauCeti.SeamedPath.sectionLoop_isotopyHomeomorph`: it carries the section of a seamed path to
  the section of its transport along the isotopy.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 2.2, for the mapping
  torus.
* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapter 8, for isotopies.
-/

public section

noncomputable section

open unitInterval

namespace TauCeti

variable {F : Type*} [TopologicalSpace F] (Φ : AmbientIsotopy F) {φ ψ : F ≃ₜ F}

namespace MappingTorus

/-- The map `[x, t] ↦ [Φ_t x, t]` of closed-interval models of mapping tori, when
`Φ_1 ∘ φ = ψ`. -/
private def intervalIsotopyMap (h : ∀ x, Φ.final (φ x) = ψ x) :
    C(IntervalMappingTorus φ, IntervalMappingTorus ψ) where
  toFun := IntervalMappingTorus.lift φ
    (fun p : F × I ↦ IntervalMappingTorus.mk ψ (Φ.toContinuousMap (p.2, p.1)) p.2) fun x ↦ by
      dsimp only
      rw [Φ.map_zero_left, ← AmbientIsotopy.final_apply, h, IntervalMappingTorus.mk_apply_one]
  continuous_toFun := IntervalMappingTorus.continuous_lift φ _ <|
    (IntervalMappingTorus.continuous_mk ψ).comp
      ((Φ.toContinuousMap.continuous.comp continuous_swap).prodMk continuous_snd)

private theorem intervalIsotopyMap_mk (h : ∀ x, Φ.final (φ x) = ψ x) (x : F) (t : I) :
    intervalIsotopyMap Φ h (IntervalMappingTorus.mk φ x t) =
      IntervalMappingTorus.mk ψ (Φ.toContinuousMap (t, x)) t :=
  IntervalMappingTorus.lift_mk φ _ _ x t

/-- **Mapping tori along an ambient isotopy.** For an ambient isotopy `Φ` of `F` and homeomorphisms
`φ, ψ` of `F` with `Φ_1 ∘ φ = ψ`, moving the point `[x, t]`, `t ∈ [0, 1]`, of the mapping torus of
`φ` by the isotopy at time `t`, `[x, t] ↦ [Φ_t x, t]`, is a homeomorphism onto the mapping torus of
`ψ`. Its inverse moves `[y, t]` by the inverse isotopy. -/
def isotopyHomeomorph (h : ∀ x, Φ.final (φ x) = ψ x) : MappingTorus φ ≃ₜ MappingTorus ψ :=
  (IntervalMappingTorus.homeomorphMappingTorus φ).symm.trans <|
    (Homeomorph.mk
      { toFun := intervalIsotopyMap Φ h
        invFun := intervalIsotopyMap Φ.symm fun x ↦ by rw [← h, Φ.symm_final_final]
        left_inv z := by
          obtain ⟨⟨x, t⟩, rfl⟩ := IntervalMappingTorus.mk_surjective φ z
          simp only [intervalIsotopyMap_mk, AmbientIsotopy.symm_apply_apply_slice]
        right_inv z := by
          obtain ⟨⟨x, t⟩, rfl⟩ := IntervalMappingTorus.mk_surjective ψ z
          simp only [intervalIsotopyMap_mk, AmbientIsotopy.apply_symm_apply_slice] }
      (intervalIsotopyMap Φ h).continuous
      (intervalIsotopyMap Φ.symm fun x ↦ by rw [← h, Φ.symm_final_final]).continuous).trans
    (IntervalMappingTorus.homeomorphMappingTorus ψ)

/-- The homeomorphism `Y_φ ≃ₜ Y_ψ` along the isotopy sends `[x, t]`, for a time `t` in `[0, 1]`, to
`[Φ_t x, t]`. -/
@[simp]
theorem isotopyHomeomorph_mk (h : ∀ x, Φ.final (φ x) = ψ x) (x : F) (t : I) :
    isotopyHomeomorph Φ h (mk φ x t) = mk ψ (Φ.toContinuousMap (t, x)) t := by
  simp only [isotopyHomeomorph, Homeomorph.trans_apply,
    IntervalMappingTorus.homeomorphMappingTorus_symm_mk, Homeomorph.homeomorph_mk_coe,
    Equiv.coe_fn_mk, intervalIsotopyMap_mk, IntervalMappingTorus.homeomorphMappingTorus_mk]

/-- The inverse of the homeomorphism `Y_φ ≃ₜ Y_ψ` along the isotopy sends `[y, t]`, for a time `t`
in `[0, 1]`, to `[Φ_t⁻¹ y, t]`. -/
@[simp]
theorem isotopyHomeomorph_symm_mk (h : ∀ x, Φ.final (φ x) = ψ x) (y : F) (t : I) :
    (isotopyHomeomorph Φ h).symm (mk ψ y t) = mk φ (Φ.symm.toContinuousMap (t, y)) t := by
  rw [Homeomorph.symm_apply_eq, isotopyHomeomorph_mk, AmbientIsotopy.apply_symm_apply_slice]

/-- **The homeomorphism along the isotopy lies over the circle**: it keeps the circle coordinate. -/
@[simp]
theorem proj_isotopyHomeomorph (h : ∀ x, Φ.final (φ x) = ψ x) (z : MappingTorus φ) :
    proj ψ (isotopyHomeomorph Φ h z) = proj φ z := by
  obtain ⟨⟨x, t⟩, rfl⟩ := (IntervalMappingTorus.homeomorphMappingTorus φ).surjective.comp
    (IntervalMappingTorus.mk_surjective φ) z
  simp only [Function.comp_apply, IntervalMappingTorus.homeomorphMappingTorus_mk,
    isotopyHomeomorph_mk, proj_mk]

end MappingTorus

namespace SeamedPath

open MappingTorus

/-- **The section of a seamed path transported along an isotopy.** The section of the `ψ`-seamed
path `t ↦ Φ_t (γ t)` passes at `θ` through the image under `Y_φ ≃ₜ Y_ψ` of the point of the
section of `γ` at `θ`. -/
theorem sectionHomeomorph_isotopyHomeomorph_apply (h : ∀ x, Φ.final (φ x) = ψ x)
    (γ : SeamedPath φ) (θ : UnitAddCircle) :
    (sectionHomeomorph ψ (SeamedPath.isotopyHomeomorph Φ h γ)).val θ =
      MappingTorus.isotopyHomeomorph Φ h ((sectionHomeomorph φ γ).val θ) := by
  obtain ⟨t, rfl⟩ := AddCircle.surjective_ofUnitInterval (p := 1) θ
  have ht : AddCircle.ofUnitInterval 1 t = (((t : I) : ℝ) : UnitAddCircle) := by
    simp [AddCircle.ofUnitInterval_apply]
  rw [ht, sectionHomeomorph_apply, sectionHomeomorph_apply, isotopyHomeomorph_apply,
    MappingTorus.isotopyHomeomorph_mk]

/-- **The free loop of a seamed path transported along an isotopy** is the image under
`Y_φ ≃ₜ Y_ψ` of the free loop of the seamed path. -/
theorem sectionLoop_isotopyHomeomorph (h : ∀ x, Φ.final (φ x) = ψ x) (γ : SeamedPath φ) :
    sectionLoop ψ (SeamedPath.isotopyHomeomorph Φ h γ) =
      (MappingTorus.isotopyHomeomorph Φ h).toContinuousMap.comp (sectionLoop φ γ) := by
  ext z
  simp [sectionLoop_apply, sectionHomeomorph_isotopyHomeomorph_apply]

end SeamedPath

end TauCeti
