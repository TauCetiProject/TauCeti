/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MappingTorus.Section
import TauCeti.Topology.Instances.AddCircle.UnitInterval

/-!
# The mapping torus of the inverse

The mapping torus of a homeomorphism `φ : F ≃ₜ F` and that of its inverse are homeomorphic, by
reversing the circle coordinate: `[x, t] ↦ [x, 1 - t]`
(`TauCeti.MappingTorus.symmHomeomorph`). The identification `(φ x, t + 1) ~ (x, t)` defining `Y_φ`
becomes `(φ x, -t) ~ (x, 1 - t)`, which is the identification `(φ⁻¹ y, s + 1) ~ (y, s)` defining
`Y_{φ⁻¹}`, for `y = φ x` and `s = -t`. The homeomorphism is the identity on the fibre coordinate
and covers the reflection `θ ↦ -θ` of the circle (`TauCeti.MappingTorus.proj_symmHomeomorph`).

Reversing time in a `φ`-seamed path gives a `φ⁻¹`-seamed path
(`TauCeti.SeamedPath.symmHomeomorph`). On sections of the two mapping tori, reversal is this
homeomorphism together with the reflection of the circle: the section of the reversed path at `θ`
is the image of the section of the path at `-θ`
(`TauCeti.SeamedPath.sectionHomeomorph_symmHomeomorph_apply`). So a family of seamed paths and its
reversal sweep out the same set, related by the homeomorphism, with the circle coordinate reversed
(`TauCeti.SeamedPath.sectionFamily_comp_symmHomeomorph`). This is how the Floer data of a
symplectomorphism are compared with those of its inverse: the torus swept out by a loop of
reversed seamed paths is the image of the torus swept out by the loop, with the opposite
orientation.

## Main definitions

* `TauCeti.MappingTorus.symmHomeomorph φ`: the homeomorphism `Y_φ ≃ₜ Y_{φ⁻¹}`,
  `[x, t] ↦ [x, 1 - t]`.

## Main results

* `TauCeti.MappingTorus.proj_symmHomeomorph`: it covers the reflection of the circle.
* `TauCeti.SeamedPath.sectionHomeomorph_symmHomeomorph_apply`: the section of a reversed seamed
  path is the image of the section of the path, read backwards.
* `TauCeti.SeamedPath.sectionFamily_comp_symmHomeomorph`: the same for families of seamed paths.

## References

* A. Hatcher, *Algebraic Topology*, Section 2.2, for the mapping torus.
-/

public section

noncomputable section

open Set Topology unitInterval

namespace TauCeti

variable {F : Type*} [TopologicalSpace F] (φ : F ≃ₜ F)

namespace MappingTorus

/-- Reversing the height is compatible with the identifications of the mapping tori of `ψ` and of
its inverse `χ`: `[(ψ ^ n) x, t + n] ↦ [(ψ ^ n) x, 1 - (t + n)]` and `[x, t] ↦ [x, 1 - t]` agree in
`Y_χ`. -/
private theorem mk_one_sub_add {ψ χ : F ≃ₜ F} (h : ψ.symm = χ) (n : ℤ) (x : F) (t : ℝ) :
    mk χ ((ψ ^ n) x) (1 - (t + n)) = mk χ x (1 - t) := by
  subst h
  -- `ψ.symm` is the inverse of `ψ` in the group of homeomorphisms, by definition.
  have hpow : (ψ.symm ^ (-n)) x = (ψ ^ n) x := by
    rw [show ψ.symm = ψ⁻¹ from rfl, inv_zpow', neg_neg]
  rw [← hpow, show 1 - (t + n) = (1 - t) + ((-n : ℤ) : ℝ) by push_cast; ring, mk_vadd]

/-- Reversing the circle coordinate, `[x, t] ↦ [x, 1 - t]`, from the mapping torus of `ψ` to that
of its inverse `χ`. -/
private def symmFun {ψ χ : F ≃ₜ F} (h : ψ.symm = χ) : MappingTorus ψ → MappingTorus χ :=
  lift ψ (fun p ↦ mk χ p.1 (1 - p.2)) (mk_one_sub_add h)

private theorem symmFun_mk {ψ χ : F ≃ₜ F} (h : ψ.symm = χ) (x : F) (t : ℝ) :
    symmFun h (mk ψ x t) = mk χ x (1 - t) :=
  lift_mk ψ _ _ x t

private theorem continuous_symmFun {ψ χ : F ≃ₜ F} (h : ψ.symm = χ) : Continuous (symmFun h) :=
  continuous_lift ψ _ <|
    (continuous_mk χ).comp (continuous_fst.prodMk (continuous_const.sub continuous_snd))

/-- **The mapping torus of the inverse.** Reversing the circle coordinate, `[x, t] ↦ [x, 1 - t]`,
is a homeomorphism from the mapping torus of `φ` to the mapping torus of `φ⁻¹`. -/
def symmHomeomorph : MappingTorus φ ≃ₜ MappingTorus φ.symm where
  toFun := symmFun (rfl : φ.symm = φ.symm)
  invFun := symmFun φ.symm_symm
  left_inv z := by
    obtain ⟨⟨x, t⟩, rfl⟩ := mk_surjective φ z
    rw [symmFun_mk, symmFun_mk, sub_sub_cancel]
  right_inv z := by
    obtain ⟨⟨x, t⟩, rfl⟩ := mk_surjective φ.symm z
    rw [symmFun_mk, symmFun_mk, sub_sub_cancel]
  continuous_toFun := continuous_symmFun _
  continuous_invFun := continuous_symmFun _

/-- The homeomorphism `Y_φ ≃ₜ Y_{φ⁻¹}` sends `[x, t]` to `[x, 1 - t]`. -/
@[simp]
theorem symmHomeomorph_mk (x : F) (t : ℝ) : symmHomeomorph φ (mk φ x t) = mk φ.symm x (1 - t) :=
  symmFun_mk rfl x t

/-- The inverse of the homeomorphism `Y_φ ≃ₜ Y_{φ⁻¹}` sends `[x, t]` to `[x, 1 - t]`. -/
@[simp]
theorem symmHomeomorph_symm_mk (x : F) (t : ℝ) :
    (symmHomeomorph φ).symm (mk φ.symm x t) = mk φ x (1 - t) :=
  symmFun_mk φ.symm_symm x t

/-- The homeomorphism `Y_φ ≃ₜ Y_{φ⁻¹}` covers the reflection `θ ↦ -θ` of the circle. -/
@[simp]
theorem proj_symmHomeomorph (z : MappingTorus φ) :
    proj φ.symm (symmHomeomorph φ z) = -proj φ z := by
  obtain ⟨⟨x, t⟩, rfl⟩ := mk_surjective φ z
  simp [AddCircle.coe_period]

end MappingTorus

namespace SeamedPath

open MappingTorus

/-- **The section of a reversed seamed path.** The section of the `φ⁻¹`-seamed path obtained by
reversing a `φ`-seamed path `γ` passes at `θ` through the image under `Y_φ ≃ₜ Y_{φ⁻¹}` of the
point of the section of `γ` at `-θ`. -/
theorem sectionHomeomorph_symmHomeomorph_apply (γ : SeamedPath φ) (θ : UnitAddCircle) :
    (sectionHomeomorph φ.symm (SeamedPath.symmHomeomorph φ γ)).val θ =
      MappingTorus.symmHomeomorph φ ((sectionHomeomorph φ γ).val (-θ)) := by
  obtain ⟨t, rfl⟩ := AddCircle.surjective_ofUnitInterval (p := 1) θ
  have hθ : -AddCircle.ofUnitInterval 1 t = (((σ t : I) : ℝ) : UnitAddCircle) := by
    simp [AddCircle.ofUnitInterval_apply, AddCircle.coe_period]
  have ht : AddCircle.ofUnitInterval 1 t = (((t : I) : ℝ) : UnitAddCircle) := by
    simp [AddCircle.ofUnitInterval_apply]
  rw [hθ, ht, sectionHomeomorph_apply, sectionHomeomorph_apply, symmHomeomorph_apply,
    symmHomeomorph_mk, coe_symm_eq, sub_sub_cancel]

variable {K : Type*} [TopologicalSpace K]

/-- **The family of sections of reversed seamed paths.** For a family `ℓ` of `φ`-seamed paths, the
family of sections of the reversed `φ⁻¹`-seamed paths is the image under `Y_φ ≃ₜ Y_{φ⁻¹}` of the
family of sections of `ℓ`, with the circle coordinate reversed: `(k, θ) ↦ s_k (-θ)`. -/
theorem sectionFamily_comp_symmHomeomorph (ℓ : C(K, SeamedPath φ)) :
    sectionFamily φ.symm ((SeamedPath.symmHomeomorph φ : C(SeamedPath φ, SeamedPath φ.symm)).comp
        ℓ) =
      (MappingTorus.symmHomeomorph φ : C(MappingTorus φ, MappingTorus φ.symm)).comp
        ((sectionFamily φ ℓ).comp
          ((ContinuousMap.id K).prodMap ⟨fun θ : UnitAddCircle ↦ -θ, continuous_neg⟩)) := by
  ext ⟨k, θ⟩
  simp [sectionHomeomorph_symmHomeomorph_apply]

end SeamedPath

end TauCeti
