/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Circle.Normalize
public import TauCeti.Topology.VectorBundle.Associated.Circle
public import TauCeti.Topology.VectorBundle.ZeroSection
import Mathlib.Topology.LocalAtTarget

/-!
# The direction map from the nonzero vectors of a circle bundle's line

A principal circle bundle `P` over `B` has the line `L = P ×_{U(1)} ℂ`
(`TauCeti.AssociatedBundle Circle P ℂ`). A nonzero vector `[p, w]` of `L` determines the point
`p · (w / ‖w‖)` of `P`: replacing `(p, w)` by `(p · g, g⁻¹ w)` for `g : U(1)` does not change it,
because the direction of `g⁻¹ w` is `g⁻¹` times that of `w` (`Complex.circleDirection_smul`). This
gives a continuous map `L₀ → P` over `B` from the complement `L₀` of the zero section
(`TauCeti.PrincipalBundle.lineDirection`). It is a retraction of `L₀` onto `P`, embedded as the
unit vectors `[p, 1]`, so the projection `L₀ → B` factors through the total space of `P`
(`TauCeti.PrincipalBundle.proj_lineDirection`).

## Main results

* `TauCeti.PrincipalBundle.lineDirection`: the continuous map `[p, w] ↦ p · (w / ‖w‖)` from the
  nonzero vectors of `P ×_{U(1)} ℂ` to the total space of `P`.
* `TauCeti.PrincipalBundle.lineDirection_mk`: its value on a representative `(p, w)`.
* `TauCeti.PrincipalBundle.proj_lineDirection`: it lies over the identity of the base.
-/

public section

noncomputable section

open Bundle MulOpposite

namespace TauCeti.PrincipalBundle

variable {B : Type} [TopologicalSpace B]
  (P : B → Type) [TopologicalSpace (TotalSpace Circle P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle Circle P] [∀ b, MulAction Circleᵐᵒᵖ (P b)] [PrincipalBundle Circle P]

/-- The quotient map `(p, w) ↦ [p, w]` onto the line `P ×_{U(1)} ℂ`. -/
private abbrev lineMk (x : TotalSpace Circle P × ℂ) : TotalSpace ℂ (AssociatedBundle Circle P ℂ) :=
  ⟨x.1.proj, AssociatedBundle.mk Circle x.1.snd x.2⟩

variable {P} in
private theorem ne_zero_of_lineMk_mem {x : TotalSpace Circle P × ℂ}
    (hx : lineMk P x ∈ zeroSectionCompl ℂ (AssociatedBundle Circle P ℂ)) : x.2 ≠ 0 := by
  rintro h
  exact mem_zeroSectionCompl.1 hx (by simp [lineMk, h])

/-- The point `p • (w / ‖w‖)` of `P` over a pair `(p, w)` with `[p, w] ≠ 0`. -/
private def lineDirectionAux :
    C(lineMk P ⁻¹' zeroSectionCompl ℂ (AssociatedBundle Circle P ℂ), TotalSpace Circle P) :=
  ⟨fun x ↦ ⟨x.val.1.proj, op (Complex.circleDirection x.val.2) • x.val.1.snd⟩,
    Continuous.totalSpaceMk_smul (continuous_fst.comp continuous_subtypeVal)
      (continuousOn_univ.1 ((continuous_snd.comp continuous_subtypeVal).continuousOn.circleDirection
        fun x _ ↦ ne_zero_of_lineMk_mem x.property))⟩

/-- The quotient map `(p, w) ↦ [p, w]` restricted to the pairs with `[p, w] ≠ 0`. -/
private def lineMkRestrict :
    C(lineMk P ⁻¹' zeroSectionCompl ℂ (AssociatedBundle Circle P ℂ),
      zeroSectionCompl ℂ (AssociatedBundle Circle P ℂ)) :=
  ⟨(zeroSectionCompl ℂ (AssociatedBundle Circle P ℂ)).restrictPreimage (lineMk P),
    (AssociatedBundle.continuous_totalSpaceMk_mk Circle P ℂ).restrictPreimage⟩

private theorem isQuotientMap_lineMkRestrict : Topology.IsQuotientMap (lineMkRestrict P) :=
  ((AssociatedBundle.isOpenQuotientMap_totalSpaceMk_mk Circle P ℂ).restrictPreimage _).isQuotientMap

private theorem factorsThrough_lineDirectionAux :
    Function.FactorsThrough (lineDirectionAux P) (lineMkRestrict P) := by
  rintro ⟨⟨⟨b, p⟩, v⟩, hx⟩ ⟨⟨⟨b', q⟩, w⟩, hy⟩ h
  obtain ⟨g, hg⟩ := AssociatedBundle.totalSpaceMk_mk_eq_iff.1 (congrArg Subtype.val h)
  simp only [Prod.mk.injEq, TotalSpace.mk.injEq] at hg
  obtain ⟨⟨rfl, hq⟩, rfl⟩ := hg
  obtain rfl := eq_of_heq hq
  simp only [lineDirectionAux, ContinuousMap.coe_mk]
  rw [Complex.circleDirection_smul g⁻¹ (ne_zero_of_lineMk_mem hx), smul_smul, ← op_mul,
    mul_inv_cancel_left]

/-- **The direction map of the line of a circle bundle.** The continuous map from the nonzero
vectors of the line `P ×_{U(1)} ℂ` to the total space of `P` sending `[p, w]` to
`p · (w / ‖w‖)` (`TauCeti.PrincipalBundle.lineDirection_mk`). It is well defined because the
direction of `w` is equivariant for the circle action. -/
def lineDirection :
    C(zeroSectionCompl ℂ (AssociatedBundle Circle P ℂ), TotalSpace Circle P) :=
  (isQuotientMap_lineMkRestrict P).lift (lineDirectionAux P) (factorsThrough_lineDirectionAux P)

/-- The direction map sends the nonzero vector `[p, w]` to `p · (w / ‖w‖)`. -/
theorem lineDirection_mk (p : TotalSpace Circle P) (w : ℂ)
    (hw : TotalSpace.mk' ℂ p.proj (AssociatedBundle.mk Circle p.snd w) ∈
      zeroSectionCompl ℂ (AssociatedBundle Circle P ℂ)) :
    lineDirection P ⟨_, hw⟩ = ⟨p.proj, op (Complex.circleDirection w) • p.snd⟩ :=
  DFunLike.congr_fun ((isQuotientMap_lineMkRestrict P).lift_comp
    (lineDirectionAux P) (factorsThrough_lineDirectionAux P)) ⟨(p, w), hw⟩

/-- The direction map lies over the identity of the base: `[p, w]` and `p · (w / ‖w‖)` have the
same base point. -/
@[simp]
theorem proj_lineDirection (v : zeroSectionCompl ℂ (AssociatedBundle Circle P ℂ)) :
    (lineDirection P v).proj = (v : TotalSpace ℂ (AssociatedBundle Circle P ℂ)).proj := by
  obtain ⟨⟨⟨p, w⟩, hx⟩, rfl⟩ := (isQuotientMap_lineMkRestrict P).surjective v
  have h : lineMkRestrict P ⟨(p, w), hx⟩ = ⟨_, hx⟩ := rfl
  rw [h, lineDirection_mk]

end TauCeti.PrincipalBundle
