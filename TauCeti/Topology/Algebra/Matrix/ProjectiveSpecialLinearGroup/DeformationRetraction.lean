/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup.SpecialUnitary

/-!
# Descending retractions of `SL(n, 𝕜)` onto `SU(n)` to `PSL(n, 𝕜)`

Over `𝕜 = ℝ` or `ℂ`, every central element of `SL(n, 𝕜)` is a unitary scalar matrix, so two matrices
of `SL(n, 𝕜)` with the same class in `PSL(n, 𝕜) = SL(n, 𝕜) ⧸ Z` differ by left multiplication by a
central element of `SU(n)`. Hence a retraction `r : SL(n, 𝕜) → SU(n)` which commutes with left
multiplication by these central elements induces a retraction of `PSL(n, 𝕜)` onto the projective
special unitary group `PSU(n)`, the image of `SU(n)`
(`Matrix.ProjectiveSpecialLinearGroup.descendRetraction`). Likewise a strong deformation retraction
of `SL(n, 𝕜)` onto `SU(n)` commuting with the center descends to a strong deformation retraction of
`PSL(n, 𝕜)` onto `PSU(n)` (`Matrix.ProjectiveSpecialLinearGroup.descendHomotopyRel`); its end
commutes with the center as well
(`Matrix.SpecialLinearGroup.retraction_toSL_mul_of_homotopyRel`). Continuity of the descended
deformation holds because `SL(n, 𝕜) → PSL(n, 𝕜)` is an open quotient map, so that its product with
the unit interval is again a quotient map.

## Main definitions

* `Matrix.ProjectiveSpecialLinearGroup.descendRetraction`,
  `Matrix.ProjectiveSpecialLinearGroup.descendHomotopyRel`: the retraction and the deformation
  retraction of `PSL(n, 𝕜)` onto `PSU(n)` induced by a retraction or a deformation retraction of
  `SL(n, 𝕜)` onto `SU(n)` commuting with the center.

## Main results

* `Matrix.SpecialLinearGroup.retraction_toSL_mul_of_homotopyRel`: the end of a deformation
  retraction of `SL(n, 𝕜)` onto `SU(n)` commuting with the center commutes with the center.
* `Matrix.SpecialLinearGroup.retraction_toSL_of_homotopyRel`,
  `Matrix.ProjectiveSpecialLinearGroup.descendRetraction_toPSL`: the end of a deformation
  retraction of `SL(n, 𝕜)` onto `SU(n)` fixes `SU(n)`, and the descent of a retraction fixing
  `SU(n)` fixes `PSU(n)`.
* `Matrix.ProjectiveSpecialLinearGroup.descendRetraction_mk`,
  `Matrix.ProjectiveSpecialLinearGroup.descendHomotopyRel_mk`: the descended maps are induced by
  the maps of `SL(n, 𝕜)`.
-/

public section

noncomputable section

open scoped unitInterval ContinuousMap

namespace Matrix.ProjectiveSpecialLinearGroup

open Matrix.specialUnitaryGroup

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Two matrices of `SL(n, 𝕜)` with the same class in `PSL(n, 𝕜)` differ by left multiplication
by a special unitary matrix which is central in `SL(n, 𝕜)`. -/
private theorem exists_toSL_mul_eq {g g' : SpecialLinearGroup n 𝕜}
    (h : (g : ProjectiveSpecialLinearGroup n 𝕜) = g') :
    ∃ k : specialUnitaryGroup n 𝕜, toSL k ∈ Subgroup.center (SpecialLinearGroup n 𝕜) ∧
      g' = toSL k * g := by
  have hc := QuotientGroup.eq.mp h
  obtain ⟨k, hk⟩ := center_le_range_toSL hc
  refine ⟨k, hk ▸ hc, ?_⟩
  rw [hk, ← Subgroup.mem_center_iff.mp hc g, mul_inv_cancel_left]

/-- A homotopy relative to `SU(n)` from the identity of `SL(n, 𝕜)` to a retraction `r` onto
`SU(n)`, which commutes with left multiplication by the central elements of `SL(n, 𝕜)`, forces `r`
to commute with them too: `r` is the end of the homotopy. -/
theorem _root_.Matrix.SpecialLinearGroup.retraction_toSL_mul_of_homotopyRel
    {r : C(SpecialLinearGroup n 𝕜, specialUnitaryGroup n 𝕜)}
    (F : (ContinuousMap.id (SpecialLinearGroup n 𝕜)).HomotopyRel
      ((⟨toSL, continuous_toSL⟩ : C(specialUnitaryGroup n 𝕜, SpecialLinearGroup n 𝕜)).comp r)
      (Set.range toSL))
    (hF : ∀ (t : I) (k : specialUnitaryGroup n 𝕜) (g : SpecialLinearGroup n 𝕜),
      toSL k ∈ Subgroup.center (SpecialLinearGroup n 𝕜) → F (t, toSL k * g) = toSL k * F (t, g))
    (k : specialUnitaryGroup n 𝕜) (g : SpecialLinearGroup n 𝕜)
    (hk : toSL k ∈ Subgroup.center (SpecialLinearGroup n 𝕜)) :
    r (toSL k * g) = k * r g :=
  toSL_injective <| by
    have h := hF 1 k g hk
    rw [F.apply_one, F.apply_one] at h
    rw [map_mul toSL]
    exact h

/-- The end `r` of a homotopy relative to `SU(n)` from the identity of `SL(n, 𝕜)` to `r` fixes
`SU(n)`. -/
theorem _root_.Matrix.SpecialLinearGroup.retraction_toSL_of_homotopyRel
    {r : C(SpecialLinearGroup n 𝕜, specialUnitaryGroup n 𝕜)}
    (F : (ContinuousMap.id (SpecialLinearGroup n 𝕜)).HomotopyRel
      ((⟨toSL, continuous_toSL⟩ : C(specialUnitaryGroup n 𝕜, SpecialLinearGroup n 𝕜)).comp r)
      (Set.range toSL))
    (k : specialUnitaryGroup n 𝕜) :
    r (toSL k) = k :=
  toSL_injective (F.fst_eq_snd (Set.mem_range_self k)).symm

/-- **Descent of retractions of `SL(n, 𝕜)` onto `SU(n)`.** A retraction `r : SL(n, 𝕜) → SU(n)`
which commutes with left multiplication by the central elements of `SL(n, 𝕜)` induces a retraction
`PSL(n, 𝕜) → PSU(n)`: the class of `g` goes to the class of `r g`. -/
def descendRetraction (r : C(SpecialLinearGroup n 𝕜, specialUnitaryGroup n 𝕜))
    (hr : ∀ (k : specialUnitaryGroup n 𝕜) (g : SpecialLinearGroup n 𝕜),
      toSL k ∈ Subgroup.center (SpecialLinearGroup n 𝕜) → r (toSL k * g) = k * r g) :
    C(ProjectiveSpecialLinearGroup n 𝕜, (toPSL : specialUnitaryGroup n 𝕜 →* _).range) where
  toFun := Quotient.lift (fun g => toPSL.rangeRestrict (r g))
    fun g g' h => by
      obtain ⟨k, hk, rfl⟩ := exists_toSL_mul_eq (Quotient.sound h)
      have hk' : toPSL.rangeRestrict k = 1 := Subtype.ext <| by
        rw [MonoidHom.coe_rangeRestrict, OneMemClass.coe_one, ← MonoidHom.mem_ker, ker_toPSL]
        exact hk
      rw [hr k g hk, map_mul, hk', one_mul]
  continuous_toFun := Continuous.quotient_lift
    ((continuous_toPSL.comp r.continuous).subtype_mk _) _

/-- The descended retraction sends the class of `g` to the class of `r g`. -/
@[simp]
theorem descendRetraction_mk (r : C(SpecialLinearGroup n 𝕜, specialUnitaryGroup n 𝕜))
    (hr : ∀ (k : specialUnitaryGroup n 𝕜) (g : SpecialLinearGroup n 𝕜),
      toSL k ∈ Subgroup.center (SpecialLinearGroup n 𝕜) → r (toSL k * g) = k * r g)
    (g : SpecialLinearGroup n 𝕜) :
    descendRetraction r hr (g : ProjectiveSpecialLinearGroup n 𝕜) = toPSL.rangeRestrict (r g) :=
  (rfl)

/-- The descended retraction fixes `PSU(n)` when `r` fixes `SU(n)`. -/
theorem descendRetraction_toPSL (r : C(SpecialLinearGroup n 𝕜, specialUnitaryGroup n 𝕜))
    (hr : ∀ (k : specialUnitaryGroup n 𝕜) (g : SpecialLinearGroup n 𝕜),
      toSL k ∈ Subgroup.center (SpecialLinearGroup n 𝕜) → r (toSL k * g) = k * r g)
    (hr' : ∀ k : specialUnitaryGroup n 𝕜, r (toSL k) = k) (k : specialUnitaryGroup n 𝕜) :
    descendRetraction r hr (toPSL k) = toPSL.rangeRestrict k := by
  rw [toPSL_apply, descendRetraction_mk, hr']

variable {r : C(SpecialLinearGroup n 𝕜, specialUnitaryGroup n 𝕜)}

/-- The deformation of `PSL(n, 𝕜)` induced by a deformation `F` of `SL(n, 𝕜)` which commutes with
the center; it is well defined because the center consists of unitary scalars. -/
private def descendHomotopyAux
    (F : (ContinuousMap.id (SpecialLinearGroup n 𝕜)).HomotopyRel
      ((⟨toSL, continuous_toSL⟩ : C(specialUnitaryGroup n 𝕜, SpecialLinearGroup n 𝕜)).comp r)
      (Set.range toSL))
    (hF : ∀ (t : I) (k : specialUnitaryGroup n 𝕜) (g : SpecialLinearGroup n 𝕜),
      toSL k ∈ Subgroup.center (SpecialLinearGroup n 𝕜) → F (t, toSL k * g) = toSL k * F (t, g)) :
    C(I × ProjectiveSpecialLinearGroup n 𝕜, ProjectiveSpecialLinearGroup n 𝕜) where
  toFun p := Quotient.lift
    (fun g => ((F (p.1, g) : SpecialLinearGroup n 𝕜) : ProjectiveSpecialLinearGroup n 𝕜))
    (fun g g' h => by
      obtain ⟨k, hk, rfl⟩ := exists_toSL_mul_eq (Quotient.sound h)
      rw [hF p.1 k g hk, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr hk, one_mul])
    p.2
  -- `I × SL(n, 𝕜) → I × PSL(n, 𝕜)` is an open quotient map, and composed with it this map is the
  -- class of `F`.
  continuous_toFun :=
    (IsOpenQuotientMap.id.prodMap QuotientGroup.isOpenQuotientMap_mk).continuous_comp_iff.mp
      (QuotientGroup.continuous_mk.comp F.continuous)

private theorem descendHomotopyAux_mk
    (F : (ContinuousMap.id (SpecialLinearGroup n 𝕜)).HomotopyRel
      ((⟨toSL, continuous_toSL⟩ : C(specialUnitaryGroup n 𝕜, SpecialLinearGroup n 𝕜)).comp r)
      (Set.range toSL))
    (hF : ∀ (t : I) (k : specialUnitaryGroup n 𝕜) (g : SpecialLinearGroup n 𝕜),
      toSL k ∈ Subgroup.center (SpecialLinearGroup n 𝕜) → F (t, toSL k * g) = toSL k * F (t, g))
    (t : I) (g : SpecialLinearGroup n 𝕜) :
    descendHomotopyAux F hF (t, (g : ProjectiveSpecialLinearGroup n 𝕜)) =
      (F (t, g) : SpecialLinearGroup n 𝕜) :=
  (rfl)

/-- **Descent of deformation retractions of `SL(n, 𝕜)` onto `SU(n)`.** A homotopy relative to
`SU(n)` from the identity of `SL(n, 𝕜)` to a retraction `r : SL(n, 𝕜) → SU(n)`, which commutes with
left multiplication by the central elements of `SL(n, 𝕜)`, induces a homotopy relative to `PSU(n)`
from the identity of `PSL(n, 𝕜)` to the descended retraction `PSL(n, 𝕜) → PSU(n)`. -/
def descendHomotopyRel
    (F : (ContinuousMap.id (SpecialLinearGroup n 𝕜)).HomotopyRel
      ((⟨toSL, continuous_toSL⟩ : C(specialUnitaryGroup n 𝕜, SpecialLinearGroup n 𝕜)).comp r)
      (Set.range toSL))
    (hF : ∀ (t : I) (k : specialUnitaryGroup n 𝕜) (g : SpecialLinearGroup n 𝕜),
      toSL k ∈ Subgroup.center (SpecialLinearGroup n 𝕜) → F (t, toSL k * g) = toSL k * F (t, g)) :
    (ContinuousMap.id (ProjectiveSpecialLinearGroup n 𝕜)).HomotopyRel
      ((⟨Subtype.val, continuous_subtypeVal⟩ :
        C((toPSL : specialUnitaryGroup n 𝕜 →* _).range, ProjectiveSpecialLinearGroup n 𝕜)).comp
          (descendRetraction r (SpecialLinearGroup.retraction_toSL_mul_of_homotopyRel F hF)))
      ((toPSL : specialUnitaryGroup n 𝕜 →* ProjectiveSpecialLinearGroup n 𝕜).range) where
  toFun := descendHomotopyAux F hF
  continuous_toFun := (descendHomotopyAux F hF).continuous
  map_zero_left x := by
    induction x using QuotientGroup.induction_on with | H g => _
    rw [descendHomotopyAux_mk, F.apply_zero, ContinuousMap.id_apply, ContinuousMap.id_apply]
  map_one_left x := by
    induction x using QuotientGroup.induction_on with | H g => _
    rw [descendHomotopyAux_mk, F.apply_one]
    simp
  prop' t := by
    rintro _ ⟨k, rfl⟩
    simp only [ContinuousMap.coe_mk, ContinuousMap.id_apply, toPSL_apply]
    rw [descendHomotopyAux_mk, F.eq_fst t (Set.mem_range_self k), ContinuousMap.id_apply]

/-- The descended homotopy of `PSL(n, 𝕜)` is induced by the homotopy of `SL(n, 𝕜)`. -/
@[simp]
theorem descendHomotopyRel_mk
    (F : (ContinuousMap.id (SpecialLinearGroup n 𝕜)).HomotopyRel
      ((⟨toSL, continuous_toSL⟩ : C(specialUnitaryGroup n 𝕜, SpecialLinearGroup n 𝕜)).comp r)
      (Set.range toSL))
    (hF : ∀ (t : I) (k : specialUnitaryGroup n 𝕜) (g : SpecialLinearGroup n 𝕜),
      toSL k ∈ Subgroup.center (SpecialLinearGroup n 𝕜) → F (t, toSL k * g) = toSL k * F (t, g))
    (t : I) (g : SpecialLinearGroup n 𝕜) :
    descendHomotopyRel F hF (t, (g : ProjectiveSpecialLinearGroup n 𝕜)) =
      (F (t, g) : SpecialLinearGroup n 𝕜) :=
  descendHomotopyAux_mk F hF t g

end Matrix.ProjectiveSpecialLinearGroup
