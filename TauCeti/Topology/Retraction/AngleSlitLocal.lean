/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Retraction.AngleSlit

/-!
# The local interior slit model as an angle cut space

`TauCeti.planeSlitGluing` models the cut topology near an interior point of a proper ray: the
plane `ℝ × ℝ` cut along the `x`-axis, represented by the disjoint union of the closed upper and
lower half-planes. This file realizes it as an exact instance of the global angle cut construction
`TauCeti.AngleCut`:

* `TauCeti.planeAngleMap : C(ℝ × ℝ, AddCircle (2π))` is the local angle map
  `(x, y) ↦ exp (2π i · y / (2 (1 + |y|)))`, whose zero fibre is the `x`-axis;
* `TauCeti.planeAngleMap_eq_ofUnitInterval_iff` classifies the fibres of the cut space: over the
  upper half-plane the interval coordinate is `y / (2 (1 + y)) ∈ [0, 1/2)`, over the lower
  half-plane it is `1 + y / (2 (1 - y)) ∈ (1/2, 1]`, and over the `x`-axis the two points have
  coordinates `0` and `1`;
* `TauCeti.planeSlitHomeomorph : (↥SlitUpperHalfPlane ⊕ ↥SlitLowerHalfPlane) ≃ₜ AngleCut
  (ℝ × ℝ) planeAngleMap` is the explicit homeomorphism;
* `TauCeti.planeSlitHomeomorph_q` and `TauCeti.planeSlitHomeomorph_mem_B` show that it conjugates
  the gluing maps and identifies the cut boundary with `planeSlitGluing.B`: the local model is the
  angle cut space of the local angle map with empty original boundary.

## Main results

* `TauCeti.planeAngleMap`: the local interior angle map on the plane.
* `TauCeti.planeAngleMap_eq_ofUnitInterval_iff`: the fibre classification of its cut space.
* `TauCeti.planeSlitHomeomorph`: the local model homeomorphism onto the angle cut space.
* `TauCeti.planeSlitHomeomorph_q`, `TauCeti.planeSlitHomeomorph_mem_B`: compatibility of the
  homeomorphism with the gluing map and the cut boundary.
-/

public section

noncomputable section

open Set Topology
open scoped unitInterval

namespace TauCeti

/-! ### The local phase function and its fibres -/

/-- The local phase `y ↦ y / (2 (1 + |y|))`, a homeomorphism from `ℝ` onto `(-1/2, 1/2)`
vanishing only at `0`. -/
def planePhase (y : ℝ) : ℝ := y / (2 * (1 + |y|))

/-- The local phase function is continuous. -/
lemma continuous_planePhase : Continuous planePhase := by
  have hnum : Continuous fun y : ℝ => y := continuous_id
  have hden : Continuous fun y : ℝ => 2 * (1 + |y|) :=
    (continuous_const.add continuous_abs).const_mul 2
  exact hnum.div hden fun y => by nlinarith [abs_nonneg y]

lemma planePhase_abs_lt (y : ℝ) : |planePhase y| < 1 / 2 := by
  have hpos : 0 < 2 * (1 + |y|) := by nlinarith [abs_nonneg y]
  rw [planePhase, abs_div, abs_of_pos hpos, div_lt_iff₀ hpos]
  nlinarith

lemma planePhase_nonneg_iff (y : ℝ) : 0 ≤ planePhase y ↔ 0 ≤ y := by
  constructor
  · intro h
    by_contra hy
    have hy' : y < 0 := lt_of_not_ge hy
    have hden : 0 < 2 * (1 + |y|) := by nlinarith [abs_nonneg y]
    have : planePhase y < 0 := div_neg_of_neg_of_pos hy' hden
    linarith
  · intro hy
    have hden : 0 < 2 * (1 + |y|) := by nlinarith [abs_nonneg y]
    exact div_nonneg hy hden.le

lemma planePhase_nonpos_iff (y : ℝ) : planePhase y ≤ 0 ↔ y ≤ 0 := by
  constructor
  · intro h
    by_contra hy
    have hy' : 0 < y := lt_of_not_ge hy
    have hden : 0 < 2 * (1 + |y|) := by nlinarith [abs_nonneg y]
    have : 0 < planePhase y := div_pos hy' hden
    linarith
  · intro hy
    have hden : 0 < 2 * (1 + |y|) := by nlinarith [abs_nonneg y]
    exact div_nonpos_of_nonpos_of_nonneg hy hden.le

lemma planePhase_zero_iff (y : ℝ) : planePhase y = 0 ↔ y = 0 := by
  constructor
  · intro h
    by_contra hy
    rcases lt_or_gt_of_ne hy with hlt | hgt
    · have hneg : planePhase y < 0 :=
        div_neg_of_neg_of_pos hlt (by nlinarith [abs_nonneg y])
      linarith
    · have hpos : 0 < planePhase y :=
        div_pos hgt (by nlinarith [abs_nonneg y])
      linarith
  · rintro rfl
    simp [planePhase]

lemma planePhase_eq_of_nonneg {y : ℝ} (hy : 0 ≤ y) :
    planePhase y = y / (2 * (1 + y)) := by
  rw [planePhase, abs_of_nonneg hy]

lemma planePhase_eq_of_nonpos {y : ℝ} (hy : y ≤ 0) :
    planePhase y = y / (2 * (1 - y)) := by
  rw [planePhase, abs_of_nonpos hy]
  ring_nf

lemma planePhase_inj : Function.Injective planePhase := by
  intro y z hyz
  by_cases hy : 0 ≤ y <;> by_cases hz : 0 ≤ z
  · rw [planePhase_eq_of_nonneg hy, planePhase_eq_of_nonneg hz] at hyz
    have hy' : 2 * (1 + y) ≠ 0 := by positivity
    have hz' : 2 * (1 + z) ≠ 0 := by positivity
    field_simp [hy', hz'] at hyz
    ring_nf at hyz
    linarith
  · have hlt : planePhase z < 0 :=
      div_neg_of_neg_of_pos (lt_of_not_ge hz) (by nlinarith [abs_nonneg z])
    have hge : 0 ≤ planePhase y := (planePhase_nonneg_iff y).mpr hy
    linarith [hlt, hge, hyz]
  · have hlt : planePhase y < 0 :=
      div_neg_of_neg_of_pos (lt_of_not_ge hy) (by nlinarith [abs_nonneg y])
    have hge : 0 ≤ planePhase z := (planePhase_nonneg_iff z).mpr hz
    linarith [hlt, hge, hyz]
  · rw [planePhase_eq_of_nonpos (le_of_not_ge hy), planePhase_eq_of_nonpos (le_of_not_ge hz)]
      at hyz
    have hy0 : y < 0 := lt_of_not_ge hy
    have hz0 : z < 0 := lt_of_not_ge hz
    have hy1 : 1 - y ≠ 0 := by linarith [hy0]
    have hz1 : 1 - z ≠ 0 := by linarith [hz0]
    have hcross : y * (1 - z) = z * (1 - y) := by
      field_simp [hy1, hz1] at hyz
      linarith [hyz]
    nlinarith [hcross]

/-! ### The local interior angle map -/

/-- The local interior angle map on the plane: `(x, y) ↦ exp (2π i · planePhase y)`. Its zero
fibre is the `x`-axis. -/
@[expose]
def planeAngleMap : C(ℝ × ℝ, AddCircle (2 * Real.pi)) where
  toFun p := ((2 * Real.pi * planePhase p.2 : ℝ) : AddCircle (2 * Real.pi))
  continuous_toFun :=
    (AddCircle.continuous_mk' (p := 2 * Real.pi)).comp
      (continuous_const.mul (continuous_planePhase.comp continuous_snd))

@[simp]
lemma planeAngleMap_apply (p : ℝ × ℝ) :
    planeAngleMap p = ((2 * Real.pi * planePhase p.2 : ℝ) : AddCircle (2 * Real.pi)) := rfl

/-- **Fibre classification of the local interior angle map.** The cut space over `p = (x, y)` has
the interval coordinate `t = y / (2 (1 + y))` on the upper half-plane and
`t = 1 + y / (2 (1 - y))` on the lower half-plane; on the `x`-axis both endpoints `0` and `1`
occur. -/
theorem planeAngleMap_eq_ofUnitInterval_iff {p : ℝ × ℝ} {t : I} :
    planeAngleMap p = AddCircle.ofUnitInterval (2 * Real.pi) t ↔
      (0 ≤ p.2 ∧ (t : ℝ) = p.2 / (2 * (1 + p.2))) ∨
        (p.2 ≤ 0 ∧ (t : ℝ) = 1 + p.2 / (2 * (1 - p.2))) := by
  have hp : 0 < 2 * Real.pi := by positivity
  have hiff : planeAngleMap p = AddCircle.ofUnitInterval (2 * Real.pi) t ↔
      ∃ n : ℤ, (n : ℝ) * (2 * Real.pi) =
        2 * Real.pi * planePhase p.2 - (t : ℝ) * (2 * Real.pi) := by
    constructor
    · intro h
      have h0 : ((2 * Real.pi * planePhase p.2 - (t : ℝ) * (2 * Real.pi) : ℝ) :
          AddCircle (2 * Real.pi)) = 0 := by
        rw [AddCircle.coe_sub]
        have h' : ((2 * Real.pi * planePhase p.2 : ℝ) : AddCircle (2 * Real.pi)) =
            AddCircle.ofUnitInterval (2 * Real.pi) t := by
          simpa only [planeAngleMap_apply] using h
        rw [h', ← AddCircle.ofUnitInterval_apply, sub_self]
      obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := 2 * Real.pi)).mp h0
      refine ⟨n, ?_⟩
      rw [zsmul_eq_mul] at hn
      exact hn
    · rintro ⟨n, hn⟩
      have h0 : ((2 * Real.pi * planePhase p.2 - (t : ℝ) * (2 * Real.pi) : ℝ) :
          AddCircle (2 * Real.pi)) = 0 := by
        refine (AddCircle.coe_eq_zero_iff (p := 2 * Real.pi)).mpr ⟨n, ?_⟩
        rw [zsmul_eq_mul]
        exact hn
      rw [AddCircle.coe_sub, sub_eq_zero] at h0
      simpa only [planeAngleMap_apply, AddCircle.ofUnitInterval_apply] using h0
  rw [hiff]
  constructor
  · rintro ⟨n, hn⟩
    have hnt : (n : ℝ) = planePhase p.2 - (t : ℝ) := by
      have h : (n : ℝ) * (2 * Real.pi) = (planePhase p.2 - (t : ℝ)) * (2 * Real.pi) := by
        rw [sub_mul, hn]
        ring
      exact mul_right_cancel₀ hp.ne' h
    have hψ := planePhase_abs_lt p.2
    have hψ₁ : -(1 / 2 : ℝ) < planePhase p.2 := (abs_lt.mp hψ).1
    have hψ₂ : planePhase p.2 < (1 / 2 : ℝ) := (abs_lt.mp hψ).2
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.property.1
    have ht1 : (t : ℝ) ≤ 1 := t.property.2
    have hlow : -(3 / 2 : ℝ) < (n : ℝ) := by rw [hnt]; linarith
    have hhigh : (n : ℝ) < (1 / 2 : ℝ) := by rw [hnt]; linarith
    have hn_cases : n = -1 ∨ n = 0 := by
      have h1 : (-2 : ℤ) < n := by exact_mod_cast (by linarith : (-2 : ℝ) < (n : ℝ))
      have h2 : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < (1 : ℝ))
      omega
    rcases hn_cases with rfl | rfl
    · right
      have ht_eq : (t : ℝ) = planePhase p.2 + 1 := by norm_num at hnt; linarith
      have hψle : planePhase p.2 ≤ 0 := by norm_num at hnt; linarith
      have hy : p.2 ≤ 0 := (planePhase_nonpos_iff p.2).mp hψle
      refine ⟨hy, ?_⟩
      rw [ht_eq, planePhase_eq_of_nonpos hy]
      ring
    · left
      have ht_eq : (t : ℝ) = planePhase p.2 := by norm_num at hnt; linarith
      have hψge : 0 ≤ planePhase p.2 := by norm_num at hnt; linarith
      have hy : 0 ≤ p.2 := (planePhase_nonneg_iff p.2).mp hψge
      refine ⟨hy, ?_⟩
      rw [ht_eq, planePhase_eq_of_nonneg hy]
  · rintro (⟨hy, ht⟩ | ⟨hy, ht⟩)
    · refine ⟨0, ?_⟩
      norm_num
      rw [ht, planePhase_eq_of_nonneg hy]
      ring
    · refine ⟨-1, ?_⟩
      norm_num
      rw [ht, planePhase_eq_of_nonpos hy]
      ring

/-- The local interior angle map vanishes exactly on the `x`-axis. -/
theorem planeAngleMap_eq_zero_iff (p : ℝ × ℝ) : planeAngleMap p = 0 ↔ p.2 = 0 := by
  have h0 : (0 : AddCircle (2 * Real.pi)) = AddCircle.ofUnitInterval (2 * Real.pi) 0 :=
    AddCircle.ofUnitInterval_zero.symm
  rw [h0, planeAngleMap_eq_ofUnitInterval_iff]
  constructor
  · rintro (⟨hy, ht⟩ | ⟨hy, ht⟩)
    · have hψ : planePhase p.2 = 0 := by
        rw [planePhase_eq_of_nonneg hy]
        exact ht.symm
      exact (planePhase_zero_iff p.2).mp hψ
    · have hψ := (abs_lt.mp (planePhase_abs_lt p.2)).1
      have hpp : planePhase p.2 = p.2 / (2 * (1 - p.2)) := planePhase_eq_of_nonpos hy
      have ht0 : (0 : ℝ) = 1 + p.2 / (2 * (1 - p.2)) := by simpa using ht
      linarith
  · intro hy
    left
    refine ⟨le_of_eq hy.symm, ?_⟩
    rw [hy]
    norm_num

/-! ### The local model homeomorphism -/

/-- The upper-half-plane interval coordinate of the local interior angle map. -/
def planeUpperAngle : C(↥SlitUpperHalfPlane, I) where
  toFun p := ⟨planePhase p.val.2, (planePhase_nonneg_iff _).mpr p.property, by
    have := (abs_lt.mp (planePhase_abs_lt p.val.2)).2
    linarith⟩
  continuous_toFun := by
    have hcont : Continuous fun p : ↥SlitUpperHalfPlane => planePhase p.val.2 :=
      continuous_planePhase.comp (continuous_snd.comp continuous_subtypeVal)
    exact hcont.subtype_mk fun p =>
      ⟨(planePhase_nonneg_iff _).mpr p.property, by
        have := (abs_lt.mp (planePhase_abs_lt p.val.2)).2
        linarith⟩

/-- The lower-half-plane interval coordinate of the local interior angle map. -/
def planeLowerAngle : C(↥SlitLowerHalfPlane, I) where
  toFun p := ⟨1 + planePhase p.val.2, by
    have := (abs_lt.mp (planePhase_abs_lt p.val.2)).1
    linarith, by
    have := (planePhase_nonpos_iff _).mpr p.property
    linarith⟩
  continuous_toFun := by
    have hcont : Continuous fun p : ↥SlitLowerHalfPlane => 1 + planePhase p.val.2 :=
      continuous_const.add (continuous_planePhase.comp (continuous_snd.comp continuous_subtypeVal))
    exact hcont.subtype_mk fun p =>
      ⟨by
        have := (abs_lt.mp (planePhase_abs_lt p.val.2)).1
        linarith, by
        have := (planePhase_nonpos_iff _).mpr p.property
        linarith⟩

private lemma planeAngleMap_eq_ofUnitInterval_upper (p : ↥SlitUpperHalfPlane) :
    planeAngleMap p.val = AddCircle.ofUnitInterval (2 * Real.pi) (planeUpperAngle p) := by
  rw [AddCircle.ofUnitInterval_apply, planeAngleMap_apply]
  change ((2 * Real.pi * planePhase p.val.2 : ℝ) : AddCircle (2 * Real.pi)) =
    ((planePhase p.val.2 * (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi))
  exact congrArg (fun x : ℝ => ((x : ℝ) : AddCircle (2 * Real.pi)))
    (mul_comm (2 * Real.pi) (planePhase p.val.2))

private lemma planeAngleMap_eq_ofUnitInterval_lower (p : ↥SlitLowerHalfPlane) :
    planeAngleMap p.val = AddCircle.ofUnitInterval (2 * Real.pi) (planeLowerAngle p) := by
  rw [AddCircle.ofUnitInterval_apply, planeAngleMap_apply]
  change ((2 * Real.pi * planePhase p.val.2 : ℝ) : AddCircle (2 * Real.pi)) =
    (((1 + planePhase p.val.2 : ℝ) * (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi))
  rw [add_mul, one_mul, AddCircle.coe_add, AddCircle.coe_period, zero_add]
  exact congrArg (fun x : ℝ => ((x : ℝ) : AddCircle (2 * Real.pi)))
    (mul_comm (2 * Real.pi) (planePhase p.val.2))

/-- The forward map of the local interior model: the upper and lower half-planes map to the two
branches `t ∈ [0, 1/2)` and `t ∈ (1/2, 1]` of the angle cut space. -/
def planeCutToFun : (↥SlitUpperHalfPlane ⊕ ↥SlitLowerHalfPlane) → AngleCut (ℝ × ℝ) planeAngleMap
  | Sum.inl p => ⟨(p.val, planeUpperAngle p), planeAngleMap_eq_ofUnitInterval_upper p⟩
  | Sum.inr p => ⟨(p.val, planeLowerAngle p), planeAngleMap_eq_ofUnitInterval_lower p⟩

private lemma upper_of_lt {y : AngleCut (ℝ × ℝ) planeAngleMap}
    (h : (y.val.2 : ℝ) < 1 / 2) : 0 ≤ y.val.1.2 := by
  rcases planeAngleMap_eq_ofUnitInterval_iff.mp y.property with h1 | h2
  · exact h1.1
  · exfalso
    have hψ := (abs_lt.mp (planePhase_abs_lt y.val.1.2)).1
    have hpp := planePhase_eq_of_nonpos h2.1
    have : (1 / 2 : ℝ) < (y.val.2 : ℝ) := by
      rw [h2.2, ← hpp]
      linarith
    linarith

private lemma lower_of_not_lt {y : AngleCut (ℝ × ℝ) planeAngleMap}
    (h : ¬ (y.val.2 : ℝ) < 1 / 2) : y.val.1.2 ≤ 0 := by
  rcases planeAngleMap_eq_ofUnitInterval_iff.mp y.property with h1 | h2
  · exfalso
    have hψ := (abs_lt.mp (planePhase_abs_lt y.val.1.2)).2
    have hpp := planePhase_eq_of_nonneg h1.1
    have : (y.val.2 : ℝ) < 1 / 2 := by
      rw [h1.2, ← hpp]
      exact hψ
    exact h this
  · exact h2.1

/-- The inverse map of the local interior model: the interval coordinate `t < 1/2` selects the
upper half-plane, and `t > 1/2` selects the lower half-plane. -/
def planeCutInvFun (y : AngleCut (ℝ × ℝ) planeAngleMap) :
    (↥SlitUpperHalfPlane ⊕ ↥SlitLowerHalfPlane) :=
  if h : (y.val.2 : ℝ) < 1 / 2 then
    Sum.inl ⟨y.val.1, upper_of_lt h⟩
  else
    Sum.inr ⟨y.val.1, lower_of_not_lt h⟩

private lemma continuous_planeCutToFun : Continuous planeCutToFun := by
  have hleft : Continuous fun p : ↥SlitUpperHalfPlane => planeCutToFun (Sum.inl p) := by
    have hcont : Continuous fun p : ↥SlitUpperHalfPlane =>
        ((p.val, planeUpperAngle p) : (ℝ × ℝ) × I) :=
      continuous_subtypeVal.prodMk planeUpperAngle.continuous
    exact hcont.subtype_mk fun p => planeAngleMap_eq_ofUnitInterval_upper p
  have hright : Continuous fun p : ↥SlitLowerHalfPlane => planeCutToFun (Sum.inr p) := by
    have hcont : Continuous fun p : ↥SlitLowerHalfPlane =>
        ((p.val, planeLowerAngle p) : (ℝ × ℝ) × I) :=
      continuous_subtypeVal.prodMk planeLowerAngle.continuous
    exact hcont.subtype_mk fun p => planeAngleMap_eq_ofUnitInterval_lower p
  exact (continuous_sumElim.mpr ⟨hleft, hright⟩).congr (by rintro (p | p) <;> rfl)

private lemma planeAngleMap_t_ne_half {y : AngleCut (ℝ × ℝ) planeAngleMap} :
    (y.val.2 : ℝ) ≠ 1 / 2 := by
  rcases planeAngleMap_eq_ofUnitInterval_iff.mp y.property with h1 | h2
  · have hψ := (abs_lt.mp (planePhase_abs_lt y.val.1.2)).2
    have hpp := planePhase_eq_of_nonneg h1.1
    rw [h1.2, ← hpp]
    exact ne_of_lt hψ
  · have hψ := (abs_lt.mp (planePhase_abs_lt y.val.1.2)).1
    have hpp := planePhase_eq_of_nonpos h2.1
    rw [h2.2, ← hpp]
    linarith

private lemma continuous_planeCutInvFun : Continuous planeCutInvFun := by
  have ht : Continuous fun y : AngleCut (ℝ × ℝ) planeAngleMap => (y.val.2 : ℝ) :=
    continuous_subtypeVal.comp (continuous_snd.comp continuous_subtypeVal)
  set U : Set (AngleCut (ℝ × ℝ) planeAngleMap) := {y | (y.val.2 : ℝ) < 1 / 2}
  set V : Set (AngleCut (ℝ × ℝ) planeAngleMap) := {y | ¬ (y.val.2 : ℝ) < 1 / 2}
  have hU : IsOpen U := isOpen_lt ht continuous_const
  have hV : IsOpen V := by
    have hVeq : V = {y : AngleCut (ℝ × ℝ) planeAngleMap | (1 / 2 : ℝ) < (y.val.2 : ℝ)} := by
      ext y
      constructor
      · intro h
        exact lt_of_le_of_ne (le_of_not_gt h) (Ne.symm planeAngleMap_t_ne_half)
      · intro h
        exact not_lt.mpr h.le
    rw [hVeq]
    exact isOpen_lt continuous_const ht
  have hUcont : ContinuousOn planeCutInvFun U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hsub : Continuous fun y : U =>
        (⟨y.val.val.1, upper_of_lt y.property⟩ : ↥SlitUpperHalfPlane) :=
      (continuous_fst.comp (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk
        (fun y => upper_of_lt y.property)
    have h : Continuous fun y : U =>
        (Sum.inl (⟨y.val.val.1, upper_of_lt y.property⟩ : ↥SlitUpperHalfPlane)) :=
      (continuous_inl : Continuous (Sum.inl : ↥SlitUpperHalfPlane →
        (↥SlitUpperHalfPlane ⊕ ↥SlitLowerHalfPlane))).comp hsub
    refine h.congr fun y => ?_
    have hy : (y.val.val.2 : ℝ) < 1 / 2 := y.property
    change (Sum.inl (⟨y.val.val.1, upper_of_lt hy⟩ : ↥SlitUpperHalfPlane)) =
      planeCutInvFun (y : AngleCut (ℝ × ℝ) planeAngleMap)
    simp only [planeCutInvFun]
    rw [dite_eq_left hy]
  have hVcont : ContinuousOn planeCutInvFun V := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hsub : Continuous fun y : V =>
        (⟨y.val.val.1, lower_of_not_lt y.property⟩ : ↥SlitLowerHalfPlane) :=
      (continuous_fst.comp (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk
        (fun y => lower_of_not_lt y.property)
    have h : Continuous fun y : V =>
        (Sum.inr (⟨y.val.val.1, lower_of_not_lt y.property⟩ : ↥SlitLowerHalfPlane)) :=
      (continuous_inr : Continuous (Sum.inr : ↥SlitLowerHalfPlane →
        (↥SlitUpperHalfPlane ⊕ ↥SlitLowerHalfPlane))).comp hsub
    refine h.congr fun y => ?_
    have hy : ¬ (y.val.val.2 : ℝ) < 1 / 2 := y.property
    change (Sum.inr (⟨y.val.val.1, lower_of_not_lt hy⟩ : ↥SlitLowerHalfPlane)) =
      planeCutInvFun (y : AngleCut (ℝ × ℝ) planeAngleMap)
    simp only [planeCutInvFun]
    rw [dite_eq_right hy]
  have hcover : U ∪ V = univ := by
    ext y
    simp only [mem_union, mem_univ, iff_true]
    by_cases h : (y.val.2 : ℝ) < 1 / 2
    · exact Or.inl h
    · exact Or.inr h
  rw [← continuousOn_univ, ← hcover]
  exact hUcont.union_of_isOpen hVcont hU hV

private lemma planeCut_left_inv : Function.LeftInverse planeCutInvFun planeCutToFun := by
  rintro (p | p)
  · have h : planePhase p.val.2 < 1 / 2 := (abs_lt.mp (planePhase_abs_lt p.val.2)).2
    have h' : ((planeCutToFun (Sum.inl p)).val.2 : ℝ) < 1 / 2 := h
    simp only [planeCutInvFun]
    rw [dite_eq_left h']
    rfl
  · have h : ¬ (1 + planePhase p.val.2 : ℝ) < 1 / 2 := by
      have := (abs_lt.mp (planePhase_abs_lt p.val.2)).1
      linarith
    have h' : ¬ ((planeCutToFun (Sum.inr p)).val.2 : ℝ) < 1 / 2 := h
    simp only [planeCutInvFun]
    rw [dite_eq_right h']
    rfl

private lemma planeCut_right_inv : Function.RightInverse planeCutInvFun planeCutToFun := by
  rintro ⟨⟨p, t⟩, hmem⟩
  have hcases := planeAngleMap_eq_ofUnitInterval_iff.mp hmem
  by_cases h : (t : ℝ) < 1 / 2
  · have hup : 0 ≤ p.2 ∧ (t : ℝ) = p.2 / (2 * (1 + p.2)) := by
      rcases hcases with h1 | h2
      · exact h1
      · exfalso
        have hψ := (abs_lt.mp (planePhase_abs_lt p.2)).1
        have hpp := planePhase_eq_of_nonpos h2.1
        have : (1 / 2 : ℝ) < (t : ℝ) := by
          rw [h2.2, ← hpp]
          linarith
        linarith
    have ht_eq : (planeUpperAngle ⟨p, hup.1⟩ : ℝ) = (t : ℝ) := by
      change planePhase p.2 = (t : ℝ)
      rw [planePhase_eq_of_nonneg hup.1, ← hup.2]
    have hinv : planeCutInvFun ⟨(p, t), hmem⟩ = Sum.inl ⟨p, hup.1⟩ := by
      simp only [planeCutInvFun]
      rw [dite_eq_left h]
    change planeCutToFun (planeCutInvFun ⟨(p, t), hmem⟩) = ⟨(p, t), hmem⟩
    rw [hinv]
    exact Subtype.ext (Prod.ext rfl (Subtype.ext ht_eq))
  · have hlow : p.2 ≤ 0 ∧ (t : ℝ) = 1 + p.2 / (2 * (1 - p.2)) := by
      rcases hcases with h1 | h2
      · exfalso
        have hψ := (abs_lt.mp (planePhase_abs_lt p.2)).2
        have hpp := planePhase_eq_of_nonneg h1.1
        have : (t : ℝ) < 1 / 2 := by
          rw [h1.2, ← hpp]
          exact hψ
        exact h this
      · exact h2
    have ht_eq : (planeLowerAngle ⟨p, hlow.1⟩ : ℝ) = (t : ℝ) := by
      change (1 + planePhase p.2 : ℝ) = (t : ℝ)
      rw [planePhase_eq_of_nonpos hlow.1, ← hlow.2]
    have hinv : planeCutInvFun ⟨(p, t), hmem⟩ = Sum.inr ⟨p, hlow.1⟩ := by
      simp only [planeCutInvFun]
      rw [dite_eq_right h]
    change planeCutToFun (planeCutInvFun ⟨(p, t), hmem⟩) = ⟨(p, t), hmem⟩
    rw [hinv]
    exact Subtype.ext (Prod.ext rfl (Subtype.ext ht_eq))

/-- **The local interior model is an angle cut space.** The plane cut along the `x`-axis, modelled
by the disjoint union of the closed upper and lower half-planes, is homeomorphic to the angle cut
space `AngleCut (ℝ × ℝ) planeAngleMap` of the local interior angle map. -/
def planeSlitHomeomorph :
    (↥SlitUpperHalfPlane ⊕ ↥SlitLowerHalfPlane) ≃ₜ AngleCut (ℝ × ℝ) planeAngleMap where
  toFun := planeCutToFun
  invFun := planeCutInvFun
  left_inv := planeCut_left_inv
  right_inv := planeCut_right_inv
  continuous_toFun := continuous_planeCutToFun
  continuous_invFun := continuous_planeCutInvFun

/-- The local model homeomorphism conjugates the gluing map of `planeSlitGluing` to the folding map
`angleCutMap` of the angle cut space. -/
theorem planeSlitHomeomorph_q (y : ↥SlitUpperHalfPlane ⊕ ↥SlitLowerHalfPlane) :
    angleCutMap (ℝ × ℝ) planeAngleMap (planeSlitHomeomorph y) = planeSlitGluing.q y := by
  rcases y with p | p <;> rfl

/-- The local model homeomorphism maps the cut boundary of `planeSlitGluing` onto the cut boundary
of the angle cut gluing with empty original boundary. -/
theorem planeSlitHomeomorph_mem_B (y : ↥SlitUpperHalfPlane ⊕ ↥SlitLowerHalfPlane) :
    planeSlitHomeomorph y ∈
        (angleCutGluing (ℝ × ℝ) planeAngleMap ∅ isClosed_empty).B ↔
      y ∈ planeSlitGluing.B := by
  have hq : angleCutMap (ℝ × ℝ) planeAngleMap (planeSlitHomeomorph y) = planeSlitGluing.q y :=
    planeSlitHomeomorph_q y
  have hB : (planeSlitHomeomorph y ∈
        (angleCutGluing (ℝ × ℝ) planeAngleMap ∅ isClosed_empty).B) ↔
      planeAngleMap (planeSlitGluing.q y) = 0 := by
    change planeSlitHomeomorph y ∈ (angleCutMap (ℝ × ℝ) planeAngleMap) ⁻¹'
      (angleCutLocus (ℝ × ℝ) planeAngleMap ∅) ↔ _
    rw [mem_preimage]
    rw [hq]
    simp only [angleCutLocus, mem_union, mem_preimage, mem_singleton_iff, mem_empty_iff_false,
      or_false]
  rw [hB, planeAngleMap_eq_zero_iff]
  rcases y with p | p
  · simp [planeSlitGluing_q_inl, planeSlitGluing_mem_B_inl]
  · simp [planeSlitGluing_q_inr, planeSlitGluing_mem_B_inr]

end TauCeti
