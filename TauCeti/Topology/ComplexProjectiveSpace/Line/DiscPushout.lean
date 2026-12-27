/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import TauCeti.Topology.Category.CompHaus.Pushout
public import TauCeti.Topology.Circle.Degree.Disc
public import TauCeti.Topology.ComplexProjectiveSpace.Charts

/-!
# The projective line glued from two closed discs

The complex projective line is covered by the closed disc `D₀ = {[z : 1] | ‖z‖ ≤ 1}` and the closed
disc `D∞ = {[1 : w] | ‖w‖ ≤ 1}` in the reciprocal coordinate `w = z⁻¹`, which meet in the circle
`‖z‖ = 1`. So it is the pushout, in compact Hausdorff spaces, of the two boundary inclusions
`x ↦ e^{2πix/T}` and `x ↦ e^{-2πix/T}` of the circle `AddCircle T` into the closed unit disc
(`TauCeti.ComplexProjectiveSpace.discPushoutHomeomorph`).
Consequently a continuous function on the projective line is a pair of continuous functions on the
closed disc that agree on the circle. The two discs are ordered: `D₀` is the first leg and `D∞` the
second.

## Main definitions

* `TauCeti.ComplexProjectiveSpace.discInl T`, `TauCeti.ComplexProjectiveSpace.discInr T`: the
  inclusions of the circle `AddCircle T` as the boundary of `D₀` and of `D∞`.
* `TauCeti.ComplexProjectiveSpace.discPushoutHomeomorph T`: the pushout of the two inclusions is
  the projective line.

* `TauCeti.ComplexProjectiveSpace.discParam k`: the parametrization of the `k`-th disc in the
  projective line, `z ↦ [z : 1]` for `k = 1` and `w ↦ [1 : w]` for `k = 0`.

## Main results

* `TauCeti.ComplexProjectiveSpace.affineParam_one_eq_affineParam_zero_iff`: `[z : 1] = [1 : w]`
  exactly when `z w = 1`.

## References

* A. Hatcher, *Vector Bundles and K-Theory*, version 2.2 (2017), §1.2, Example 1.10, for the
  decomposition of `CP¹` into the two discs.
-/

public section

noncomputable section

open CategoryTheory CompHaus Limits Metric

namespace TauCeti.ComplexProjectiveSpace

/-! ### The two discs in the projective line -/

/-- The points `[z : 1]` and `[1 : w]` of the projective line agree exactly when `w` is the inverse
of `z`. -/
theorem affineParam_one_eq_affineParam_zero_iff {z w : ℂ} :
    affineParam (n := 1) 1 (fun _ ↦ z) = affineParam 0 (fun _ ↦ w) ↔ z * w = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h₀ := congrArg (ratio 1 0) h
    have h₁ := congrArg (ratio 1 1) h
    have hw : w ≠ 0 := by rintro rfl; simp at h₁
    have hz : Fin.insertNth (α := fun _ ↦ ℂ) (1 : Fin 2) 1 (fun _ ↦ z) 0 = z :=
      Fin.insertNth_apply_succAbove (1 : Fin 2) _ _ 0
    have h₀ : z = w⁻¹ := by simpa [hz] using h₀
    rw [h₀, inv_mul_cancel₀ hw]
  · have hw : w ≠ 0 := right_ne_zero_of_mul_eq_one h
    rw [← affineParam_ratio 1 (p := affineParam 0 fun _ ↦ w) (by simpa using hw)]
    congr 1
    ext j
    fin_cases j
    simpa using eq_inv_of_mul_eq_one_left h

/-- Every point of the projective line is `[z : 1]` or `[1 : w]` with `z` or `w` in the closed unit
disc. -/
theorem exists_affineParam_eq_of_norm_le_one (p : ComplexProjectiveSpace 1) :
    (∃ z : closedBall (0 : ℂ) 1, affineParam 1 (fun _ ↦ (z : ℂ)) = p) ∨
      ∃ w : closedBall (0 : ℂ) 1, affineParam 0 (fun _ ↦ (w : ℂ)) = p := by
  -- `[a : b]` is `[a / b : 1]` or `[1 : b / a]`, according to which coordinate is larger.
  have key (k : Fin 2) (hk : p ∈ affineOpen k) :
      affineParam k (fun _ ↦ ratio k (k.succAbove 0) p) = p := by
    conv_rhs => rw [← affineParam_ratio k hk]
    congr 1
    ext j
    rw [Subsingleton.elim j 0]
  have hne (k : Fin 2) (hk : p ∈ affineOpen k) (hr : ‖ratio k (k.succAbove 0) p‖ ≤ 1) :
      ∃ z : closedBall (0 : ℂ) 1, affineParam k (fun _ ↦ (z : ℂ)) = p :=
    ⟨⟨_, by simpa using hr⟩, key k hk⟩
  obtain ⟨v, rfl⟩ := mk_surjective 1 p
  have hv : v.val 0 ≠ 0 ∨ v.val 1 ≠ 0 := by
    by_contra! h
    exact ne_zero_of_mem_unit_sphere v (by ext j; fin_cases j <;> simp [h.1, h.2])
  rcases le_total ‖v.val 0‖ ‖v.val 1‖ with h | h
  · refine .inl (hne 1 ?_ ?_)
    · rw [mk_mem_affineOpen_iff]
      rcases hv with hv | hv
      exacts [norm_pos_iff.1 ((norm_pos_iff.2 hv).trans_le h), hv]
    · simpa using div_le_one_of_le₀ h (norm_nonneg _)
  · refine .inr (hne 0 ?_ ?_)
    · rw [mk_mem_affineOpen_iff]
      rcases hv with hv | hv
      exacts [hv, norm_pos_iff.1 ((norm_pos_iff.2 hv).trans_le h)]
    · simpa using div_le_one_of_le₀ h (norm_nonneg _)

/-! ### The pushout -/

variable (T : ℝ) [hT : Fact (0 < T)]

/-- The circle `AddCircle T` as the boundary of the disc `D₀`: the map `x ↦ e^{2πix/T}`. -/
def discInl : CompHaus.of (AddCircle T) ⟶ CompHaus.of (closedBall (0 : ℂ) 1) :=
  CompHausLike.ofHom _
    ((circleToClosedBall zero_le_one).comp ⟨AddCircle.toCircle, AddCircle.continuous_toCircle⟩)

/-- The circle `AddCircle T` as the boundary of the disc `D∞`, whose coordinate is the reciprocal of
that of `D₀`: the map `x ↦ e^{-2πix/T}`. -/
def discInr : CompHaus.of (AddCircle T) ⟶ CompHaus.of (closedBall (0 : ℂ) 1) :=
  CompHausLike.ofHom _ ((circleToClosedBall zero_le_one).comp
    ⟨fun x ↦ AddCircle.toCircle (-x), AddCircle.continuous_toCircle.comp continuous_neg⟩)

variable {T}

/-- The boundary inclusion of the first disc is `x ↦ e^{2πix/T}`. -/
@[simp]
theorem coe_discInl_apply (x : AddCircle T) : (discInl T x : ℂ) = x.toCircle := by
  simp [discInl]

/-- The boundary inclusion of the second disc is `x ↦ e^{-2πix/T}`. -/
@[simp]
theorem coe_discInr_apply (x : AddCircle T) : (discInr T x : ℂ) = (x.toCircle : ℂ)⁻¹ := by
  simp [discInr, AddCircle.toCircle_neg]

variable (T)

/-- The boundary inclusion of the circle in the first disc is injective. -/
theorem discInl_injective : Function.Injective (discInl T) := fun x y h ↦
  AddCircle.injective_toCircle hT.out.ne' <| Circle.ext <| by
    rw [← coe_discInl_apply, h, coe_discInl_apply]

/-- The boundary inclusion of the circle in the second disc is injective. -/
theorem discInr_injective : Function.Injective (discInr T) := fun x y h ↦
  AddCircle.injective_toCircle hT.out.ne' <| Circle.ext <| inv_injective <| by
    rw [← coe_discInr_apply, h, coe_discInr_apply]

/-- The inclusion of the closed unit disc in the projective line by the affine parametrization
`TauCeti.ComplexProjectiveSpace.affineParam k`, which is `z ↦ [z : 1]` for `k = 1` and
`w ↦ [1 : w]` for `k = 0`. -/
def discParam (k : Fin 2) : C(closedBall (0 : ℂ) 1, ComplexProjectiveSpace 1) where
  toFun z := affineParam k fun _ ↦ z
  continuous_toFun := by fun_prop

@[simp]
theorem discParam_apply (k : Fin 2) (z : closedBall (0 : ℂ) 1) :
    discParam k z = affineParam k fun _ ↦ (z : ℂ) :=
  (rfl)

/-- Each disc is embedded in the projective line. -/
theorem discParam_injective (k : Fin 2) : Function.Injective (discParam k) := fun z w h ↦
  Subtype.ext <| by simpa using congr_fun (congrArg (affineChart k) h) 0

/-- The two boundary inclusions of the circle agree in the projective line:
`[z : 1] = [1 : z⁻¹]`. -/
theorem discParam_discInl (x : AddCircle T) :
    discParam 1 (discInl T x) = discParam 0 (discInr T x) := by
  rw [discParam_apply, discParam_apply, affineParam_one_eq_affineParam_zero_iff,
    coe_discInl_apply, coe_discInr_apply, mul_inv_cancel₀ (Circle.coe_ne_zero _)]

/-- The images of the two discs in the projective line meet only in the circle. -/
theorem exists_discInl_eq_discInr_eq {z w : closedBall (0 : ℂ) 1}
    (h : discParam 1 z = discParam 0 w) : ∃ x, discInl T x = z ∧ discInr T x = w := by
  rw [discParam_apply, discParam_apply, affineParam_one_eq_affineParam_zero_iff] at h
  have hz : ‖(z : ℂ)‖ = 1 := by
    have hz := mem_closedBall_zero_iff.1 z.property
    have hw := mem_closedBall_zero_iff.1 w.property
    have hn := congrArg norm h
    rw [norm_mul, norm_one] at hn
    nlinarith [norm_nonneg (z : ℂ), norm_nonneg (w : ℂ)]
  obtain ⟨x, hx⟩ := (AddCircle.homeomorphCircle hT.out.ne').surjective
    ⟨z, mem_sphere_zero_iff_norm.2 hz⟩
  have hx : (x.toCircle : ℂ) = z := by
    simpa [AddCircle.homeomorphCircle_apply] using congrArg ((↑) : Circle → ℂ) hx
  refine ⟨x, Subtype.ext ?_, Subtype.ext ?_⟩
  · rw [coe_discInl_apply, hx]
  · rw [coe_discInr_apply, hx, eq_comm]
    exact eq_inv_of_mul_eq_one_right h

/-- **The projective line is glued from two discs**: the pushout of the two boundary inclusions of
the circle is homeomorphic to `CP¹`, by `z ↦ [z : 1]` on the first disc and `w ↦ [1 : w]` on the
second. -/
def discPushoutHomeomorph :
    (pushout (discInl T) (discInr T) : CompHaus) ≃ₜ ComplexProjectiveSpace 1 :=
  pushoutHomeomorph (discInl T) (discInr T) (discParam 1) (discParam 0) (discParam_discInl T)
    (discParam_injective 1) (discParam_injective 0) (fun _ _ ↦ exists_discInl_eq_discInr_eq T)
    exists_affineParam_eq_of_norm_le_one

/-- On the first disc the homeomorphism is `z ↦ [z : 1]`. -/
@[simp]
theorem discPushoutHomeomorph_inl (z : closedBall (0 : ℂ) 1) :
    discPushoutHomeomorph T (pushout.inl (discInl T) (discInr T) z) =
      affineParam 1 fun _ ↦ (z : ℂ) :=
  pushoutHomeomorph_inl ..

/-- On the second disc the homeomorphism is `w ↦ [1 : w]`. -/
@[simp]
theorem discPushoutHomeomorph_inr (w : closedBall (0 : ℂ) 1) :
    discPushoutHomeomorph T (pushout.inr (discInl T) (discInr T) w) =
      affineParam 0 fun _ ↦ (w : ℂ) :=
  pushoutHomeomorph_inr ..

end TauCeti.ComplexProjectiveSpace
