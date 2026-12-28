/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TauCeti.Topology.Category.CompHaus.Pushout
public import TauCeti.Topology.Circle.Degree.Disc
public import TauCeti.Topology.ComplexProjectiveSpace.Charts
import Mathlib.Analysis.Complex.Tietze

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

* `TauCeti.ComplexProjectiveSpace.discParam k`: the parametrization of the `k`-th disc in the
  projective line, `z ↦ [z : 1]` for `k = 1` and `w ↦ [1 : w]` for `k = 0`.
* `TauCeti.ComplexProjectiveSpace.discRestriction k`: the restriction of continuous functions on the
  projective line to a disc, which is `D₀` for `k = 1` and `D∞` for `k = 0`.
* `TauCeti.ComplexProjectiveSpace.discBoundaryLeft T`,
  `TauCeti.ComplexProjectiveSpace.discBoundaryRight T`: the inclusions of the circle `AddCircle T`
  as the boundary of `D₀` and of `D∞`.
* `TauCeti.ComplexProjectiveSpace.discPushoutHomeomorph T`: the pushout of the two inclusions is
  the projective line.

## Main results

* `TauCeti.ComplexProjectiveSpace.exists_discParam_one_eq_or_exists_discParam_zero_eq`: the two
  discs cover the projective line.
* `TauCeti.ComplexProjectiveSpace.discRestriction_one_comp_pullbackRingEquivOfHomeomorph`,
  `TauCeti.ComplexProjectiveSpace.discRestriction_zero_comp_pullbackRingEquivOfHomeomorph`: on the
  pairs of functions that agree on the circle, the restrictions to the two discs are the
  projections.

## References

* A. Hatcher, *Vector Bundles and K-Theory*, version 2.2 (2017), §1.2, Example 1.10, for the
  decomposition of `CP¹` into the two discs.
-/

public section

noncomputable section

open CategoryTheory CompHaus Limits Metric

namespace TauCeti.ComplexProjectiveSpace

/-! ### The two discs in the projective line -/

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

/-- Restriction of continuous functions on the projective line to a closed disc, along the
parametrization `TauCeti.ComplexProjectiveSpace.discParam k`: the disc is `D₀ = {[z : 1] | ‖z‖ ≤ 1}`
for `k = 1` and `D∞ = {[1 : w] | ‖w‖ ≤ 1}` for `k = 0`. -/
def discRestriction (k : Fin 2) : C(ComplexProjectiveSpace 1, ℂ) →+* C(closedBall (0 : ℂ) 1, ℂ) :=
  (ContinuousMap.compRightAlgHom ℤ ℂ (discParam k)).toRingHom

@[simp]
theorem discRestriction_apply_apply (k : Fin 2) (f : C(ComplexProjectiveSpace 1, ℂ))
    (z : closedBall (0 : ℂ) 1) : discRestriction k f z = f (discParam k z) :=
  (rfl)

/-- Every point of the projective line is `[z : 1]` or `[1 : w]` with `z` or `w` in the closed unit
disc. -/
theorem exists_discParam_one_eq_or_exists_discParam_zero_eq (p : ComplexProjectiveSpace 1) :
    (∃ z, discParam 1 z = p) ∨ ∃ w, discParam 0 w = p := by
  -- `[a : b]` is `[a / b : 1]` or `[1 : b / a]`, according to which coordinate is larger.
  have key (k : Fin 2) (hk : p ∈ affineOpen k) :
      affineParam k (fun _ ↦ ratio k (k.succAbove 0) p) = p := by
    conv_rhs => rw [← affineParam_ratio k hk]
    congr 1
    ext j
    rw [Subsingleton.elim j 0]
  have hne (k : Fin 2) (hk : p ∈ affineOpen k) (hr : ‖ratio k (k.succAbove 0) p‖ ≤ 1) :
      ∃ z, discParam k z = p :=
    ⟨⟨_, mem_closedBall_zero_iff.2 hr⟩, (discParam_apply k _).trans (key k hk)⟩
  obtain ⟨v, rfl⟩ := mk_surjective 1 p
  have hv : v.val 0 ≠ 0 ∨ v.val 1 ≠ 0 := by
    simpa [Fin.exists_fin_two] using exists_mem_affineOpen (mk 1 v)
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
def discBoundaryLeft : CompHaus.of (AddCircle T) ⟶ CompHaus.of (closedBall (0 : ℂ) 1) :=
  CompHausLike.ofHom _
    ((circleToClosedBall zero_le_one).comp ⟨AddCircle.toCircle, AddCircle.continuous_toCircle⟩)

/-- The circle `AddCircle T` as the boundary of the disc `D∞`, whose coordinate is the reciprocal of
that of `D₀`: the map `x ↦ e^{-2πix/T}`. -/
def discBoundaryRight : CompHaus.of (AddCircle T) ⟶ CompHaus.of (closedBall (0 : ℂ) 1) :=
  CompHausLike.ofHom _ ((circleToClosedBall zero_le_one).comp
    ⟨fun x ↦ AddCircle.toCircle (-x), AddCircle.continuous_toCircle.comp continuous_neg⟩)

variable {T}

/-- The boundary inclusion of the first disc is `x ↦ e^{2πix/T}`. -/
@[simp]
theorem coe_discBoundaryLeft_apply (x : AddCircle T) : (discBoundaryLeft T x : ℂ) = x.toCircle := by
  simp [discBoundaryLeft]

/-- The boundary inclusion of the second disc is `x ↦ e^{-2πix/T}`. -/
@[simp]
theorem coe_discBoundaryRight_apply (x : AddCircle T) :
    (discBoundaryRight T x : ℂ) = (x.toCircle : ℂ)⁻¹ := by
  simp [discBoundaryRight, AddCircle.toCircle_neg]

variable (T)

/-- The boundary inclusion of the circle in the first disc is injective. -/
theorem discBoundaryLeft_injective : Function.Injective (discBoundaryLeft T) := fun x y h ↦
  AddCircle.injective_toCircle hT.out.ne' <| Circle.ext <| by
    rw [← coe_discBoundaryLeft_apply, h, coe_discBoundaryLeft_apply]

/-- The boundary inclusion of the circle in the second disc is injective. -/
theorem discBoundaryRight_injective : Function.Injective (discBoundaryRight T) := fun x y h ↦
  AddCircle.injective_toCircle hT.out.ne' <| Circle.ext <| inv_injective <| by
    rw [← coe_discBoundaryRight_apply, h, coe_discBoundaryRight_apply]

/-- Restriction to the boundary circle of the first disc is surjective on continuous functions. -/
theorem compRightRingHom_discBoundaryLeft_surjective :
    Function.Surjective (compRightRingHom ℂ (discBoundaryLeft T)) := by
  rw [coe_compRightRingHom]
  -- The instance `TietzeExtension ℂ` is Tietze's theorem for complex functions.
  exact surjective_comp_of_injective _ (discBoundaryLeft_injective T)

/-- Restriction to the boundary circle of the second disc is surjective on continuous functions. -/
theorem compRightRingHom_discBoundaryRight_surjective :
    Function.Surjective (compRightRingHom ℂ (discBoundaryRight T)) := by
  rw [coe_compRightRingHom]
  -- As for the first disc, this is Tietze's theorem.
  exact surjective_comp_of_injective _ (discBoundaryRight_injective T)

/-- The boundary circle of the first disc is nullhomotopic in the disc. -/
theorem nullhomotopic_discBoundaryLeft :
    (ConcreteCategory.hom (C := CompHaus) (discBoundaryLeft T)).Nullhomotopic := by
  rw [discBoundaryLeft, CompHausLike.hom_ofHom]
  exact (nullhomotopic_circleToClosedBall zero_le_one).comp_left _

/-- The boundary circle of the second disc is nullhomotopic in the disc. -/
theorem nullhomotopic_discBoundaryRight :
    (ConcreteCategory.hom (C := CompHaus) (discBoundaryRight T)).Nullhomotopic := by
  rw [discBoundaryRight, CompHausLike.hom_ofHom]
  exact (nullhomotopic_circleToClosedBall zero_le_one).comp_left _

/-- The two boundary inclusions of the circle agree in the projective line:
`[z : 1] = [1 : z⁻¹]`. -/
theorem discParam_discBoundaryLeft (x : AddCircle T) :
    discParam 1 (discBoundaryLeft T x) = discParam 0 (discBoundaryRight T x) := by
  rw [discParam_apply, discParam_apply, affineParam_one_eq_affineParam_zero_iff,
    coe_discBoundaryLeft_apply, coe_discBoundaryRight_apply, mul_inv_cancel₀ (Circle.coe_ne_zero _)]

/-- The images of the two discs in the projective line meet only in the circle. -/
theorem exists_discBoundaryLeft_eq_discBoundaryRight_eq {z w : closedBall (0 : ℂ) 1}
    (h : discParam 1 z = discParam 0 w) :
    ∃ x, discBoundaryLeft T x = z ∧ discBoundaryRight T x = w := by
  rw [discParam_apply, discParam_apply, affineParam_one_eq_affineParam_zero_iff] at h
  have hz : ‖(z : ℂ)‖ = 1 := by
    have hz := mem_closedBall_zero_iff.1 z.property
    have hw := mem_closedBall_zero_iff.1 w.property
    have hn := congrArg norm h
    rw [norm_mul, norm_one] at hn
    nlinarith [norm_nonneg (z : ℂ), norm_nonneg (w : ℂ)]
  obtain ⟨x, hx⟩ := AddCircle.surjective_toCircle hT.out.ne' ⟨z, mem_sphere_zero_iff_norm.2 hz⟩
  have hx : (x.toCircle : ℂ) = z := congrArg ((↑) : Circle → ℂ) hx
  refine ⟨x, Subtype.ext ?_, Subtype.ext ?_⟩
  · rw [coe_discBoundaryLeft_apply, hx]
  · rw [coe_discBoundaryRight_apply, hx, eq_comm]
    exact eq_inv_of_mul_eq_one_right h

/-- **The projective line is glued from two discs**: the pushout of the two boundary inclusions of
the circle is homeomorphic to `CP¹`, by `z ↦ [z : 1]` on the first disc and `w ↦ [1 : w]` on the
second. -/
def discPushoutHomeomorph :
    (pushout (discBoundaryLeft T) (discBoundaryRight T) : CompHaus) ≃ₜ ComplexProjectiveSpace 1 :=
  pushoutHomeomorph (discBoundaryLeft T) (discBoundaryRight T) (discParam 1) (discParam 0)
    (discParam_discBoundaryLeft T) (discParam_injective 1) (discParam_injective 0)
    (fun _ _ ↦ exists_discBoundaryLeft_eq_discBoundaryRight_eq T)
    exists_discParam_one_eq_or_exists_discParam_zero_eq

/-- On the first disc the homeomorphism is `z ↦ [z : 1]`. -/
@[simp]
theorem discPushoutHomeomorph_inl (z : closedBall (0 : ℂ) 1) :
    discPushoutHomeomorph T (pushout.inl (discBoundaryLeft T) (discBoundaryRight T) z) =
      affineParam 1 fun _ ↦ (z : ℂ) :=
  (pushoutHomeomorph_inl ..).trans (discParam_apply 1 z)

/-- On the second disc the homeomorphism is `w ↦ [1 : w]`. -/
@[simp]
theorem discPushoutHomeomorph_inr (w : closedBall (0 : ℂ) 1) :
    discPushoutHomeomorph T (pushout.inr (discBoundaryLeft T) (discBoundaryRight T) w) =
      affineParam 0 fun _ ↦ (w : ℂ) :=
  (pushoutHomeomorph_inr ..).trans (discParam_apply 0 w)

/-- On functions glued from the two discs, restriction to the first disc is the first
projection. -/
@[simp]
theorem discRestriction_one_comp_pullbackRingEquivOfHomeomorph : (discRestriction 1).comp
    (pullbackRingEquivOfHomeomorph ℂ (discPushoutHomeomorph T) :
      ↥((compRightRingHom ℂ (discBoundaryLeft T)).pullback
        (compRightRingHom ℂ (discBoundaryRight T))) →+* C(ComplexProjectiveSpace 1, ℂ)) =
      (compRightRingHom ℂ (discBoundaryLeft T)).pullbackFst
        (compRightRingHom ℂ (discBoundaryRight T)) := by
  ext p z
  have h := pullbackRingEquivOfHomeomorph_apply_apply _ _ ℂ (discPushoutHomeomorph T) p
    (pushout.inl (discBoundaryLeft T) (discBoundaryRight T) z)
  rw [discPushoutHomeomorph_inl, continuousMapPushoutRingEquiv_symm_apply_inl] at h
  simpa [RingHom.pullbackFst] using h

/-- On functions glued from the two discs, restriction to the second disc is the second
projection. -/
@[simp]
theorem discRestriction_zero_comp_pullbackRingEquivOfHomeomorph : (discRestriction 0).comp
    (pullbackRingEquivOfHomeomorph ℂ (discPushoutHomeomorph T) :
      ↥((compRightRingHom ℂ (discBoundaryLeft T)).pullback
        (compRightRingHom ℂ (discBoundaryRight T))) →+* C(ComplexProjectiveSpace 1, ℂ)) =
      (compRightRingHom ℂ (discBoundaryLeft T)).pullbackSnd
        (compRightRingHom ℂ (discBoundaryRight T)) := by
  ext p z
  have h := pullbackRingEquivOfHomeomorph_apply_apply _ _ ℂ (discPushoutHomeomorph T) p
    (pushout.inr (discBoundaryLeft T) (discBoundaryRight T) z)
  rw [discPushoutHomeomorph_inr, continuousMapPushoutRingEquiv_symm_apply_inr] at h
  simpa [RingHom.pullbackSnd] using h

end TauCeti.ComplexProjectiveSpace
