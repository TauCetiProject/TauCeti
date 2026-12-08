/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Disk.LinearIsometry
public import TauCeti.Topology.CWComplex.Abstract.FiberwiseCell.Reattachment.Basic
public import TauCeti.Topology.Homotopy.FiberHomotopyEquiv.Basic
import TauCeti.Topology.Homotopy.Homotopic.Rel
import TauCeti.Topology.Homotopy.Trans
import TauCeti.Topology.MetricSpace.Isometry.Group

/-!
# The inverse of a fiberwise reattachment map

Let `E : (P × A) ∪_{α₁} ⨆ᵢ (P × D^{k i}) → (P × A) ∪_{α₀} ⨆ᵢ (P × D^{k i})` be the fiberwise
reattachment map (`TauCeti.fiberwiseCellReattachment`) of self-maps `h i` of `P × D^{k i}` over `P`
and of homotopies `K i : χ₁ i ≃ χ₀ i ∘ (p, h i)` keeping the boundary spheres in `A`.
When each `h i (p, ·)` is a linear isometry `e i p` of the disc, as for the polar factors in
Milnor's comparison of two charts, `E` is a homotopy equivalence over `P` relative to `P × A`. Its
inverse (`TauCeti.fiberwiseCellReattachmentInv`) is the reattachment map of the inverse isometries
`(e i p)⁻¹` and of the reversed homotopies `(t, (p, x)) ↦ K i (1 - t, (p, (e i p)⁻¹ x))`, and both
composites are homotopic to the identity relative to `P × A` through maps over `P`, by the explicit
homotopies `TauCeti.fiberwiseCellReattachmentCompInvHomotopy` (from `E⁻¹ ∘ E`) and
`TauCeti.fiberwiseCellReattachmentInvCompHomotopy` (from `E ∘ E⁻¹`). On each cell the composite
runs out along the track of the boundary sphere and back; the homotopy contracts this out-and-back
track and then undoes a radial push of the disc.

The inverse is natural in the parameter space
(`TauCeti.fiberwiseCellReattachmentInv_comp_fiberwiseCellAttachmentMap`), and, like `E`, it is
compatible with the comparison maps up to a homotopy over `P` relative to `P × A`
(`TauCeti.fiberwiseCellReattachmentInvHomotopy`, from `Φ₁ ∘ E⁻¹` to `Φ₀`). The two homotopies to
the identity are natural in the parameter space as well
(`TauCeti.fiberwiseCellReattachmentCompInvHomotopy_fiberwiseCellAttachmentMap`,
`TauCeti.fiberwiseCellReattachmentInvCompHomotopy_fiberwiseCellAttachmentMap`): for data restricted
along a map `g : P' → P`, such as the inclusion of a subcomplex, the homotopies over `P` restrict to
the homotopies over `P'` of the restricted data. Together with the naturality of `E` and of the
homotopy `Φ₀ ∘ E ≃ Φ₁`, this makes the whole homotopy equivalence over `P` compatible with
restriction of the parameter space.

So `E` is a fibre homotopy equivalence over `P`
(`TauCeti.fiberwiseCellReattachmentFiberHomotopyEquiv`). In particular, two families of cell
attachments whose characteristic families are homotopic as maps of pairs up to a family of linear
isometries of the discs, continuous in the operator norm, are fibre homotopy equivalent relative to
`P × A`, compatibly with their comparison maps
(`TauCeti.exists_fiberHomotopyEquiv_fiberwiseCellAttachment_of_homotopy`).

Through `E`, homotopy inverses of the comparison maps transfer from one attachment to the other. If
`g₁` is a left inverse of `Φ₁` up to homotopy over `P` relative to `P × A`, then `E ∘ g₁` is one of
`Φ₀` (`TauCeti.exists_homotopyRel_fiberwiseCellReattachment_comp_comp_fiberwiseCellComparison`),
since `Φ₀` is homotopic to `Φ₁ ∘ E⁻¹`. So if `Φ₁` has a fibre homotopy inverse over `P` whose
homotopies are relative to `P × A` and to a set the inverse sends into `P × A`, then `Φ₀` is a
fibre homotopy equivalence over `P` onto `P × Y` with the same properties
(`TauCeti.exists_fiberHomotopyEquiv_fiberwiseCellComparison_of_homotopy`).

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Lemma 3.6 and Remark 3.3.
-/

public section

noncomputable section

open CategoryTheory Limits Set Metric unitInterval

universe u

namespace TauCeti

variable {P Y : Type u} [TopologicalSpace P] [TopologicalSpace Y] {A : Set Y} {ι : Type u}
  {k : ι → ℕ}

/-- The time `(1 - u) · min (3s) ((3 - 3s) / 2)`: for fixed `u` a tent in `s`, vanishing at both
ends, peaking at `s = 1/3`, and vanishing identically at `u = 1`. -/
private def reattachmentLoopTime (u s : I) : I :=
  projIcc 0 1 zero_le_one ((1 - (u : ℝ)) * min (3 * (s : ℝ)) ((3 - 3 * (s : ℝ)) / 2))

private theorem continuous_reattachmentLoopTime :
    Continuous fun q : I × I ↦ reattachmentLoopTime q.1 q.2 :=
  continuous_projIcc.comp ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul
    ((continuous_const.mul (continuous_subtypeVal.comp continuous_snd)).min
      ((continuous_const.sub (continuous_const.mul
        (continuous_subtypeVal.comp continuous_snd))).div_const _)))

private theorem coe_reattachmentLoopTime (u s : I) :
    (reattachmentLoopTime u s : ℝ) = (1 - (u : ℝ)) * min (3 * (s : ℝ)) ((3 - 3 * (s : ℝ)) / 2) := by
  have hu₀ : 0 ≤ (u : ℝ) := u.property.1
  have hu₁ : (u : ℝ) ≤ 1 := u.property.2
  have hs₀ : 0 ≤ (s : ℝ) := s.property.1
  have hs₁ : (s : ℝ) ≤ 1 := s.property.2
  have hm₀ : 0 ≤ min (3 * (s : ℝ)) ((3 - 3 * (s : ℝ)) / 2) := le_min (by linarith) (by linarith)
  have hm₁ : min (3 * (s : ℝ)) ((3 - 3 * (s : ℝ)) / 2) ≤ 1 := by
    rcases le_or_gt (s : ℝ) (1 / 3) with h | h
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
  have h₀ : 0 ≤ (1 - (u : ℝ)) * min (3 * (s : ℝ)) ((3 - 3 * (s : ℝ)) / 2) :=
    mul_nonneg (by linarith) hm₀
  have h₁ : (1 - (u : ℝ)) * min (3 * (s : ℝ)) ((3 - 3 * (s : ℝ)) / 2) ≤ 1 :=
    (mul_le_of_le_one_left hm₀ (by linarith)).trans hm₁
  rw [reattachmentLoopTime, projIcc_of_mem _ ⟨h₀, h₁⟩]

private theorem reattachmentLoopTime_zero_right (u : I) : reattachmentLoopTime u 0 = 0 :=
  Subtype.ext (by rw [coe_reattachmentLoopTime]; norm_num)

private theorem reattachmentLoopTime_one_right (u : I) : reattachmentLoopTime u 1 = 0 :=
  Subtype.ext (by rw [coe_reattachmentLoopTime]; norm_num)

private theorem reattachmentLoopTime_one_left (s : I) : reattachmentLoopTime 1 s = 0 :=
  Subtype.ext (by rw [coe_reattachmentLoopTime]; norm_num)

/-- At `u = 0` and a point `w` of the annulus `1/4 ≤ ‖w‖`, the time is the tent `4‖w‖ - 1` on
`‖w‖ ≤ 1/2` and `2 - 2‖w‖` on `1/2 ≤ ‖w‖`, that is, `min (4‖w‖ - 1) (2 - 2‖w‖)`. -/
private theorem coe_reattachmentLoopTime_zero_annulusParam {n : ℕ} {w : TopCat.disk.{u} n}
    (hw : 1 / 4 ≤ ‖w.down.val‖) :
    (reattachmentLoopTime 0 (TopCat.annulusParam (1 / 4) w) : ℝ) =
      min (4 * ‖w.down.val‖ - 1) (2 - 2 * ‖w.down.val‖) := by
  have h := TopCat.add_one_sub_mul_annulusParam (by norm_num : (1 / 4 : ℝ) ≤ 1) hw
  rw [coe_reattachmentLoopTime, Icc.coe_zero, sub_zero, one_mul]
  congr 1 <;> linarith

variable (α : ∀ i, C(P × TopCat.diskBoundary.{u} (k i), A))

/-- The inclusion of the ball of radius `1/4` into the disk. -/
private def quarterBallInclusion (n : ℕ) :
    C(closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4), TopCat.disk.{u} n) :=
  ⟨fun v ↦ (ULift.up ⟨v.val, closedBall_subset_closedBall
      (by norm_num) v.property⟩ : TopCat.disk.{u} n),
    continuous_uliftUp.comp (continuous_subtypeVal.subtype_mk _)⟩

@[simp]
private theorem coe_quarterBallInclusion_apply_down {n : ℕ}
    (v : closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4)) :
    ((quarterBallInclusion.{u} n v).down : EuclideanSpace ℝ (Fin n)) = v :=
  rfl

/-- The radial push of radius `1/4` at time `1` of the point `(1/4) θ` of the disk is `θ`. -/
private theorem diskRadialPush_one_quarterBallInclusion {n : ℕ} (θ : TopCat.diskBoundary.{u} n) :
    TopCat.diskRadialPush.{u} n (by norm_num : (0 : ℝ) ≤ 1 / 4) (1, quarterBallInclusion n
      ⟨(1 / 4 : ℝ) • θ.down.val, TopCat.smul_diskBoundary_mem_closedBall (by norm_num) θ⟩) =
      TopCat.diskBoundaryInclusion n θ := by
  have hθ := TopCat.smul_diskBoundary_mem_closedBall.{u} (by norm_num : (0 : ℝ) ≤ 1 / 4) θ
  have hx : ‖((quarterBallInclusion.{u} n ⟨(1 / 4 : ℝ) • θ.down.val, hθ⟩).down :
      EuclideanSpace ℝ (Fin n))‖ ≤ 1 / 4 := by
    rw [coe_quarterBallInclusion_apply_down]
    exact mem_closedBall_zero_iff.1 hθ
  refine ULift.ext (Subtype.ext ?_)
  rw [TopCat.coe_diskRadialPush_one_of_norm_le _ hx, TopCat.coe_diskBoundaryInclusion_apply_down,
    coe_quarterBallInclusion_apply_down, smul_smul]
  norm_num

/-- The inner piece of `TauCeti.reattachmentLoop`: `(p, v) ↦ (p, 4v)` in the `i`-th cell, written
with the radial push of radius `1/4`. -/
private def reattachmentLoopInner (i : ι) :
    C((I × P) × closedBall (0 : EuclideanSpace ℝ (Fin (k i))) (1 / 4), fiberwiseCellAttachment α) :=
  ⟨fun q ↦ fiberwiseCellAttachmentCell α i (q.1.2, TopCat.diskRadialPush (k i)
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (1, quarterBallInclusion (k i) q.2)),
    (fiberwiseCellAttachmentCell α i).hom.continuous.comp
      ((continuous_snd.comp continuous_fst).prodMk
      ((TopCat.diskRadialPush (k i) (by norm_num : (0 : ℝ) ≤ 1 / 4)).continuous.comp
        (continuous_const.prodMk ((quarterBallInclusion (k i)).continuous.comp continuous_snd))))⟩

variable {α} in
/-- The outer piece of `TauCeti.reattachmentLoop`: `(s, θ)` goes along the track `H` of `θ` for the
time `reattachmentLoopTime u s`, read in `P × A`. -/
private def reattachmentLoopOuter (i : ι) (H : C(I × (P × TopCat.diskBoundary.{u} (k i)), A)) :
    C((I × P) × (I × TopCat.diskBoundary.{u} (k i)), fiberwiseCellAttachment α) :=
  ⟨fun q ↦ fiberwiseCellAttachmentIncl α
      (q.1.2, H (reattachmentLoopTime q.1.1 q.2.1, (q.1.2, q.2.2))),
    (fiberwiseCellAttachmentIncl α).hom.continuous.comp ((continuous_snd.comp continuous_fst).prodMk
      (H.continuous.comp ((continuous_reattachmentLoopTime.comp
        ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))).prodMk
        ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)))))⟩

/-- **The loop homotopy on a cell.** For a track `H : I × (P × ∂D^{k i}) → A` starting at the
attaching map `α i`, this is the map `I × (P × D^{k i}) → (P × A) ∪_α ⨆ᵢ (P × D^{k i})` sending
`(u, (p, w))` to the point `(p, 4w)` of the `i`-th cell when `‖w‖ ≤ 1/4`, and, when
`‖w‖ = 1/4 + 3s/4` with `s ∈ [0, 1]`, to the point `(p, H((1 - u) τ(s), (p, w/‖w‖)))` of `P × A`,
where `τ(s) = min (3s) ((3 - 3s)/2)`. At `u = 1` it is the `i`-th cell composed with the radial
push of radius `1/4`. -/
private def reattachmentLoop (i : ι) (H : C(I × (P × TopCat.diskBoundary.{u} (k i)), A))
    (hH : ∀ p s, H (0, (p, s)) = α i (p, s)) :
    C(I × (P × TopCat.disk.{u} (k i)), fiberwiseCellAttachment α) :=
  (TopCat.discGlue (by norm_num : (0 : ℝ) < 1 / 4) (reattachmentLoopInner α i)
    (reattachmentLoopOuter i H) fun q θ ↦ by
      simp only [reattachmentLoopOuter, reattachmentLoopInner, ContinuousMap.coe_mk,
        reattachmentLoopTime_zero_right, hH, diskRadialPush_one_quarterBallInclusion]
      exact (fiberwiseCellAttachmentCell_diskBoundaryInclusion α i q.2 θ).symm).comp
    ⟨fun q ↦ ((q.1, q.2.1), q.2.2),
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd)⟩

variable {α}

section Loop

variable {i : ι} {H : C(I × (P × TopCat.diskBoundary.{u} (k i)), A)}
  {hH : ∀ p s, H (0, (p, s)) = α i (p, s)}

private theorem reattachmentLoop_of_norm_le (t : I) (p : P) {w : TopCat.disk.{u} (k i)}
    (hw : ‖w.down.val‖ ≤ 1 / 4) :
    reattachmentLoop α i H hH (t, (p, w)) = fiberwiseCellAttachmentCell α i
      (p, TopCat.diskRadialPush (k i) (by norm_num : (0 : ℝ) ≤ 1 / 4) (1, w)) := by
  rw [reattachmentLoop, ContinuousMap.comp_apply]
  exact TopCat.discGlue_apply_of_norm_le _ _ _ _ (t, p) hw

private theorem reattachmentLoop_of_le_norm (t : I) (p : P) {w : TopCat.disk.{u} (k i)}
    (hw : 1 / 4 ≤ ‖w.down.val‖) :
    reattachmentLoop α i H hH (t, (p, w)) = fiberwiseCellAttachmentIncl α
      (p, H (reattachmentLoopTime t (TopCat.annulusParam (1 / 4) w),
        (p, TopCat.annulusDir (by norm_num) ⟨w, hw⟩))) := by
  rw [reattachmentLoop, ContinuousMap.comp_apply]
  exact TopCat.discGlue_apply_of_le_norm _ _ _ _ (t, p) hw

/-- On the boundary spheres the loop homotopy is the attaching map at all times. -/
private theorem reattachmentLoop_diskBoundaryInclusion (t : I) (p : P)
    (s : TopCat.diskBoundary.{u} (k i)) :
    reattachmentLoop α i H hH (t, (p, TopCat.diskBoundaryInclusion (k i) s)) =
      fiberwiseCellAttachmentIncl α (p, α i (p, s)) := by
  have hw : 1 / 4 ≤ ‖(TopCat.diskBoundaryInclusion (k i) s).down.val‖ := by
    rw [TopCat.norm_diskBoundaryInclusion]
    norm_num
  rw [reattachmentLoop_of_le_norm t p hw, TopCat.annulusDir_diskBoundaryInclusion,
    TopCat.annulusParam_of_norm_eq_one (by norm_num) (TopCat.norm_diskBoundaryInclusion s),
    reattachmentLoopTime_one_right, hH]

/-- At time `1` the loop homotopy is the `i`-th cell composed with the radial push of radius
`1/4`. -/
private theorem reattachmentLoop_one (p : P) (w : TopCat.disk.{u} (k i)) :
    reattachmentLoop α i H hH (1, (p, w)) = fiberwiseCellAttachmentCell α i
      (p, TopCat.diskRadialPush (k i) (by norm_num : (0 : ℝ) ≤ 1 / 4) (1, w)) := by
  rcases le_total ‖w.down.val‖ (1 / 4) with hw | hw
  · exact reattachmentLoop_of_norm_le 1 p hw
  · rw [reattachmentLoop_of_le_norm 1 p hw, reattachmentLoopTime_one_left, hH,
      ← fiberwiseCellAttachmentCell_diskBoundaryInclusion, TopCat.diskBoundaryInclusion_annulusDir]

/-- The loop homotopy lies over `P`. -/
private theorem fiberwiseCellAttachmentProj_reattachmentLoop (t : I) (p : P)
    (w : TopCat.disk.{u} (k i)) :
    fiberwiseCellAttachmentProj α (reattachmentLoop α i H hH (t, (p, w))) = p := by
  rcases le_total ‖w.down.val‖ (1 / 4) with hw | hw
  · rw [reattachmentLoop_of_norm_le t p hw, fiberwiseCellAttachmentProj_fiberwiseCellAttachmentCell]
  · rw [reattachmentLoop_of_le_norm t p hw, fiberwiseCellAttachmentProj_fiberwiseCellAttachmentIncl]

end Loop

variable (α) in
/-- **The loop homotopy followed by the radial unpush.** For a track `H` of the attaching map
`α i`, the loop homotopy `TauCeti.reattachmentLoop`, followed by the homotopy
`(t, (p, w)) ↦ (p, ρ (1 - t) w)` in the `i`-th cell, where `ρ` is the radial push of radius `1/4`.
It runs over `P` from the loop homotopy at time `0` to the `i`-th cell and is constant on the
boundary spheres. -/
private def reattachmentLoopCylinder (i : ι)
    (H : C(I × (P × TopCat.diskBoundary.{u} (k i)), A)) (hH : ∀ p s, H (0, (p, s)) = α i (p, s)) :
    C(I × (P × TopCat.disk.{u} (k i)), fiberwiseCellAttachment α) :=
  have hr : (0 : ℝ) ≤ 1 / 4 := by norm_num
  let F₀ : C(P × TopCat.disk.{u} (k i), fiberwiseCellAttachment α) :=
    ⟨fun x ↦ reattachmentLoop α i H hH (0, x),
      (reattachmentLoop α i H hH).continuous.comp (continuous_const.prodMk continuous_id)⟩
  let F₁ : C(P × TopCat.disk.{u} (k i), fiberwiseCellAttachment α) :=
    ⟨fun x ↦ fiberwiseCellAttachmentCell α i (x.1, TopCat.diskRadialPush (k i) hr (1, x.2)),
      (fiberwiseCellAttachmentCell α i).hom.continuous.comp (continuous_fst.prodMk
        ((TopCat.diskRadialPush (k i) hr).continuous.comp
          (continuous_const.prodMk continuous_snd)))⟩
  let Θ₁ : F₀.Homotopy F₁ :=
    { toFun := reattachmentLoop α i H hH
      continuous_toFun := (reattachmentLoop α i H hH).continuous
      map_zero_left := fun _ ↦ rfl
      map_one_left := fun x ↦ reattachmentLoop_one x.1 x.2 }
  let Θ₂ : F₁.Homotopy (fiberwiseCellAttachmentCell α i).hom :=
    { toFun := fun q ↦ fiberwiseCellAttachmentCell α i
        (q.2.1, TopCat.diskRadialPush (k i) hr (σ q.1, q.2.2))
      continuous_toFun := (fiberwiseCellAttachmentCell α i).hom.continuous.comp
        ((continuous_fst.comp continuous_snd).prodMk
          ((TopCat.diskRadialPush (k i) hr).continuous.comp
            ((continuous_symm.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))))
      map_zero_left := fun x ↦ by simp [F₁]
      map_one_left := fun x ↦ by simp [TopCat.diskRadialPush_zero] }
  (Θ₁.trans Θ₂).toContinuousMap

section Cylinder

variable {i : ι} {H : C(I × (P × TopCat.diskBoundary.{u} (k i)), A)}
  {hH : ∀ p s, H (0, (p, s)) = α i (p, s)}

/-- The loop cylinder runs along the loop homotopy for `t ≤ 1/2`, then undoes the radial push of
radius `1/4` in the `i`-th cell. -/
private theorem reattachmentLoopCylinder_apply (t : I) (x : P × TopCat.disk.{u} (k i)) :
    reattachmentLoopCylinder α i H hH (t, x) =
      if ht : (t : ℝ) ≤ 1 / 2 then
        reattachmentLoop α i H hH
          (⟨2 * t, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.property.1, ht⟩⟩, x)
      else
        fiberwiseCellAttachmentCell α i (x.1, TopCat.diskRadialPush (k i)
          (by norm_num : (0 : ℝ) ≤ 1 / 4)
          (σ ⟨2 * t - 1,
            unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 ht).le, t.property.2⟩⟩, x.2)) :=
  ContinuousMap.Homotopy.trans_apply _ _ _

private theorem reattachmentLoopCylinder_zero (x : P × TopCat.disk.{u} (k i)) :
    reattachmentLoopCylinder α i H hH (0, x) = reattachmentLoop α i H hH (0, x) :=
  ContinuousMap.Homotopy.apply_zero _ x

private theorem reattachmentLoopCylinder_one (x : P × TopCat.disk.{u} (k i)) :
    reattachmentLoopCylinder α i H hH (1, x) = fiberwiseCellAttachmentCell α i x :=
  ContinuousMap.Homotopy.apply_one _ x

/-- On the boundary spheres the loop cylinder is the attaching map at all times. -/
private theorem reattachmentLoopCylinder_diskBoundaryInclusion (t : I) (p : P)
    (s : TopCat.diskBoundary.{u} (k i)) :
    reattachmentLoopCylinder α i H hH (t, (p, TopCat.diskBoundaryInclusion (k i) s)) =
      fiberwiseCellAttachmentIncl α (p, α i (p, s)) := by
  rw [reattachmentLoopCylinder_apply]
  split_ifs
  · exact reattachmentLoop_diskBoundaryInclusion _ p s
  · rw [TopCat.diskRadialPush_diskBoundaryInclusion (by norm_num) (by norm_num),
      fiberwiseCellAttachmentCell_diskBoundaryInclusion]

/-- The loop cylinder lies over `P`. -/
private theorem fiberwiseCellAttachmentProj_reattachmentLoopCylinder (t : I)
    (x : P × TopCat.disk.{u} (k i)) :
    fiberwiseCellAttachmentProj α (reattachmentLoopCylinder α i H hH (t, x)) = x.1 := by
  rw [reattachmentLoopCylinder_apply]
  split_ifs
  · exact fiberwiseCellAttachmentProj_reattachmentLoop _ x.1 x.2
  · exact fiberwiseCellAttachmentProj_fiberwiseCellAttachmentCell α i _

variable {P' : Type u} [TopologicalSpace P'] (g : C(P', P))
  {α' : ∀ i, C(P' × TopCat.diskBoundary.{u} (k i), A)} (hα : ∀ i p s, α' i (p, s) = α i (g p, s))
  {H' : C(I × (P' × TopCat.diskBoundary.{u} (k i)), A)} {hH' : ∀ p s, H' (0, (p, s)) = α' i (p, s)}

/-- The loop homotopy is natural in the parameter space, for a track restricted along `g`. -/
private theorem fiberwiseCellAttachmentMap_reattachmentLoop
    (hH'H : ∀ t p s, H' (t, (p, s)) = H (t, (g p, s))) (t : I) (p : P')
    (w : TopCat.disk.{u} (k i)) :
    fiberwiseCellAttachmentMap g α α' hα (reattachmentLoop α' i H' hH' (t, (p, w))) =
      reattachmentLoop α i H hH (t, (g p, w)) := by
  rcases le_total ‖w.down.val‖ (1 / 4) with hw | hw
  · rw [reattachmentLoop_of_norm_le t p hw, reattachmentLoop_of_norm_le t (g p) hw,
      fiberwiseCellAttachmentMap_fiberwiseCellAttachmentCell]
  · rw [reattachmentLoop_of_le_norm t p hw, reattachmentLoop_of_le_norm t (g p) hw,
      fiberwiseCellAttachmentMap_fiberwiseCellAttachmentIncl, hH'H]

/-- The loop cylinder is natural in the parameter space, for a track restricted along `g`. -/
private theorem fiberwiseCellAttachmentMap_reattachmentLoopCylinder
    (hH'H : ∀ t p s, H' (t, (p, s)) = H (t, (g p, s))) (t : I) (p : P')
    (w : TopCat.disk.{u} (k i)) :
    fiberwiseCellAttachmentMap g α α' hα (reattachmentLoopCylinder α' i H' hH' (t, (p, w))) =
      reattachmentLoopCylinder α i H hH (t, (g p, w)) := by
  rw [reattachmentLoopCylinder_apply, reattachmentLoopCylinder_apply]
  split_ifs
  · exact fiberwiseCellAttachmentMap_reattachmentLoop g hα hH'H _ p w
  · exact fiberwiseCellAttachmentMap_fiberwiseCellAttachmentCell g α α' hα i _

end Cylinder

section Desc

variable (α) (H : ∀ i, C(I × (P × TopCat.diskBoundary.{u} (k i)), A))
  (hH : ∀ i p s, H i (0, (p, s)) = α i (p, s))

/-- The homotopy of the fiberwise adjunction space `(P × A) ∪_α ⨆ᵢ (P × D^{k i})` which is constant
on `P × A` and is the loop cylinder `TauCeti.reattachmentLoopCylinder` of the track `H i` on the
`i`-th family of discs. At time `1` it is the identity. -/
private def reattachmentLoopDesc : C(I × fiberwiseCellAttachment α, fiberwiseCellAttachment α) :=
  fiberwiseCellAttachmentCylinderDesc α ((fiberwiseCellAttachmentIncl α).hom.comp ContinuousMap.snd)
    (fun i ↦ reattachmentLoopCylinder α i (H i) (hH i))
    fun _ t p s ↦ reattachmentLoopCylinder_diskBoundaryInclusion t p s

private theorem reattachmentLoopDesc_fiberwiseCellAttachmentIncl (t : I) (x : P × A) :
    reattachmentLoopDesc α H hH (t, fiberwiseCellAttachmentIncl α x) =
      fiberwiseCellAttachmentIncl α x :=
  fiberwiseCellAttachmentCylinderDesc_fiberwiseCellAttachmentIncl α _ _ _ t x

private theorem reattachmentLoopDesc_fiberwiseCellAttachmentCell (t : I) (i : ι)
    (x : P × TopCat.disk.{u} (k i)) :
    reattachmentLoopDesc α H hH (t, fiberwiseCellAttachmentCell α i x) =
      reattachmentLoopCylinder α i (H i) (hH i) (t, x) :=
  fiberwiseCellAttachmentCylinderDesc_fiberwiseCellAttachmentCell α _ _ _ t i x

private theorem reattachmentLoopDesc_one (y : fiberwiseCellAttachment α) :
    reattachmentLoopDesc α H hH (1, y) = y := by
  refine fiberwiseCellAttachment_induction α (fun x ↦ ?_) (fun i x ↦ ?_) y
  · exact reattachmentLoopDesc_fiberwiseCellAttachmentIncl α H hH 1 x
  · rw [reattachmentLoopDesc_fiberwiseCellAttachmentCell, reattachmentLoopCylinder_one]

private theorem fiberwiseCellAttachmentProj_reattachmentLoopDesc (t : I)
    (y : fiberwiseCellAttachment α) :
    fiberwiseCellAttachmentProj α (reattachmentLoopDesc α H hH (t, y)) =
      fiberwiseCellAttachmentProj α y := by
  refine fiberwiseCellAttachment_induction α (fun x ↦ ?_) (fun i x ↦ ?_) y
  · rw [reattachmentLoopDesc_fiberwiseCellAttachmentIncl]
  · rw [reattachmentLoopDesc_fiberwiseCellAttachmentCell,
      fiberwiseCellAttachmentProj_reattachmentLoopCylinder,
      fiberwiseCellAttachmentProj_fiberwiseCellAttachmentCell]

variable {P' : Type u} [TopologicalSpace P'] (g : C(P', P))
  (α' : ∀ i, C(P' × TopCat.diskBoundary.{u} (k i), A)) (hα : ∀ i p s, α' i (p, s) = α i (g p, s))
  (H' : ∀ i, C(I × (P' × TopCat.diskBoundary.{u} (k i)), A))
  (hH' : ∀ i p s, H' i (0, (p, s)) = α' i (p, s))

/-- The homotopy `TauCeti.reattachmentLoopDesc` is natural in the parameter space, for tracks
restricted along `g`. -/
private theorem reattachmentLoopDesc_fiberwiseCellAttachmentMap
    (hH'H : ∀ i t p s, H' i (t, (p, s)) = H i (t, (g p, s))) (t : I)
    (y : fiberwiseCellAttachment α') :
    reattachmentLoopDesc α H hH (t, fiberwiseCellAttachmentMap g α α' hα y) =
      fiberwiseCellAttachmentMap g α α' hα (reattachmentLoopDesc α' H' hH' (t, y)) := by
  refine fiberwiseCellAttachment_induction α' (fun x ↦ ?_) (fun i x ↦ ?_) y
  · rw [fiberwiseCellAttachmentMap_fiberwiseCellAttachmentIncl,
      reattachmentLoopDesc_fiberwiseCellAttachmentIncl,
      reattachmentLoopDesc_fiberwiseCellAttachmentIncl,
      fiberwiseCellAttachmentMap_fiberwiseCellAttachmentIncl]
  · rw [fiberwiseCellAttachmentMap_fiberwiseCellAttachmentCell,
      reattachmentLoopDesc_fiberwiseCellAttachmentCell,
      reattachmentLoopDesc_fiberwiseCellAttachmentCell,
      fiberwiseCellAttachmentMap_reattachmentLoopCylinder g hα (hH'H i)]

end Desc

section Composite

variable (α₀ α₁ : ∀ i, C(P × TopCat.diskBoundary.{u} (k i), A))
  (χ₀ χ₁ : ∀ i, C(P × TopCat.disk.{u} (k i), Y))
  (hχ₀ : ∀ i p s, χ₀ i (p, TopCat.diskBoundaryInclusion (k i) s) = α₀ i (p, s))
  (hχ₁ : ∀ i p s, χ₁ i (p, TopCat.diskBoundaryInclusion (k i) s) = α₁ i (p, s))
  (h h' : ∀ i, C(P × TopCat.disk.{u} (k i), TopCat.disk.{u} (k i)))
  (hh : ∀ i p, MapsTo (fun w ↦ h i (p, w)) (range (TopCat.diskBoundaryInclusion (k i)))
    (range (TopCat.diskBoundaryInclusion (k i))))
  (hh' : ∀ i p, MapsTo (fun w ↦ h' i (p, w)) (range (TopCat.diskBoundaryInclusion (k i)))
    (range (TopCat.diskBoundaryInclusion (k i))))
  (K : ∀ i, (χ₁ i).Homotopy ((χ₀ i).comp (ContinuousMap.fst.prodMk (h i))))
  (hK : ∀ i t p s, K i (t, (p, TopCat.diskBoundaryInclusion (k i) s)) ∈ A)
  (K' : ∀ i, (χ₀ i).Homotopy ((χ₁ i).comp (ContinuousMap.fst.prodMk (h' i))))
  (hK' : ∀ i t p s, K' i (t, (p, TopCat.diskBoundaryInclusion (k i) s)) ∈ A)
  (e : ∀ i, P → EuclideanSpace ℝ (Fin (k i)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k i)))
  (he : ∀ i p w, ((h i (p, w)).down : EuclideanSpace ℝ (Fin (k i))) = e i p w.down)
  (he' : ∀ i p w, ((h' i (p, w)).down : EuclideanSpace ℝ (Fin (k i))) = (e i p).symm w.down)
  (hKK' : ∀ i t x, K' i (t, x) = K i (σ t, (x.1, h' i x)))

/-- The track `(t, (p, s)) ↦ K i (t, (p, s))` of the boundary spheres in `A`. -/
private def reattachmentTrack (i : ι) : C(I × (P × TopCat.diskBoundary.{u} (k i)), A) :=
  ⟨fun q ↦ ⟨K i (q.1, (q.2.1, TopCat.diskBoundaryInclusion (k i) q.2.2)), hK i _ _ _⟩,
    ((K i).continuous.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      ((TopCat.diskBoundaryInclusion (k i)).hom.continuous.comp
        (continuous_snd.comp continuous_snd))))).subtype_mk _⟩

private theorem reattachmentTrack_apply (i : ι) (q : I × (P × TopCat.diskBoundary.{u} (k i))) :
    reattachmentTrack χ₀ χ₁ h K hK i q =
      ⟨K i (q.1, (q.2.1, TopCat.diskBoundaryInclusion (k i) q.2.2)), hK i _ _ _⟩ :=
  rfl

include hχ₁ in
private theorem reattachmentTrack_zero (i : ι) (p : P) (s : TopCat.diskBoundary.{u} (k i)) :
    reattachmentTrack χ₀ χ₁ h K hK i (0, (p, s)) = α₁ i (p, s) :=
  Subtype.ext ((K i).apply_zero _ |>.trans (hχ₁ i p s))

include he he' hKK' in
/-- On the `i`-th cell, the composite of the two reattachment maps is the loop homotopy at time
`0`, built on the track of the boundary spheres along `K i`. -/
private theorem fiberwiseCellReattachment_fiberwiseCellReattachment_fiberwiseCellAttachmentCell
    (i : ι) (p : P) (w : TopCat.disk.{u} (k i)) :
    fiberwiseCellReattachment α₁ α₀ χ₁ χ₀ hχ₁ hχ₀ h' hh' K' hK'
        (fiberwiseCellReattachment α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h hh K hK
          (fiberwiseCellAttachmentCell α₁ i (p, w))) =
      reattachmentLoop α₁ i (reattachmentTrack χ₀ χ₁ h K hK i)
        (reattachmentTrack_zero α₁ χ₀ χ₁ hχ₁ h K hK i) (0, (p, w)) := by
  -- the norm of `h i (p, v)` is that of `v`
  have hnorm : ∀ v : TopCat.disk.{u} (k i), ‖(h i (p, v)).down.val‖ = ‖v.down.val‖ := fun v ↦ by
    rw [he, LinearIsometryEquiv.norm_map]
  rcases le_total ‖w.down.val‖ (1 / 2) with hw₂ | hw₂
  · rw [fiberwiseCellReattachment_fiberwiseCellAttachmentCell_of_norm_le α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h hh K
      hK i p hw₂ (TopCat.coe_reattachmentRadial_of_norm_le hw₂)]
    have hv : ‖(h i (p, TopCat.reattachmentRadial w)).down.val‖ = 2 * ‖w.down.val‖ := by
      rw [hnorm, TopCat.coe_reattachmentRadial_of_norm_le hw₂, norm_smul, Real.norm_two]
    rcases le_total ‖w.down.val‖ (1 / 4) with hw₄ | hw₄
    · -- On the ball of radius `1/4` the composite is `x ↦ 4x`.
      have hv₂ : ‖(h i (p, TopCat.reattachmentRadial w)).down.val‖ ≤ 1 / 2 := by
        rw [hv]
        linarith
      rw [fiberwiseCellReattachment_fiberwiseCellAttachmentCell_of_norm_le α₁ α₀ χ₁ χ₀ hχ₁ hχ₀ h'
        hh' K' hK' i p hv₂ (TopCat.coe_reattachmentRadial_of_norm_le hv₂),
        reattachmentLoop_of_norm_le 0 p hw₄]
      congr 2
      refine ULift.ext (Subtype.ext ?_)
      simp only [he', he, TopCat.coe_reattachmentRadial_of_norm_le hv₂,
        TopCat.coe_reattachmentRadial_of_norm_le hw₂,
        TopCat.coe_diskRadialPush_one_of_norm_le _ hw₄, map_smul,
        LinearIsometryEquiv.symm_apply_apply, smul_smul]
      norm_num
    · -- On the annulus `1/4 ≤ ‖x‖ ≤ 1/2` the composite runs out along `K i` and back.
      have hv₂ : 1 / 2 ≤ ‖(h i (p, TopCat.reattachmentRadial w)).down.val‖ := by
        rw [hv]
        linarith
      have ht := coe_reattachmentLoopTime_zero_annulusParam hw₄
      rw [min_eq_left (by linarith)] at ht
      rw [fiberwiseCellReattachment_fiberwiseCellAttachmentCell_of_le_norm α₁ α₀ χ₁ χ₀ hχ₁ hχ₀ h'
        hh' K' hK' i p hv₂ (t := σ (reattachmentLoopTime 0 (TopCat.annulusParam (1 / 4) w)))
        (by rw [coe_symm_eq, ht, hv]; ring) (s := TopCat.annulusDir (by norm_num) ⟨_, hv₂⟩)
        (TopCat.coe_annulusDir _ _), reattachmentLoop_of_le_norm 0 p hw₄]
      congr 2
      rw [reattachmentTrack_apply, Subtype.mk.injEq, hKK', symm_symm]
      congr 3
      refine ULift.ext (Subtype.ext ?_)
      simp only [he', he, TopCat.coe_diskBoundaryInclusion_apply_down, TopCat.coe_annulusDir,
        TopCat.coe_reattachmentRadial_of_norm_le hw₂, LinearIsometryEquiv.norm_map, norm_smul,
        Real.norm_two, map_smul, LinearIsometryEquiv.symm_apply_apply, smul_smul]
      congr 1
      field_simp
  · -- On the annulus `1/2 ≤ ‖x‖` the composite runs back along `K i`.
    have ht := coe_reattachmentLoopTime_zero_annulusParam (by linarith : 1 / 4 ≤ ‖w.down.val‖)
    rw [min_eq_right (by linarith)] at ht
    rw [fiberwiseCellReattachment_fiberwiseCellAttachmentCell_of_le_norm α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h hh K
      hK i p hw₂ (t := reattachmentLoopTime 0 (TopCat.annulusParam (1 / 4) w)) ht
      (s := TopCat.annulusDir (by norm_num : (0 : ℝ) < 1 / 4) ⟨w, by linarith⟩)
      (TopCat.coe_annulusDir _ _),
      fiberwiseCellReattachment_fiberwiseCellAttachmentIncl,
      reattachmentLoop_of_le_norm 0 p (by linarith), reattachmentTrack_apply]

-- On the `i`-th cell, the composite is `x ↦ 4x` on the disc of radius `1/4`, while on the annulus
-- `1/4 ≤ ‖x‖` it runs out along `K i` and back. Contracting this out-and-back track
-- (`reattachmentLoop`) and then undoing the radial push of radius `1/4`
-- (`reattachmentLoopCylinder`) gives the homotopy, with no left inverse of `Φ₀`.
include he he' hKK' in
/-- **Reattaching back along the reversed homotopy undoes a reattachment, over `P` and relative to
`P × A`.** Let `h i (p, ·)` act on the disc by linear isometries `e i p`, let `h' i (p, ·)` act by
their inverses, and let `K' i (t, (p, x)) = K i (1 - t, (p, h' i (p, x)))`. Then the fiberwise
reattachment map of `(h, K)` followed by that of `(h', K')` is homotopic to the identity relative to
`P × A`, by the homotopy `TauCeti.reattachmentLoopDesc` of the tracks of the boundary spheres
along `K i`. -/
private def reattachmentCompHomotopy :
    (fiberwiseCellReattachment α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h hh K hK ≫
        fiberwiseCellReattachment α₁ α₀ χ₁ χ₀ hχ₁ hχ₀ h' hh' K' hK').hom.HomotopyRel
        (ContinuousMap.id _) (range (fiberwiseCellAttachmentIncl α₁)) where
  toFun := reattachmentLoopDesc α₁ (reattachmentTrack χ₀ χ₁ h K hK)
    (reattachmentTrack_zero α₁ χ₀ χ₁ hχ₁ h K hK)
  continuous_toFun := (reattachmentLoopDesc α₁ _ _).continuous
  map_zero_left y := by
    refine fiberwiseCellAttachment_induction α₁ (fun x ↦ ?_) (fun i x ↦ ?_) y
    · rw [reattachmentLoopDesc_fiberwiseCellAttachmentIncl, TopCat.hom_comp,
        ContinuousMap.comp_apply, fiberwiseCellReattachment_fiberwiseCellAttachmentIncl,
        fiberwiseCellReattachment_fiberwiseCellAttachmentIncl]
    · rw [reattachmentLoopDesc_fiberwiseCellAttachmentCell, reattachmentLoopCylinder_zero,
        TopCat.hom_comp, ContinuousMap.comp_apply,
        fiberwiseCellReattachment_fiberwiseCellReattachment_fiberwiseCellAttachmentCell α₀ α₁ χ₀ χ₁
          hχ₀ hχ₁ h h' hh hh' K hK K' hK' e he he' hKK' i x.1 x.2]
  map_one_left y := reattachmentLoopDesc_one α₁ _ _ y
  prop' := by
    rintro t _ ⟨x, rfl⟩
    refine (reattachmentLoopDesc_fiberwiseCellAttachmentIncl α₁ _ _ t x).trans ?_
    rw [TopCat.hom_comp, ContinuousMap.comp_apply,
      fiberwiseCellReattachment_fiberwiseCellAttachmentIncl,
      fiberwiseCellReattachment_fiberwiseCellAttachmentIncl]

end Composite

section Inv

variable (α₀ α₁ : ∀ i, C(P × TopCat.diskBoundary.{u} (k i), A))
  (χ₀ χ₁ : ∀ i, C(P × TopCat.disk.{u} (k i), Y))
  (hχ₀ : ∀ i p s, χ₀ i (p, TopCat.diskBoundaryInclusion (k i) s) = α₀ i (p, s))
  (hχ₁ : ∀ i p s, χ₁ i (p, TopCat.diskBoundaryInclusion (k i) s) = α₁ i (p, s))
  (h : ∀ i, C(P × TopCat.disk.{u} (k i), TopCat.disk.{u} (k i)))
  (hh : ∀ i p, MapsTo (fun w ↦ h i (p, w)) (range (TopCat.diskBoundaryInclusion (k i)))
    (range (TopCat.diskBoundaryInclusion (k i))))
  (K : ∀ i, (χ₁ i).Homotopy ((χ₀ i).comp (ContinuousMap.fst.prodMk (h i))))
  (hK : ∀ i t p s, K i (t, (p, TopCat.diskBoundaryInclusion (k i) s)) ∈ A)
  (e : ∀ i, P → EuclideanSpace ℝ (Fin (k i)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k i)))
  (he : ∀ i p w, ((h i (p, w)).down : EuclideanSpace ℝ (Fin (k i))) = e i p w.down)

include h he in
/-- The family `(p, w) ↦ (e i p)⁻¹ w` of inverse isometries of the disc. It is continuous because
`p ↦ e i p v` is, being `p ↦ c • h i (p, c⁻¹ v)` for `c = ‖v‖ + 1`, and inversion of isometric
equivalences is continuous for pointwise convergence (`IsometryEquiv.continuous_symm`). -/
private def fiberwiseDiskInv (i : ι) : C(P × TopCat.disk.{u} (k i), TopCat.disk.{u} (k i)) where
  toFun x := (ULift.up ⟨(e i x.1).symm x.2.down.val, by
    rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
    exact mem_closedBall_zero_iff.1 x.2.down.property⟩ : TopCat.disk.{u} (k i))
  continuous_toFun := by
    have hcont : ∀ v, Continuous fun p ↦ e i p v := fun v ↦ by
      have hc : (0 : ℝ) < ‖v‖ + 1 := by positivity
      have hu : (‖v‖ + 1)⁻¹ • v ∈ closedBall (0 : EuclideanSpace ℝ (Fin (k i))) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc.le),
          inv_mul_le_iff₀ hc]
        linarith
      have hcu : Continuous fun p ↦ e i p ((‖v‖ + 1)⁻¹ • v) :=
        (continuous_subtypeVal.comp (continuous_uliftDown.comp ((h i).continuous.comp
          (continuous_id.prodMk continuous_const)))).congr fun p ↦ he i p (ULift.up ⟨_, hu⟩)
      exact (hcu.const_smul (‖v‖ + 1)).congr fun p ↦ by
        rw [Pi.smul_apply, ← map_smul, smul_inv_smul₀ hc.ne']
    have he' : Continuous fun p ↦ (e i p).toIsometryEquiv := IsometryEquiv.continuous_iff.2 hcont
    have hsymm : Continuous fun x : P × EuclideanSpace ℝ (Fin (k i)) ↦ (e i x.1).symm x.2 :=
      ((IsometryEquiv.continuous_symm.comp he').comp continuous_fst).eval continuous_snd
    exact continuous_uliftUp.comp ((hsymm.comp (continuous_fst.prodMk (continuous_subtypeVal.comp
      (continuous_uliftDown.comp continuous_snd)))).subtype_mk _)

private theorem coe_fiberwiseDiskInv_apply_down (i : ι) (x : P × TopCat.disk.{u} (k i)) :
    ((fiberwiseDiskInv h e he i x).down : EuclideanSpace ℝ (Fin (k i))) = (e i x.1).symm x.2.down :=
  rfl

private theorem apply_fiberwiseDiskInv (i : ι) (p : P) (w : TopCat.disk.{u} (k i)) :
    h i (p, fiberwiseDiskInv h e he i (p, w)) = w :=
  ULift.ext (Subtype.ext (by rw [he, coe_fiberwiseDiskInv_apply_down,
    LinearIsometryEquiv.apply_symm_apply]))

private theorem fiberwiseDiskInv_apply (i : ι) (p : P) (w : TopCat.disk.{u} (k i)) :
    fiberwiseDiskInv h e he i (p, h i (p, w)) = w :=
  ULift.ext (Subtype.ext (by rw [coe_fiberwiseDiskInv_apply_down, he,
    LinearIsometryEquiv.symm_apply_apply]))

private theorem mapsTo_fiberwiseDiskInv (i : ι) (p : P) :
    MapsTo (fun w ↦ fiberwiseDiskInv h e he i (p, w)) (range (TopCat.diskBoundaryInclusion (k i)))
      (range (TopCat.diskBoundaryInclusion (k i))) := by
  rintro _ ⟨s, rfl⟩
  rw [mem_range_diskBoundaryInclusion_iff, coe_fiberwiseDiskInv_apply_down,
    LinearIsometryEquiv.norm_map]
  exact TopCat.norm_diskBoundaryInclusion s

/-- The reversed homotopy `(t, (p, x)) ↦ K i (1 - t, (p, (e i p)⁻¹ x))` from `χ₀ i` to
`χ₁ i ∘ (p, (e i p)⁻¹)`. -/
private def fiberwiseReversedHomotopy (i : ι) :
    (χ₀ i).Homotopy ((χ₁ i).comp (ContinuousMap.fst.prodMk (fiberwiseDiskInv h e he i))) where
  toFun q := K i (σ q.1, (q.2.1, fiberwiseDiskInv h e he i q.2))
  continuous_toFun := (K i).continuous.comp ((continuous_symm.comp continuous_fst).prodMk
    ((continuous_fst.comp continuous_snd).prodMk
      ((fiberwiseDiskInv h e he i).continuous.comp continuous_snd)))
  map_zero_left x := by
    rw [symm_zero, (K i).apply_one, ContinuousMap.comp_apply, ContinuousMap.prod_eval,
      ContinuousMap.fst_apply, apply_fiberwiseDiskInv]
  map_one_left x := by
    rw [symm_one, (K i).apply_zero, ContinuousMap.comp_apply, ContinuousMap.prod_eval,
      ContinuousMap.fst_apply]

private theorem fiberwiseReversedHomotopy_apply (i : ι) (t : I)
    (x : P × TopCat.disk.{u} (k i)) :
    fiberwiseReversedHomotopy χ₀ χ₁ h K e he i (t, x) =
      K i (σ t, (x.1, fiberwiseDiskInv h e he i x)) :=
  rfl

include hK in
private theorem fiberwiseReversedHomotopy_mem (i : ι) (t : I) (p : P)
    (s : TopCat.diskBoundary.{u} (k i)) :
    fiberwiseReversedHomotopy χ₀ χ₁ h K e he i
      (t, (p, TopCat.diskBoundaryInclusion (k i) s)) ∈ A := by
  obtain ⟨s', hs'⟩ := mapsTo_fiberwiseDiskInv h e he i p ⟨s, rfl⟩
  rw [fiberwiseReversedHomotopy_apply]
  simp only at hs'
  rw [← hs']
  exact hK i _ p s'

/-- **The inverse of a fiberwise reattachment map** along isometries of the discs. When `h i (p, ·)`
is a linear isometry `e i p` of the disc for every `p`, this is the fiberwise reattachment map
`(P × A) ∪_{α₀} ⨆ᵢ (P × D^{k i}) → (P × A) ∪_{α₁} ⨆ᵢ (P × D^{k i})` of the inverse isometries
`(e i p)⁻¹` and the reversed homotopies `(t, (p, x)) ↦ K i (1 - t, (p, (e i p)⁻¹ x))` from `χ₀ i`
to `χ₁ i ∘ (p, (e i p)⁻¹)`. It is a homotopy inverse of `TauCeti.fiberwiseCellReattachment` over
`P`, relative to `P × A` (`TauCeti.fiberwiseCellReattachmentCompInvHomotopy`,
`TauCeti.fiberwiseCellReattachmentInvCompHomotopy`). -/
def fiberwiseCellReattachmentInv : fiberwiseCellAttachment α₀ ⟶ fiberwiseCellAttachment α₁ :=
  fiberwiseCellReattachment α₁ α₀ χ₁ χ₀ hχ₁ hχ₀ (fiberwiseDiskInv h e he)
    (mapsTo_fiberwiseDiskInv h e he) (fiberwiseReversedHomotopy χ₀ χ₁ h K e he)
    (fiberwiseReversedHomotopy_mem χ₀ χ₁ h K hK e he)

/-- The inverse of a fiberwise reattachment map is the identity on `P × A`. -/
@[simp]
theorem fiberwiseCellReattachmentInv_fiberwiseCellAttachmentIncl (x : P × A) :
    fiberwiseCellReattachmentInv α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h K hK e he
        (fiberwiseCellAttachmentIncl α₀ x) = fiberwiseCellAttachmentIncl α₁ x :=
  fiberwiseCellReattachment_fiberwiseCellAttachmentIncl _ _ _ _ _ _ _ _ _ _ x

/-- The inverse of a fiberwise reattachment map lies over `P`. -/
@[simp]
theorem fiberwiseCellAttachmentProj_fiberwiseCellReattachmentInv
    (y : fiberwiseCellAttachment α₀) :
    fiberwiseCellAttachmentProj α₁
        (fiberwiseCellReattachmentInv α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h K hK e he y) =
      fiberwiseCellAttachmentProj α₀ y :=
  fiberwiseCellAttachmentProj_fiberwiseCellReattachment _ _ _ _ _ _ _ _ _ _ y

/-- On the disc of radius `1/2` of the `i`-th cell over `p`, the inverse of a fiberwise
reattachment map is `x ↦ (e i p)⁻¹ (2x)`, read in the `i`-th cell over `p`. -/
theorem fiberwiseCellReattachmentInv_fiberwiseCellAttachmentCell_of_norm_le (i : ι) (p : P)
    {w v : TopCat.disk.{u} (k i)} (hw : ‖w.down.val‖ ≤ 1 / 2)
    (hv : v.down.val = (e i p).symm ((2 : ℝ) • w.down.val)) :
    fiberwiseCellReattachmentInv α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h K hK e he
        (fiberwiseCellAttachmentCell α₀ i (p, w)) =
      fiberwiseCellAttachmentCell α₁ i (p, v) := by
  rw [fiberwiseCellReattachmentInv, fiberwiseCellReattachment_fiberwiseCellAttachmentCell_of_norm_le
    _ _ _ _ _ _ _ _ _ _ i p hw (TopCat.coe_reattachmentRadial_of_norm_le hw)]
  refine congrArg (fun v ↦ fiberwiseCellAttachmentCell α₁ i (p, v)) (ULift.ext (Subtype.ext ?_))
  rw [coe_fiberwiseDiskInv_apply_down, TopCat.coe_reattachmentRadial_of_norm_le hw, hv]

/-- Outside the disc of radius `1/2` of the `i`-th cell over `p`, the inverse of a fiberwise
reattachment map is `x ↦ K i (2‖x‖ - 1, (p, (e i p)⁻¹ (x/‖x‖)))`, read in `P × A`. -/
theorem fiberwiseCellReattachmentInv_fiberwiseCellAttachmentCell_of_le_norm (i : ι) (p : P)
    {w : TopCat.disk.{u} (k i)} (hw : 1 / 2 ≤ ‖w.down.val‖) {t : I}
    (ht : (t : ℝ) = 2 * ‖w.down.val‖ - 1) {s : TopCat.diskBoundary.{u} (k i)}
    (hs : s.down.val = (e i p).symm (‖w.down.val‖⁻¹ • w.down.val)) :
    fiberwiseCellReattachmentInv α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h K hK e he
        (fiberwiseCellAttachmentCell α₀ i (p, w)) =
      fiberwiseCellAttachmentIncl α₁ (p, ⟨K i (t, (p, TopCat.diskBoundaryInclusion (k i) s)),
        hK i t p s⟩) := by
  rw [fiberwiseCellReattachmentInv, fiberwiseCellReattachment_fiberwiseCellAttachmentCell_of_le_norm
    _ _ _ _ _ _ _ _ _ _ i p hw (t := σ t) (by rw [coe_symm_eq, ht]; ring)
    (s := TopCat.annulusDir (by norm_num : (0 : ℝ) < 1 / 2) ⟨w, hw⟩) (TopCat.coe_annulusDir _ _)]
  refine congrArg (fun a ↦ fiberwiseCellAttachmentIncl α₁ (p, a)) (Subtype.ext ?_)
  rw [Subtype.coe_mk, fiberwiseReversedHomotopy_apply, symm_symm]
  refine congrArg (fun v ↦ K i (t, (p, v))) (ULift.ext (Subtype.ext ?_))
  rw [coe_fiberwiseDiskInv_apply_down, TopCat.coe_diskBoundaryInclusion_apply_down,
    TopCat.coe_annulusDir, TopCat.coe_diskBoundaryInclusion_apply_down, hs]

/-- **`E` followed by its inverse is homotopic to the identity over `P`, relative to `P × A`.** The
homotopy contracts, on each cell, the track of the boundary sphere along `K i` that the composite
runs out and back along, and then undoes a radial push of the disc. It fixes the points of
`P × A` (`TauCeti.fiberwiseCellReattachmentCompInvHomotopy_fiberwiseCellAttachmentIncl`), lies
over `P` at all times
(`TauCeti.fiberwiseCellAttachmentProj_fiberwiseCellReattachmentCompInvHomotopy`) and is natural in
the parameter space
(`TauCeti.fiberwiseCellReattachmentCompInvHomotopy_fiberwiseCellAttachmentMap`). -/
def fiberwiseCellReattachmentCompInvHomotopy :
    (fiberwiseCellReattachment α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h hh K hK ≫
        fiberwiseCellReattachmentInv α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h K hK e he).hom.HomotopyRel
      (ContinuousMap.id _) (range (fiberwiseCellAttachmentIncl α₁)) :=
  reattachmentCompHomotopy α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h (fiberwiseDiskInv h e he) hh
    (mapsTo_fiberwiseDiskInv h e he) K hK (fiberwiseReversedHomotopy χ₀ χ₁ h K e he)
    (fiberwiseReversedHomotopy_mem χ₀ χ₁ h K hK e he) e he
    (fun i p w ↦ coe_fiberwiseDiskInv_apply_down h e he i (p, w))
    (fiberwiseReversedHomotopy_apply χ₀ χ₁ h K e he)

/-- **The inverse followed by `E` is homotopic to the identity over `P`, relative to `P × A`.** It
is the homotopy `TauCeti.fiberwiseCellReattachmentCompInvHomotopy` for the reattachment data of the
inverse, whose own inverse data are the original ones. It fixes the points of `P × A`
(`TauCeti.fiberwiseCellReattachmentInvCompHomotopy_fiberwiseCellAttachmentIncl`), lies over `P`
at all times (`TauCeti.fiberwiseCellAttachmentProj_fiberwiseCellReattachmentInvCompHomotopy`) and
is natural in the parameter space
(`TauCeti.fiberwiseCellReattachmentInvCompHomotopy_fiberwiseCellAttachmentMap`). -/
def fiberwiseCellReattachmentInvCompHomotopy :
    (fiberwiseCellReattachmentInv α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h K hK e he ≫
        fiberwiseCellReattachment α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h hh K hK).hom.HomotopyRel
      (ContinuousMap.id _) (range (fiberwiseCellAttachmentIncl α₀)) :=
  reattachmentCompHomotopy α₁ α₀ χ₁ χ₀ hχ₁ hχ₀ (fiberwiseDiskInv h e he) h
    (mapsTo_fiberwiseDiskInv h e he) hh (fiberwiseReversedHomotopy χ₀ χ₁ h K e he)
    (fiberwiseReversedHomotopy_mem χ₀ χ₁ h K hK e he) K hK (fun i p ↦ (e i p).symm)
    (fun i p w ↦ coe_fiberwiseDiskInv_apply_down h e he i (p, w))
    (fun i p w ↦ by rw [LinearIsometryEquiv.symm_symm]; exact he i p w)
    fun i t x ↦ by rw [fiberwiseReversedHomotopy_apply, symm_symm, fiberwiseDiskInv_apply]

/-- The homotopy from `E⁻¹ ∘ E` to the identity is `TauCeti.reattachmentLoopDesc` of the tracks of
the boundary spheres along `K i`. -/
private theorem fiberwiseCellReattachmentCompInvHomotopy_apply
    (q : I × fiberwiseCellAttachment α₁) :
    fiberwiseCellReattachmentCompInvHomotopy α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h hh K hK e he q =
      reattachmentLoopDesc α₁ (reattachmentTrack χ₀ χ₁ h K hK)
        (reattachmentTrack_zero α₁ χ₀ χ₁ hχ₁ h K hK) q :=
  rfl

/-- The homotopy from `E ∘ E⁻¹` to the identity is `TauCeti.reattachmentLoopDesc` of the tracks of
the boundary spheres along the reversed homotopies. -/
private theorem fiberwiseCellReattachmentInvCompHomotopy_apply
    (q : I × fiberwiseCellAttachment α₀) :
    fiberwiseCellReattachmentInvCompHomotopy α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h hh K hK e he q =
      reattachmentLoopDesc α₀ (reattachmentTrack χ₁ χ₀ (fiberwiseDiskInv h e he)
          (fiberwiseReversedHomotopy χ₀ χ₁ h K e he)
          (fiberwiseReversedHomotopy_mem χ₀ χ₁ h K hK e he))
        (reattachmentTrack_zero α₀ χ₁ χ₀ hχ₀ (fiberwiseDiskInv h e he)
          (fiberwiseReversedHomotopy χ₀ χ₁ h K e he)
          (fiberwiseReversedHomotopy_mem χ₀ χ₁ h K hK e he)) q :=
  rfl

/-- The homotopy from `E⁻¹ ∘ E` to the identity is constant on `P × A`. -/
@[simp]
theorem fiberwiseCellReattachmentCompInvHomotopy_fiberwiseCellAttachmentIncl (t : I)
    (x : P × A) :
    fiberwiseCellReattachmentCompInvHomotopy α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h hh K hK e he
        (t, fiberwiseCellAttachmentIncl α₁ x) = fiberwiseCellAttachmentIncl α₁ x := by
  rw [fiberwiseCellReattachmentCompInvHomotopy_apply,
    reattachmentLoopDesc_fiberwiseCellAttachmentIncl]

/-- The homotopy from `E ∘ E⁻¹` to the identity is constant on `P × A`. -/
@[simp]
theorem fiberwiseCellReattachmentInvCompHomotopy_fiberwiseCellAttachmentIncl (t : I)
    (x : P × A) :
    fiberwiseCellReattachmentInvCompHomotopy α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h hh K hK e he
        (t, fiberwiseCellAttachmentIncl α₀ x) = fiberwiseCellAttachmentIncl α₀ x := by
  rw [fiberwiseCellReattachmentInvCompHomotopy_apply,
    reattachmentLoopDesc_fiberwiseCellAttachmentIncl]

/-- The homotopy from `E⁻¹ ∘ E` to the identity lies over `P` at all times. -/
@[simp]
theorem fiberwiseCellAttachmentProj_fiberwiseCellReattachmentCompInvHomotopy (t : I)
    (y : fiberwiseCellAttachment α₁) :
    fiberwiseCellAttachmentProj α₁
        (fiberwiseCellReattachmentCompInvHomotopy α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h hh K hK e he (t, y)) =
      fiberwiseCellAttachmentProj α₁ y := by
  rw [fiberwiseCellReattachmentCompInvHomotopy_apply,
    fiberwiseCellAttachmentProj_reattachmentLoopDesc]

/-- The homotopy from `E ∘ E⁻¹` to the identity lies over `P` at all times. -/
@[simp]
theorem fiberwiseCellAttachmentProj_fiberwiseCellReattachmentInvCompHomotopy (t : I)
    (y : fiberwiseCellAttachment α₀) :
    fiberwiseCellAttachmentProj α₀
        (fiberwiseCellReattachmentInvCompHomotopy α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h hh K hK e he (t, y)) =
      fiberwiseCellAttachmentProj α₀ y := by
  rw [fiberwiseCellReattachmentInvCompHomotopy_apply,
    fiberwiseCellAttachmentProj_reattachmentLoopDesc]

/-- **`E` followed by its inverse is homotopic to the identity over `P`, relative to `P × A`**, by
`TauCeti.fiberwiseCellReattachmentCompInvHomotopy`. -/
theorem exists_homotopyRel_fiberwiseCellReattachment_comp_fiberwiseCellReattachmentInv :
    ∃ G : (fiberwiseCellReattachment α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h hh K hK ≫
        fiberwiseCellReattachmentInv α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h K hK e he).hom.HomotopyRel
        (ContinuousMap.id _) (range (fiberwiseCellAttachmentIncl α₁)),
      ∀ t y, fiberwiseCellAttachmentProj α₁ (G (t, y)) = fiberwiseCellAttachmentProj α₁ y :=
  ⟨fiberwiseCellReattachmentCompInvHomotopy α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h hh K hK e he,
    fiberwiseCellAttachmentProj_fiberwiseCellReattachmentCompInvHomotopy _ _ _ _ _ _ _ _ _ _ _ _⟩

/-- **The inverse followed by `E` is homotopic to the identity over `P`, relative to `P × A`**, by
`TauCeti.fiberwiseCellReattachmentInvCompHomotopy`. -/
theorem exists_homotopyRel_fiberwiseCellReattachmentInv_comp_fiberwiseCellReattachment :
    ∃ G : (fiberwiseCellReattachmentInv α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h K hK e he ≫
        fiberwiseCellReattachment α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h hh K hK).hom.HomotopyRel
        (ContinuousMap.id _) (range (fiberwiseCellAttachmentIncl α₀)),
      ∀ t y, fiberwiseCellAttachmentProj α₀ (G (t, y)) = fiberwiseCellAttachmentProj α₀ y :=
  ⟨fiberwiseCellReattachmentInvCompHomotopy α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h hh K hK e he,
    fiberwiseCellAttachmentProj_fiberwiseCellReattachmentInvCompHomotopy _ _ _ _ _ _ _ _ _ _ _ _⟩

/-- **`Φ₁ ∘ E⁻¹` is homotopic to `Φ₀` over `P`, relative to `P × A`.** The homotopy from the
inverse of a fiberwise reattachment map followed by the comparison map `Φ₁` to the comparison map
`Φ₀`: it is `TauCeti.fiberwiseCellReattachmentHomotopy` for the reattachment data of the inverse. It
fixes the points of `P × A` and lies over `P` at all times
(`TauCeti.fst_fiberwiseCellReattachmentInvHomotopy`). -/
def fiberwiseCellReattachmentInvHomotopy :
    (fiberwiseCellReattachmentInv α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h K hK e he ≫
        fiberwiseCellComparison α₁ χ₁ hχ₁).hom.HomotopyRel
      (fiberwiseCellComparison α₀ χ₀ hχ₀).hom (range (fiberwiseCellAttachmentIncl α₀)) :=
  fiberwiseCellReattachmentHomotopy α₁ α₀ χ₁ χ₀ hχ₁ hχ₀ (fiberwiseDiskInv h e he)
    (mapsTo_fiberwiseDiskInv h e he) (fiberwiseReversedHomotopy χ₀ χ₁ h K e he)
    (fiberwiseReversedHomotopy_mem χ₀ χ₁ h K hK e he)

/-- The homotopy from `Φ₁ ∘ E⁻¹` to `Φ₀` is constant on `P × A`. -/
@[simp]
theorem fiberwiseCellReattachmentInvHomotopy_fiberwiseCellAttachmentIncl (t : I) (x : P × A) :
    fiberwiseCellReattachmentInvHomotopy α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h K hK e he
        (t, fiberwiseCellAttachmentIncl α₀ x) = (x.1, (x.2 : Y)) :=
  fiberwiseCellReattachmentHomotopy_fiberwiseCellAttachmentIncl _ _ _ _ _ _ _ _ _ _ t x

/-- On the `i`-th cell over `p`, the homotopy from `Φ₁ ∘ E⁻¹` to `Φ₀` is the reversed homotopy
`(s, x) ↦ K i (1 - s, (p, (e i p)⁻¹ x))` read along the straight-line homotopy
`TauCeti.TopCat.reattachmentPath` in the cylinder `I × D^{k i}`. -/
@[simp]
theorem fiberwiseCellReattachmentInvHomotopy_fiberwiseCellAttachmentCell (t : I) (i : ι)
    (x : P × TopCat.disk.{u} (k i)) :
    fiberwiseCellReattachmentInvHomotopy α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h K hK e he
        (t, fiberwiseCellAttachmentCell α₀ i x) =
      (x.1, K i (σ (TopCat.reattachmentPath (x.2, t)).1,
        (x.1, ULift.up ⟨(e i x.1).symm (TopCat.reattachmentPath (x.2, t)).2.down.val, by
          rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
          exact mem_closedBall_zero_iff.1 (TopCat.reattachmentPath (x.2, t)).2.down.property⟩))) :=
  fiberwiseCellReattachmentHomotopy_fiberwiseCellAttachmentCell _ _ _ _ _ _ _ _ _ _ t i x

/-- The homotopy from `Φ₁ ∘ E⁻¹` to `Φ₀` lies over `P` at all times. -/
@[simp]
theorem fst_fiberwiseCellReattachmentInvHomotopy (t : I) (y : fiberwiseCellAttachment α₀) :
    (fiberwiseCellReattachmentInvHomotopy α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h K hK e he (t, y)).1 =
      fiberwiseCellAttachmentProj α₀ y :=
  fst_fiberwiseCellReattachmentHomotopy _ _ _ _ _ _ _ _ _ _ t y

/-- **The fiberwise reattachment map as a fibre homotopy equivalence over `P`.** When the self-maps
`h i (p, ·)` of the discs are the linear isometries `e i p`, the fiberwise reattachment map along
`K` is a fibre homotopy equivalence over `P`, with inverse
`TauCeti.fiberwiseCellReattachmentInv`. -/
def fiberwiseCellReattachmentFiberHomotopyEquiv :
    FiberHomotopyEquiv (fiberwiseCellAttachmentProj α₁).hom
      (fiberwiseCellAttachmentProj α₀).hom where
  toFun := (fiberwiseCellReattachment α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h hh K hK).hom
  invFun := (fiberwiseCellReattachmentInv α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h K hK e he).hom
  comp_toFun := ContinuousMap.ext fun _ ↦ fiberwiseCellAttachmentProj_fiberwiseCellReattachment ..
  comp_invFun :=
    ContinuousMap.ext fun _ ↦ fiberwiseCellAttachmentProj_fiberwiseCellReattachmentInv ..
  left_inv := by
    obtain ⟨G, hG⟩ :=
      exists_homotopyRel_fiberwiseCellReattachment_comp_fiberwiseCellReattachmentInv
        α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h hh K hK e he
    exact ⟨{ toHomotopy := G.toHomotopy, prop' := fun t ↦ ContinuousMap.ext (hG t) }⟩
  right_inv := by
    obtain ⟨G, hG⟩ :=
      exists_homotopyRel_fiberwiseCellReattachmentInv_comp_fiberwiseCellReattachment
        α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h hh K hK e he
    exact ⟨{ toHomotopy := G.toHomotopy, prop' := fun t ↦ ContinuousMap.ext (hG t) }⟩

@[simp]
theorem fiberwiseCellReattachmentFiberHomotopyEquiv_toFun :
    (fiberwiseCellReattachmentFiberHomotopyEquiv α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h hh K hK e he).toFun =
      (fiberwiseCellReattachment α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h hh K hK).hom :=
  (rfl)

@[simp]
theorem fiberwiseCellReattachmentFiberHomotopyEquiv_invFun :
    (fiberwiseCellReattachmentFiberHomotopyEquiv α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h hh K hK e he).invFun =
      (fiberwiseCellReattachmentInv α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h K hK e he).hom :=
  (rfl)

include he in
/-- **A left homotopy inverse of `Φ₁` gives one of `Φ₀`.** If `g₁ : P × Y → X₁` lies over `P` and
`g₁ ∘ Φ₁` is homotopic to the identity relative to `P × A` by a homotopy over `P`, then so is
`E ∘ g₁ ∘ Φ₀`, for the fiberwise reattachment map `E` along isometries: `Φ₀` is homotopic to
`Φ₁ ∘ E⁻¹` (`TauCeti.fiberwiseCellReattachmentInvHomotopy`), so `E ∘ g₁ ∘ Φ₀` is homotopic to
`E ∘ E⁻¹`, and then to the identity. -/
theorem exists_homotopyRel_fiberwiseCellReattachment_comp_comp_fiberwiseCellComparison
    (g₁ : C(P × Y, fiberwiseCellAttachment α₁))
    (hg₁P : ∀ y, fiberwiseCellAttachmentProj α₁ (g₁ y) = y.1)
    (G₁ : (g₁.comp (fiberwiseCellComparison α₁ χ₁ hχ₁).hom).HomotopyRel (ContinuousMap.id _)
      (range (fiberwiseCellAttachmentIncl α₁)))
    (hG₁ : ∀ t y, fiberwiseCellAttachmentProj α₁ (G₁ (t, y)) = fiberwiseCellAttachmentProj α₁ y) :
    ∃ G : (((fiberwiseCellReattachment α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h hh K hK).hom.comp g₁).comp
        (fiberwiseCellComparison α₀ χ₀ hχ₀).hom).HomotopyRel (ContinuousMap.id _)
        (range (fiberwiseCellAttachmentIncl α₀)),
      ∀ t y, fiberwiseCellAttachmentProj α₀ (G (t, y)) = fiberwiseCellAttachmentProj α₀ y := by
  -- `E ∘ g₁ ∘ Φ₀ ≃ E ∘ g₁ ∘ Φ₁ ∘ E⁻¹ ≃ E ∘ E⁻¹ ≃ id`.
  obtain ⟨G₃, hG₃⟩ := exists_homotopyRel_fiberwiseCellReattachmentInv_comp_fiberwiseCellReattachment
    α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h hh K hK e he
  have hmono : range (fiberwiseCellAttachmentIncl α₀) ⊆
      (fiberwiseCellReattachmentInv α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h K hK e he).hom ⁻¹'
        range (fiberwiseCellAttachmentIncl α₁) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨x, (fiberwiseCellReattachmentInv_fiberwiseCellAttachmentIncl ..).symm⟩
  let F₁ := ((fiberwiseCellReattachmentInvHomotopy α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h K hK e
    he).symm.compContinuousMap
      ((fiberwiseCellReattachment α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h hh K hK).hom.comp g₁)).cast
    (g₁ := (fiberwiseCellReattachment α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h hh K hK).hom.comp
      ((g₁.comp (fiberwiseCellComparison α₁ χ₁ hχ₁).hom).comp
        (fiberwiseCellReattachmentInv α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h K hK e he).hom))
    rfl (ContinuousMap.ext fun _ ↦ rfl)
  let F₂ := (((G₁.precomp (fiberwiseCellReattachmentInv α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h K hK e he).hom).mono
    hmono).compContinuousMap (fiberwiseCellReattachment α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h hh K hK).hom).cast
    (g₁ := (fiberwiseCellReattachmentInv α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h K hK e he ≫
      fiberwiseCellReattachment α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h hh K hK).hom)
    rfl (ContinuousMap.ext fun _ ↦ rfl)
  have hF₂ (t y) :
      fiberwiseCellAttachmentProj α₀ (F₂ (t, y)) = fiberwiseCellAttachmentProj α₀ y := by
    rw [ContinuousMap.HomotopyRel.cast_apply, ContinuousMap.HomotopyRel.compContinuousMap_apply,
      fiberwiseCellAttachmentProj_fiberwiseCellReattachment, ContinuousMap.HomotopyRel.mono_apply,
      ContinuousMap.HomotopyRel.precomp_apply, hG₁,
      fiberwiseCellAttachmentProj_fiberwiseCellReattachmentInv]
  have hF₁ (t y) :
      fiberwiseCellAttachmentProj α₀ (F₁ (t, y)) = fiberwiseCellAttachmentProj α₀ y := by
    rw [ContinuousMap.HomotopyRel.cast_apply, ContinuousMap.HomotopyRel.compContinuousMap_apply,
      ContinuousMap.comp_apply, fiberwiseCellAttachmentProj_fiberwiseCellReattachment, hg₁P,
      ContinuousMap.HomotopyRel.symm_apply, fst_fiberwiseCellReattachmentInvHomotopy]
  exact ⟨F₁.trans (F₂.trans G₃), ContinuousMap.Homotopy.trans_apply_mem
    (S := fun y ↦ fiberwiseCellAttachmentProj α₀ ⁻¹' {fiberwiseCellAttachmentProj α₀ y}) hF₁
    (ContinuousMap.Homotopy.trans_apply_mem hF₂ hG₃)⟩

section BaseChange

variable {P' : Type u} [TopologicalSpace P'] (g : C(P', P))
  (α₀' α₁' : ∀ i, C(P' × TopCat.diskBoundary.{u} (k i), A))
  (χ₀' χ₁' : ∀ i, C(P' × TopCat.disk.{u} (k i), Y))
  (hχ₀' : ∀ i p s, χ₀' i (p, TopCat.diskBoundaryInclusion (k i) s) = α₀' i (p, s))
  (hχ₁' : ∀ i p s, χ₁' i (p, TopCat.diskBoundaryInclusion (k i) s) = α₁' i (p, s))
  (h' : ∀ i, C(P' × TopCat.disk.{u} (k i), TopCat.disk.{u} (k i)))
  (hh' : ∀ i p, MapsTo (fun w ↦ h' i (p, w)) (range (TopCat.diskBoundaryInclusion (k i)))
    (range (TopCat.diskBoundaryInclusion (k i))))
  (K' : ∀ i, (χ₁' i).Homotopy ((χ₀' i).comp (ContinuousMap.fst.prodMk (h' i))))
  (hK' : ∀ i t p s, K' i (t, (p, TopCat.diskBoundaryInclusion (k i) s)) ∈ A)
  (e' : ∀ i, P' → EuclideanSpace ℝ (Fin (k i)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k i)))
  (he' : ∀ i p w, ((h' i (p, w)).down : EuclideanSpace ℝ (Fin (k i))) = e' i p w.down)
  (hα₀ : ∀ i p s, α₀' i (p, s) = α₀ i (g p, s)) (hα₁ : ∀ i p s, α₁' i (p, s) = α₁ i (g p, s))

private theorem fiberwiseDiskInv_comp_prodMap (he'e : ∀ i p, e' i p = e i (g p)) (i : ι) (p : P')
    (x : TopCat.disk.{u} (k i)) :
    fiberwiseDiskInv h' e' he' i (p, x) = fiberwiseDiskInv h e he i (g p, x) :=
  ULift.ext (Subtype.ext (by
    rw [coe_fiberwiseDiskInv_apply_down, coe_fiberwiseDiskInv_apply_down, he'e]))

/-- **The inverse of a fiberwise reattachment map is natural in the parameter space.** For data
restricted along a continuous map `g : P' → P`, with isometries `e' i p = e i (g p)` and homotopies
`K' i (t, (p, x)) = K i (t, (g p, x))`, the inverse over `P'` followed by the map of fiberwise
adjunction spaces over `g` is the map over `g` followed by the inverse over `P`. -/
theorem fiberwiseCellReattachmentInv_comp_fiberwiseCellAttachmentMap
    (he'e : ∀ i p, e' i p = e i (g p))
    (hK'K : ∀ i t p x, K' i (t, (p, x)) = K i (t, (g p, x))) :
    fiberwiseCellReattachmentInv α₀' α₁' χ₀' χ₁' hχ₀' hχ₁' h' K' hK' e' he' ≫
        fiberwiseCellAttachmentMap g α₁ α₁' hα₁ =
      fiberwiseCellAttachmentMap g α₀ α₀' hα₀ ≫
        fiberwiseCellReattachmentInv α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h K hK e he := by
  have hd := fiberwiseDiskInv_comp_prodMap h e he g h' e' he' he'e
  exact fiberwiseCellReattachment_comp_fiberwiseCellAttachmentMap g α₁ α₀ χ₁ χ₀ hχ₁ hχ₀ _
    (mapsTo_fiberwiseDiskInv h e he) _ (fiberwiseReversedHomotopy_mem χ₀ χ₁ h K hK e he)
    α₁' α₀' χ₁' χ₀' hχ₁' hχ₀' _ (mapsTo_fiberwiseDiskInv h' e' he') _
    (fiberwiseReversedHomotopy_mem χ₀' χ₁' h' K' hK' e' he') hα₁ hα₀ hd fun i t p x ↦ by
      rw [fiberwiseReversedHomotopy_apply, fiberwiseReversedHomotopy_apply, hK'K, hd]

/-- **The homotopy `Φ₁ ∘ E⁻¹ ≃ Φ₀` is natural in the parameter space.** For data restricted along a
continuous map `g : P' → P`, with isometries `e' i p = e i (g p)` and homotopies
`K' i (t, (p, x)) = K i (t, (g p, x))`, the homotopy over `P` read on the image of the map of
fiberwise adjunction spaces over `g` is the homotopy over `P'` followed by `g × id`. -/
theorem fiberwiseCellReattachmentInvHomotopy_fiberwiseCellAttachmentMap
    (he'e : ∀ i p, e' i p = e i (g p))
    (hK'K : ∀ i t p x, K' i (t, (p, x)) = K i (t, (g p, x))) (t : I)
    (y : fiberwiseCellAttachment α₀') :
    fiberwiseCellReattachmentInvHomotopy α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h K hK e he
        (t, fiberwiseCellAttachmentMap g α₀ α₀' hα₀ y) =
      (g (fiberwiseCellReattachmentInvHomotopy α₀' α₁' χ₀' χ₁' hχ₀' hχ₁' h' K' hK' e' he'
          (t, y)).1,
        (fiberwiseCellReattachmentInvHomotopy α₀' α₁' χ₀' χ₁' hχ₀' hχ₁' h' K' hK' e' he'
          (t, y)).2) := by
  have hd := fiberwiseDiskInv_comp_prodMap h e he g h' e' he' he'e
  exact fiberwiseCellReattachmentHomotopy_fiberwiseCellAttachmentMap g α₁ α₀ χ₁ χ₀ hχ₁ hχ₀ _
    (mapsTo_fiberwiseDiskInv h e he) _ (fiberwiseReversedHomotopy_mem χ₀ χ₁ h K hK e he)
    α₁' α₀' χ₁' χ₀' hχ₁' hχ₀' _ (mapsTo_fiberwiseDiskInv h' e' he') _
    (fiberwiseReversedHomotopy_mem χ₀' χ₁' h' K' hK' e' he') hα₀ (fun i t p x ↦ by
      rw [fiberwiseReversedHomotopy_apply, fiberwiseReversedHomotopy_apply, hK'K, hd]) t y

/-- **The homotopy `E⁻¹ ∘ E ≃ id` is natural in the parameter space.** For data restricted along a
continuous map `g : P' → P`, with homotopies `K' i (t, (p, x)) = K i (t, (g p, x))`, the homotopy
over `P` read on the image of the map of fiberwise adjunction spaces over `g` is the homotopy over
`P'` followed by that map. -/
theorem fiberwiseCellReattachmentCompInvHomotopy_fiberwiseCellAttachmentMap
    (hK'K : ∀ i t p x, K' i (t, (p, x)) = K i (t, (g p, x))) (t : I)
    (y : fiberwiseCellAttachment α₁') :
    fiberwiseCellReattachmentCompInvHomotopy α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h hh K hK e he
        (t, fiberwiseCellAttachmentMap g α₁ α₁' hα₁ y) =
      fiberwiseCellAttachmentMap g α₁ α₁' hα₁
        (fiberwiseCellReattachmentCompInvHomotopy α₀' α₁' χ₀' χ₁' hχ₀' hχ₁' h' hh' K' hK' e' he'
          (t, y)) := by
  rw [fiberwiseCellReattachmentCompInvHomotopy_apply,
    fiberwiseCellReattachmentCompInvHomotopy_apply]
  refine reattachmentLoopDesc_fiberwiseCellAttachmentMap α₁ _ _ g α₁' hα₁ _ _ (fun i t p s ↦ ?_) t y
  rw [reattachmentTrack_apply, reattachmentTrack_apply, Subtype.mk.injEq, hK'K]

/-- **The homotopy `E ∘ E⁻¹ ≃ id` is natural in the parameter space.** For data restricted along a
continuous map `g : P' → P`, with isometries `e' i p = e i (g p)` and homotopies
`K' i (t, (p, x)) = K i (t, (g p, x))`, the homotopy over `P` read on the image of the map of
fiberwise adjunction spaces over `g` is the homotopy over `P'` followed by that map. -/
theorem fiberwiseCellReattachmentInvCompHomotopy_fiberwiseCellAttachmentMap
    (he'e : ∀ i p, e' i p = e i (g p))
    (hK'K : ∀ i t p x, K' i (t, (p, x)) = K i (t, (g p, x))) (t : I)
    (y : fiberwiseCellAttachment α₀') :
    fiberwiseCellReattachmentInvCompHomotopy α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ h hh K hK e he
        (t, fiberwiseCellAttachmentMap g α₀ α₀' hα₀ y) =
      fiberwiseCellAttachmentMap g α₀ α₀' hα₀
        (fiberwiseCellReattachmentInvCompHomotopy α₀' α₁' χ₀' χ₁' hχ₀' hχ₁' h' hh' K' hK' e' he'
          (t, y)) := by
  rw [fiberwiseCellReattachmentInvCompHomotopy_apply,
    fiberwiseCellReattachmentInvCompHomotopy_apply]
  refine reattachmentLoopDesc_fiberwiseCellAttachmentMap α₀ _ _ g α₀' hα₀ _ _ (fun i t p s ↦ ?_) t y
  rw [reattachmentTrack_apply, reattachmentTrack_apply, Subtype.mk.injEq,
    fiberwiseReversedHomotopy_apply, fiberwiseReversedHomotopy_apply, hK'K,
    fiberwiseDiskInv_comp_prodMap h e he g h' e' he' he'e]

end BaseChange

end Inv

section IsometryFamily

variable (α₀ α₁ : ∀ i, C(P × TopCat.diskBoundary.{u} (k i), A))
  (χ₀ χ₁ : ∀ i, C(P × TopCat.disk.{u} (k i), Y))
  (hχ₀ : ∀ i p s, χ₀ i (p, TopCat.diskBoundaryInclusion (k i) s) = α₀ i (p, s))
  (hχ₁ : ∀ i p s, χ₁ i (p, TopCat.diskBoundaryInclusion (k i) s) = α₁ i (p, s))
  (g : ∀ i, P → EuclideanSpace ℝ (Fin (k i)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k i)))
  (hg : ∀ i, Continuous fun p ↦
    (g i p : EuclideanSpace ℝ (Fin (k i)) →L[ℝ] EuclideanSpace ℝ (Fin (k i))))
  (K : ∀ i, (χ₁ i).Homotopy
    ((χ₀ i).comp (ContinuousMap.fst.prodMk (diskMapFamily (g i) (hg i)))))
  (hK : ∀ i t p s, K i (t, (p, TopCat.diskBoundaryInclusion (k i) s)) ∈ A)

include hK in
/-- **Cell attachments with characteristic maps homotopic up to isometries are fibre homotopy
equivalent.** Let `g i p` be linear isometries of `ℝ^{k i}`, continuous in `p` in the operator
norm, and let `K i : χ₁ i ≃ χ₀ i ∘ (p, g i p)` be homotopies of families of characteristic maps
keeping the boundary spheres in `A`. Then there is a fibre homotopy equivalence over `P` from the
attachment along `α₁` to the attachment along `α₀` which is the identity on `P × A` in both
directions, whose composite with the comparison map `Φ₀` is homotopic to `Φ₁`, and whose two
composites are homotopic to the identities, all by homotopies relative to `P × A` which stay over
`P`. It is the fiberwise reattachment map along `K`, with inverse
`TauCeti.fiberwiseCellReattachmentInv`. -/
theorem exists_fiberHomotopyEquiv_fiberwiseCellAttachment_of_homotopy :
    ∃ Ψ : FiberHomotopyEquiv (fiberwiseCellAttachmentProj α₁).hom
        (fiberwiseCellAttachmentProj α₀).hom,
      (∀ x, Ψ.toFun (fiberwiseCellAttachmentIncl α₁ x) = fiberwiseCellAttachmentIncl α₀ x) ∧
      (∀ x, Ψ.invFun (fiberwiseCellAttachmentIncl α₀ x) = fiberwiseCellAttachmentIncl α₁ x) ∧
      (∃ G : ((fiberwiseCellComparison α₀ χ₀ hχ₀).hom.comp Ψ.toFun).HomotopyRel
          (fiberwiseCellComparison α₁ χ₁ hχ₁).hom (range (fiberwiseCellAttachmentIncl α₁)),
        ∀ t y, (G (t, y)).1 = fiberwiseCellAttachmentProj α₁ y) ∧
      (∃ G : (Ψ.invFun.comp Ψ.toFun).HomotopyRel (ContinuousMap.id _)
          (range (fiberwiseCellAttachmentIncl α₁)),
        ∀ t y, fiberwiseCellAttachmentProj α₁ (G (t, y)) = fiberwiseCellAttachmentProj α₁ y) ∧
      ∃ G : (Ψ.toFun.comp Ψ.invFun).HomotopyRel (ContinuousMap.id _)
          (range (fiberwiseCellAttachmentIncl α₀)),
        ∀ t y, fiberwiseCellAttachmentProj α₀ (G (t, y)) = fiberwiseCellAttachmentProj α₀ y := by
  have hh (i : ι) := mapsTo_diskMapFamily_range_diskBoundaryInclusion (g i) (hg i)
  have he (i : ι) (p : P) (w : TopCat.disk.{u} (k i)) :
      ((diskMapFamily (g i) (hg i) (p, w)).down : EuclideanSpace ℝ (Fin (k i))) = g i p w.down := by
    rw [diskMapFamily_apply, LinearIsometryEquiv.coe_diskMap_apply_down]
  -- The forward and backward maps of the equivalence are, by definition, the reattachment map
  -- along `K` and its inverse.
  exact ⟨fiberwiseCellReattachmentFiberHomotopyEquiv α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ _ hh K hK g he,
    fun _ ↦ fiberwiseCellReattachment_fiberwiseCellAttachmentIncl ..,
    fun _ ↦ fiberwiseCellReattachmentInv_fiberwiseCellAttachmentIncl ..,
    ⟨fiberwiseCellReattachmentHomotopy .., fun _ _ ↦ fst_fiberwiseCellReattachmentHomotopy ..⟩,
    exists_homotopyRel_fiberwiseCellReattachment_comp_fiberwiseCellReattachmentInv ..,
    exists_homotopyRel_fiberwiseCellReattachmentInv_comp_fiberwiseCellReattachment ..⟩

include hK in
/-- **Fibre homotopy inverses of comparison maps transfer along isometric reattachment.** Let
`K i : χ₁ i ≃ χ₀ i ∘ (p, g i p)` be homotopies keeping the boundary spheres in `A`, for linear
isometries `g i p` continuous in `p`. If the comparison map `Φ₁` has a homotopy inverse `g₁` over
`P`, with `g₁ ∘ Φ₁` homotopic to the identity relative to `P × A` and `Φ₁ ∘ g₁` homotopic to the
identity relative to a set `T` which `g₁` sends into `P × A`, all through maps over `P`, then the
comparison map `Φ₀` is a fibre homotopy equivalence over `P` with the same properties. Its
homotopy inverse is `E ∘ g₁`, for the fiberwise reattachment map `E` along `K`. -/
theorem exists_fiberHomotopyEquiv_fiberwiseCellComparison_of_homotopy
    (g₁ : C(P × Y, fiberwiseCellAttachment α₁))
    (hg₁P : ∀ y, fiberwiseCellAttachmentProj α₁ (g₁ y) = y.1)
    (G₁ : (g₁.comp (fiberwiseCellComparison α₁ χ₁ hχ₁).hom).HomotopyRel (ContinuousMap.id _)
      (range (fiberwiseCellAttachmentIncl α₁)))
    (hG₁ : ∀ t y, fiberwiseCellAttachmentProj α₁ (G₁ (t, y)) = fiberwiseCellAttachmentProj α₁ y)
    {T : Set (P × Y)} (hT : MapsTo g₁ T (range (fiberwiseCellAttachmentIncl α₁)))
    (G₂ : ((fiberwiseCellComparison α₁ χ₁ hχ₁).hom.comp g₁).HomotopyRel (ContinuousMap.id _) T)
    (hG₂ : ∀ t y, (G₂ (t, y)).1 = y.1) :
    ∃ Θ : FiberHomotopyEquiv (fiberwiseCellAttachmentProj α₀).hom
        (ContinuousMap.fst : C(P × Y, P)),
      Θ.toFun = (fiberwiseCellComparison α₀ χ₀ hχ₀).hom ∧
      (∃ G : (Θ.invFun.comp Θ.toFun).HomotopyRel (ContinuousMap.id _)
          (range (fiberwiseCellAttachmentIncl α₀)),
        ∀ t y, fiberwiseCellAttachmentProj α₀ (G (t, y)) = fiberwiseCellAttachmentProj α₀ y) ∧
      ∃ G : (Θ.toFun.comp Θ.invFun).HomotopyRel (ContinuousMap.id _) T,
        ∀ t y, (G (t, y)).1 = y.1 := by
  have hh (i : ι) := mapsTo_diskMapFamily_range_diskBoundaryInclusion (g i) (hg i)
  have he (i : ι) (p : P) (w : TopCat.disk.{u} (k i)) :
      ((diskMapFamily (g i) (hg i) (p, w)).down : EuclideanSpace ℝ (Fin (k i))) = g i p w.down := by
    rw [diskMapFamily_apply, LinearIsometryEquiv.coe_diskMap_apply_down]
  obtain ⟨A, hA⟩ := exists_homotopyRel_fiberwiseCellReattachment_comp_comp_fiberwiseCellComparison
    α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ _ hh K hK g he g₁ hg₁P G₁ hG₁
  obtain ⟨B, hB⟩ := exists_homotopyRel_fiberwiseCellComparison_comp_fiberwiseCellReattachment_comp
    α₀ α₁ χ₀ χ₁ hχ₀ hχ₁ _ hh K hK g₁ hg₁P hT G₂ hG₂
  refine ⟨
    { toFun := _
      invFun := _
      comp_toFun := ?_
      comp_invFun := ?_
      left_inv := ⟨{ toHomotopy := A.toHomotopy, prop' := fun t ↦ ContinuousMap.ext (hA t) }⟩
      right_inv := ⟨{ toHomotopy := B.toHomotopy, prop' := fun t ↦ ContinuousMap.ext (hB t) }⟩ },
    rfl, ⟨A, hA⟩, ⟨B, hB⟩⟩
  · exact ContinuousMap.ext fun y ↦ fst_fiberwiseCellComparison ..
  · exact ContinuousMap.ext fun y ↦
      (fiberwiseCellAttachmentProj_fiberwiseCellReattachment ..).trans (hg₁P y)

end IsometryFamily

end TauCeti
