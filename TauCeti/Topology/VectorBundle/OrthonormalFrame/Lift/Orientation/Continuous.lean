/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Orientation.Cover
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Lift.Orientation
import TauCeti.Topology.VectorBundle.Orientation.OrthonormalFrame

/-!
# The bundle orientation induced by a lift of the orthonormal frame bundle

Let `s` be a lift of the orthonormal frame bundle of a real vector bundle `E → X` along
`ρ : G →* GL(ℝⁿ)`, where `G` acts by transformations of positive determinant, such as a `Spinᶜ`
structure. The fibre orientations `TauCeti.OrthonormalFrameLift.fiberOrientation` induced by `s` and
a model orientation vary continuously, so they form an orientation of the bundle,
`TauCeti.OrthonormalFrameLift.orientation`. Hence whether two lifts induce the same orientation of a
fibre does not change along a preconnected subset of the base
(`TauCeti.OrthonormalFrameLift.fiberOrientation_eq_of_isPreconnected`).

For Spin structures the bundle orientation is also available as `TauCeti.SpinStructure.orientation`.

## Main definitions

* `TauCeti.OrthonormalFrameLift.orientation`: the bundle orientation induced by a lift.

## Main results

* `TauCeti.OrthonormalFrameLift.fiberOrientation_eq_of_isPreconnected`: two lifts which induce the
  same orientation of one fibre over a preconnected set do so over the whole set.

## References

* H. B. Lawson, M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989, Chapter II,
  §1.
-/

public section

noncomputable section

open Bundle Module

universe w

namespace TauCeti.OrthonormalFrameLift

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type w} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ}
  {G : Type*} [Group G] [TopologicalSpace G] {ρ : G →* (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)}

/-- The **orientation of a vector bundle induced by a lift** `s` of its orthonormal frame bundle and
a model orientation `o`, when the structure group acts by transformations of positive determinant.
Over `x` it is `s.fiberOrientation o x`. -/
def orientation (s : OrthonormalFrameLift F E n G ρ) (hρ : ∀ g, 0 < (LinearEquiv.det (ρ g) : ℝ))
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n)) : VectorBundleOrientation F E (Fin n) :=
  VectorBundleOrientation.ofContinuous (s.fiberOrientation o) <| by
    rw [(FiberBundle.isQuotientMap_proj (F := G) (E := s.P)).continuous_iff]
    refine ((OrthonormalFrameBundle.continuous_toOrientationCover (by simp) o).comp
      s.continuous_toFrame).congr fun p ↦ ?_
    obtain ⟨x, p⟩ := p
    simp only [Function.comp_apply]
    rw [s.toFrame_mk, OrthonormalFrameBundle.toOrientationCover_eq_mk,
      s.fiberOrientation_eq_map_frameAt hρ o p]

@[simp]
theorem orientation_apply (s : OrthonormalFrameLift F E n G ρ)
    (hρ : ∀ g, 0 < (LinearEquiv.det (ρ g) : ℝ))
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n)) (x : X) :
    s.orientation hρ o x = s.fiberOrientation o x := by
  rw [orientation, VectorBundleOrientation.coe_ofContinuous]

/-- **Agreement of the induced orientations propagates along preconnected sets.** If two lifts, with
structure groups acting by transformations of positive determinant, induce the same orientation of
the fibre over a point of a preconnected set `A`, then they do so over all of `A`. -/
theorem fiberOrientation_eq_of_isPreconnected {G' : Type*} [Group G'] [TopologicalSpace G']
    {ρ' : G' →* (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)} {s : OrthonormalFrameLift F E n G ρ}
    {t : OrthonormalFrameLift F E n G' ρ'} (hρ : ∀ g, 0 < (LinearEquiv.det (ρ g) : ℝ))
    (hρ' : ∀ g, 0 < (LinearEquiv.det (ρ' g) : ℝ))
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n)) {A : Set X} (hA : IsPreconnected A)
    {x y : X} (hx : x ∈ A) (hy : y ∈ A) (h : s.fiberOrientation o x = t.fiberOrientation o x) :
    s.fiberOrientation o y = t.fiberOrientation o y := by
  have : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.1 hA
  have hn : Fintype.card (Fin n) = finrank ℝ F := by
    obtain ⟨p⟩ := s.nonempty_P x
    rw [← ((trivializationAt F E x).continuousLinearEquivAt ℝ x
        (FiberBundle.mem_baseSet_trivializationAt' x)).toLinearEquiv.finrank_eq,
      ← (s.frameAt p).toLinearEquiv.finrank_eq]
    simp
  let ι : C(A, X) := ⟨(↑), continuous_subtypeVal⟩
  have hs (z : A) : (s.orientation hρ o).pullback ι z = s.fiberOrientation o z :=
    (VectorBundleOrientation.pullback_apply ..).trans (s.orientation_apply hρ o z)
  have ht (z : A) : (t.orientation hρ' o).pullback ι z = t.fiberOrientation o z :=
    (VectorBundleOrientation.pullback_apply ..).trans (t.orientation_apply hρ' o z)
  rcases VectorBundleOrientation.eq_or_eq_neg hn ((s.orientation hρ o).pullback ι)
    ((t.orientation hρ' o).pullback ι) with h' | h'
  · exact (hs ⟨y, hy⟩).symm.trans ((DFunLike.congr_fun h' _).trans (ht ⟨y, hy⟩))
  · have hneg : s.fiberOrientation o x = -t.fiberOrientation o x :=
      (hs ⟨x, hx⟩).symm.trans <| (DFunLike.congr_fun h' _).trans <|
        (VectorBundleOrientation.neg_apply ..).trans (congrArg Neg.neg (ht ⟨x, hx⟩))
    exact absurd (h.symm.trans hneg) (Module.Ray.ne_neg_self _)

end TauCeti.OrthonormalFrameLift
