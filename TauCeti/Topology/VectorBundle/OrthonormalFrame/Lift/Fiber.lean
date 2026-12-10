/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Lift.Basic
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Principal

/-!
# The frame map of a lift into the orthonormal frame principal bundle

A lift `s` of the orthonormal frame bundle of `E` along `ρ : K →* GL(ℝⁿ)`
(`TauCeti.OrthonormalFrameLift`) attaches to each point `p` of its principal bundle over `b` an
orthonormal frame `s.frameAt p : ℝⁿ ≃ E b`. This file reads that frame as a point of the fibre over
`b` of the orthonormal frame principal bundle `TauCeti.OrthonormalFrameBundle.Fiber ℝ F E ℝⁿ`,
whose structure group is the orthogonal group `unitary (ℝⁿ →L[ℝ] ℝⁿ)`
(`TauCeti.OrthonormalFrameLift.frameFiber`). The result is a family of maps between the fibres of
two principal bundles over the same base, the form in which maps of principal bundles enter the
smooth theory (connection forms are pulled back along them).

When `ρ` acts through orthogonal transformations `u`, the frame map is equivariant along `u`
(`TauCeti.OrthonormalFrameLift.frameFiber_op_smul`).

## Main definitions

* `TauCeti.OrthonormalFrameLift.frameFiber`: the frame of a point of the principal bundle of a
  lift, as a point of the orthonormal frame principal bundle.

## Main results

* `TauCeti.OrthonormalFrameLift.frameFiber_op_smul`: equivariance of the frame map.
-/

public section

noncomputable section

open Bundle MulOpposite

namespace TauCeti.OrthonormalFrameLift

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type*}
  [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] {n : ℕ}
  {K : Type*} [Group K] [TopologicalSpace K] {ρ : K →* (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)}

/-- The frame map of a lift `s` of the orthonormal frame bundle, as a fibrewise map from the
principal bundle of `s` to the orthonormal frame principal bundle: a point `p` over `x` goes to its
frame `s.frameAt p`, a point of the fibre over `x`. -/
def frameFiber (s : OrthonormalFrameLift F E n K ρ) (x : X) (p : s.P x) :
    OrthonormalFrameBundle.Fiber ℝ F E (EuclideanSpace ℝ (Fin n)) x :=
  .ofFrame (s.frameAt p)

@[simp]
theorem frame_frameFiber (s : OrthonormalFrameLift F E n K ρ) {x : X} (p : s.P x) :
    (s.frameFiber x p).frame = s.frameAt p :=
  (rfl)

/-- **Equivariance of the frame map.** If `u g` is an orthogonal transformation of `ℝⁿ` acting as
`ρ g` for each `g`, then the frame of `p • g` is the frame of `p` acted on by `u g`. -/
theorem frameFiber_op_smul (s : OrthonormalFrameLift F E n K ρ)
    {u : K → unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    (hu : ∀ g v, (u g : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
      (WithLp.toLp 2 v) = WithLp.toLp 2 (ρ g v)) (x : X) (p : s.P x) (g : K) :
    s.frameFiber x (op g • p) = op (u g) • s.frameFiber x p := by
  refine OrthonormalFrameBundle.Fiber.ext (LinearIsometryEquiv.ext fun w ↦ ?_)
  rw [OrthonormalFrameBundle.Fiber.frame_smul_apply, unop_op, frame_frameFiber, frame_frameFiber,
    ← WithLp.toLp_ofLp (p := 2) w, hu, s.frameAt_smul]

end TauCeti.OrthonormalFrameLift
