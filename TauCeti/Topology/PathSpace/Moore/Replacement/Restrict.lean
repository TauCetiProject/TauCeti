/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.PathSpace.Moore.Comparison.Basic
public import TauCeti.Topology.PathSpace.Moore.Replacement.Basic

/-!
# The Moore-path replacement of a restriction to a union of fibres

Let `p : E → B` be a continuous map and `b` a point of `B`. A point `(e, γ)` of the fibre `F'` over
`b` of the Moore-path replacement of `p` has `γ` joining `p e` to `b`
(`TauCeti.MooreReplacement.Fiber.joined_point`). So if a subset `S ⊆ E` contains every point whose
image is joined to `b`, for instance all the points over the path component of `b`, the fibre over
`b` of the replacement of the restriction `p|_S` is that of `p`: the map of fibres induced by the
inclusion `S → E` is a homeomorphism
(`TauCeti.MooreReplacement.Fiber.subtypeValHomeomorph`). The DG local system of `p` at `b` only
sees the points of `E` over the path component of `b`.

## Main definitions

* `TauCeti.MooreReplacement.Fiber.subtypeValHomeomorph`: the homeomorphism of fibres over `b`
  induced by the inclusion `S → E`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.1.
-/

public section

noncomputable section

namespace TauCeti.MooreReplacement.Fiber

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {b : B} {p : C(E, B)}
  {S : Set E}

/-- A point `(e, γ)` of the fibre over `b` of the Moore-path replacement of `p` has `γ` joining
`p e` to `b`. -/
theorem joined_point (x : Fiber p b) : Joined (p x.val.point) b := by
  have h : Joined x.val.path.source x.val.path.target := ⟨x.val.path.toPath⟩
  rwa [source_path, target_path_val] at h

variable (S) in
/-- **The fibre of the replacement of a restriction.** If `S` contains every point of `E` whose
image is joined to `b`, the map of fibres over `b` of the Moore-path replacements induced by the
inclusion `S → E` is a homeomorphism: a point `(e, γ)` of the fibre of `p` has `e ∈ S`, since `γ`
joins `p e` to `b`. -/
def subtypeValHomeomorph (hS : ∀ e, Joined (p e) b → e ∈ S) :
    Fiber (p.comp (ContinuousMap.subtypeVal S)) b ≃ₜ Fiber p b where
  toFun := map (ContinuousMap.subtypeVal S) rfl
  invFun x := mk'
    (MooreReplacement.mk ⟨x.val.point, hS _ (joined_point x)⟩ x.val.path
      (x.val.source_path.trans
        (ContinuousMap.comp_apply p (ContinuousMap.subtypeVal S) ⟨x.val.point, _⟩).symm))
    ((congrArg MoorePath.target (path_mk _ _ _)).trans (target_path_val x))
  left_inv x := ext (MooreReplacement.ext (Subtype.ext (by simp)) (by simp))
  right_inv x := ext (MooreReplacement.ext (by simp) (by simp))
  continuous_toFun := (map _ _).continuous
  continuous_invFun := continuous_mk' (continuous_mk
    ((continuous_point.comp continuous_val).subtype_mk _)
    (continuous_path.comp continuous_val) _) _

/-- The homeomorphism `TauCeti.MooreReplacement.Fiber.subtypeValHomeomorph` is the map of fibres
induced by the inclusion `S → E`. -/
@[simp]
theorem coe_subtypeValHomeomorph (hS : ∀ e, Joined (p e) b → e ∈ S) :
    ⇑(subtypeValHomeomorph S hS) = map (ContinuousMap.subtypeVal S) rfl :=
  (rfl)

end TauCeti.MooreReplacement.Fiber
