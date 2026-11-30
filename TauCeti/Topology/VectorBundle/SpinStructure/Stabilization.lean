/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.SpinC.Inclusion
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Stabilization
public import TauCeti.Topology.VectorBundle.SpinStructure.Basic

/-!
# Stabilizing a `Spinᶜ` structure by a unit section

Let `E` and `E'` be real vector bundles with fibre inner products over the same base, `E'` of rank
`n + 1`, with a section `T` of unit vectors of `E'` and fibrewise linear isometries
`ι x : E x → E' x` whose ranges are orthogonal to `T`, so that `E' = ℝ T ⊕ ι E`. A `Spinᶜ`
structure `s` on `E`, with principal `Spinᶜ(n)`-bundle `P`, **stabilizes** to a `Spinᶜ` structure
on `E'` (`TauCeti.SpinCStructure.stabilize`): its principal bundle is `P ×_{Spinᶜ(n)} Spinᶜ(n + 1)`,
the extension along the stabilization `Spinᶜ(n) → Spinᶜ(n + 1)` by a first coordinate
(`TauCeti.realCliffordSpinCFirstInclusion`), and the frame of `[p, 1]` is the frame of `p` with `T`
put first, `(r, v) ↦ r T + ι (φ v)`
(`TauCeti.SpinCStructure.toFrame_stabilize_inl`, `TauCeti.OrthonormalFrameBundle.stabilize`).

For `X = S¹ × Y` with `T = ∂ₛ` and `ι` the inclusion of the pulled-back tangent bundle of `Y`, this
is the `Spinᶜ` structure on `X` induced by a `Spinᶜ` structure on `Y`, with the line `ℝ ∂ₛ` first.

## Main definitions

* `TauCeti.SpinCStructure.stabilize`: the stabilization of a `Spinᶜ` structure on `E` to one on
  `E'`.

## Main results

* `TauCeti.SpinCStructure.toFrame_stabilize_inl`: the frame of `[p, 1]` is the stabilization of the
  frame of `p`.

## References

* H. B. Lawson, M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989, Chapter II,
  §2 and Appendix D.
-/

public section

noncomputable section

open Bundle Module CliffordAlgebra
open scoped InnerProductSpace

namespace TauCeti.SpinCStructure

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {E' : X → Type}
  [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℝ F' E'] {n : ℕ}
  [NeZero n] {T : ∀ x, E' x} {ι : ∀ x, E x →ₗᵢ[ℝ] E' x}
  (hT₁ : ∀ x, ‖T x‖ = 1) (hTι : ∀ x v, ⟪T x, ι x v⟫_ℝ = 0) (hF' : finrank ℝ F' = n + 1)
  (hT : Continuous fun x ↦ (⟨x, T x⟩ : TotalSpace F' E'))
  (hι : Continuous fun v : TotalSpace F E ↦ (⟨v.proj, ι v.proj v.snd⟩ : TotalSpace F' E'))

/-- **The stabilization of a `Spinᶜ` structure.** For a section `T` of unit vectors of `E'` and
continuous fibrewise linear isometries `ι x : E x → E' x` with ranges orthogonal to `T`, a `Spinᶜ`
structure `s` on `E` of rank `n` stabilizes to the `Spinᶜ` structure on `E'` of rank `n + 1` whose
principal bundle is `P ×_{Spinᶜ(n)} Spinᶜ(n + 1)`, through the stabilization
`Spinᶜ(n) → Spinᶜ(n + 1)` by a first coordinate, and whose frame at `[p, 1]` is the frame
`(r, v) ↦ r T + ι (φ v)` built from the frame `φ` of `p`. -/
@[expose] def stabilize (s : SpinCStructure F E n) : SpinCStructure F' E' (n + 1) :=
  (OrthonormalFrameLift.stabilize hT₁ hTι hF'
    (ρ := (QuadraticMap.specialOrthogonalGroup (realCliffordForm n 0)).subtype.comp
      (spinCGroup.toSpecialOrthogonal (realCliffordForm n 0) _))
    (ρ' := ((QuadraticMap.specialOrthogonalGroup (realCliffordForm (n + 1) 0)).subtype.comp
      (spinCGroup.toSpecialOrthogonal (realCliffordForm (n + 1) 0) _)).comp
        (realCliffordSpinCFirstInclusion n))
    (fun g r v ↦ by
      simp) hT hι
    s).extendSpinC (realCliffordSpinCFirstInclusion n)
      (continuous_realCliffordSpinCFirstInclusion n) rfl

/-- **The frame of `[p, 1]`** in the stabilization of a `Spinᶜ` structure is the stabilization of
the frame of `p`: the frame of `p` with `T` put first. -/
@[simp]
theorem toFrame_stabilize_inl (s : SpinCStructure F E n) (x : X) (p : s.P x) :
    (s.stabilize hT₁ hTι hF' hT hι).toFrame
        ⟨x, PrincipalBundle.Extend.inl (realCliffordSpinCFirstInclusion n)
          (continuous_realCliffordSpinCFirstInclusion n) p⟩ =
      OrthonormalFrameBundle.stabilize hT₁ hTι hF' (s.toFrame ⟨x, p⟩) := by
  unfold stabilize
  exact OrthonormalFrameLift.toFrame_extendSpinC_inl (OrthonormalFrameLift.stabilize hT₁ hTι hF' _
    hT hι s) (realCliffordSpinCFirstInclusion n) (continuous_realCliffordSpinCFirstInclusion n) rfl
    x p

end TauCeti.SpinCStructure
