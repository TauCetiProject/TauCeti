/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.SpinC.Inclusion
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Stabilization
public import TauCeti.Topology.VectorBundle.SpinStructure.Basic
import TauCeti.Topology.VectorBundle.OrthonormalFrame.Extension.Pullback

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
stabilizes a `Spinᶜ` structure on the pulled-back tangent bundle of `Y` (for instance the pullback
of one on `Y`), with the line `ℝ ∂ₛ` first.

Equivalences of `Spinᶜ` structures stabilize as well
(`TauCeti.OrthonormalFrameLift.Equiv.stabilizeSpinC`), and stabilization commutes with pullback:
for a continuous map `f : Y → X`, the stabilization of `f^* s` by the pulled-back data `T ∘ f` and
`ι ∘ f` is equivalent to the pullback of the stabilization of `s`, by `[p, h] ↦ [p, h]`
(`TauCeti.SpinCStructure.stabilizePullbackEquiv`). So when the rank-`(n + 1)` bundle with its unit
section is itself pulled back from `Y`, as `ℝ ⊕ TY` is along the projection `S¹ × Y → Y`, the
stabilization of a `Spinᶜ` structure pulled back from `Y` is a `Spinᶜ` structure pulled back from
`Y`.

## Main definitions

* `TauCeti.SpinCStructure.stabilize`: the stabilization of a `Spinᶜ` structure on `E` to one on
  `E'`.
* `TauCeti.OrthonormalFrameLift.Equiv.stabilizeSpinC`: the stabilization of an equivalence of
  `Spinᶜ` structures.
* `TauCeti.SpinCStructure.stabilizePullbackEquiv`: the stabilization of a pulled-back `Spinᶜ`
  structure is the pullback of the stabilization.

## Main results

* `TauCeti.SpinCStructure.toFrame_stabilize_inl`: the frame of `[p, 1]` is the stabilization of the
  frame of `p`.
* `TauCeti.SpinCStructure.stabilizePullbackEquiv_toEquiv_inl`: the comparison with the pullback
  sends `[p, 1]` to `[p, 1]`.

## References

* H. B. Lawson, M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989, Chapter II,
  §2 and Appendix D.
-/

public section

noncomputable section

open Bundle Module CliffordAlgebra
open scoped InnerProductSpace

namespace TauCeti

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

namespace SpinCStructure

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
      OrthonormalFrameBundle.stabilize hT₁ hTι hF' (s.toFrame ⟨x, p⟩) :=
  OrthonormalFrameLift.toFrame_extendSpinC_inl (OrthonormalFrameLift.stabilize hT₁ hTι hF' _
    hT hι s) (realCliffordSpinCFirstInclusion n) (continuous_realCliffordSpinCFirstInclusion n) rfl
    x p

/-- The principal bundle of the stabilization of a `Spinᶜ` structure is the extension of its
principal bundle along `Spinᶜ(n) → Spinᶜ(n + 1)`. -/
@[simp]
theorem stabilize_P (s : SpinCStructure F E n) :
    (s.stabilize hT₁ hTι hF' hT hι).P =
      PrincipalBundle.Extend s.P (realCliffordSpinCFirstInclusion n)
        (continuous_realCliffordSpinCFirstInclusion n) :=
  (rfl)

end SpinCStructure

namespace OrthonormalFrameLift

/-- **The stabilization of an equivalence of `Spinᶜ` structures**: an equivalence `s ≃ t` induces
an equivalence of their stabilizations, sending `[p, h]` to `[φ p, h]`. -/
noncomputable def Equiv.stabilizeSpinC {s t : SpinCStructure F E n} (φ : s.Equiv t) :
    (s.stabilize hT₁ hTι hF' hT hι).Equiv (t.stabilize hT₁ hTι hF' hT hι) :=
  (φ.stabilize hT₁ hTι hF' _ hT hι).extend (realCliffordSpinCFirstInclusion n)
    (continuous_realCliffordSpinCFirstInclusion n)
    (ρ' := (QuadraticMap.specialOrthogonalGroup (realCliffordForm (n + 1) 0)).subtype.comp
      (spinCGroup.toSpecialOrthogonal (realCliffordForm (n + 1) 0) _)) rfl
    spinCGroup.norm_toLp_toSpecialOrthogonal_apply spinCGroup.continuous_toSpecialOrthogonal_apply

@[simp]
theorem Equiv.stabilizeSpinC_toEquiv_inl {s t : SpinCStructure F E n} (φ : s.Equiv t) (x : X)
    (p : s.P x) :
    (φ.stabilizeSpinC hT₁ hTι hF' hT hι).toEquiv x
        (PrincipalBundle.Extend.inl (realCliffordSpinCFirstInclusion n)
          (continuous_realCliffordSpinCFirstInclusion n) p) =
      PrincipalBundle.Extend.inl (realCliffordSpinCFirstInclusion n)
        (continuous_realCliffordSpinCFirstInclusion n) (φ.toEquiv x p) :=
  ((φ.stabilize hT₁ hTι hF' _ hT hι).extend_toEquiv_inl _ _ _ _ _ x p).trans
    (congrArg (PrincipalBundle.Extend.inl _ _)
      (DFunLike.congr_fun (φ.stabilize_toEquiv _ _ _ _ _ _ x) p))

@[simp]
theorem Equiv.stabilizeSpinC_refl (s : SpinCStructure F E n) :
    (Equiv.refl s).stabilizeSpinC hT₁ hTι hF' hT hι =
      Equiv.refl (s.stabilize hT₁ hTι hF' hT hι) :=
  (congrArg (Equiv.extend _ _ _ _ _) (Equiv.stabilize_refl hT₁ hTι hF' _ hT hι s)).trans
    (Equiv.extend_refl _ _ _ _ _ _)

@[simp]
theorem Equiv.stabilizeSpinC_symm {s t : SpinCStructure F E n} (φ : s.Equiv t) :
    φ.symm.stabilizeSpinC hT₁ hTι hF' hT hι = (φ.stabilizeSpinC hT₁ hTι hF' hT hι).symm :=
  (congrArg (Equiv.extend _ _ _ _ _) (φ.stabilize_symm hT₁ hTι hF' _ hT hι)).trans
    (Equiv.extend_symm _ _ _ _ _ _)

@[simp]
theorem Equiv.stabilizeSpinC_trans {s t u : SpinCStructure F E n} (φ : s.Equiv t)
    (ψ : t.Equiv u) :
    (φ.trans ψ).stabilizeSpinC hT₁ hTι hF' hT hι =
      (φ.stabilizeSpinC hT₁ hTι hF' hT hι).trans (ψ.stabilizeSpinC hT₁ hTι hF' hT hι) :=
  (congrArg (Equiv.extend _ _ _ _ _) (φ.stabilize_trans hT₁ hTι hF' _ hT hι ψ)).trans
    (Equiv.extend_trans _ _ _ _ _ _ _)

end OrthonormalFrameLift

namespace SpinCStructure

variable {Y : Type*} [TopologicalSpace Y] {K : Type*} [FunLike K Y X] [ContinuousMapClass K Y X]

/-- **Stabilization of `Spinᶜ` structures commutes with pullback.** For a continuous map
`f : Y → X`, the stabilization of the pullback `f^* s` by the pulled-back unit section `T ∘ f` and
isometries `ι ∘ f` is equivalent to the pullback of the stabilization of `s`. Over `y`, both
principal bundles are `P_{f y} ×_{Spinᶜ(n)} Spinᶜ(n + 1)`, and the equivalence is
`[p, h] ↦ [p, h]`. -/
noncomputable def stabilizePullbackEquiv (s : SpinCStructure F E n) (f : K) :
    (SpinCStructure.stabilize (E := (f : Y → X) *ᵖ E) (E' := (f : Y → X) *ᵖ E')
        (T := fun y ↦ T (f y)) (ι := fun y ↦ ι (f y)) (fun y ↦ hT₁ (f y))
        (fun y v ↦ hTι (f y) v) hF' (Bundle.Pullback.continuous_section_comp hT (map_continuous f))
        (Bundle.Pullback.continuous_fiberwise (Φ := fun x ↦ ι x) hι f) (s.pullback f)).Equiv
      ((s.stabilize hT₁ hTι hF' hT hι).pullback f) :=
  ((OrthonormalFrameLift.stabilizePullbackEquiv hT₁ hTι hF'
      (ρ := (QuadraticMap.specialOrthogonalGroup (realCliffordForm n 0)).subtype.comp
        (spinCGroup.toSpecialOrthogonal (realCliffordForm n 0) _))
      (ρ' := ((QuadraticMap.specialOrthogonalGroup (realCliffordForm (n + 1) 0)).subtype.comp
        (spinCGroup.toSpecialOrthogonal (realCliffordForm (n + 1) 0) _)).comp
          (realCliffordSpinCFirstInclusion n))
      (fun g r v ↦ by simp) hT hι s f).extend (realCliffordSpinCFirstInclusion n)
      (continuous_realCliffordSpinCFirstInclusion n)
      (ρ' := (QuadraticMap.specialOrthogonalGroup (realCliffordForm (n + 1) 0)).subtype.comp
        (spinCGroup.toSpecialOrthogonal (realCliffordForm (n + 1) 0) _))
      rfl spinCGroup.norm_toLp_toSpecialOrthogonal_apply
      spinCGroup.continuous_toSpecialOrthogonal_apply).trans
    (OrthonormalFrameLift.extendPullbackEquiv _ (realCliffordSpinCFirstInclusion n)
      (continuous_realCliffordSpinCFirstInclusion n)
      (ρ' := (QuadraticMap.specialOrthogonalGroup (realCliffordForm (n + 1) 0)).subtype.comp
        (spinCGroup.toSpecialOrthogonal (realCliffordForm (n + 1) 0) _))
      rfl spinCGroup.norm_toLp_toSpecialOrthogonal_apply
      spinCGroup.continuous_toSpecialOrthogonal_apply f)

/-- The equivalence `stabilizePullbackEquiv` sends `[p, 1]` to `[p, 1]`. -/
-- Not `@[simp]`: `OrthonormalFrameLift.pullback_P` rewrites the left-hand side.
theorem stabilizePullbackEquiv_toEquiv_inl (s : SpinCStructure F E n) (f : K) (y : Y)
    (p : s.P (f y)) :
    (s.stabilizePullbackEquiv hT₁ hTι hF' hT hι f).toEquiv y
        (PrincipalBundle.Extend.inl (P := (f : Y → X) *ᵖ s.P) (realCliffordSpinCFirstInclusion n)
          (continuous_realCliffordSpinCFirstInclusion n) p) =
      PrincipalBundle.Extend.inl (P := s.P) (realCliffordSpinCFirstInclusion n)
        (continuous_realCliffordSpinCFirstInclusion n) p :=
  OrthonormalFrameLift.Equiv.trans_toEquiv_apply_of_eq _ _
    ((OrthonormalFrameLift.Equiv.extend_toEquiv_inl ..).trans
      (congrArg (PrincipalBundle.Extend.inl _ _)
        (OrthonormalFrameLift.stabilizePullbackEquiv_toEquiv_apply ..)))
    (OrthonormalFrameLift.extendPullbackEquiv_toEquiv_inl ..)

end SpinCStructure

end TauCeti
