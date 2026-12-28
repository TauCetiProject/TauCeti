/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.SpinStructure.FirstChernClass
public import TauCeti.Topology.VectorBundle.SpinStructure.Stabilization

/-!
# The first Chern class of a stabilized `Spinᶜ` structure

Let `𝔰` be a `Spinᶜ` structure of rank `n` on `E`, and let `E' = ℝ T ⊕ ι E` for a unit section `T`
and fibrewise linear isometries `ι`. The stabilization of `𝔰`
(`TauCeti.SpinCStructure.stabilize`) is a `Spinᶜ` structure on `E'` whose principal bundle is
extended along `Spinᶜ(n) → Spinᶜ(n + 1)`. That homomorphism preserves the determinant character
(`TauCeti.det_realCliffordSpinCFirstInclusion`), so the stabilization has the first Chern class of
`𝔰` (`TauCeti.SpinCStructure.firstChernClass_stabilize`). The corresponding statement for the
restriction to the complement of a unit section is
`TauCeti.SpinCStructure.firstChernClass_restrict`.

## Main results

* `TauCeti.SpinCStructure.firstChernClass_stabilize`: stabilization keeps the first Chern class.

## References

* H. B. Lawson, M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989, Chapter II,
  §2 and Appendix D.
-/

public section

noncomputable section

open Bundle Module CliffordAlgebra
open scoped InnerProductSpace

namespace TauCeti.SpinCStructure

variable {X : Type} [TopologicalSpace X] {F : Type*} {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {E' : X → Type}
  [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℝ F' E'] {n : ℕ}
  [NeZero n] {T : ∀ x, E' x} {ι : ∀ x, E x →ₗᵢ[ℝ] E' x}
  (hT₁ : ∀ x, ‖T x‖ = 1) (hTι : ∀ x v, ⟪T x, ι x v⟫_ℝ = 0) (hF' : finrank ℝ F' = n + 1)
  (hT : Continuous fun x ↦ (⟨x, T x⟩ : TotalSpace F' E'))
  (hι : Continuous fun v : TotalSpace F E ↦ (⟨v.proj, ι v.proj v.snd⟩ : TotalSpace F' E'))

/-- **Stabilization keeps the first Chern class.** The stabilization `Spinᶜ(n) → Spinᶜ(n + 1)`
preserves the determinant character, and `p ↦ [p, 1]` maps the principal bundle of `𝔰` equivariantly
to that of its stabilization. -/
@[simp]
theorem firstChernClass_stabilize (s : SpinCStructure F E n) :
    (s.stabilize hT₁ hTι hF' hT hι).firstChernClass = s.firstChernClass := by
  let ρ : spinCGroup (realCliffordForm n 0)
      (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)) →ₜ*
        spinCGroup (realCliffordForm (n + 1) 0)
          (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm (n + 1) 0)) :=
    { toMonoidHom := realCliffordSpinCFirstInclusion n
      continuous_toFun := continuous_realCliffordSpinCFirstInclusion n }
  have hdet : (spinCGroup.detContinuousMonoidHom (realCliffordForm (n + 1) 0) _).comp ρ =
      spinCGroup.detContinuousMonoidHom (realCliffordForm n 0) _ := by
    -- `ρ` is the structure literal above, whose underlying map is this.
    have hρ (g : spinCGroup (realCliffordForm n 0) _) : ρ g = realCliffordSpinCFirstInclusion n g :=
      rfl
    refine ContinuousMonoidHom.ext fun g ↦ ?_
    simp only [ContinuousMonoidHom.comp_toFun, spinCGroup.detContinuousMonoidHom_apply]
    rw [hρ, det_realCliffordSpinCFirstInclusion]
  rw [firstChernClass_eq_characterFirstChernClass, firstChernClass_eq_characterFirstChernClass,
    ← hdet]
  -- The principal bundle of the stabilization is this extension by `stabilize_P`.
  exact (PrincipalBundle.characterFirstChernClass_comp_of_equivariant s.P
    (PrincipalBundle.Extend s.P (realCliffordSpinCFirstInclusion n) ρ.continuous) ρ _
    (fun _ ↦ PrincipalBundle.Extend.inl (realCliffordSpinCFirstInclusion n) ρ.continuous)
    (fun _ _ _ ↦ PrincipalBundle.Extend.inl_smul _ _ _ _)
    (PrincipalBundle.Extend.continuous_inl _ _ _)).symm

end TauCeti.SpinCStructure
