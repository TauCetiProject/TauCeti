/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.SpinStructure.AlmostComplex.CanonicalLine
public import TauCeti.Topology.VectorBundle.SpinStructure.Twist.FirstChernClass

/-!
# The determinant line of the twisted canonical `Spinᶜ` structure

Let `s_ω` be the canonical `Spinᶜ` structure of a rank-four bundle with an orthogonal complex
structure `J` (`TauCeti.OrthonormalFrameBundle.canonicalSpinCStructure`), and let `L` be a
principal `U(1)`-bundle over the same base, with Hermitian line `E = L ×_{U(1)} ℂ`. The
determinant line of the twist `s_ω ⊗ E = s_ω.twist L` is `L(s_ω)_x ⊗ (E_x ⊗ E_x)`
(`TauCeti.SpinCStructure.determinantLineTwistEquiv`), and `L(s_ω)` is the anticanonical line
`K⁻¹ = Λ²_ℂ (E, J)` (`TauCeti.OrthonormalFrameBundle.canonicalDeterminantLineEquivDetBundle`).
This file combines the two:

`L(s_ω ⊗ E)_x ≃ K⁻¹_x ⊗ (E_x ⊗ E_x)`

(`TauCeti.OrthonormalFrameBundle.canonicalDeterminantLineTwistEquiv`), continuous on total
spaces. The twist keeps the line `E` itself, not only its first Chern class.

**The label.** With `κ = c₁(K)` the first Chern class of the canonical line `K`
(`TauCeti.OrthonormalFrameBundle.canonicalLine`) and `e = c₁(E)`, the first Chern class of
`s_ω ⊗ E` is

`l = c₁(s_ω ⊗ E) = -κ + 2 e`

(`TauCeti.OrthonormalFrameBundle.firstChernClass_twist_canonicalSpinCStructure`): the twist adds
`2 e` (`TauCeti.SpinCStructure.firstChernClass_twist`), and `c₁(s_ω) = -κ`
(`TauCeti.OrthonormalFrameBundle.lineFirstChernClass_canonicalLine`). This is a statement about the
actual line `E`, a principal `U(1)`-bundle, so every torsion class of `H²(X; ℤ)` is kept.

## Main definitions

* `TauCeti.OrthonormalFrameBundle.canonicalDeterminantLineTwistEquiv`:
  `L(s_ω ⊗ E)_x ≃ K⁻¹_x ⊗ (E_x ⊗ E_x)`.

## Main results

* `TauCeti.OrthonormalFrameBundle.canonicalDeterminantLineTwistEquiv_mk`: the comparison in
  frames.
* `TauCeti.OrthonormalFrameBundle.continuous_canonicalDeterminantLineTwistEquiv`: continuity on
  total spaces.
* `TauCeti.OrthonormalFrameBundle.firstChernClass_twist_canonicalSpinCStructure`:
  `c₁(s_ω ⊗ E) = -κ + 2 e`.

## References

* C. Okonek and A. Teleman, *Seiberg–Witten invariants and the Van de Ven conjecture*, 1995, §5
  (`L = K⁻¹E²` for the twisted canonical structure).
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1.
-/

public section

noncomputable section

open Bundle CliffordAlgebra Module TauCeti.PrincipalBundle
open scoped TensorProduct TauCeti.ModuleTopology

namespace TauCeti.OrthonormalFrameBundle

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos
/-- Multiplication by the central circle of `Spinᶜ(4)`. -/
local notation "μ" => spinCGroup.mulCircle (realCliffordForm 4 0) hpos
local notation "hμ" => spinCGroup.continuous_mulCircle (realCliffordForm 4 0) hpos

variable {X : Type} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] {J : ∀ x, E x ≃ₗᵢ[ℝ] E x}
  {J₀ : unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))}
  {hJ : Continuous fun v : TotalSpace F E ↦ (⟨v.proj, J v.proj v.snd⟩ : TotalSpace F E)}
  {hJ₂ : ∀ x v, J x (J x v) = -v}
  {hJ₀ : ∀ v, (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) v) = -v}
  {hF : finrank ℝ F = 4} {e : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4))}
  {h₀ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 0) = e 1}
  {h₂ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 2) = e 3}
  {Jc : Bundle.ContinuousComplexStructure F E} (hJc : ∀ x v, Jc x v = J x v)
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [Fact (finrank ℝ F = 2 * finrank ℂ G)]
  [FiniteDimensional ℂ G] [FiniteDimensional ℝ F]
  (L : X → Type) [TopologicalSpace (TotalSpace Circle L)] [∀ x, TopologicalSpace (L x)]
  [FiberBundle Circle L] [∀ x, MulAction Circleᵐᵒᵖ (L x)] [PrincipalBundle Circle L]

/-- The canonical `Spinᶜ` structure, abbreviated in this file. -/
local notation "𝔰" => canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂

/-- The comparison `L(s_ω.twist L)_x ≃ L(s_ω)_x ⊗ (E_x ⊗ E_x)`, abbreviated in this file. -/
local notation "τL" x:max => SpinCStructure.determinantLineTwistEquiv L (𝔰) x

variable (hJ hJ₂ hJ₀ hF e h₀ h₂) in
/-- **The determinant line of the twisted canonical `Spinᶜ` structure** `s_ω ⊗ E` is
`K⁻¹ ⊗ E²`: the comparison `L(s_ω ⊗ E)_x ≃ L(s_ω)_x ⊗ (E_x ⊗ E_x)`
(`TauCeti.SpinCStructure.determinantLineTwistEquiv`), followed by the identification
`L(s_ω)_x ≃ K⁻¹_x = Λ²_ℂ (E x, J x)`
(`TauCeti.OrthonormalFrameBundle.canonicalDeterminantLineEquivDetBundle`) on the first factor. Its
forward map is continuous on total spaces
(`TauCeti.OrthonormalFrameBundle.continuous_canonicalDeterminantLineTwistEquiv`). -/
def canonicalDeterminantLineTwistEquiv (x : X) :
    ((𝔰).twist L).determinantLine x ≃L[ℂ]
      DetBundle ℂ G Jc.Fiber x ⊗[ℂ]
        (AssociatedBundle Circle L ℂ x ⊗[ℂ] AssociatedBundle Circle L ℂ x) :=
  (τL x).trans (TensorProduct.congr
    (canonicalDeterminantLineEquivDetBundle (G := G) hJ hJ₂ hJ₀ hF e h₀ h₂ hJc x).toLinearEquiv
    (LinearEquiv.refl ℂ _)).toContinuousLinearEquivOfIsModuleTopology

/-- The determinant line comparison of the twist, abbreviated in this file. -/
local notation "δ" x:max =>
  canonicalDeterminantLineTwistEquiv (G := G) hJ hJ₂ hJ₀ hF e h₀ h₂ hJc L x

/-- **The determinant line of the twist on pure tensors**: `w ⊗ t ↦ w' ⊗ t`, where `w'` is the
image of `w` in `K⁻¹_x`. -/
@[simp]
theorem canonicalDeterminantLineTwistEquiv_determinantLineTwistEquiv_symm_tmul (x : X)
    (w : (𝔰).determinantLine x)
    (t : AssociatedBundle Circle L ℂ x ⊗[ℂ] AssociatedBundle Circle L ℂ x) :
    (δ x) ((τL x).symm (w ⊗ₜ[ℂ] t)) =
      canonicalDeterminantLineEquivDetBundle (G := G) hJ hJ₂ hJ₀ hF e h₀ h₂ hJc x w ⊗ₜ[ℂ] t := by
  simp [canonicalDeterminantLineTwistEquiv]

/-- **The determinant line of the twist in a frame**:
`[[(p, q), h], w] ↦ w' ⊗ ([q, 1] ⊗ [q, 1])`, where `w'` is the image of `[p, h w]` in `K⁻¹_x`. -/
theorem canonicalDeterminantLineTwistEquiv_mk {x : X} (p : (𝔰).P x) (q : L x) (h : SpinC)
    (w : SpinCStructure.DeterminantModel 4) :
    (δ x) (AssociatedBundle.mk (P := Extend (FiberProd (𝔰).P L) μ hμ) SpinC
        (Extend.mk μ hμ (FiberProd.mk p q) h) w) =
      canonicalDeterminantLineEquivDetBundle (G := G) hJ hJ₂ hJ₀ hF e h₀ h₂ hJc x
          (AssociatedBundle.mk SpinC p (h • w)) ⊗ₜ[ℂ]
        (AssociatedBundle.mk Circle q (1 : ℂ) ⊗ₜ[ℂ] AssociatedBundle.mk Circle q (1 : ℂ)) :=
  (congrArg (δ x) ((τL x).symm_apply_eq.2
    (SpinCStructure.determinantLineTwistEquiv_mk L (𝔰) p q h w).symm)).symm.trans
    (canonicalDeterminantLineTwistEquiv_determinantLineTwistEquiv_symm_tmul hJc L x _ _)

/-- **The determinant line comparison of the twist is continuous** on total spaces. -/
theorem continuous_canonicalDeterminantLineTwistEquiv :
    Continuous fun v : TotalSpace (SpinCStructure.DeterminantModel 4)
        ((𝔰).twist L).determinantLine ↦
      TotalSpace.mk' (ProjectiveTensor ℂ ℂ (ProjectiveTensor ℂ ℂ ℂ))
        (E := fun x ↦ DetBundle ℂ G Jc.Fiber x ⊗[ℂ]
          (AssociatedBundle Circle L ℂ x ⊗[ℂ] AssociatedBundle Circle L ℂ x))
        v.proj ((δ v.proj) v.snd) := by
  refine (SpinCStructure.continuous_twist_associatedBundle_iff L (𝔰)).2 ?_
  -- On `((P ×_X L) × Spinᶜ(4)) × Λ`, the comparison is
  -- `(((p, q), h), w) ↦ w' ⊗ ([q, 1] ⊗ [q, 1])`.
  have hc := ((continuous_canonicalDeterminantLineEquivDetBundle (G := G) h₀ h₂ hJc).comp
    (SpinCStructure.continuous_twist_associatedBundleMk_fst_smul
      (M := SpinCStructure.DeterminantModel 4) L (𝔰))).tmul_section (𝕜 := ℂ)
    ((SpinCStructure.continuous_twist_associatedBundleMk_snd_one
      (M := SpinCStructure.DeterminantModel 4) L (𝔰)).tmul_section (𝕜 := ℂ)
      (SpinCStructure.continuous_twist_associatedBundleMk_snd_one
        (M := SpinCStructure.DeterminantModel 4) L (𝔰)))
  exact hc.congr fun y ↦ congrArg (TotalSpace.mk _)
    (canonicalDeterminantLineTwistEquiv_mk (G := G) hJc L ..).symm

/-! ### The first Chern class -/

omit [FiniteDimensional ℝ F] in
/-- **The label of the twisted canonical `Spinᶜ` structure**: the determinant line of
`s_ω ⊗ E = s_ω.twist L` is `K⁻¹ ⊗ E²`, so its first Chern class is `l = -κ + 2 e`, where `κ` is the
first Chern class of the canonical line `K` and `e` that of the Hermitian line `E` of `L`. -/
theorem firstChernClass_twist_canonicalSpinCStructure :
    ((𝔰).twist L).firstChernClass =
      -lineFirstChernClass ℂ (canonicalLine hJ hJ₂ hJ₀ hF e h₀ h₂) (finrank_self ℂ) +
        2 • lineFirstChernClass ℂ (AssociatedBundle Circle L ℂ) (finrank_self ℂ) := by
  rw [SpinCStructure.firstChernClass_twist, lineFirstChernClass_canonicalLine, neg_neg]

end TauCeti.OrthonormalFrameBundle
