/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.SpinStructure.AlmostComplex.Basic
public import TauCeti.Topology.VectorBundle.SpinStructure.Twist.ChargeConjugation

/-!
# Charge conjugation of the canonical `Spinᶜ` structure and the canonical line

Let `E → X` be a rank-four real vector bundle with fibre inner products and a continuous fibrewise
orthogonal complex structure `J`, with unitary frame bundle `P`
(`TauCeti.OrthonormalFrameBundle.unitaryFrameLift`) and canonical `Spinᶜ` structure
`s_ω = P ×_σ Spinᶜ(4)` (`TauCeti.OrthonormalFrameBundle.canonicalSpinCStructure`), for the lift
`σ : U(ℝ⁴, J₀) → Spinᶜ(4)` of a unitary frame `e` of the model complex structure `J₀`. The
determinant character of `σ` is the complex determinant `det_ℂ` of the unitary matrix in the frame
`e` (`TauCeti.det_unitarySpinCLift`), so the determinant line of `s_ω` is `P ×_{det_ℂ} ℂ`, the
anticanonical line `K⁻¹ = Λ²_ℂ (E, J)`
(`TauCeti.OrthonormalFrameBundle.canonicalDeterminantLineEquivDetBundle`).

The **canonical circle bundle** `TauCeti.OrthonormalFrameBundle.canonicalBundle` is the
extension `P ×_{det_ℂ⁻¹} U(1)` of the unitary frames along the inverse complex determinant
(`TauCeti.canonicalLineCharacter`, defined with the lift `σ` in
`TauCeti.Topology.Algebra.CliffordAlgebra.Spin.UnitaryLift`). Its transition functions are
`det_ℂ(g_αβ)⁻¹`, the inverses of those of `Λ²_ℂ (E, J)`: it is the principal `U(1)`-bundle of
the canonical line `K = (Λ²_ℂ (E, J))*`, for an almost Hermitian four-manifold with `E` its tangent
bundle the line `K = Λ^{2,0}`, described through the unitary frames. Its associated line
(`TauCeti.OrthonormalFrameBundle.canonicalLine`) is the conjugate of `Λ²_ℂ (E, J)` as a complex
line bundle, with first Chern class `-c₁(E, J)`, by
`TauCeti.Topology.VectorBundle.SpinStructure.AlmostComplex.CanonicalLine`. This file identifies the
bundles of the charge conjugation theorems of
`TauCeti.Topology.VectorBundle.SpinStructure.Twist.ChargeConjugation` for `s_ω`:

* **`L⁻¹ ≃ K`.** The inverse determinant bundle `P_ω ×_{det⁻¹} U(1)` of `s_ω`
  (`TauCeti.SpinCStructure.inverseDeterminantBundle`) is equivalent to the canonical circle
  bundle (`TauCeti.OrthonormalFrameBundle.inverseDeterminantBundleEquivCanonicalBundle`), by
  `[[p, h], w] ↦ [p, (det h)⁻¹ w]`. Extending first along `σ` and then along `det⁻¹` is extending
  along `det⁻¹ ∘ σ = det_ℂ⁻¹`.
* **`conj s_ω ≃ s_ω ⊗ K`** (`TauCeti.OrthonormalFrameBundle.chargeConjEquivTwistCanonicalBundle`),
  from `conj s ≃ s ⊗ L⁻¹` (`TauCeti.SpinCStructure.chargeConjEquivTwist`).
* **`conj (s_ω ⊗ E) ≃ s_ω ⊗ (K ⊗ E⁻¹)`** for every principal `U(1)`-bundle `Q` with line `E`
  (`TauCeti.OrthonormalFrameBundle.chargeConjTwistEquivTwistCanonicalBundle`), from
  `conj (s ⊗ E) ≃ s ⊗ (L⁻¹ ⊗ E⁻¹)` (`TauCeti.SpinCStructure.chargeConjTwistEquivTwist`) and the
  functoriality of the tensor product (`TauCeti.PrincipalBundle.Equiv.extend`).

The last is Taubes's isomorphism `conj (s_ω ⊗ E) ≃ s_ω ⊗ (K ⊗ E⁻¹)`, which carries the
Seiberg–Witten equations of the label `E` to those of the label `K ⊗ E⁻¹`. It is an equivalence of
`Spinᶜ` structures over the frame bundle, constructed through the `U(2)` and `Spinᶜ`
representations, so it keeps every two-torsion label: no class is replaced by its first Chern
class. In frames it sends `[[([p, 1], q), 1], 1]` to `[([p, 1], [([p, 1], [q, 1]), 1]), 1]` for
a unitary frame `p` and a point `q` of `Q`
(`TauCeti.OrthonormalFrameBundle.chargeConjTwistEquivTwistCanonicalBundle_toEquiv_inl`).

**Involutivity.** Taubes's isomorphism is involutive: charge conjugating it, following it with
Taubes's isomorphism for the label `K ⊗ E⁻¹`, and identifying `K ⊗ (K ⊗ E⁻¹)⁻¹` with `E`
(`TauCeti.PrincipalBundle.tensorInverseTensorInverseEquiv`, which induces
`TauCeti.OrthonormalFrameBundle.twistTensorInverseTensorInverseEquiv`) gives the equivalence
`conj (conj (s_ω ⊗ E)) ≃ s_ω ⊗ E` of charge conjugation itself
(`TauCeti.OrthonormalFrameBundle.`
`chargeConj_trans_chargeConjTwistEquivTwistCanonicalBundle_trans_eq_chargeConjChargeConjEquiv`).
In frames both send `[[[([p, 1], q), 1], 1], 1]` to `[([p, 1], q), 1]`: the two factors `[p, 1]`
of `K` cancel.

## Main definitions

* `TauCeti.OrthonormalFrameBundle.canonicalBundle`: the circle bundle `P ×_{det_ℂ⁻¹} U(1)` of
  the canonical line `K`.
* `TauCeti.OrthonormalFrameBundle.inverseDeterminantBundleEquivCanonicalBundle`: the equivalence
  of the inverse determinant bundle of `s_ω` with `K`.
* `TauCeti.OrthonormalFrameBundle.chargeConjEquivTwistCanonicalBundle`: `conj s_ω ≃ s_ω ⊗ K`.
* `TauCeti.OrthonormalFrameBundle.chargeConjTwistEquivTwistCanonicalBundle`:
  `conj (s_ω ⊗ E) ≃ s_ω ⊗ (K ⊗ E⁻¹)`.
* `TauCeti.OrthonormalFrameBundle.twistTensorInverseTensorInverseEquiv`:
  `s_ω ⊗ (K ⊗ (K ⊗ E⁻¹)⁻¹) ≃ s_ω ⊗ E`.

## Main results

* `TauCeti.OrthonormalFrameBundle.inverseDeterminantBundleEquivCanonicalBundle_toEquiv_mk`,
  `TauCeti.OrthonormalFrameBundle.chargeConjEquivTwistCanonicalBundle_toEquiv_mk` and
  `TauCeti.OrthonormalFrameBundle.chargeConjTwistEquivTwistCanonicalBundle_toEquiv_mk`: the three
  equivalences in frames, with their `_toEquiv_inl` versions.
* `TauCeti.OrthonormalFrameBundle.twistTensorInverseTensorInverseEquiv_toEquiv_inl`: the
  equivalence `s_ω ⊗ (K ⊗ (K ⊗ E⁻¹)⁻¹) ≃ s_ω ⊗ E` sends `[(y, k ⊗ [k ⊗ [q, 1], 1]), 1]` to
  `[(y, q), 1]`.
* `TauCeti.OrthonormalFrameBundle.`
  `chargeConj_trans_chargeConjTwistEquivTwistCanonicalBundle_trans_eq_chargeConjChargeConjEquiv`:
  Taubes's isomorphism is involutive.

## References

* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.4.
* H. B. Lawson, M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989, Appendix D.
-/

public section

noncomputable section

open Bundle CliffordAlgebra Module MulOpposite TauCeti.PrincipalBundle

namespace TauCeti

namespace OrthonormalFrameBundle

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] {J : ∀ x, E x ≃ₗᵢ[ℝ] E x}
  {J₀ : unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))}
  (hJ : Continuous fun v : TotalSpace F E ↦ (⟨v.proj, J v.proj v.snd⟩ : TotalSpace F E))
  (hJ₂ : ∀ x v, J x (J x v) = -v)
  (hJ₀ : ∀ v, (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) v) = -v)
  (hF : finrank ℝ F = 4) (e : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
  (h₀ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 0) = e 1)
  (h₂ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 2) = e 3)

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hQ" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)

/-- The group `Spinᶜ(4)`. -/
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hQ

/-- The canonical lift `σ : U(ℝ⁴, J₀) → Spinᶜ(4)`. -/
local notation "σ" => unitarySpinCLift hJ₀ e h₀ h₂

/-- The canonical lift is continuous. -/
local notation "hσ" => continuous_unitarySpinCLift hJ₀ e h₀ h₂

/-- The inverse determinant character `Spinᶜ(4) → U(1)`, `g ↦ (det g)⁻¹`. -/
local notation "δ" => (spinCGroup.det (realCliffordForm 4 0) hQ)⁻¹

/-- The inverse determinant character is continuous. -/
local notation "hδ" => spinCGroup.continuous_inv_det (realCliffordForm 4 0) hQ

/-- The inverse complex determinant `κ : U(ℝ⁴, J₀) → U(1)`
(`TauCeti.canonicalLineCharacter`). -/
local notation "κ" => ContinuousMonoidHom.toMonoidHom (canonicalLineCharacter hJ₀ e h₀ h₂)

/-- The inverse complex determinant is continuous. -/
local notation "hκ" => map_continuous (canonicalLineCharacter hJ₀ e h₀ h₂)

/-- Charge conjugation of `Spinᶜ(4)` as a homomorphism. -/
local notation "χ" => MonoidHom.ofClass (spinCGroup.chargeConj (realCliffordForm 4 0) hQ)

/-- Charge conjugation is continuous. -/
local notation "hχ" => spinCGroup.continuous_chargeConj (realCliffordForm 4 0) hQ

/-- Multiplication by the central circle, `μ (a, w) = a [1, w]`. -/
local notation "μ" => spinCGroup.mulCircle (realCliffordForm 4 0) hQ

/-- Multiplication by the central circle is continuous. -/
local notation "hμ" => spinCGroup.continuous_mulCircle (realCliffordForm 4 0) hQ

/-- Inversion of the circle, along which a principal `U(1)`-bundle extends to its inverse. -/
local notation "ν" => (ContinuousMonoidHom.inv Circle : Circle →* Circle)

/-- Inversion of the circle is continuous. -/
local notation "hν" => map_continuous (ContinuousMonoidHom.inv Circle)

/-- Multiplication of the circle, along which the fibre product of two principal `U(1)`-bundles
extends to their tensor product. -/
local notation "τ" => (ContinuousMonoidHom.mul Circle : Circle × Circle →* Circle)

/-- Multiplication of the circle is continuous. -/
local notation "hτ" => map_continuous (ContinuousMonoidHom.mul Circle)

/-! ### The canonical circle bundle -/

/-- The **canonical circle bundle** of a rank-four bundle with an orthogonal complex structure
`J`: the extension `P ×_{det_ℂ⁻¹} U(1)` of the unitary frame bundle `P` along the inverse complex
determinant, read in the unitary frame `e` of the model. Its transition functions are
`det_ℂ(g_αβ)⁻¹`, the inverses of those of the anticanonical line `Λ²_ℂ (E, J) = P ×_{det_ℂ} ℂ`
(`TauCeti.OrthonormalFrameBundle.unitaryFrameDetEquiv`): it is the principal `U(1)`-bundle of the
canonical line `K`, described by its transition functions. -/
abbrev canonicalBundle : X → Type :=
  Extend (unitaryFrameLift hJ hJ₂ hJ₀ hF).P κ hκ

/-- **The inverse determinant bundle of the canonical `Spinᶜ` structure is the canonical circle
bundle**: `P_ω ×_{det⁻¹} U(1) ≃ P ×_{det_ℂ⁻¹} U(1)`, by `[[p, h], w] ↦ [p, (det h)⁻¹ w]`. This is
`L⁻¹ ≃ K` for the determinant line `L = K⁻¹` of `s_ω`: extending first along `σ` and then along
`det⁻¹` is extending along `det⁻¹ ∘ σ`, which is the character `det_ℂ⁻¹` of `K`
(`TauCeti.inv_det_comp_unitarySpinCLift`). -/
def inverseDeterminantBundleEquivCanonicalBundle :
    PrincipalBundle.Equiv Circle
      (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).inverseDeterminantBundle
      (canonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂) :=
  (Extend.compPrincipalEquiv σ hσ δ hδ).trans
    (Extend.congrPrincipalEquiv (inv_det_comp_unitarySpinCLift hJ₀ e h₀ h₂) ((hδ).comp hσ) hκ)

/-- **The equivalence `L⁻¹ ≃ K` in a frame**: it sends `[[p, h], w]` to `[p, (det h)⁻¹ w]`. -/
@[simp]
theorem inverseDeterminantBundleEquivCanonicalBundle_toEquiv_mk {x : X}
    (p : (unitaryFrameLift hJ hJ₂ hJ₀ hF).P x) (h : SpinC) (w : Circle) :
    (inverseDeterminantBundleEquivCanonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂).toEquiv x
        (Extend.mk δ hδ (Extend.mk σ hσ p h) w) =
      Extend.mk κ hκ p (δ h * w) := by
  simp only [inverseDeterminantBundleEquivCanonicalBundle, PrincipalBundle.Equiv.trans_toEquiv,
    Extend.compPrincipalEquiv_toEquiv, Extend.congrPrincipalEquiv_toEquiv]
  exact (congrArg
    (Extend.congrEquiv (inv_det_comp_unitarySpinCLift hJ₀ e h₀ h₂) ((hδ).comp hσ) hκ x)
    (Extend.compEquiv_mk σ hσ δ hδ p h w)).trans (Extend.congrEquiv_mk _ _ _ p _)

/-- **The equivalence `L⁻¹ ≃ K` at `[[p, 1], 1]`**: it sends `[[p, 1], 1]` to `[p, 1]`. -/
@[simp]
theorem inverseDeterminantBundleEquivCanonicalBundle_toEquiv_inl {x : X}
    (p : (unitaryFrameLift hJ hJ₂ hJ₀ hF).P x) :
    (inverseDeterminantBundleEquivCanonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂).toEquiv x
        (Extend.inl δ hδ (canonicalSpinCStructureInl hJ hJ₂ hJ₀ hF e h₀ h₂ p)) =
      Extend.inl κ hκ p := by
  simp only [inverseDeterminantBundleEquivCanonicalBundle, PrincipalBundle.Equiv.trans_toEquiv,
    Extend.compPrincipalEquiv_toEquiv, Extend.congrPrincipalEquiv_toEquiv]
  exact (congrArg
    (Extend.congrEquiv (inv_det_comp_unitarySpinCLift hJ₀ e h₀ h₂) ((hδ).comp hσ) hκ x)
    (Extend.compEquiv_inl σ hσ δ hδ p)).trans (Extend.congrEquiv_inl _ _ _ p)

/-! ### Charge conjugation of the canonical `Spinᶜ` structure -/

/-- **The charge conjugate of the canonical `Spinᶜ` structure is its twist by the canonical
line**: `conj s_ω ≃ s_ω ⊗ K`. It is `conj s ≃ s ⊗ L⁻¹`
(`TauCeti.SpinCStructure.chargeConjEquivTwist`) followed by `L⁻¹ ≃ K`
(`TauCeti.OrthonormalFrameBundle.inverseDeterminantBundleEquivCanonicalBundle`), and sends
`[[p, 1], 1]` to `[([p, 1], [p, 1]), 1]` for a unitary frame `p`. -/
def chargeConjEquivTwistCanonicalBundle :
    (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).chargeConj.Equiv
      ((canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).twist
        (canonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂)) :=
  (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).chargeConjEquivTwist.trans
    (OrthonormalFrameLift.twistEquiv μ hμ
      (spinCGroup.subtype_comp_toSpecialOrthogonal_comp_mulCircle _ _)
      spinCGroup.norm_toLp_toSpecialOrthogonal_apply
      spinCGroup.continuous_toSpecialOrthogonal_apply
      (OrthonormalFrameLift.Equiv.refl _)
      (inverseDeterminantBundleEquivCanonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂))

/-- The equivalence `conj s_ω ≃ s_ω ⊗ K` is `conj s ≃ s ⊗ L⁻¹` followed by the twist of `s_ω` by
`L⁻¹ ≃ K`. -/
theorem chargeConjEquivTwistCanonicalBundle_def :
    chargeConjEquivTwistCanonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂ =
      (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).chargeConjEquivTwist.trans
        (SpinCStructure.twistEquiv (OrthonormalFrameLift.Equiv.refl _)
          (inverseDeterminantBundleEquivCanonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂)) :=
  (rfl)

/-- **The equivalence `conj s_ω ≃ s_ω ⊗ K` at `[[p, 1], 1]`**: it sends `[[p, 1], 1]` to
`[([p, 1], [p, 1]), 1]`. -/
@[simp]
theorem chargeConjEquivTwistCanonicalBundle_toEquiv_inl {x : X}
    (p : (unitaryFrameLift hJ hJ₂ hJ₀ hF).P x) :
    (chargeConjEquivTwistCanonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂).toEquiv x
        (Extend.inl χ hχ (canonicalSpinCStructureInl hJ hJ₂ hJ₀ hF e h₀ h₂ p)) =
      Extend.inl μ hμ
        (P := FiberProd (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).P
          (canonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂))
        (FiberProd.mk (canonicalSpinCStructureInl hJ hJ₂ hJ₀ hF e h₀ h₂ p)
          (Extend.inl κ hκ p)) := by
  refine (OrthonormalFrameLift.Equiv.trans_toEquiv_apply _ _ x _).trans ?_
  exact (congrArg ((OrthonormalFrameLift.twistEquiv μ hμ
      (spinCGroup.subtype_comp_toSpecialOrthogonal_comp_mulCircle _ _)
      spinCGroup.norm_toLp_toSpecialOrthogonal_apply
      spinCGroup.continuous_toSpecialOrthogonal_apply
      (OrthonormalFrameLift.Equiv.refl _)
      (inverseDeterminantBundleEquivCanonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂)).toEquiv x)
    ((canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).chargeConjEquivTwist_toEquiv_inl x
      (canonicalSpinCStructureInl hJ hJ₂ hJ₀ hF e h₀ h₂ p))).trans <|
  (OrthonormalFrameLift.twistEquiv_toEquiv_inl _ _ _ _ _ _ _ x _ _).trans <| by
    rw [OrthonormalFrameLift.Equiv.refl_toEquiv, _root_.Equiv.refl_apply,
      inverseDeterminantBundleEquivCanonicalBundle_toEquiv_inl]
    -- The two sides differ only in the fibre `FiberProd (P ×_σ Spinᶜ(4)) _ x` versus
    -- `(s_ω.fiberProd Circle _).P x`, which agree by unfolding `OrthonormalFrameLift.fiberProd`.
    rfl

/-- **The equivalence `conj s_ω ≃ s_ω ⊗ K` in a frame**: it sends `[[p, 1], h]` to
`[([p, 1], [p, 1]), h]` for a unitary frame `p`. Every point of `conj s_ω` has this form. -/
@[simp]
theorem chargeConjEquivTwistCanonicalBundle_toEquiv_mk {x : X}
    (p : (unitaryFrameLift hJ hJ₂ hJ₀ hF).P x) (h : SpinC) :
    (chargeConjEquivTwistCanonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂).toEquiv x
        (Extend.mk χ hχ (canonicalSpinCStructureInl hJ hJ₂ hJ₀ hF e h₀ h₂ p) h) =
      Extend.mk μ hμ
        (P := FiberProd (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).P
          (canonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂))
        (FiberProd.mk (canonicalSpinCStructureInl hJ hJ₂ hJ₀ hF e h₀ h₂ p)
          (Extend.inl κ hκ p)) h :=
  (congrArg ((chargeConjEquivTwistCanonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂).toEquiv x)
    (Extend.smul_inl χ hχ (canonicalSpinCStructureInl hJ hJ₂ hJ₀ hF e h₀ h₂ p) h).symm).trans <|
  ((chargeConjEquivTwistCanonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂).map_smul x _ h).trans <|
  (congrArg (op h • ·)
    (chargeConjEquivTwistCanonicalBundle_toEquiv_inl hJ hJ₂ hJ₀ hF e h₀ h₂ p)).trans
    (Extend.smul_inl μ hμ _ h)

variable (Q : X → Type) [TopologicalSpace (TotalSpace Circle Q)] [∀ x, TopologicalSpace (Q x)]
  [FiberBundle Circle Q] [∀ x, MulAction Circleᵐᵒᵖ (Q x)] [PrincipalBundle Circle Q]

/-- **Taubes's charge conjugation isomorphism** `conj (s_ω ⊗ E) ≃ s_ω ⊗ (K ⊗ E⁻¹)`: for the
canonical `Spinᶜ` structure `s_ω` of a rank-four bundle with an orthogonal complex structure and a
principal `U(1)`-bundle `Q` with line `E`, the charge conjugate of `s_ω ⊗ E` is equivalent to the
twist of `s_ω` by the tensor product of the canonical circle bundle with the inverse of `Q`
(`TauCeti.PrincipalBundle.Tensor`, `TauCeti.PrincipalBundle.Inverse`). It is
`conj (s ⊗ E) ≃ s ⊗ (L⁻¹ ⊗ E⁻¹)` (`TauCeti.SpinCStructure.chargeConjTwistEquivTwist`) followed by
`L⁻¹ ⊗ E⁻¹ ≃ K ⊗ E⁻¹`, the tensor product of `L⁻¹ ≃ K`
(`TauCeti.OrthonormalFrameBundle.inverseDeterminantBundleEquivCanonicalBundle`) with the
identity. -/
def chargeConjTwistEquivTwistCanonicalBundle :
    ((canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).twist Q).chargeConj.Equiv
      ((canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).twist
        (Tensor Circle (canonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂) (Inverse Circle Q))) :=
  ((canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).chargeConjTwistEquivTwist Q).trans
    (OrthonormalFrameLift.twistEquiv μ hμ
      (spinCGroup.subtype_comp_toSpecialOrthogonal_comp_mulCircle _ _)
      spinCGroup.norm_toLp_toSpecialOrthogonal_apply
      spinCGroup.continuous_toSpecialOrthogonal_apply
      (OrthonormalFrameLift.Equiv.refl _)
      (((inverseDeterminantBundleEquivCanonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂).fiberProd
        (PrincipalBundle.Equiv.refl Circle (Inverse Circle Q))).extend τ hτ))

/-- Taubes's isomorphism is `conj (s ⊗ E) ≃ s ⊗ (L⁻¹ ⊗ E⁻¹)` followed by the twist of `s_ω` by
`L⁻¹ ⊗ E⁻¹ ≃ K ⊗ E⁻¹`. -/
theorem chargeConjTwistEquivTwistCanonicalBundle_def :
    chargeConjTwistEquivTwistCanonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂ Q =
      ((canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).chargeConjTwistEquivTwist Q).trans
        (SpinCStructure.twistEquiv (OrthonormalFrameLift.Equiv.refl _)
          (((inverseDeterminantBundleEquivCanonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂).fiberProd
            (PrincipalBundle.Equiv.refl Circle (Inverse Circle Q))).extend τ hτ)) :=
  (rfl)

/-- **Taubes's isomorphism `conj (s_ω ⊗ E) ≃ s_ω ⊗ (K ⊗ E⁻¹)` at `[[([p, 1], q), 1], 1]`**: it
sends `[[([p, 1], q), 1], 1]` to `[([p, 1], [([p, 1], [q, 1]), 1]), 1]` for a unitary frame `p`
and a point `q` of `Q`. -/
@[simp]
theorem chargeConjTwistEquivTwistCanonicalBundle_toEquiv_inl {x : X}
    (p : (unitaryFrameLift hJ hJ₂ hJ₀ hF).P x) (q : Q x) :
    (chargeConjTwistEquivTwistCanonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂ Q).toEquiv x
        (Extend.inl χ hχ (Extend.inl μ hμ
          (P := FiberProd (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).P Q)
          (FiberProd.mk (canonicalSpinCStructureInl hJ hJ₂ hJ₀ hF e h₀ h₂ p) q))) =
      Extend.inl μ hμ
        (P := FiberProd (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).P
          (Tensor Circle (canonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂) (Inverse Circle Q)))
        (FiberProd.mk (canonicalSpinCStructureInl hJ hJ₂ hJ₀ hF e h₀ h₂ p)
          (Extend.inl τ hτ (FiberProd.mk (Extend.inl κ hκ p) (Extend.inl ν hν q)))) := by
  refine (OrthonormalFrameLift.Equiv.trans_toEquiv_apply _ _ x _).trans ?_
  exact (congrArg ((OrthonormalFrameLift.twistEquiv μ hμ
      (spinCGroup.subtype_comp_toSpecialOrthogonal_comp_mulCircle _ _)
      spinCGroup.norm_toLp_toSpecialOrthogonal_apply
      spinCGroup.continuous_toSpecialOrthogonal_apply
      (OrthonormalFrameLift.Equiv.refl _)
      (((inverseDeterminantBundleEquivCanonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂).fiberProd
        (PrincipalBundle.Equiv.refl Circle (Inverse Circle Q))).extend τ hτ)).toEquiv x)
    ((canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).chargeConjTwistEquivTwist_toEquiv_inl Q x
      (canonicalSpinCStructureInl hJ hJ₂ hJ₀ hF e h₀ h₂ p) q)).trans <|
  (OrthonormalFrameLift.twistEquiv_toEquiv_inl _ _ _ _ _ _ _ x _ _).trans <| by
    rw [OrthonormalFrameLift.Equiv.refl_toEquiv, _root_.Equiv.refl_apply,
      PrincipalBundle.Equiv.extend_toEquiv_inl, PrincipalBundle.Equiv.fiberProd_toEquiv_mk,
      inverseDeterminantBundleEquivCanonicalBundle_toEquiv_inl, PrincipalBundle.Equiv.refl_toEquiv,
      _root_.Equiv.refl_apply]
    -- As above, the fibres agree by unfolding `OrthonormalFrameLift.fiberProd`.
    rfl

/-- **Taubes's isomorphism `conj (s_ω ⊗ E) ≃ s_ω ⊗ (K ⊗ E⁻¹)` in a frame**: it sends
`[[([p, 1], q), 1], h]` to `[([p, 1], [([p, 1], [q, 1]), 1]), h]` for a unitary frame `p` and a
point `q` of `Q`. Every point of `conj (s_ω ⊗ E)` has this form. -/
@[simp]
theorem chargeConjTwistEquivTwistCanonicalBundle_toEquiv_mk {x : X}
    (p : (unitaryFrameLift hJ hJ₂ hJ₀ hF).P x) (q : Q x) (h : SpinC) :
    (chargeConjTwistEquivTwistCanonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂ Q).toEquiv x
        (Extend.mk χ hχ (Extend.inl μ hμ
          (P := FiberProd (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).P Q)
          (FiberProd.mk (canonicalSpinCStructureInl hJ hJ₂ hJ₀ hF e h₀ h₂ p) q)) h) =
      Extend.mk μ hμ
        (P := FiberProd (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).P
          (Tensor Circle (canonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂) (Inverse Circle Q)))
        (FiberProd.mk (canonicalSpinCStructureInl hJ hJ₂ hJ₀ hF e h₀ h₂ p)
          (Extend.inl τ hτ (FiberProd.mk (Extend.inl κ hκ p) (Extend.inl ν hν q)))) h :=
  (congrArg ((chargeConjTwistEquivTwistCanonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂ Q).toEquiv x)
    (Extend.smul_inl χ hχ _ h).symm).trans <|
  ((chargeConjTwistEquivTwistCanonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂ Q).map_smul x _ h).trans <|
  (congrArg (op h • ·)
    (chargeConjTwistEquivTwistCanonicalBundle_toEquiv_inl hJ hJ₂ hJ₀ hF e h₀ h₂ Q p q)).trans
    (Extend.smul_inl μ hμ _ h)

/-! ### Involutivity -/

/-- The equivalence `s_ω ⊗ (K ⊗ (K ⊗ E⁻¹)⁻¹) ≃ s_ω ⊗ E` of twists of the canonical `Spinᶜ`
structure induced by the equivalence of circle bundles `K ⊗ (K ⊗ E⁻¹)⁻¹ ≃ E`
(`TauCeti.PrincipalBundle.tensorInverseTensorInverseEquiv`). It identifies the label obtained by
applying `E ↦ K ⊗ E⁻¹` twice with the original label. -/
def twistTensorInverseTensorInverseEquiv :
    ((canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).twist
        (Tensor Circle (canonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂)
          (Inverse Circle (Tensor Circle (canonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂)
            (Inverse Circle Q))))).Equiv
      ((canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).twist Q) :=
  OrthonormalFrameLift.twistEquiv μ hμ
    (spinCGroup.subtype_comp_toSpecialOrthogonal_comp_mulCircle _ _)
    spinCGroup.norm_toLp_toSpecialOrthogonal_apply
    spinCGroup.continuous_toSpecialOrthogonal_apply
    (OrthonormalFrameLift.Equiv.refl _)
    (tensorInverseTensorInverseEquiv (canonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂) Q)

/-- The equivalence `s_ω ⊗ (K ⊗ (K ⊗ E⁻¹)⁻¹) ≃ s_ω ⊗ E` is the twist of `s_ω` by
`K ⊗ (K ⊗ E⁻¹)⁻¹ ≃ E`. -/
theorem twistTensorInverseTensorInverseEquiv_def :
    twistTensorInverseTensorInverseEquiv hJ hJ₂ hJ₀ hF e h₀ h₂ Q =
      SpinCStructure.twistEquiv (OrthonormalFrameLift.Equiv.refl _)
        (tensorInverseTensorInverseEquiv (canonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂) Q) :=
  (rfl)

/-- **The equivalence `s_ω ⊗ (K ⊗ (K ⊗ E⁻¹)⁻¹) ≃ s_ω ⊗ E` at `[(y, k ⊗ [k ⊗ [q, 1], 1]), 1]`**: it
sends `[(y, k ⊗ [k ⊗ [q, 1], 1]), 1]` to `[(y, q), 1]` for points `y` of `s_ω`, `k` of `K` and `q`
of `Q`. -/
@[simp]
theorem twistTensorInverseTensorInverseEquiv_toEquiv_inl {x : X}
    (y : (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).P x)
    (k : canonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂ x) (q : Q x) :
    (twistTensorInverseTensorInverseEquiv hJ hJ₂ hJ₀ hF e h₀ h₂ Q).toEquiv x
        (Extend.inl μ hμ
          (P := FiberProd (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).P
            (Tensor Circle (canonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂)
              (Inverse Circle (Tensor Circle (canonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂)
                (Inverse Circle Q)))))
          (FiberProd.mk y (Tensor.mk Circle k (Extend.inl ν hν (Tensor.mk Circle k
            (Extend.inl ν hν q)))))) =
      Extend.inl μ hμ (P := FiberProd (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).P Q)
        (FiberProd.mk y q) := by
  refine (OrthonormalFrameLift.twistEquiv_toEquiv_inl _ _ _ _ _ _ _ x _ _).trans ?_
  rw [OrthonormalFrameLift.Equiv.refl_toEquiv, _root_.Equiv.refl_apply,
    tensorInverseTensorInverseEquiv_toEquiv_tensorMk]
  -- As above, the fibres agree by unfolding `OrthonormalFrameLift.fiberProd`.
  rfl

/-- **Taubes's isomorphism is involutive.** Applying Taubes's isomorphism
`conj (s_ω ⊗ E) ≃ s_ω ⊗ (K ⊗ E⁻¹)` twice, first charge conjugated and then for the label
`K ⊗ E⁻¹`, and reading the result through `K ⊗ (K ⊗ E⁻¹)⁻¹ ≃ E`
(`TauCeti.OrthonormalFrameBundle.twistTensorInverseTensorInverseEquiv`), gives the equivalence
`conj (conj (s_ω ⊗ E)) ≃ s_ω ⊗ E` of charge conjugation itself
(`TauCeti.SpinCStructure.chargeConjChargeConjEquiv`). In frames both send
`[[[([p, 1], q), 1], 1], 1]` to `[([p, 1], q), 1]`; since both are equivariant, they agree. -/
theorem
    chargeConj_trans_chargeConjTwistEquivTwistCanonicalBundle_trans_eq_chargeConjChargeConjEquiv :
    (chargeConjTwistEquivTwistCanonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂ Q).chargeConj.trans
        ((chargeConjTwistEquivTwistCanonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂
            (Tensor Circle (canonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂) (Inverse Circle Q))).trans
          (twistTensorInverseTensorInverseEquiv hJ hJ₂ hJ₀ hF e h₀ h₂ Q)) =
      ((canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).twist Q).chargeConjChargeConjEquiv := by
  ext x z
  obtain ⟨p⟩ := (unitaryFrameLift hJ hJ₂ hJ₀ hF).nonempty_P x
  obtain ⟨q⟩ : Nonempty (Q x) := ⟨(FiberBundle.homeomorphAt Circle Q x).symm 1⟩
  -- The point `[([p, 1], q), 1]` of `s_ω ⊗ E`.
  set y : ((canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).twist Q).P x :=
    Extend.inl μ hμ (P := FiberProd (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).P Q)
      (FiberProd.mk (canonicalSpinCStructureInl hJ hJ₂ hJ₀ hF e h₀ h₂ p) q)
  set z₀ : ((canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).twist Q).chargeConj.chargeConj.P x :=
    Extend.inl χ hχ (Extend.inl χ hχ y) with hz₀
  -- Both equivalences are equivariant, so it suffices to compare them at `[[y, 1], 1]`.
  rw [← smul_division (G := SpinC) z₀ z, PrincipalBundle.Equiv.map_smul,
    PrincipalBundle.Equiv.map_smul]
  congr 1
  -- `z₀` is `[[y, 1], 1]`, written with the canonical maps `SpinCStructure.chargeConjInl`.
  conv_rhs =>
    rw [show z₀ = ((canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).twist Q).chargeConj.chargeConjInl
        x (((canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).twist Q).chargeConjInl x y) by
      rw [SpinCStructure.chargeConjInl_def, SpinCStructure.chargeConjInl_def]; exact hz₀,
      SpinCStructure.chargeConjChargeConjEquiv_toEquiv_chargeConjInl_chargeConjInl]
  refine OrthonormalFrameLift.Equiv.trans_toEquiv_apply_of_eq _ _ ?_
    (OrthonormalFrameLift.Equiv.trans_toEquiv_apply_of_eq _ _
      (chargeConjTwistEquivTwistCanonicalBundle_toEquiv_inl hJ hJ₂ hJ₀ hF e h₀ h₂ _ p
        (Extend.inl τ hτ (FiberProd.mk (Extend.inl κ hκ p) (Extend.inl ν hν q)))) ?_)
  · -- Charge conjugating Taubes's isomorphism for `E` sends `[[y, 1], 1]` to `[𝔱 [y, 1], 1]`.
    rw [hz₀, Extend.inl_def χ hχ (Extend.inl χ hχ y)]
    refine (OrthonormalFrameLift.Equiv.chargeConj_toEquiv_mk _ x _ 1).trans ?_
    rw [← Extend.inl_def]
    exact congrArg (Extend.inl χ hχ)
      (chargeConjTwistEquivTwistCanonicalBundle_toEquiv_inl hJ hJ₂ hJ₀ hF e h₀ h₂ Q p q)
  · -- The twist by `K ⊗ (K ⊗ E⁻¹)⁻¹ ≃ E` cancels the two factors `K`.
    rw [← Tensor.mk_def, ← Tensor.mk_def]
    exact twistTensorInverseTensorInverseEquiv_toEquiv_inl hJ hJ₂ hJ₀ hF e h₀ h₂ Q _ _ q

end OrthonormalFrameBundle

end TauCeti
