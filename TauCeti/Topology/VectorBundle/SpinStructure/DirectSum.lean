/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.SpinC.BlockSum
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.DirectSum
public import TauCeti.Topology.VectorBundle.SpinStructure.ExtendDeterminant
public import TauCeti.Topology.VectorBundle.TensorProduct.Basic
import TauCeti.Topology.VectorBundle.Hom
import TauCeti.Topology.VectorBundle.OrthonormalFrame.Extension.Pullback
import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass.Additive

/-!
# Direct sums of `Spinᶜ` structures

Let `E₁` and `E₂` be real vector bundles with fibre inner products over the same base, of ranks
`m` and `n`, and let `E'` be their orthogonal direct sum: a bundle of rank `m + n` with continuous
fibrewise linear isometries `ι₁ x : E₁ x → E' x` and `ι₂ x : E₂ x → E' x` of orthogonal ranges.
`Spinᶜ` structures `s` on `E₁` and `t` on `E₂`, with principal bundles `P` and `Q`, have a **direct
sum** (`TauCeti.SpinCStructure.directSum`), a `Spinᶜ` structure on `E'`. Its principal bundle is the
extension

`(P ×_X Q) ×_{Spinᶜ(m) × Spinᶜ(n)} Spinᶜ(m + n)`

of the fibre product along the block sum `Spinᶜ(m) × Spinᶜ(n) → Spinᶜ(m + n)`
(`TauCeti.realCliffordSpinCBlockSum`), and the frame of `[(p, q), 1]` is the direct sum of the
frames of `p` and `q` (`TauCeti.SpinCStructure.frameAt_directSum_inl`).

The determinant character is multiplicative on block sums, so the determinant line of the direct sum
is the tensor product of the determinant lines
(`TauCeti.SpinCStructure.determinantLineDirectSumEquiv`), and the first Chern class is additive:

`c₁(s ⊕ t) = c₁(s) + c₁(t)`

(`TauCeti.SpinCStructure.firstChernClass_directSum`). Direct sums are functorial for equivalences
(`TauCeti.OrthonormalFrameLift.Equiv.directSumSpinC`) and commute with pullback
(`TauCeti.SpinCStructure.directSumPullbackEquiv`).

## Main definitions

* `TauCeti.SpinCStructure.directSum`: the direct sum of two `Spinᶜ` structures.
* `TauCeti.OrthonormalFrameLift.Equiv.directSumSpinC`: the direct sum of two equivalences.
* `TauCeti.SpinCStructure.directSumPullbackEquiv`: the direct sum of pullbacks is the pullback of
  the direct sum.
* `TauCeti.SpinCStructure.determinantLineDirectSumEquiv`: `L(s ⊕ t) ≃ L(s) ⊗ L(t)`.

## Main results

* `TauCeti.SpinCStructure.firstChernClass_directSum`: `c₁(s ⊕ t) = c₁(s) + c₁(t)`.
-/

public section

noncomputable section

open Bundle Module MulOpposite CliffordAlgebra TauCeti.PrincipalBundle
open scoped InnerProductSpace TensorProduct TauCeti.ModuleTopology

namespace TauCeti

section Construction

variable {X : Type*} [TopologicalSpace X]
  {F₁ : Type*} {E₁ : X → Type} [∀ x, NormedAddCommGroup (E₁ x)] [∀ x, InnerProductSpace ℝ (E₁ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)]
  {F₂ : Type*} {E₂ : X → Type} [∀ x, NormedAddCommGroup (E₂ x)] [∀ x, InnerProductSpace ℝ (E₂ x)]
  [TopologicalSpace (TotalSpace F₂ E₂)]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {E' : X → Type}
  [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℝ F' E'] {m n : ℕ}
  [NeZero m] [NeZero n]
  {ι₁ : ∀ x, E₁ x →ₗᵢ[ℝ] E' x} {ι₂ : ∀ x, E₂ x →ₗᵢ[ℝ] E' x}
  (hι : ∀ x v w, ⟪ι₁ x v, ι₂ x w⟫_ℝ = 0) (hF' : finrank ℝ F' = m + n)
  (hι₁ : Continuous fun v : TotalSpace F₁ E₁ ↦ (⟨v.proj, ι₁ v.proj v.snd⟩ : TotalSpace F' E'))
  (hι₂ : Continuous fun v : TotalSpace F₂ E₂ ↦ (⟨v.proj, ι₂ v.proj v.snd⟩ : TotalSpace F' E'))

namespace SpinCStructure

/-- The lift of the orthonormal frame bundle of `E'` along `Spinᶜ(m) × Spinᶜ(n) → SO(m + n)` on the
fibre product of the principal bundles of two `Spinᶜ` structures: their direct sum before extending
the structure group to `Spinᶜ(m + n)`. -/
@[expose] def directSumLift (s : SpinCStructure F₁ E₁ m) (t : SpinCStructure F₂ E₂ n) :
    OrthonormalFrameLift F' E' (m + n)
      (realCliffordSpinCGroupZero m × realCliffordSpinCGroupZero n)
      (((QuadraticMap.specialOrthogonalGroup (realCliffordForm (m + n) 0)).subtype.comp
        (spinCGroup.toSpecialOrthogonal (realCliffordForm (m + n) 0) _)).comp
          (realCliffordSpinCBlockSum m n)) :=
  OrthonormalFrameLift.directSum hι hF'
    (ρ₁ := (QuadraticMap.specialOrthogonalGroup (realCliffordForm m 0)).subtype.comp
      (spinCGroup.toSpecialOrthogonal (realCliffordForm m 0) _))
    (ρ₂ := (QuadraticMap.specialOrthogonalGroup (realCliffordForm n 0)).subtype.comp
      (spinCGroup.toSpecialOrthogonal (realCliffordForm n 0) _))
    (toSpecialOrthogonal_realCliffordSpinCBlockSum_append m n) hι₁ hι₂ s t

/-- **The direct sum of two `Spinᶜ` structures.** For continuous fibrewise linear isometries
`ι₁ x : E₁ x → E' x` and `ι₂ x : E₂ x → E' x` with orthogonal ranges into a bundle `E'` of rank
`m + n`, and `Spinᶜ` structures `s` on `E₁` and `t` on `E₂` with principal bundles `P` and `Q`, the
`Spinᶜ` structure on `E'` whose principal bundle is the extension of `P ×_X Q` along the block sum
`Spinᶜ(m) × Spinᶜ(n) → Spinᶜ(m + n)`, and whose frame at `[(p, q), 1]` is
`(v, w) ↦ ι₁ (φ₁ v) + ι₂ (φ₂ w)`, for the frames `φ₁` of `p` and `φ₂` of `q`. -/
@[expose] def directSum (s : SpinCStructure F₁ E₁ m) (t : SpinCStructure F₂ E₂ n) :
    SpinCStructure F' E' (m + n) :=
  (s.directSumLift hι hF' hι₁ hι₂ t).extendSpinC (realCliffordSpinCBlockSum m n)
    (continuous_realCliffordSpinCBlockSum m n) rfl

/-- The principal bundle of a direct sum of `Spinᶜ` structures is the extension of the fibre product
of their principal bundles along `Spinᶜ(m) × Spinᶜ(n) → Spinᶜ(m + n)`. -/
@[simp]
theorem directSum_P (s : SpinCStructure F₁ E₁ m) (t : SpinCStructure F₂ E₂ n) :
    (s.directSum hι hF' hι₁ hι₂ t).P =
      Extend (FiberProd s.P t.P) (realCliffordSpinCBlockSum m n)
        (continuous_realCliffordSpinCBlockSum m n) :=
  (rfl)

/-- **The frame of `[(p, q), 1]`** in a direct sum of `Spinᶜ` structures is the direct sum of the
frames of `p` and `q`. -/
@[simp]
theorem frameAt_directSum_inl (s : SpinCStructure F₁ E₁ m) (t : SpinCStructure F₂ E₂ n) {x : X}
    (p : s.P x) (q : t.P x) :
    (s.directSum hι hF' hι₁ hι₂ t).frameAt
        (Extend.inl (P := FiberProd s.P t.P) (realCliffordSpinCBlockSum m n)
          (continuous_realCliffordSpinCBlockSum m n) (FiberProd.mk p q)) =
      OrthonormalFrameBundle.directSumFrame hι hF' (s.frameAt p) (t.frameAt q) :=
  (OrthonormalFrameLift.frameAt_extend_inl (s.directSumLift hι hF' hι₁ hι₂ t) _ _ rfl
    spinCGroup.norm_toLp_toSpecialOrthogonal_apply
    spinCGroup.continuous_toSpecialOrthogonal_apply (FiberProd.mk p q)).trans
    (OrthonormalFrameLift.frameAt_directSum hι hF' _ hι₁ hι₂ s t (FiberProd.mk p q))

end SpinCStructure

namespace OrthonormalFrameLift

/-- **The direct sum of two equivalences of `Spinᶜ` structures**: equivalences `φ : s ≃ s'` and
`ψ : t ≃ t'` induce an equivalence of the direct sums, sending `[(p, q), h]` to
`[(φ p, ψ q), h]`. -/
def Equiv.directSumSpinC {s s' : SpinCStructure F₁ E₁ m} {t t' : SpinCStructure F₂ E₂ n}
    (φ : s.Equiv s') (ψ : t.Equiv t') :
    (s.directSum hι hF' hι₁ hι₂ t).Equiv (s'.directSum hι hF' hι₁ hι₂ t') :=
  (φ.directSum hι hF' (toSpecialOrthogonal_realCliffordSpinCBlockSum_append m n) hι₁ hι₂ ψ).extend
    (realCliffordSpinCBlockSum m n) (continuous_realCliffordSpinCBlockSum m n)
    (ρ' := (QuadraticMap.specialOrthogonalGroup (realCliffordForm (m + n) 0)).subtype.comp
      (spinCGroup.toSpecialOrthogonal (realCliffordForm (m + n) 0) _)) rfl
    spinCGroup.norm_toLp_toSpecialOrthogonal_apply spinCGroup.continuous_toSpecialOrthogonal_apply

/-- The direct sum of `φ` and `ψ` sends `[(p, q), 1]` to `[(φ p, ψ q), 1]`. -/
@[simp]
theorem Equiv.directSumSpinC_toEquiv_inl {s s' : SpinCStructure F₁ E₁ m}
    {t t' : SpinCStructure F₂ E₂ n} (φ : s.Equiv s') (ψ : t.Equiv t') (x : X) (p : s.P x)
    (q : t.P x) :
    (φ.directSumSpinC hι hF' hι₁ hι₂ ψ).toEquiv x
        (Extend.inl (P := FiberProd s.P t.P) (realCliffordSpinCBlockSum m n)
          (continuous_realCliffordSpinCBlockSum m n) (FiberProd.mk p q)) =
      Extend.inl (P := FiberProd s'.P t'.P) (realCliffordSpinCBlockSum m n)
        (continuous_realCliffordSpinCBlockSum m n)
          (FiberProd.mk (φ.toEquiv x p) (ψ.toEquiv x q)) :=
  ((φ.directSum hι hF' (toSpecialOrthogonal_realCliffordSpinCBlockSum_append m n) hι₁ hι₂
    ψ).extend_toEquiv_inl _ _ _ _ _ x (FiberProd.mk p q)).trans
      (congrArg (Extend.inl _ _) (φ.directSum_toEquiv_mk hι hF' _ hι₁ hι₂ ψ x p q))

/-- The direct sum of identity equivalences is the identity. -/
@[simp]
theorem Equiv.directSumSpinC_refl (s : SpinCStructure F₁ E₁ m) (t : SpinCStructure F₂ E₂ n) :
    (Equiv.refl s).directSumSpinC hι hF' hι₁ hι₂ (Equiv.refl t) =
      Equiv.refl (s.directSum hι hF' hι₁ hι₂ t) :=
  (congrArg (Equiv.extend _ _ _ _ _) (Equiv.directSum_refl hι hF' _ hι₁ hι₂ s t)).trans
    (Equiv.extend_refl _ _ _ _ _ _)

/-- The inverse of a direct sum of equivalences is the direct sum of the inverses. -/
@[simp]
theorem Equiv.directSumSpinC_symm {s s' : SpinCStructure F₁ E₁ m} {t t' : SpinCStructure F₂ E₂ n}
    (φ : s.Equiv s') (ψ : t.Equiv t') :
    φ.symm.directSumSpinC hι hF' hι₁ hι₂ ψ.symm = (φ.directSumSpinC hι hF' hι₁ hι₂ ψ).symm :=
  (congrArg (Equiv.extend _ _ _ _ _) (φ.directSum_symm hι hF' _ hι₁ hι₂ ψ)).trans
    (Equiv.extend_symm _ _ _ _ _ _)

/-- A direct sum of composites of equivalences is the composite of the direct sums. -/
@[simp]
theorem Equiv.directSumSpinC_trans {s s' s'' : SpinCStructure F₁ E₁ m}
    {t t' t'' : SpinCStructure F₂ E₂ n} (φ : s.Equiv s') (φ' : s'.Equiv s'') (ψ : t.Equiv t')
    (ψ' : t'.Equiv t'') :
    (φ.trans φ').directSumSpinC hι hF' hι₁ hι₂ (ψ.trans ψ') =
      (φ.directSumSpinC hι hF' hι₁ hι₂ ψ).trans (φ'.directSumSpinC hι hF' hι₁ hι₂ ψ') :=
  (congrArg (Equiv.extend _ _ _ _ _) (φ.directSum_trans hι hF' _ hι₁ hι₂ φ' ψ ψ')).trans
    (Equiv.extend_trans _ _ _ _ _ _ _)

end OrthonormalFrameLift

namespace SpinCStructure

variable {Y : Type*} [TopologicalSpace Y] {K : Type*} [FunLike K Y X] [ContinuousMapClass K Y X]

/-- **Direct sums of `Spinᶜ` structures commute with pullback.** For a continuous map `f : Y → X`,
the direct sum of `f^* s` and `f^* t` along the pulled-back isometries `ι₁ ∘ f` and `ι₂ ∘ f` is
equivalent to the pullback of the direct sum of `s` and `t`, by `[(p, q), h] ↦ [(p, q), h]`. -/
def directSumPullbackEquiv (s : SpinCStructure F₁ E₁ m) (t : SpinCStructure F₂ E₂ n) (f : K) :
    (SpinCStructure.directSum (E₁ := (f : Y → X) *ᵖ E₁) (E₂ := (f : Y → X) *ᵖ E₂)
        (E' := (f : Y → X) *ᵖ E') (ι₁ := fun y ↦ ι₁ (f y)) (ι₂ := fun y ↦ ι₂ (f y))
        (fun y ↦ hι (f y)) hF' (Bundle.Pullback.continuous_fiberwise (Φ := fun x ↦ ι₁ x) hι₁ f)
        (Bundle.Pullback.continuous_fiberwise (Φ := fun x ↦ ι₂ x) hι₂ f) (s.pullback f)
        (t.pullback f)).Equiv
      ((s.directSum hι hF' hι₁ hι₂ t).pullback f) :=
  ((OrthonormalFrameLift.directSumPullbackEquiv hι hF'
      (toSpecialOrthogonal_realCliffordSpinCBlockSum_append m n) hι₁ hι₂ s t f).extend
      (realCliffordSpinCBlockSum m n) (continuous_realCliffordSpinCBlockSum m n)
      (ρ' := (QuadraticMap.specialOrthogonalGroup (realCliffordForm (m + n) 0)).subtype.comp
        (spinCGroup.toSpecialOrthogonal (realCliffordForm (m + n) 0) _)) rfl
      spinCGroup.norm_toLp_toSpecialOrthogonal_apply
      spinCGroup.continuous_toSpecialOrthogonal_apply).trans
    ((s.directSumLift hι hF' hι₁ hι₂ t).extendPullbackEquiv (realCliffordSpinCBlockSum m n)
      (continuous_realCliffordSpinCBlockSum m n)
      (ρ' := (QuadraticMap.specialOrthogonalGroup (realCliffordForm (m + n) 0)).subtype.comp
        (spinCGroup.toSpecialOrthogonal (realCliffordForm (m + n) 0) _)) rfl
      spinCGroup.norm_toLp_toSpecialOrthogonal_apply
      spinCGroup.continuous_toSpecialOrthogonal_apply f)

/-- The equivalence `directSumPullbackEquiv` sends `[(p, q), 1]` to `[(p, q), 1]`. -/
-- Not `@[simp]`: `OrthonormalFrameLift.pullback_P` rewrites the left-hand side.
theorem directSumPullbackEquiv_toEquiv_inl (s : SpinCStructure F₁ E₁ m)
    (t : SpinCStructure F₂ E₂ n) (f : K) (y : Y) (p : s.P (f y)) (q : t.P (f y)) :
    (s.directSumPullbackEquiv hι hF' hι₁ hι₂ t f).toEquiv y
        (Extend.inl (P := FiberProd ((f : Y → X) *ᵖ s.P) ((f : Y → X) *ᵖ t.P))
          (realCliffordSpinCBlockSum m n) (continuous_realCliffordSpinCBlockSum m n)
          (FiberProd.mk (P := (f : Y → X) *ᵖ s.P) (Q := (f : Y → X) *ᵖ t.P) p q)) =
      Extend.inl (P := FiberProd s.P t.P) (realCliffordSpinCBlockSum m n)
        (continuous_realCliffordSpinCBlockSum m n) (FiberProd.mk p q) :=
  OrthonormalFrameLift.Equiv.trans_toEquiv_apply_of_eq _ _
    ((OrthonormalFrameLift.Equiv.extend_toEquiv_inl ..).trans
      (congrArg (Extend.inl _ _)
        (OrthonormalFrameLift.directSumPullbackEquiv_toEquiv_mk hι hF' _ hι₁ hι₂ s t f y p q)))
    (OrthonormalFrameLift.extendPullbackEquiv_toEquiv_inl ..)

end SpinCStructure

end Construction

/-! ### The determinant line and the first Chern class -/

namespace SpinCStructure

section DeterminantLine

variable {X : Type} [TopologicalSpace X] {m n : ℕ} [NeZero m] [NeZero n]
  (P : X → Type) [TopologicalSpace (TotalSpace (realCliffordSpinCGroupZero m) P)]
  [∀ x, TopologicalSpace (P x)] [FiberBundle (realCliffordSpinCGroupZero m) P]
  [∀ x, MulAction (realCliffordSpinCGroupZero m)ᵐᵒᵖ (P x)]
  [PrincipalBundle (realCliffordSpinCGroupZero m) P]
  (Q : X → Type) [TopologicalSpace (TotalSpace (realCliffordSpinCGroupZero n) Q)]
  [∀ x, TopologicalSpace (Q x)] [FiberBundle (realCliffordSpinCGroupZero n) Q]
  [∀ x, MulAction (realCliffordSpinCGroupZero n)ᵐᵒᵖ (Q x)]
  [PrincipalBundle (realCliffordSpinCGroupZero n) Q]

/-- The determinant model of the block sum. -/
local notation "Λ[" m ", " n "]" =>
  LiftDeterminantModel (realCliffordSpinCBlockSumContinuousMonoidHom m n)

variable {P Q} in
/-- The line associated to a fibre product by the determinant of the block sum, compared in the
frames `(p₀, q₀)`, `p₀` and `q₀` with the tensor product of the two determinant lines:
`[(p₀, q₀), w] ↦ [p₀, 1] ⊗ [q₀, w]`. -/
private def blockSumLineLinearEquiv {x : X} (p₀ : P x) (q₀ : Q x) :
    AssociatedBundle (realCliffordSpinCGroupZero m × realCliffordSpinCGroupZero n)
        (FiberProd P Q) Λ[m, n] x ≃ₗ[ℂ]
      AssociatedBundle (realCliffordSpinCGroupZero m) P (DeterminantModel m) x ⊗[ℂ]
        AssociatedBundle (realCliffordSpinCGroupZero n) Q (DeterminantModel n) x :=
  (AssociatedBundle.mkContinuousLinearEquiv ℂ
      (realCliffordSpinCGroupZero m × realCliffordSpinCGroupZero n)
      (F := Λ[m, n]) (FiberProd.mk p₀ q₀)).symm.toLinearEquiv ≪≫ₗ
    LiftDeterminantModel.toComplex.toLinearEquiv ≪≫ₗ (TensorProduct.lid ℂ ℂ).symm ≪≫ₗ
    TensorProduct.congr
      (DeterminantModel.toComplex.symm.toLinearEquiv ≪≫ₗ
        (AssociatedBundle.mkContinuousLinearEquiv ℂ (realCliffordSpinCGroupZero m)
          (F := DeterminantModel m) p₀).toLinearEquiv)
      (DeterminantModel.toComplex.symm.toLinearEquiv ≪≫ₗ
        (AssociatedBundle.mkContinuousLinearEquiv ℂ (realCliffordSpinCGroupZero n)
          (F := DeterminantModel n) q₀).toLinearEquiv)

variable {P Q} in
/-- The comparison in its reference frames. -/
private theorem blockSumLineLinearEquiv_mk_self {x : X} (p₀ : P x) (q₀ : Q x)
    (w : Λ[m, n]) :
    blockSumLineLinearEquiv p₀ q₀
        (AssociatedBundle.mk (realCliffordSpinCGroupZero m × realCliffordSpinCGroupZero n)
          (FiberProd.mk p₀ q₀) w) =
      AssociatedBundle.mk (realCliffordSpinCGroupZero m) p₀ (DeterminantModel.toComplex.symm 1)
        ⊗ₜ[ℂ] AssociatedBundle.mk (realCliffordSpinCGroupZero n) q₀
          (DeterminantModel.toComplex.symm (LiftDeterminantModel.toComplex w)) := by
  simp [blockSumLineLinearEquiv, AssociatedBundle.mkContinuousLinearEquiv_symm_apply_mk]

/-- Moving the frame by `g` multiplies a class in a determinant line by `det g`:
`[r g, c] = det g • [r, c]`. -/
private theorem associatedBundleMk_toComplex_symm {k : ℕ} [NeZero k] {R : X → Type}
    [TopologicalSpace (TotalSpace (realCliffordSpinCGroupZero k) R)]
    [∀ x, TopologicalSpace (R x)] [FiberBundle (realCliffordSpinCGroupZero k) R]
    [∀ x, MulAction (realCliffordSpinCGroupZero k)ᵐᵒᵖ (R x)]
    [PrincipalBundle (realCliffordSpinCGroupZero k) R] {x : X} (r : R x)
    (g : realCliffordSpinCGroupZero k) (c : ℂ) :
    AssociatedBundle.mk (realCliffordSpinCGroupZero k) (op g • r)
        (DeterminantModel.toComplex.symm c : DeterminantModel k) =
      (spinCGroup.det _ _ g : ℂ) • AssociatedBundle.mk (realCliffordSpinCGroupZero k) r
        (DeterminantModel.toComplex.symm c : DeterminantModel k) := by
  rw [AssociatedBundle.mk_smul, ← AssociatedBundle.mk_smul_scalar]
  congr 1

variable {P Q} in
/-- The comparison in every frame, whatever its reference frames:
`[(p, q), w] ↦ [p, 1] ⊗ [q, w]`. -/
private theorem blockSumLineLinearEquiv_mk {x : X} (p₀ p : P x) (q₀ q : Q x)
    (w : Λ[m, n]) :
    blockSumLineLinearEquiv p₀ q₀
        (AssociatedBundle.mk (realCliffordSpinCGroupZero m × realCliffordSpinCGroupZero n)
          (FiberProd.mk p q) w) =
      AssociatedBundle.mk (realCliffordSpinCGroupZero m) p (DeterminantModel.toComplex.symm 1)
        ⊗ₜ[ℂ] AssociatedBundle.mk (realCliffordSpinCGroupZero n) q
          (DeterminantModel.toComplex.symm (LiftDeterminantModel.toComplex w)) := by
  -- Write `(p, q) = (p₀, q₀) • (g, h)`; then `[(p, q), w] = [(p₀, q₀), det g det h w]`.
  obtain ⟨g, rfl⟩ : ∃ g, op g • p₀ = p :=
    ⟨_, smul_division (G := realCliffordSpinCGroupZero m) p₀ p⟩
  obtain ⟨h, rfl⟩ : ∃ h, op h • q₀ = q :=
    ⟨_, smul_division (G := realCliffordSpinCGroupZero n) q₀ q⟩
  rw [← FiberProd.op_smul_mk, AssociatedBundle.mk_smul, blockSumLineLinearEquiv_mk_self,
    LiftDeterminantModel.toComplex_smul, associatedBundleMk_toComplex_symm,
    associatedBundleMk_toComplex_symm, realCliffordSpinCBlockSumContinuousMonoidHom_apply,
    det_realCliffordSpinCBlockSum, Circle.coe_mul, ← smul_eq_mul, map_smul,
    AssociatedBundle.mk_smul_scalar, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
    ← TensorProduct.smul_tmul', smul_smul, mul_comm]

/-- **The line associated to a fibre product by the determinant of the block sum** is the tensor
product of the determinant lines: `[(p, q), w] ↦ [p, 1] ⊗ [q, w]`. -/
private def blockSumLineEquiv (x : X) :
    AssociatedBundle (realCliffordSpinCGroupZero m × realCliffordSpinCGroupZero n)
        (FiberProd P Q) Λ[m, n] x ≃L[ℂ]
      AssociatedBundle (realCliffordSpinCGroupZero m) P (DeterminantModel m) x ⊗[ℂ]
        AssociatedBundle (realCliffordSpinCGroupZero n) Q (DeterminantModel n) x :=
  (blockSumLineLinearEquiv
    ((FiberBundle.homeomorphAt (realCliffordSpinCGroupZero m) P x).symm 1)
    ((FiberBundle.homeomorphAt (realCliffordSpinCGroupZero n) Q x).symm
      1)).toContinuousLinearEquivOfIsModuleTopology

private theorem blockSumLineEquiv_mk {x : X} (p : P x) (q : Q x) (w : Λ[m, n]) :
    blockSumLineEquiv P Q x
        (AssociatedBundle.mk (realCliffordSpinCGroupZero m × realCliffordSpinCGroupZero n)
          (FiberProd.mk p q) w) =
      AssociatedBundle.mk (realCliffordSpinCGroupZero m) p (DeterminantModel.toComplex.symm 1)
        ⊗ₜ[ℂ] AssociatedBundle.mk (realCliffordSpinCGroupZero n) q
          (DeterminantModel.toComplex.symm (LiftDeterminantModel.toComplex w)) :=
  (congrFun (LinearEquiv.coe_toContinuousLinearEquivOfIsModuleTopology _) _).trans
    (blockSumLineLinearEquiv_mk _ p _ q w)

private theorem continuous_blockSumLineEquiv :
    Continuous fun v : TotalSpace Λ[m, n]
        (AssociatedBundle (realCliffordSpinCGroupZero m × realCliffordSpinCGroupZero n)
          (FiberProd P Q) Λ[m, n]) ↦
      TotalSpace.mk' (ProjectiveTensor ℂ (DeterminantModel m) (DeterminantModel n))
        (E := fun x ↦ AssociatedBundle (realCliffordSpinCGroupZero m) P (DeterminantModel m) x
          ⊗[ℂ] AssociatedBundle (realCliffordSpinCGroupZero n) Q (DeterminantModel n) x)
        v.proj (blockSumLineEquiv P Q v.proj v.snd) := by
  -- On `(P ×_X Q) × ℂ` the comparison is `((p, q), w) ↦ [p, 1] ⊗ [q, w]`.
  refine (AssociatedBundle.isOpenQuotientMap_totalSpaceMk_mk
    (realCliffordSpinCGroupZero m × realCliffordSpinCGroupZero n) (FiberProd P Q)
    Λ[m, n]).continuous_comp_iff.1 ?_
  have h₁ : Continuous fun y : TotalSpace (realCliffordSpinCGroupZero m ×
      realCliffordSpinCGroupZero n) (FiberProd P Q) × Λ[m, n] ↦
      TotalSpace.mk' (DeterminantModel m)
        (E := AssociatedBundle (realCliffordSpinCGroupZero m) P (DeterminantModel m)) y.1.proj
        (AssociatedBundle.mk (realCliffordSpinCGroupZero m) y.1.snd.fst
          (DeterminantModel.toComplex.symm 1)) :=
    (FiberProd.continuous_totalSpaceMk_fst.comp continuous_fst).totalSpaceMk_associatedBundleMk
      continuous_const
  have h₂ : Continuous fun y : TotalSpace (realCliffordSpinCGroupZero m ×
      realCliffordSpinCGroupZero n) (FiberProd P Q) × Λ[m, n] ↦
      TotalSpace.mk' (DeterminantModel n)
        (E := AssociatedBundle (realCliffordSpinCGroupZero n) Q (DeterminantModel n)) y.1.proj
        (AssociatedBundle.mk (realCliffordSpinCGroupZero n) y.1.snd.snd
          (DeterminantModel.toComplex.symm (LiftDeterminantModel.toComplex y.2))) :=
    (FiberProd.continuous_totalSpaceMk_snd.comp continuous_fst).totalSpaceMk_associatedBundleMk
      (DeterminantModel.toComplex.symm.continuous.comp
        (LiftDeterminantModel.toComplex.continuous.comp continuous_snd))
  exact (h₁.tmul_section h₂).congr fun y ↦
    congrArg (TotalSpace.mk _) (blockSumLineEquiv_mk P Q y.1.snd.fst y.1.snd.snd y.2).symm

end DeterminantLine

section FirstChernClass

variable {X : Type} [TopologicalSpace X]
  {F₁ : Type*} {E₁ : X → Type} [∀ x, NormedAddCommGroup (E₁ x)] [∀ x, InnerProductSpace ℝ (E₁ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)]
  {F₂ : Type*} {E₂ : X → Type} [∀ x, NormedAddCommGroup (E₂ x)] [∀ x, InnerProductSpace ℝ (E₂ x)]
  [TopologicalSpace (TotalSpace F₂ E₂)]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {E' : X → Type}
  [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℝ F' E'] {m n : ℕ}
  [NeZero m] [NeZero n]
  {ι₁ : ∀ x, E₁ x →ₗᵢ[ℝ] E' x} {ι₂ : ∀ x, E₂ x →ₗᵢ[ℝ] E' x}
  (hι : ∀ x v w, ⟪ι₁ x v, ι₂ x w⟫_ℝ = 0) (hF' : finrank ℝ F' = m + n)
  (hι₁ : Continuous fun v : TotalSpace F₁ E₁ ↦ (⟨v.proj, ι₁ v.proj v.snd⟩ : TotalSpace F' E'))
  (hι₂ : Continuous fun v : TotalSpace F₂ E₂ ↦ (⟨v.proj, ι₂ v.proj v.snd⟩ : TotalSpace F' E'))
  (s : SpinCStructure F₁ E₁ m) (t : SpinCStructure F₂ E₂ n)

/-- **The determinant line of a direct sum of `Spinᶜ` structures** is the tensor product of the
determinant lines,

`L(s ⊕ t)_x ≃ L(s)_x ⊗ L(t)_x`,  `[[(p, q), 1], w] ↦ [p, 1] ⊗ [q, w]`

(`TauCeti.SpinCStructure.determinantLineDirectSumEquiv_mk_inl`), since the determinant character is
multiplicative on block sums. Its forward map is continuous on total spaces
(`TauCeti.SpinCStructure.continuous_determinantLineDirectSumEquiv`). -/
def determinantLineDirectSumEquiv (x : X) :
    (s.directSum hι hF' hι₁ hι₂ t).determinantLine x ≃L[ℂ]
      s.determinantLine x ⊗[ℂ] t.determinantLine x :=
  ((s.directSumLift hι hF' hι₁ hι₂ t).determinantLineExtendSpinCEquiv
    (realCliffordSpinCBlockSumContinuousMonoidHom m n) rfl x).trans (blockSumLineEquiv s.P t.P x)

/-- **The comparison of determinant lines at `[(p, q), 1]`**:
`[[(p, q), 1], w] ↦ [p, 1] ⊗ [q, w]`. -/
@[simp]
theorem determinantLineDirectSumEquiv_mk_inl {x : X} (p : s.P x) (q : t.P x)
    (w : DeterminantModel (m + n)) :
    s.determinantLineDirectSumEquiv hι hF' hι₁ hι₂ t x
        (AssociatedBundle.mk (realCliffordSpinCGroupZero (m + n))
          (Extend.inl (P := FiberProd s.P t.P) (realCliffordSpinCBlockSum m n)
            (continuous_realCliffordSpinCBlockSum m n) (FiberProd.mk p q)) w) =
      AssociatedBundle.mk (realCliffordSpinCGroupZero m) p (DeterminantModel.toComplex.symm 1)
        ⊗ₜ[ℂ] AssociatedBundle.mk (realCliffordSpinCGroupZero n) q
          (DeterminantModel.toComplex.symm (DeterminantModel.toComplex w)) :=
  (congrArg (blockSumLineEquiv s.P t.P x)
    ((s.directSumLift hι hF' hι₁ hι₂ t).determinantLineExtendSpinCEquiv_mk_inl
      (realCliffordSpinCBlockSumContinuousMonoidHom m n) rfl (FiberProd.mk p q) w)).trans
    ((blockSumLineEquiv_mk s.P t.P p q _).trans
      (by rw [LiftDeterminantModel.toComplex_ofDeterminantModel]))

/-- **The inverse comparison of determinant lines on pure tensors**:
`[p, a] ⊗ [q, b] ↦ [[(p, q), 1], a b]`. -/
@[simp]
theorem determinantLineDirectSumEquiv_symm_tmul {x : X} (p : s.P x) (q : t.P x)
    (a : DeterminantModel m) (b : DeterminantModel n) :
    (s.determinantLineDirectSumEquiv hι hF' hι₁ hι₂ t x).symm
        (AssociatedBundle.mk (realCliffordSpinCGroupZero m) p a ⊗ₜ[ℂ]
          AssociatedBundle.mk (realCliffordSpinCGroupZero n) q b) =
      AssociatedBundle.mk (realCliffordSpinCGroupZero (m + n))
        (Extend.inl (P := FiberProd s.P t.P) (realCliffordSpinCBlockSum m n)
          (continuous_realCliffordSpinCBlockSum m n) (FiberProd.mk p q))
        (DeterminantModel.toComplex.symm
          (DeterminantModel.toComplex a * DeterminantModel.toComplex b)) := by
  refine (ContinuousLinearEquiv.symm_apply_eq _).2
    ((?_ : _ = _).trans (determinantLineDirectSumEquiv_mk_inl hι hF' hι₁ hι₂ s t p q _).symm)
  -- `[p, a] = a [p, 1]`, and the scalar `a` moves across the tensor product.
  have ha : a = DeterminantModel.toComplex a • DeterminantModel.toComplex.symm 1 :=
    DeterminantModel.toComplex.injective (by simp)
  conv_lhs => rw [ha]
  rw [AssociatedBundle.mk_smul_scalar, TensorProduct.smul_tmul, ← AssociatedBundle.mk_smul_scalar]
  congr 2
  exact DeterminantModel.toComplex.injective (by simp)

/-- **The comparison of determinant lines is continuous** on total spaces. -/
theorem continuous_determinantLineDirectSumEquiv :
    Continuous fun v : TotalSpace (DeterminantModel (m + n))
        (s.directSum hι hF' hι₁ hι₂ t).determinantLine ↦
      TotalSpace.mk' (ProjectiveTensor ℂ (DeterminantModel m) (DeterminantModel n))
        (E := fun x ↦ s.determinantLine x ⊗[ℂ] t.determinantLine x) v.proj
        (s.determinantLineDirectSumEquiv hι hF' hι₁ hι₂ t v.proj v.snd) :=
  (continuous_blockSumLineEquiv s.P t.P).comp
    ((s.directSumLift hι hF' hι₁ hι₂ t).continuous_determinantLineExtendSpinCEquiv
      (realCliffordSpinCBlockSumContinuousMonoidHom m n) rfl)

/-- **The first Chern class of a direct sum of `Spinᶜ` structures** is the sum of the first Chern
classes: `c₁(s ⊕ t) = c₁(s) + c₁(t)`. -/
@[simp]
theorem firstChernClass_directSum :
    (s.directSum hι hF' hι₁ hι₂ t).firstChernClass = s.firstChernClass + t.firstChernClass := by
  rw [firstChernClass_def, firstChernClass_def, firstChernClass_def,
    ← firstChernClass_eq_lineFirstChernClass, ← firstChernClass_eq_lineFirstChernClass,
    ← firstChernClass_eq_lineFirstChernClass,
    firstChernClass_eq_of_fiberwise (s.continuous_determinantLineDirectSumEquiv hι hF' hι₁ hι₂ t),
    firstChernClass_tensorProduct_eq_add (DeterminantModel.finrank_eq_one m)
      (DeterminantModel.finrank_eq_one n)]

end FirstChernClass

end SpinCStructure

end TauCeti
