/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Real.Stabilization.Basic
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.DirectSum
public import TauCeti.Topology.VectorBundle.SpinStructure.Basic
import TauCeti.Topology.VectorBundle.OrthonormalFrame.Extension.Pullback

/-!
# Direct sums of Spin structures

Let `E₁` and `E₂` be real vector bundles with fibre inner products over the same base, of ranks
`m` and `n`, and let `E'` be their orthogonal direct sum: a bundle of rank `m + n` with continuous
fibrewise linear isometries `ι₁ x : E₁ x → E' x` and `ι₂ x : E₂ x → E' x` of orthogonal ranges.
Spin structures `s` on `E₁` and `t` on `E₂`, with principal bundles `P` and `Q`, have a **direct
sum** (`TauCeti.SpinStructure.directSum`), a Spin structure on `E'`. Its principal bundle is the
extension

`(P ×_X Q) ×_{Spin(m) × Spin(n)} Spin(m + n)`

of the fibre product along the block sum `Spin(m) × Spin(n) → Spin(m + n)`
(`TauCeti.realCliffordSpinBlockSum`), and the frame of `[(p, q), 1]` is the direct sum of
the frames of `p` and `q` (`TauCeti.SpinStructure.frameAt_directSum_inl`). For `m, n ≥ 1` the
kernel of the block sum is `{(1, 1), (-1, -1)}` (`TauCeti.ker_realCliffordSpinBlockSum`),
so this is the extension along `(Spin(m) × Spin(n)) / {±(1, 1)} → Spin(m + n)`.

Direct sums are functorial for equivalences (`TauCeti.OrthonormalFrameLift.Equiv.directSumSpin`)
and commute with pullback (`TauCeti.SpinStructure.directSumPullbackEquiv`). The construction is
the one of the direct sum of `Spinᶜ` structures (`TauCeti.SpinCStructure.directSum`), with the
block sum of Spin groups in place of that of `Spinᶜ` groups.

## Main definitions

* `TauCeti.SpinStructure.directSum`: the direct sum of two Spin structures.
* `TauCeti.OrthonormalFrameLift.Equiv.directSumSpin`: the direct sum of two equivalences.
* `TauCeti.SpinStructure.directSumPullbackEquiv`: the direct sum of pullbacks is the pullback of
  the direct sum.

## Main results

* `TauCeti.SpinStructure.frameAt_directSum_inl`: the frame of `[(p, q), 1]` is the direct sum of
  the frames of `p` and `q`.

## References

* H. B. Lawson, M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989, Chapter II,
  §1.
* R. C. Kirby, *The topology of 4-manifolds*, Lecture Notes in Mathematics 1374, Springer, 1989,
  Chapter IV.
-/

public section

noncomputable section

open Bundle Module MulOpposite CliffordAlgebra TauCeti.PrincipalBundle
open scoped InnerProductSpace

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
  [NeZero (m + n)]
  {ι₁ : ∀ x, E₁ x →ₗᵢ[ℝ] E' x} {ι₂ : ∀ x, E₂ x →ₗᵢ[ℝ] E' x}
  (hι : ∀ x v w, ⟪ι₁ x v, ι₂ x w⟫_ℝ = 0) (hF' : finrank ℝ F' = m + n)
  (hι₁ : Continuous fun v : TotalSpace F₁ E₁ ↦ (⟨v.proj, ι₁ v.proj v.snd⟩ : TotalSpace F' E'))
  (hι₂ : Continuous fun v : TotalSpace F₂ E₂ ↦ (⟨v.proj, ι₂ v.proj v.snd⟩ : TotalSpace F' E'))

/-- The vector action of `Spin(m + n)` preserves the Euclidean norm of `ℝᵐ⁺ⁿ`. -/
local notation "hn" => fun g v ↦
  CliffordAlgebra.norm_toLp_specialOrthogonalGroup_realCliffordForm_apply (m + n)
    (spinToSpecialOrthogonal (realCliffordForm (m + n) 0) g) v

/-- The vector action of `Spin(m + n)` on a fixed vector is continuous in the group element. -/
local notation "hc" => fun v ↦ Continuous.comp
  (CliffordAlgebra.continuous_specialOrthogonalGroup_realCliffordForm_apply (m + n) v)
  (continuous_spinToSpecialOrthogonal_pi (realCliffordForm (m + n) 0))

namespace SpinStructure

/-- The lift of the orthonormal frame bundle of `E'` along `Spin(m) × Spin(n) → SO(m + n)` on the
fibre product of the principal bundles of two Spin structures: their direct sum before extending
the structure group to `Spin(m + n)`. -/
@[expose] def directSumLift (s : SpinStructure F₁ E₁ m) (t : SpinStructure F₂ E₂ n) :
    OrthonormalFrameLift F' E' (m + n)
      (realCliffordSpinGroupZero m × realCliffordSpinGroupZero n)
      (((QuadraticMap.specialOrthogonalGroup (realCliffordForm (m + n) 0)).subtype.comp
        (spinToSpecialOrthogonal (realCliffordForm (m + n) 0))).comp
          (realCliffordSpinBlockSum m n)) :=
  OrthonormalFrameLift.directSum hι hF'
    (ρ₁ := (QuadraticMap.specialOrthogonalGroup (realCliffordForm m 0)).subtype.comp
      (spinToSpecialOrthogonal (realCliffordForm m 0)))
    (ρ₂ := (QuadraticMap.specialOrthogonalGroup (realCliffordForm n 0)).subtype.comp
      (spinToSpecialOrthogonal (realCliffordForm n 0)))
    (fun g v w ↦ by simp) hι₁ hι₂ s t

/-- **The direct sum of two Spin structures.** For continuous fibrewise linear isometries
`ι₁ x : E₁ x → E' x` and `ι₂ x : E₂ x → E' x` with orthogonal ranges into a bundle `E'` of rank
`m + n`, and Spin structures `s` on `E₁` and `t` on `E₂` with principal bundles `P` and `Q`, the
Spin structure on `E'` whose principal bundle is the extension of `P ×_X Q` along the block sum
`Spin(m) × Spin(n) → Spin(m + n)`, and whose frame at `[(p, q), 1]` is
`(v, w) ↦ ι₁ (φ₁ v) + ι₂ (φ₂ w)`, for the frames `φ₁` of `p` and `φ₂` of `q`. -/
@[expose] def directSum (s : SpinStructure F₁ E₁ m) (t : SpinStructure F₂ E₂ n) :
    SpinStructure F' E' (m + n) :=
  (s.directSumLift hι hF' hι₁ hι₂ t).extend (realCliffordSpinBlockSum m n)
    (continuous_realCliffordSpinBlockSum m n) rfl hn hc

/-- The principal bundle of a direct sum of Spin structures is the extension of the fibre product
of their principal bundles along `Spin(m) × Spin(n) → Spin(m + n)`. -/
@[simp]
theorem directSum_P (s : SpinStructure F₁ E₁ m) (t : SpinStructure F₂ E₂ n) :
    (s.directSum hι hF' hι₁ hι₂ t).P =
      Extend (FiberProd s.P t.P) (realCliffordSpinBlockSum m n)
        (continuous_realCliffordSpinBlockSum m n) :=
  (rfl)

/-- **The frame of `[(p, q), 1]`** in a direct sum of Spin structures is the direct sum of the
frames of `p` and `q`. -/
@[simp]
theorem frameAt_directSum_inl (s : SpinStructure F₁ E₁ m) (t : SpinStructure F₂ E₂ n) {x : X}
    (p : s.P x) (q : t.P x) :
    (s.directSum hι hF' hι₁ hι₂ t).frameAt
        (Extend.inl (P := FiberProd s.P t.P) (realCliffordSpinBlockSum m n)
          (continuous_realCliffordSpinBlockSum m n) (FiberProd.mk p q)) =
      OrthonormalFrameBundle.directSumFrame hι hF' (s.frameAt p) (t.frameAt q) :=
  (OrthonormalFrameLift.frameAt_extend_inl (s.directSumLift hι hF' hι₁ hι₂ t) _ _ rfl hn hc
    (FiberProd.mk p q)).trans
    (OrthonormalFrameLift.frameAt_directSum hι hF' _ hι₁ hι₂ s t (FiberProd.mk p q))

end SpinStructure

namespace OrthonormalFrameLift

/-- **The direct sum of two equivalences of Spin structures**: equivalences `φ : s ≃ s'` and
`ψ : t ≃ t'` induce an equivalence of the direct sums, sending `[(p, q), h]` to
`[(φ p, ψ q), h]`. -/
def Equiv.directSumSpin {s s' : SpinStructure F₁ E₁ m} {t t' : SpinStructure F₂ E₂ n}
    (φ : s.Equiv s') (ψ : t.Equiv t') :
    (s.directSum hι hF' hι₁ hι₂ t).Equiv (s'.directSum hι hF' hι₁ hι₂ t') :=
  (φ.directSum hι hF' (fun g v w ↦ by simp) hι₁ hι₂ ψ).extend (realCliffordSpinBlockSum m n)
    (continuous_realCliffordSpinBlockSum m n)
    (ρ' := (QuadraticMap.specialOrthogonalGroup (realCliffordForm (m + n) 0)).subtype.comp
      (spinToSpecialOrthogonal (realCliffordForm (m + n) 0))) rfl hn hc

/-- The direct sum of `φ` and `ψ` sends `[(p, q), 1]` to `[(φ p, ψ q), 1]`. -/
@[simp]
theorem Equiv.directSumSpin_toEquiv_inl {s s' : SpinStructure F₁ E₁ m}
    {t t' : SpinStructure F₂ E₂ n} (φ : s.Equiv s') (ψ : t.Equiv t') (x : X) (p : s.P x)
    (q : t.P x) :
    (φ.directSumSpin hι hF' hι₁ hι₂ ψ).toEquiv x
        (Extend.inl (P := FiberProd s.P t.P) (realCliffordSpinBlockSum m n)
          (continuous_realCliffordSpinBlockSum m n) (FiberProd.mk p q)) =
      Extend.inl (P := FiberProd s'.P t'.P) (realCliffordSpinBlockSum m n)
        (continuous_realCliffordSpinBlockSum m n)
          (FiberProd.mk (φ.toEquiv x p) (ψ.toEquiv x q)) :=
  ((φ.directSum hι hF' _ hι₁ hι₂ ψ).extend_toEquiv_inl _ _ _ _ _ x (FiberProd.mk p q)).trans
    (congrArg (Extend.inl _ _) (φ.directSum_toEquiv_mk hι hF' _ hι₁ hι₂ ψ x p q))

/-- The direct sum of identity equivalences is the identity. -/
@[simp]
theorem Equiv.directSumSpin_refl (s : SpinStructure F₁ E₁ m) (t : SpinStructure F₂ E₂ n) :
    (Equiv.refl s).directSumSpin hι hF' hι₁ hι₂ (Equiv.refl t) =
      Equiv.refl (s.directSum hι hF' hι₁ hι₂ t) :=
  (congrArg (Equiv.extend _ _ _ _ _) (Equiv.directSum_refl hι hF' _ hι₁ hι₂ s t)).trans
    (Equiv.extend_refl _ _ _ _ _ _)

/-- The inverse of a direct sum of equivalences is the direct sum of the inverses. -/
@[simp]
theorem Equiv.directSumSpin_symm {s s' : SpinStructure F₁ E₁ m} {t t' : SpinStructure F₂ E₂ n}
    (φ : s.Equiv s') (ψ : t.Equiv t') :
    φ.symm.directSumSpin hι hF' hι₁ hι₂ ψ.symm = (φ.directSumSpin hι hF' hι₁ hι₂ ψ).symm :=
  (congrArg (Equiv.extend _ _ _ _ _) (φ.directSum_symm hι hF' _ hι₁ hι₂ ψ)).trans
    (Equiv.extend_symm _ _ _ _ _ _)

/-- A direct sum of composites of equivalences is the composite of the direct sums. -/
@[simp]
theorem Equiv.directSumSpin_trans {s s' s'' : SpinStructure F₁ E₁ m}
    {t t' t'' : SpinStructure F₂ E₂ n} (φ : s.Equiv s') (φ' : s'.Equiv s'') (ψ : t.Equiv t')
    (ψ' : t'.Equiv t'') :
    (φ.trans φ').directSumSpin hι hF' hι₁ hι₂ (ψ.trans ψ') =
      (φ.directSumSpin hι hF' hι₁ hι₂ ψ).trans (φ'.directSumSpin hι hF' hι₁ hι₂ ψ') :=
  (congrArg (Equiv.extend _ _ _ _ _) (φ.directSum_trans hι hF' _ hι₁ hι₂ φ' ψ ψ')).trans
    (Equiv.extend_trans _ _ _ _ _ _ _)

end OrthonormalFrameLift

namespace SpinStructure

variable {Y : Type*} [TopologicalSpace Y] {K : Type*} [FunLike K Y X] [ContinuousMapClass K Y X]

/-- **Direct sums of Spin structures commute with pullback.** For a continuous map `f : Y → X`,
the direct sum of `f^* s` and `f^* t` along the pulled-back isometries `ι₁ ∘ f` and `ι₂ ∘ f` is
equivalent to the pullback of the direct sum of `s` and `t`, by `[(p, q), h] ↦ [(p, q), h]`. -/
def directSumPullbackEquiv (s : SpinStructure F₁ E₁ m) (t : SpinStructure F₂ E₂ n) (f : K) :
    (SpinStructure.directSum (E₁ := (f : Y → X) *ᵖ E₁) (E₂ := (f : Y → X) *ᵖ E₂)
        (E' := (f : Y → X) *ᵖ E') (ι₁ := fun y ↦ ι₁ (f y)) (ι₂ := fun y ↦ ι₂ (f y))
        (fun y ↦ hι (f y)) hF' (Bundle.Pullback.continuous_fiberwise (Φ := fun x ↦ ι₁ x) hι₁ f)
        (Bundle.Pullback.continuous_fiberwise (Φ := fun x ↦ ι₂ x) hι₂ f) (s.pullback f)
        (t.pullback f)).Equiv
      ((s.directSum hι hF' hι₁ hι₂ t).pullback f) :=
  ((OrthonormalFrameLift.directSumPullbackEquiv hι hF' (fun g v w ↦ by simp) hι₁ hι₂ s t f).extend
      (realCliffordSpinBlockSum m n) (continuous_realCliffordSpinBlockSum m n)
      (ρ' := (QuadraticMap.specialOrthogonalGroup (realCliffordForm (m + n) 0)).subtype.comp
        (spinToSpecialOrthogonal (realCliffordForm (m + n) 0))) rfl hn hc).trans
    ((s.directSumLift hι hF' hι₁ hι₂ t).extendPullbackEquiv (realCliffordSpinBlockSum m n)
      (continuous_realCliffordSpinBlockSum m n)
      (ρ' := (QuadraticMap.specialOrthogonalGroup (realCliffordForm (m + n) 0)).subtype.comp
        (spinToSpecialOrthogonal (realCliffordForm (m + n) 0))) rfl hn hc f)

/-- The equivalence `directSumPullbackEquiv` sends `[(p, q), 1]` to `[(p, q), 1]`. -/
-- Not `@[simp]`: `OrthonormalFrameLift.pullback_P` rewrites the left-hand side.
theorem directSumPullbackEquiv_toEquiv_inl (s : SpinStructure F₁ E₁ m)
    (t : SpinStructure F₂ E₂ n) (f : K) (y : Y) (p : s.P (f y)) (q : t.P (f y)) :
    (s.directSumPullbackEquiv hι hF' hι₁ hι₂ t f).toEquiv y
        (Extend.inl (P := FiberProd ((f : Y → X) *ᵖ s.P) ((f : Y → X) *ᵖ t.P))
          (realCliffordSpinBlockSum m n) (continuous_realCliffordSpinBlockSum m n)
          (FiberProd.mk (P := (f : Y → X) *ᵖ s.P) (Q := (f : Y → X) *ᵖ t.P) p q)) =
      Extend.inl (P := FiberProd s.P t.P) (realCliffordSpinBlockSum m n)
        (continuous_realCliffordSpinBlockSum m n) (FiberProd.mk p q) :=
  OrthonormalFrameLift.Equiv.trans_toEquiv_apply_of_eq _ _
    ((OrthonormalFrameLift.Equiv.extend_toEquiv_inl ..).trans
      (congrArg (Extend.inl _ _)
        (OrthonormalFrameLift.directSumPullbackEquiv_toEquiv_mk hι hF' _ hι₁ hι₂ s t f y p q)))
    (OrthonormalFrameLift.extendPullbackEquiv_toEquiv_inl ..)

end SpinStructure

end Construction

end TauCeti
