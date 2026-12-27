/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.SpinStructure.DirectSum.Basic
public import TauCeti.Topology.VectorBundle.SpinStructure.Twist.Sign

/-!
# Direct sums of Spin structures and twisting by double covers

Let `s` and `t` be Spin structures of ranks `m` and `n` on real vector bundles `E₁` and `E₂` with
fibre inner products, with principal bundles `P` and `Q`, let `s ⊕ t` be their direct sum on an
orthogonal direct sum `E'` (`TauCeti.SpinStructure.directSum`), and let `L` be a principal
`ℤ/2`-bundle over the base. Twisting either summand by `L` twists the direct sum by `L`:

`s ⊕ (t ⊗ L) ≃ (s ⊕ t) ⊗ L`  and  `(s ⊗ L) ⊕ t ≃ (s ⊕ t) ⊗ L`

(`TauCeti.SpinStructure.directSumTwistRightEquiv`, `TauCeti.SpinStructure.directSumTwistLeftEquiv`),
where `s ⊗ L` is the twist `TauCeti.SpinStructure.twist`. Both hold because the block sum
`Spin(m) × Spin(n) → Spin(m + n)` sends the signs `±1` of either factor to the signs of
`Spin(m + n)` (`TauCeti.realCliffordSpinBlockSum_mk_realCliffordSpinMulSign`,
`TauCeti.realCliffordSpinBlockSum_realCliffordSpinMulSign_mk`). Both equivalences are instances of
a universal property of the twisted direct sum
(`TauCeti.SpinStructure.twistDirectSumEquivOfEquivariant`): a Spin structure receiving a
continuous equivariant frame-preserving map from `(P ×_X Q) ×_X L` is equivalent to
`(s ⊕ t) ⊗ L`.

Applying both, twisting the summands by principal `ℤ/2`-bundles `L` and `L'` twists the direct sum
by `L` and then by `L'` (`TauCeti.SpinStructure.twistDirectSumTwistEquiv`); on the classes of Spin
structures, where double covers act through their classes in `H¹(X; ℤ/2)`, twisting the summands
by `a` and `b` twists the direct sum by `a + b` (the classification of double covers by
`H¹(X; ℤ/2)` is not proved here). Since twisting twice by the same double cover gives
back a Spin structure (`TauCeti.SpinStructure.twistTwistEquiv`), twisting both summands by `L` does
not change the direct sum: `(s ⊗ L) ⊕ (t ⊗ L) ≃ s ⊕ t`
(`TauCeti.SpinStructure.twistDirectSumTwistSelfEquiv`). For instance, over the circle, where the
antiperiodic Spin structure of the trivial line bundle is the twist of the periodic one by the
connected double cover, the direct sum of two copies of the antiperiodic structure is equivalent to
the direct sum of two copies of the periodic one.

## Main definitions

* `TauCeti.SpinStructure.twistDirectSumEquivOfEquivariant`: the equivalence of `(s ⊕ t) ⊗ L` with a
  Spin structure receiving an equivariant map from `(P ×_X Q) ×_X L`.
* `TauCeti.SpinStructure.directSumTwistRightEquiv`: `(s ⊕ t) ⊗ L ≃ s ⊕ (t ⊗ L)`.
* `TauCeti.SpinStructure.directSumTwistLeftEquiv`: `(s ⊕ t) ⊗ L ≃ (s ⊗ L) ⊕ t`.
* `TauCeti.SpinStructure.twistDirectSumTwistEquiv`: `(s ⊗ L) ⊕ (t ⊗ L') ≃ ((s ⊕ t) ⊗ L) ⊗ L'`.
* `TauCeti.SpinStructure.twistDirectSumTwistSelfEquiv`: `(s ⊗ L) ⊕ (t ⊗ L) ≃ s ⊕ t`.

## References

* H. B. Lawson, M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989, Chapter II,
  §1, Theorem 1.7.
* L. I. Nicolaescu, *Lectures on the Geometry of Manifolds*, 3rd ed., World Scientific, 2020,
  Remark 12.2.28.
-/

public section

noncomputable section

open Bundle Module MulOpposite CliffordAlgebra TauCeti.PrincipalBundle
open scoped InnerProductSpace

namespace TauCeti

namespace SpinStructure

variable {X : Type*} [TopologicalSpace X]
  {F₁ : Type*} {E₁ : X → Type} [∀ x, NormedAddCommGroup (E₁ x)] [∀ x, InnerProductSpace ℝ (E₁ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)]
  {F₂ : Type*} {E₂ : X → Type} [∀ x, NormedAddCommGroup (E₂ x)] [∀ x, InnerProductSpace ℝ (E₂ x)]
  [TopologicalSpace (TotalSpace F₂ E₂)]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {E' : X → Type}
  [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℝ F' E'] {m n : ℕ}
  {ι₁ : ∀ x, E₁ x →ₗᵢ[ℝ] E' x} {ι₂ : ∀ x, E₂ x →ₗᵢ[ℝ] E' x}
  (hι : ∀ x v w, ⟪ι₁ x v, ι₂ x w⟫_ℝ = 0) (hF' : finrank ℝ F' = m + n)
  (hι₁ : Continuous fun v : TotalSpace F₁ E₁ ↦ (⟨v.proj, ι₁ v.proj v.snd⟩ : TotalSpace F' E'))
  (hι₂ : Continuous fun v : TotalSpace F₂ E₂ ↦ (⟨v.proj, ι₂ v.proj v.snd⟩ : TotalSpace F' E'))
  (L : X → Type) [TopologicalSpace (TotalSpace (Multiplicative (ZMod 2)) L)]
  [∀ x, TopologicalSpace (L x)] [FiberBundle (Multiplicative (ZMod 2)) L]
  [∀ x, MulAction (Multiplicative (ZMod 2))ᵐᵒᵖ (L x)] [PrincipalBundle (Multiplicative (ZMod 2)) L]

/-- The cyclic group of order two, the kernel `{1, -1}` of `Spin(n) → SO(n)`. -/
local notation "C₂" => Multiplicative (ZMod 2)

/-- The vector action of `Spin(m + n)` preserves the Euclidean norm of `ℝᵐ⁺ⁿ`. -/
local notation "hn" => fun g v ↦
  CliffordAlgebra.norm_toLp_specialOrthogonalGroup_realCliffordForm_apply (m + n)
    (spinToSpecialOrthogonal (realCliffordForm (m + n) 0) g) v

/-- The vector action of `Spin(m + n)` on a fixed vector is continuous in the group element. -/
local notation "hc" => fun v ↦ Continuous.comp
  (CliffordAlgebra.continuous_specialOrthogonalGroup_realCliffordForm_apply (m + n) v)
  (continuous_spinToSpecialOrthogonal_pi (realCliffordForm (m + n) 0))

/-- The vector action of `Spin(m + n)` along which Spin structures of rank `m + n` lift the
orthonormal frame bundle. -/
local notation "ρ" => MonoidHom.comp
  (Subgroup.subtype (QuadraticMap.specialOrthogonalGroup (realCliffordForm (m + n) 0)))
  (spinToSpecialOrthogonal (realCliffordForm (m + n) 0))

/-- The block sum followed by multiplication by the signs,
`((a, b), ε) ↦ (a ⊕ b) ε`. -/
local notation "β" => MonoidHom.comp (realCliffordSpinMulSign (m + n))
  (MonoidHom.prodMap (realCliffordSpinBlockSum m n) (MonoidHom.id C₂))

/-! ### The universal property of a twisted direct sum -/

section Universal

variable [NeZero (m + n)]

omit [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiberBundle F' E'] [VectorBundle ℝ F' E'] in
/-- The block sum followed by multiplication by the signs lifts the vector action of the block
sum, composed with the first projection. -/
private theorem comp_blockSumMulSign_eq :
    MonoidHom.comp ρ β = (MonoidHom.comp ρ (realCliffordSpinBlockSum m n)).comp
      (MonoidHom.fst (realCliffordSpinGroupZero m × realCliffordSpinGroupZero n) C₂) :=
  MonoidHom.ext fun _ ↦
    DFunLike.congr_fun (subtype_comp_spinToSpecialOrthogonal_comp_realCliffordSpinMulSign (m + n)) _

/-- **The universal property of a twisted direct sum of Spin structures.** For Spin structures `s`
and `t` with principal bundles `P` and `Q` and a principal `ℤ/2`-bundle `L`, a Spin structure `u`
receiving a continuous frame-preserving map `f` from `(P ×_X Q) ×_X L`, equivariant along
`((a, b), ε) ↦ (a ⊕ b) ε`, is equivalent to the twist of the direct sum `s ⊕ t` by `L`. The
equivalence sends `[([(p, q), 1], l), 1]` to `f ((p, q), l)`
(`TauCeti.SpinStructure.twistDirectSumEquivOfEquivariant_toEquiv_inl`). -/
def twistDirectSumEquivOfEquivariant (s : SpinStructure F₁ E₁ m) (t : SpinStructure F₂ E₂ n)
    (u : SpinStructure F' E' (m + n))
    (f : ∀ x, ((s.directSumLift hι hF' hι₁ hι₂ t).fiberProd C₂ L).P x → u.P x)
    (hf : ∀ x z (g : (realCliffordSpinGroupZero m × realCliffordSpinGroupZero n) × C₂),
      f x (op g • z) = op (β g) • f x z)
    (hfc : Continuous fun z : TotalSpace
        ((realCliffordSpinGroupZero m × realCliffordSpinGroupZero n) × C₂)
        ((s.directSumLift hι hF' hι₁ hι₂ t).fiberProd C₂ L).P ↦
      (⟨z.proj, f z.proj z.snd⟩ : TotalSpace (realCliffordSpinGroupZero (m + n)) u.P))
    (hff : ∀ x z, u.toFrame ⟨x, f x z⟩ =
      ((s.directSumLift hι hF' hι₁ hι₂ t).fiberProd C₂ L).toFrame ⟨x, z⟩) :
    ((s.directSum hι hF' hι₁ hι₂ t).twist L).Equiv u :=
  (((s.directSumLift hι hF' hι₁ hι₂ t).extendFiberProdEquiv L (realCliffordSpinBlockSum m n)
      (continuous_realCliffordSpinBlockSum m n) rfl hn hc).symm.extend
      (realCliffordSpinMulSign (m + n)) (continuous_realCliffordSpinMulSign (m + n))
      (subtype_comp_spinToSpecialOrthogonal_comp_realCliffordSpinMulSign (m + n)) hn hc).trans <|
  (((s.directSumLift hι hF' hι₁ hι₂ t).fiberProd C₂ L).extendCompEquiv
      (ρ' := MonoidHom.comp ρ (MonoidHom.fst _ C₂))
      ((realCliffordSpinBlockSum m n).prodMap (MonoidHom.id C₂))
      ((continuous_realCliffordSpinBlockSum m n).prodMap continuous_id)
      (MonoidHom.ext fun _ ↦ rfl) (fun k v ↦ hn k.1 v) (fun v ↦ (hc v).comp continuous_fst)
      (realCliffordSpinMulSign (m + n)) (continuous_realCliffordSpinMulSign (m + n))
      (subtype_comp_spinToSpecialOrthogonal_comp_realCliffordSpinMulSign (m + n)) hn
      hc).symm.trans <|
  ((s.directSumLift hι hF' hι₁ hι₂ t).fiberProd C₂ L).extendEquivOfEquivariant β
    ((continuous_realCliffordSpinMulSign (m + n)).comp
      ((continuous_realCliffordSpinBlockSum m n).prodMap continuous_id))
    comp_blockSumMulSign_eq hn hc u f hf hfc hff

/-- The equivalence `(s ⊕ t) ⊗ L ≃ u` induced by `f` sends `[([(p, q), 1], l), 1]` to
`f ((p, q), l)`. -/
@[simp]
theorem twistDirectSumEquivOfEquivariant_toEquiv_inl (s : SpinStructure F₁ E₁ m)
    (t : SpinStructure F₂ E₂ n) (u : SpinStructure F' E' (m + n))
    (f : ∀ x, ((s.directSumLift hι hF' hι₁ hι₂ t).fiberProd C₂ L).P x → u.P x)
    (hf : ∀ x z (g : (realCliffordSpinGroupZero m × realCliffordSpinGroupZero n) × C₂),
      f x (op g • z) = op (β g) • f x z)
    (hfc : Continuous fun z : TotalSpace
        ((realCliffordSpinGroupZero m × realCliffordSpinGroupZero n) × C₂)
        ((s.directSumLift hι hF' hι₁ hι₂ t).fiberProd C₂ L).P ↦
      (⟨z.proj, f z.proj z.snd⟩ : TotalSpace (realCliffordSpinGroupZero (m + n)) u.P))
    (hff : ∀ x z, u.toFrame ⟨x, f x z⟩ =
      ((s.directSumLift hι hF' hι₁ hι₂ t).fiberProd C₂ L).toFrame ⟨x, z⟩)
    (x : X) (p : s.P x) (q : t.P x) (l : L x) :
    (twistDirectSumEquivOfEquivariant hι hF' hι₁ hι₂ L s t u f hf hfc hff).toEquiv x
        (Extend.inl (realCliffordSpinMulSign (m + n)) (continuous_realCliffordSpinMulSign (m + n))
          (P := ((s.directSum hι hF' hι₁ hι₂ t).fiberProd C₂ L).P)
          (FiberProd.mk (Extend.inl (realCliffordSpinBlockSum m n)
            (continuous_realCliffordSpinBlockSum m n) (P := FiberProd s.P t.P)
            (FiberProd.mk p q)) l)) =
      f x (FiberProd.mk (FiberProd.mk p q) l) := by
  -- `rw` and `simp` cannot see through the fibres of the twisted direct sum, so the values of the
  -- three equivalences composed in `twistDirectSumEquivOfEquivariant` are computed one at a time
  -- and chained by `TauCeti.OrthonormalFrameLift.Equiv.trans_toEquiv_apply_of_eq`.
  unfold twistDirectSumEquivOfEquivariant
  apply OrthonormalFrameLift.Equiv.trans_toEquiv_apply_of_eq
  · exact (OrthonormalFrameLift.Equiv.extend_toEquiv_inl ..).trans
      (congrArg (Extend.inl _ _) (OrthonormalFrameLift.Equiv.symm_toEquiv_apply_of_eq _
        (OrthonormalFrameLift.extendFiberProdEquiv_toEquiv_inl ..)))
  apply OrthonormalFrameLift.Equiv.trans_toEquiv_apply_of_eq
  · exact OrthonormalFrameLift.Equiv.symm_toEquiv_apply_of_eq _
      (OrthonormalFrameLift.extendCompEquiv_toEquiv_inl ..)
  · exact OrthonormalFrameLift.extendEquivOfEquivariant_toEquiv_inl ..

end Universal

/-! ### Twisting the second summand -/

section Right

variable [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂]
  [NeZero n] (s : SpinStructure F₁ E₁ m) (t : SpinStructure F₂ E₂ n)

/-- The map `((p, q), l) ↦ [(p, [(q, l), 1]), 1]` from `(P ×_X Q) ×_X L` to the principal bundle
of `s ⊕ (t ⊗ L)`. -/
private def twistRightMap (x : X) (z : ((s.directSumLift hι hF' hι₁ hι₂ t).fiberProd C₂ L).P x) :
    (s.directSum hι hF' hι₁ hι₂ (t.twist L)).P x :=
  Extend.inl (realCliffordSpinBlockSum m n) (continuous_realCliffordSpinBlockSum m n)
    (P := FiberProd s.P (t.twist L).P)
    (FiberProd.mk (FiberProd.fst (P := s.P) (Q := t.P) (FiberProd.fst (Q := L) z))
      (Extend.inl (realCliffordSpinMulSign n) (continuous_realCliffordSpinMulSign n)
        (P := FiberProd t.P L)
        (FiberProd.mk (FiberProd.snd (P := s.P) (Q := t.P) (FiberProd.fst (Q := L) z))
          (FiberProd.snd (P := FiberProd s.P t.P) (Q := L) z))))

private theorem twistRightMap_smul (x : X) (z : FiberProd (FiberProd s.P t.P) L x)
    (g : (realCliffordSpinGroupZero m × realCliffordSpinGroupZero n) × C₂) :
    twistRightMap hι hF' hι₁ hι₂ L s t x (op g • z) =
      op (β g) • twistRightMap hι hF' hι₁ hι₂ L s t x z := by
  obtain ⟨⟨a, b⟩, ε⟩ := g
  -- `z • ((a, b), ε)` has components `p • a`, `q • b` and `l • ε`; the class `[(q • b, l • ε), 1]`
  -- is `[(q, l), 1] • (b ε)`, and then `[(p • a, [(q, l), 1] • b ε), 1]` is
  -- `[(p, [(q, l), 1]), 1] • (a ⊕ b ε)`.
  refine (congrArg (fun w ↦ Extend.inl (realCliffordSpinBlockSum m n)
      (continuous_realCliffordSpinBlockSum m n) (P := FiberProd s.P (t.twist L).P)
      (FiberProd.mk (op a • z.fst.fst) w))
    (Extend.inl_smul (realCliffordSpinMulSign n) (continuous_realCliffordSpinMulSign n)
      (P := FiberProd t.P L) (FiberProd.mk z.fst.snd z.snd) (b, ε))).trans ?_
  refine (Extend.inl_smul (realCliffordSpinBlockSum m n) (continuous_realCliffordSpinBlockSum m n)
    (P := FiberProd s.P (t.twist L).P) (FiberProd.mk z.fst.fst _)
    (a, realCliffordSpinMulSign n (b, ε))).trans ?_
  rw [realCliffordSpinBlockSum_mk_realCliffordSpinMulSign]
  -- Both sides are now `[(p, w), 1] • (a ⊕ b) ε`, up to unfolding the fibres of the direct sum
  -- `(… .directSum …).P x` to the extensions they are defined as.
  rfl

private theorem continuous_twistRightMap :
    Continuous fun z : TotalSpace
        ((realCliffordSpinGroupZero m × realCliffordSpinGroupZero n) × C₂)
        ((s.directSumLift hι hF' hι₁ hι₂ t).fiberProd C₂ L).P ↦
      (⟨z.proj, twistRightMap hι hF' hι₁ hι₂ L s t z.proj z.snd⟩ :
        TotalSpace (realCliffordSpinGroupZero (m + n))
          (s.directSum hι hF' hι₁ hι₂ (t.twist L)).P) :=
  (Extend.continuous_inl (FiberProd s.P (t.twist L).P) (realCliffordSpinBlockSum m n)
    (continuous_realCliffordSpinBlockSum m n)).comp
    ((FiberProd.continuous_totalSpaceMk_fst.comp
      FiberProd.continuous_totalSpaceMk_fst).totalSpaceMk_fiberProdMk
      ((Extend.continuous_inl (t.fiberProd C₂ L).P (realCliffordSpinMulSign n)
        (continuous_realCliffordSpinMulSign n)).comp
        ((FiberProd.continuous_totalSpaceMk_snd.comp
          FiberProd.continuous_totalSpaceMk_fst).totalSpaceMk_fiberProdMk
          FiberProd.continuous_totalSpaceMk_snd)))

private theorem toFrame_twistRightMap (x : X)
    (z : ((s.directSumLift hι hF' hι₁ hι₂ t).fiberProd C₂ L).P x) :
    (s.directSum hι hF' hι₁ hι₂ (t.twist L)).toFrame ⟨x, twistRightMap hι hF' hι₁ hι₂ L s t x z⟩ =
      ((s.directSumLift hι hF' hι₁ hι₂ t).fiberProd C₂ L).toFrame ⟨x, z⟩ := by
  -- The frame map of a direct sum of lifts at `(p, w)` is by definition the direct sum of the
  -- frames of `p` and `w` (`TauCeti.OrthonormalFrameLift.frameAt_directSum`).
  refine (OrthonormalFrameLift.toFrame_extend_inl _ _ _ _ _ _ x _).trans
    (OrthonormalFrameBundle.mk_eq_mk_iff.2 (congrArg
      (OrthonormalFrameBundle.directSumFrame hι hF' _) ?_))
  -- The frame of `[(q, l), 1]` in `t ⊗ L` is the frame of `q`.
  refine ((t.fiberProd C₂ L).frameAt_extend_inl _ _ _ _ _ _).trans ?_
  exact OrthonormalFrameBundle.mk_eq_mk_iff.1 (((t.fiberProd C₂ L).toFrame_mk _).symm.trans
    (t.toFrame_mk _))

/-- **Twisting the second summand twists the direct sum**: `(s ⊕ t) ⊗ L ≃ s ⊕ (t ⊗ L)`, by
`[([(p, q), 1], l), 1] ↦ [(p, [(q, l), 1]), 1]`
(`TauCeti.SpinStructure.directSumTwistRightEquiv_toEquiv_inl`). -/
def directSumTwistRightEquiv :
    ((s.directSum hι hF' hι₁ hι₂ t).twist L).Equiv (s.directSum hι hF' hι₁ hι₂ (t.twist L)) :=
  twistDirectSumEquivOfEquivariant hι hF' hι₁ hι₂ L s t _ (twistRightMap hι hF' hι₁ hι₂ L s t)
    (twistRightMap_smul hι hF' hι₁ hι₂ L s t) (continuous_twistRightMap hι hF' hι₁ hι₂ L s t)
    (toFrame_twistRightMap hι hF' hι₁ hι₂ L s t)

/-- The equivalence `(s ⊕ t) ⊗ L ≃ s ⊕ (t ⊗ L)` sends `[([(p, q), 1], l), 1]` to
`[(p, [(q, l), 1]), 1]`. -/
@[simp]
theorem directSumTwistRightEquiv_toEquiv_inl (x : X) (p : s.P x) (q : t.P x) (l : L x) :
    (directSumTwistRightEquiv hι hF' hι₁ hι₂ L s t).toEquiv x
        (Extend.inl (realCliffordSpinMulSign (m + n)) (continuous_realCliffordSpinMulSign (m + n))
          (P := ((s.directSum hι hF' hι₁ hι₂ t).fiberProd C₂ L).P)
          (FiberProd.mk (Extend.inl (realCliffordSpinBlockSum m n)
            (continuous_realCliffordSpinBlockSum m n) (P := FiberProd s.P t.P)
            (FiberProd.mk p q)) l)) =
      Extend.inl (realCliffordSpinBlockSum m n) (continuous_realCliffordSpinBlockSum m n)
        (P := FiberProd s.P (t.twist L).P)
        (FiberProd.mk p (Extend.inl (realCliffordSpinMulSign n)
          (continuous_realCliffordSpinMulSign n) (P := (t.fiberProd C₂ L).P)
          (FiberProd.mk q l))) :=
  twistDirectSumEquivOfEquivariant_toEquiv_inl ..

end Right

/-! ### Twisting the first summand -/

section Left

variable [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁]
  [NeZero m] (s : SpinStructure F₁ E₁ m) (t : SpinStructure F₂ E₂ n)

/-- The map `((p, q), l) ↦ [([(p, l), 1], q), 1]` from `(P ×_X Q) ×_X L` to the principal bundle
of `(s ⊗ L) ⊕ t`. -/
private def twistLeftMap (x : X) (z : ((s.directSumLift hι hF' hι₁ hι₂ t).fiberProd C₂ L).P x) :
    ((s.twist L).directSum hι hF' hι₁ hι₂ t).P x :=
  Extend.inl (realCliffordSpinBlockSum m n) (continuous_realCliffordSpinBlockSum m n)
    (P := FiberProd (s.twist L).P t.P)
    (FiberProd.mk
      (Extend.inl (realCliffordSpinMulSign m) (continuous_realCliffordSpinMulSign m)
        (P := FiberProd s.P L)
        (FiberProd.mk (FiberProd.fst (P := s.P) (Q := t.P) (FiberProd.fst (Q := L) z))
          (FiberProd.snd (P := FiberProd s.P t.P) (Q := L) z)))
      (FiberProd.snd (P := s.P) (Q := t.P) (FiberProd.fst (Q := L) z)))

private theorem twistLeftMap_smul (x : X) (z : FiberProd (FiberProd s.P t.P) L x)
    (g : (realCliffordSpinGroupZero m × realCliffordSpinGroupZero n) × C₂) :
    twistLeftMap hι hF' hι₁ hι₂ L s t x (op g • z) =
      op (β g) • twistLeftMap hι hF' hι₁ hι₂ L s t x z := by
  obtain ⟨⟨a, b⟩, ε⟩ := g
  -- `z • ((a, b), ε)` has components `p • a`, `q • b` and `l • ε`; the class `[(p • a, l • ε), 1]`
  -- is `[(p, l), 1] • (a ε)`, and then `[([(p, l), 1] • a ε, q • b), 1]` is
  -- `[([(p, l), 1], q), 1] • (a ε ⊕ b)`.
  refine (congrArg (fun w ↦ Extend.inl (realCliffordSpinBlockSum m n)
      (continuous_realCliffordSpinBlockSum m n) (P := FiberProd (s.twist L).P t.P)
      (FiberProd.mk w (op b • z.fst.snd)))
    (Extend.inl_smul (realCliffordSpinMulSign m) (continuous_realCliffordSpinMulSign m)
      (P := FiberProd s.P L) (FiberProd.mk z.fst.fst z.snd) (a, ε))).trans ?_
  refine (Extend.inl_smul (realCliffordSpinBlockSum m n) (continuous_realCliffordSpinBlockSum m n)
    (P := FiberProd (s.twist L).P t.P) (FiberProd.mk _ z.fst.snd)
    (realCliffordSpinMulSign m (a, ε), b)).trans ?_
  rw [realCliffordSpinBlockSum_realCliffordSpinMulSign_mk]
  -- Both sides are now `[(p, w), 1] • (a ⊕ b) ε`, up to unfolding the fibres of the direct sum
  -- `(… .directSum …).P x` to the extensions they are defined as.
  rfl

private theorem continuous_twistLeftMap :
    Continuous fun z : TotalSpace
        ((realCliffordSpinGroupZero m × realCliffordSpinGroupZero n) × C₂)
        ((s.directSumLift hι hF' hι₁ hι₂ t).fiberProd C₂ L).P ↦
      (⟨z.proj, twistLeftMap hι hF' hι₁ hι₂ L s t z.proj z.snd⟩ :
        TotalSpace (realCliffordSpinGroupZero (m + n))
          ((s.twist L).directSum hι hF' hι₁ hι₂ t).P) :=
  (Extend.continuous_inl (FiberProd (s.twist L).P t.P) (realCliffordSpinBlockSum m n)
    (continuous_realCliffordSpinBlockSum m n)).comp
    (((Extend.continuous_inl (s.fiberProd C₂ L).P (realCliffordSpinMulSign m)
        (continuous_realCliffordSpinMulSign m)).comp
        ((FiberProd.continuous_totalSpaceMk_fst.comp
          FiberProd.continuous_totalSpaceMk_fst).totalSpaceMk_fiberProdMk
          FiberProd.continuous_totalSpaceMk_snd)).totalSpaceMk_fiberProdMk
      (FiberProd.continuous_totalSpaceMk_snd.comp FiberProd.continuous_totalSpaceMk_fst))

private theorem toFrame_twistLeftMap (x : X)
    (z : ((s.directSumLift hι hF' hι₁ hι₂ t).fiberProd C₂ L).P x) :
    ((s.twist L).directSum hι hF' hι₁ hι₂ t).toFrame ⟨x, twistLeftMap hι hF' hι₁ hι₂ L s t x z⟩ =
      ((s.directSumLift hι hF' hι₁ hι₂ t).fiberProd C₂ L).toFrame ⟨x, z⟩ := by
  -- The frame map of a direct sum of lifts at `(p, w)` is by definition the direct sum of the
  -- frames of `p` and `w` (`TauCeti.OrthonormalFrameLift.frameAt_directSum`).
  refine (OrthonormalFrameLift.toFrame_extend_inl _ _ _ _ _ _ x _).trans
    (OrthonormalFrameBundle.mk_eq_mk_iff.2 (congrArg
      (OrthonormalFrameBundle.directSumFrame hι hF' · _) ?_))
  -- The frame of `[(p, l), 1]` in `s ⊗ L` is the frame of `p`.
  refine ((s.fiberProd C₂ L).frameAt_extend_inl _ _ _ _ _ _).trans ?_
  exact OrthonormalFrameBundle.mk_eq_mk_iff.1 (((s.fiberProd C₂ L).toFrame_mk _).symm.trans
    (s.toFrame_mk _))

/-- **Twisting the first summand twists the direct sum**: `(s ⊕ t) ⊗ L ≃ (s ⊗ L) ⊕ t`, by
`[([(p, q), 1], l), 1] ↦ [([(p, l), 1], q), 1]`
(`TauCeti.SpinStructure.directSumTwistLeftEquiv_toEquiv_inl`). -/
def directSumTwistLeftEquiv :
    ((s.directSum hι hF' hι₁ hι₂ t).twist L).Equiv ((s.twist L).directSum hι hF' hι₁ hι₂ t) :=
  twistDirectSumEquivOfEquivariant hι hF' hι₁ hι₂ L s t _ (twistLeftMap hι hF' hι₁ hι₂ L s t)
    (twistLeftMap_smul hι hF' hι₁ hι₂ L s t) (continuous_twistLeftMap hι hF' hι₁ hι₂ L s t)
    (toFrame_twistLeftMap hι hF' hι₁ hι₂ L s t)

/-- The equivalence `(s ⊕ t) ⊗ L ≃ (s ⊗ L) ⊕ t` sends `[([(p, q), 1], l), 1]` to
`[([(p, l), 1], q), 1]`. -/
@[simp]
theorem directSumTwistLeftEquiv_toEquiv_inl (x : X) (p : s.P x) (q : t.P x) (l : L x) :
    (directSumTwistLeftEquiv hι hF' hι₁ hι₂ L s t).toEquiv x
        (Extend.inl (realCliffordSpinMulSign (m + n)) (continuous_realCliffordSpinMulSign (m + n))
          (P := ((s.directSum hι hF' hι₁ hι₂ t).fiberProd C₂ L).P)
          (FiberProd.mk (Extend.inl (realCliffordSpinBlockSum m n)
            (continuous_realCliffordSpinBlockSum m n) (P := FiberProd s.P t.P)
            (FiberProd.mk p q)) l)) =
      Extend.inl (realCliffordSpinBlockSum m n) (continuous_realCliffordSpinBlockSum m n)
        (P := FiberProd (s.twist L).P t.P)
        (FiberProd.mk (Extend.inl (realCliffordSpinMulSign m)
          (continuous_realCliffordSpinMulSign m) (P := (s.fiberProd C₂ L).P)
          (FiberProd.mk p l)) q) :=
  twistDirectSumEquivOfEquivariant_toEquiv_inl ..

end Left

/-! ### Twisting both summands -/

variable [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂]
  [NeZero m] [NeZero n]

variable (s : SpinStructure F₁ E₁ m) (t : SpinStructure F₂ E₂ n)

/-- **Twisting the summands by `L` and `L'` twists the direct sum by `L` and then by `L'`**:
`(s ⊗ L) ⊕ (t ⊗ L') ≃ ((s ⊕ t) ⊗ L) ⊗ L'`, the composite of
`TauCeti.SpinStructure.directSumTwistRightEquiv` and
`TauCeti.SpinStructure.directSumTwistLeftEquiv`.
Read on classes of double covers in `H¹(X; ℤ/2)`, twisting the summands by `a` and `b` twists the
direct sum by `a + b`. -/
def twistDirectSumTwistEquiv (L' : X → Type) [TopologicalSpace (TotalSpace C₂ L')]
    [∀ x, TopologicalSpace (L' x)] [FiberBundle C₂ L'] [∀ x, MulAction C₂ᵐᵒᵖ (L' x)]
    [PrincipalBundle C₂ L'] :
    ((s.twist L).directSum hι hF' hι₁ hι₂ (t.twist L')).Equiv
      (((s.directSum hι hF' hι₁ hι₂ t).twist L).twist L') :=
  (directSumTwistRightEquiv hι hF' hι₁ hι₂ L' (s.twist L) t).symm.trans <|
    OrthonormalFrameLift.twistEquiv (realCliffordSpinMulSign (m + n))
      (continuous_realCliffordSpinMulSign (m + n))
      (subtype_comp_spinToSpecialOrthogonal_comp_realCliffordSpinMulSign (m + n)) hn hc
      (directSumTwistLeftEquiv hι hF' hι₁ hι₂ L s t).symm (PrincipalBundle.Equiv.refl _ L')

/-- **Twisting both summands by the same double cover does not change the direct sum**:
`(s ⊗ L) ⊕ (t ⊗ L) ≃ s ⊕ t`, since twisting twice by `L` gives back a Spin structure
(`TauCeti.SpinStructure.twistTwistEquiv`). -/
def twistDirectSumTwistSelfEquiv :
    ((s.twist L).directSum hι hF' hι₁ hι₂ (t.twist L)).Equiv (s.directSum hι hF' hι₁ hι₂ t) :=
  (twistDirectSumTwistEquiv hι hF' hι₁ hι₂ L s t L).trans
    (s.directSum hι hF' hι₁ hι₂ t).twistTwistEquiv

end SpinStructure

end TauCeti
