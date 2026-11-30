/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Principal.Tensor
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Extension.FiberProd
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Twist

/-!
# Twisting twice is twisting by the tensor product

Let `s` be a lift of the orthonormal frame bundle of a real vector bundle `E → X` along
`ρ : G →* GL(ℝⁿ)`, with principal `G`-bundle `P`, let `H` be a commutative topological group and
let `μ : G × H →* G` be a continuous homomorphism with `ρ ∘ μ = ρ ∘ fst` that is an action of `H`:
`μ (μ (g, h), h') = μ (g, h h')`. For principal `H`-bundles `Q` and `Q'`, twisting `s` by `Q` and
then by `Q'` (`TauCeti.OrthonormalFrameLift.twist`) is equivalent to twisting `s` by the tensor
product `Q ⊗ Q'` (`TauCeti.PrincipalBundle.Tensor`)
(`TauCeti.OrthonormalFrameLift.twistTwistTensorEquiv`): over `x`, the class
`[([(p, q), a], q'), b]` corresponds to `[(p, [(q, q'), 1]), μ (a, 1) b]`, and in particular
`[([(p, q), 1], q'), 1]` to `[(p, [(q, q'), 1]), 1]`.

The equivalence is assembled from three pieces: extension commutes with fibre products
(`TauCeti.OrthonormalFrameLift.extendFiberProdEquiv`), so the iterated twist is the extension
along `μ` of the extension of `(P ×_X Q) ×_X Q'` along `μ × id`; iterated extensions are
extensions along the composite (`TauCeti.OrthonormalFrameLift.extendCompEquiv`); and the
universal property of the extension (`TauCeti.OrthonormalFrameLift.extendEquivOfEquivariant`)
applied to `((p, q), q') ↦ [(p, [(q, q'), 1]), 1]`.

For a `Spinᶜ` structure and principal `U(1)`-bundles `L` and `L'` this is
`(s ⊗ L) ⊗ L' ≃ s ⊗ (L ⊗ L')` (`TauCeti.SpinCStructure.twistTwistTensorEquiv`), the compatibility of
the twisting action of complex line bundles with their tensor product.

## Main definitions

* `TauCeti.OrthonormalFrameLift.twistTwistTensorEquiv`: `(s.twist Q).twist Q' ≃ s.twist (Q ⊗ Q')`.

## Main results

* `TauCeti.OrthonormalFrameLift.twistTwistTensorEquiv_toEquiv_inl`: the equivalence sends
  `[([(p, q), 1], q'), 1]` to `[(p, [(q, q'), 1]), 1]`.
-/

public section

open Bundle MulOpposite TauCeti.PrincipalBundle

universe w

namespace TauCeti

namespace OrthonormalFrameLift

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type w} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ}
  {G : Type w} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)} (s : OrthonormalFrameLift F E n G ρ)
  {H : Type w} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
  (Q Q' : X → Type w) [TopologicalSpace (TotalSpace H Q)] [∀ x, TopologicalSpace (Q x)]
  [FiberBundle H Q] [∀ x, MulAction Hᵐᵒᵖ (Q x)] [PrincipalBundle H Q]
  [TopologicalSpace (TotalSpace H Q')] [∀ x, TopologicalSpace (Q' x)]
  [FiberBundle H Q'] [∀ x, MulAction Hᵐᵒᵖ (Q' x)] [PrincipalBundle H Q']
  (μ : G × H →* G) (hμ : Continuous μ) (hρμ : ρ.comp μ = ρ.comp (MonoidHom.fst G H))
  (hρn : ∀ g v, ‖WithLp.toLp 2 (ρ g v)‖ = ‖WithLp.toLp 2 v‖)
  (hρc : ∀ v, Continuous fun g ↦ ρ g v)
  (hμμ : ∀ g h h', μ (μ (g, h), h') = μ (g, h * h'))

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H] [IsTopologicalGroup H] in
include hρμ in
/-- `μ × id` lifts the double first projection along the vector action. -/
private theorem comp_fst_comp_prodMap_eq :
    (ρ.comp (MonoidHom.fst G H)).comp (μ.prodMap (MonoidHom.id H)) =
      (ρ.comp (MonoidHom.fst G H)).comp (MonoidHom.fst (G × H) H) :=
  MonoidHom.ext fun g ↦ DFunLike.congr_fun hρμ g.1

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H] [IsTopologicalGroup H] in
include hρμ in
/-- The composite `μ ∘ (μ × id)` lifts the double first projection along the vector action. -/
private theorem comp_comp_prodMap_eq :
    ρ.comp (μ.comp (μ.prodMap (MonoidHom.id H))) =
      (ρ.comp (MonoidHom.fst G H)).comp (MonoidHom.fst (G × H) H) :=
  MonoidHom.ext fun g ↦
    (DFunLike.congr_fun hρμ (μ.prodMap (MonoidHom.id H) g)).trans (DFunLike.congr_fun hρμ g.1)

/-- The map `((p, q), q') ↦ [(p, [(q, q'), 1]), 1]` from `(P ×_X Q) ×_X Q'` to the principal
bundle of the twist by `Q ⊗ Q'`. -/
private noncomputable def tensorMap (x : X) (z : ((s.fiberProd H Q).fiberProd H Q').P x) :
    (s.twist (Tensor H Q Q') μ hμ hρμ hρn hρc).P x :=
  Extend.inl μ hμ (P := (s.fiberProd H (Tensor H Q Q')).P)
    (FiberProd.mk z.fst.fst (Extend.inl (ContinuousMonoidHom.mul H : H × H →* H)
      (map_continuous (ContinuousMonoidHom.mul H)) (P := FiberProd Q Q')
      (FiberProd.mk z.fst.snd z.snd)))

include hμμ in
private theorem tensorMap_smul (x : X) (z : ((s.fiberProd H Q).fiberProd H Q').P x)
    (g : (G × H) × H) :
    tensorMap s Q Q' μ hμ hρμ hρn hρc x (op g • z) =
      op (μ.comp (μ.prodMap (MonoidHom.id H)) g) • tensorMap s Q Q' μ hμ hρμ hρn hρc x z := by
  obtain ⟨⟨a, h⟩, h'⟩ := g
  have hq : Extend.inl (ContinuousMonoidHom.mul H : H × H →* H)
      (map_continuous (ContinuousMonoidHom.mul H)) (P := FiberProd Q Q')
      (FiberProd.mk (op h • z.fst.snd) (op h' • z.snd)) =
      op (h * h') • Extend.inl (ContinuousMonoidHom.mul H : H × H →* H)
        (map_continuous (ContinuousMonoidHom.mul H)) (P := FiberProd Q Q')
        (FiberProd.mk z.fst.snd z.snd) := by
    rw [← FiberProd.op_smul_mk, Extend.inl_smul]
    rfl
  have hp : FiberProd.mk (Q := Tensor H Q Q') (op a • z.fst.fst)
      (op (h * h') • Extend.inl (ContinuousMonoidHom.mul H : H × H →* H)
        (map_continuous (ContinuousMonoidHom.mul H)) (P := FiberProd Q Q')
        (FiberProd.mk z.fst.snd z.snd)) =
      op (a, h * h') • FiberProd.mk (Q := Tensor H Q Q') z.fst.fst
        (Extend.inl (ContinuousMonoidHom.mul H : H × H →* H)
          (map_continuous (ContinuousMonoidHom.mul H)) (P := FiberProd Q Q')
          (FiberProd.mk z.fst.snd z.snd)) :=
    (FiberProd.op_smul_mk _ _ _ _).symm
  change Extend.inl μ hμ (P := (s.fiberProd H (Tensor H Q Q')).P)
      (FiberProd.mk (op a • z.fst.fst) (Extend.inl (ContinuousMonoidHom.mul H : H × H →* H)
        (map_continuous (ContinuousMonoidHom.mul H)) (P := FiberProd Q Q')
        (FiberProd.mk (op h • z.fst.snd) (op h' • z.snd)))) =
    op (μ (μ (a, h), h')) • tensorMap s Q Q' μ hμ hρμ hρn hρc x z
  rw [hq, hp, hμμ]
  exact Extend.inl_smul μ hμ (P := (s.fiberProd H (Tensor H Q Q')).P) _ (a, h * h')

private theorem continuous_tensorMap :
    Continuous fun z : TotalSpace ((G × H) × H) ((s.fiberProd H Q).fiberProd H Q').P ↦
      (⟨z.proj, tensorMap s Q Q' μ hμ hρμ hρn hρc z.proj z.snd⟩ :
        TotalSpace G (s.twist (Tensor H Q Q') μ hμ hρμ hρn hρc).P) :=
  (Extend.continuous_inl (s.fiberProd H (Tensor H Q Q')).P μ hμ).comp
    ((FiberProd.continuous_totalSpaceMk_fst.comp
      FiberProd.continuous_totalSpaceMk_fst).totalSpaceMk_fiberProdMk
      ((Extend.continuous_inl (FiberProd Q Q') (ContinuousMonoidHom.mul H : H × H →* H)
        (map_continuous (ContinuousMonoidHom.mul H))).comp
        ((FiberProd.continuous_totalSpaceMk_snd.comp
          FiberProd.continuous_totalSpaceMk_fst).totalSpaceMk_fiberProdMk
          FiberProd.continuous_totalSpaceMk_snd)))

/-- **Twisting twice is twisting by the tensor product**: for a commutative topological group `H`
acting through `μ` (`μ (μ (g, h), h') = μ (g, h h')`) and principal `H`-bundles `Q` and `Q'`,
`(s.twist Q).twist Q' ≃ s.twist (Q ⊗ Q')`, by `[([(p, q), 1], q'), 1] ↦ [(p, [(q, q'), 1]), 1]`
(`TauCeti.OrthonormalFrameLift.twistTwistTensorEquiv_toEquiv_inl`). -/
noncomputable def twistTwistTensorEquiv :
    ((s.twist Q μ hμ hρμ hρn hρc).twist Q' μ hμ hρμ hρn hρc).Equiv
      (s.twist (Tensor H Q Q') μ hμ hρμ hρn hρc) :=
  (((s.fiberProd H Q).extendFiberProdEquiv Q' μ hμ hρμ hρn hρc).symm.extend μ hμ hρμ hρn
    hρc).trans <|
  (((s.fiberProd H Q).fiberProd H Q').extendCompEquiv
    (ρ' := ρ.comp (MonoidHom.fst G H))
    (μ.prodMap (MonoidHom.id H)) (hμ.prodMap continuous_id)
    (comp_fst_comp_prodMap_eq μ hρμ) (fun k v ↦ hρn k.1 v) (fun v ↦ (hρc v).comp continuous_fst)
    μ hμ hρμ hρn hρc).symm.trans <|
  ((s.fiberProd H Q).fiberProd H Q').extendEquivOfEquivariant
    (μ.comp (μ.prodMap (MonoidHom.id H))) (hμ.comp (hμ.prodMap continuous_id))
    (comp_comp_prodMap_eq μ hρμ) hρn hρc (s.twist (Tensor H Q Q') μ hμ hρμ hρn hρc)
    (tensorMap s Q Q' μ hμ hρμ hρn hρc) (tensorMap_smul s Q Q' μ hμ hρμ hρn hρc hμμ)
    (continuous_tensorMap s Q Q' μ hμ hρμ hρn hρc)
    (fun x _ ↦ toFrame_twist_inl s μ hμ hρμ hρn hρc x _ _)

/-- The equivalence `(s.twist Q).twist Q' ≃ s.twist (Q ⊗ Q')` sends `[([(p, q), 1], q'), 1]` to
`[(p, [(q, q'), 1]), 1]`. -/
@[simp]
theorem twistTwistTensorEquiv_toEquiv_inl (x : X) (p : s.P x) (q : Q x) (q' : Q' x) :
    (s.twistTwistTensorEquiv Q Q' μ hμ hρμ hρn hρc hμμ).toEquiv x
        (Extend.inl μ hμ (P := ((s.twist Q μ hμ hρμ hρn hρc).fiberProd H Q').P)
          (FiberProd.mk (Extend.inl μ hμ (P := (s.fiberProd H Q).P) (FiberProd.mk p q)) q')) =
      Extend.inl μ hμ (P := (s.fiberProd H (Tensor H Q Q')).P)
        (FiberProd.mk p (Extend.inl (ContinuousMonoidHom.mul H : H × H →* H)
          (map_continuous (ContinuousMonoidHom.mul H)) (P := FiberProd Q Q')
          (FiberProd.mk q q'))) := by
  -- `rw` and `simp` cannot see through the fibres of the iterated twist, so the values of the
  -- three equivalences composed in `twistTwistTensorEquiv` are computed one at a time.
  unfold twistTwistTensorEquiv
  apply Equiv.trans_toEquiv_apply_of_eq
  · exact (Equiv.extend_toEquiv_inl _ _ _ _ _ _ x _).trans
      (congrArg _ (Equiv.symm_toEquiv_apply_of_eq _
        ((s.fiberProd H Q).extendFiberProdEquiv_toEquiv_inl Q' μ hμ hρμ hρn hρc x
          (FiberProd.mk p q) q')))
  apply Equiv.trans_toEquiv_apply_of_eq
  · exact Equiv.symm_toEquiv_apply_of_eq _ (extendCompEquiv_toEquiv_inl ..)
  · exact extendEquivOfEquivariant_toEquiv_inl ..

end OrthonormalFrameLift

end TauCeti
