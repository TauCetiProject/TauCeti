/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Principal.Tensor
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

The equivalence is the comparison of the iterated twist, the extension of `(P ×_X Q) ×_X Q'`
along `μ ∘ (μ × id)`, with a lift receiving an equivariant map from `(P ×_X Q) ×_X Q'`
(`TauCeti.OrthonormalFrameLift.twistTwistEquivOfEquivariant`), applied to
`((p, q), q') ↦ [(p, [(q, q'), 1]), 1]`, where `[(q, q'), 1]` is
`TauCeti.PrincipalBundle.Tensor.mk`.

For a `Spinᶜ` structure and principal `U(1)`-bundles `L` and `L'` this is
`(s ⊗ L) ⊗ L' ≃ s ⊗ (L ⊗ L')` (`TauCeti.SpinCStructure.twistTwistTensorEquiv`), the compatibility of
the twisting action of complex line bundles with their tensor product.

## Main definitions

* `TauCeti.OrthonormalFrameLift.twistTwistTensorEquiv`: `(s.twist Q).twist Q' ≃ s.twist (Q ⊗ Q')`.

## Main results

* `TauCeti.OrthonormalFrameLift.twistTwistTensorEquiv_toEquiv_mk`: the equivalence sends
  `[([(p, q), a], q'), b]` to `[(p, [(q, q'), 1]), μ (a, 1) b]`.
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

/-- The map `((p, q), q') ↦ [(p, [(q, q'), 1]), 1]` from `(P ×_X Q) ×_X Q'` to the principal
bundle of the twist by `Q ⊗ Q'`. -/
private noncomputable def tensorMap (x : X) (z : ((s.fiberProd H Q).fiberProd H Q').P x) :
    (s.twist (Tensor H Q Q') μ hμ hρμ hρn hρc).P x :=
  Extend.inl μ hμ (P := (s.fiberProd H (Tensor H Q Q')).P)
    (FiberProd.mk z.fst.fst (Tensor.mk H z.fst.snd z.snd))

include hμμ in
/-- `tensorMap` is equivariant along `μ ∘ (μ × id)`, by the action law `hμμ`. -/
private theorem tensorMap_smul (x : X) (z : ((s.fiberProd H Q).fiberProd H Q').P x)
    (g : (G × H) × H) :
    tensorMap s Q Q' μ hμ hρμ hρn hρc x (op g • z) =
      op (μ.comp (μ.prodMap (MonoidHom.id H)) g) • tensorMap s Q Q' μ hμ hρμ hρn hρc x z := by
  obtain ⟨⟨a, h⟩, h'⟩ := g
  have hg : μ.comp (μ.prodMap (MonoidHom.id H)) ((a, h), h') = μ (a, h * h') := hμμ a h h'
  simp only [tensorMap, fiberProd_fst_smul, fiberProd_snd_smul, unop_op, Tensor.mk_smul, hg]
  rw [← FiberProd.op_smul_mk]
  -- `rw [Extend.inl_smul]` cannot see `Extend.inl` through the fibre of the twist.
  exact Extend.inl_smul μ hμ (P := (s.fiberProd H (Tensor H Q Q')).P) _ (a, h * h')

private theorem continuous_tensorMap :
    Continuous fun z : TotalSpace ((G × H) × H) ((s.fiberProd H Q).fiberProd H Q').P ↦
      (⟨z.proj, tensorMap s Q Q' μ hμ hρμ hρn hρc z.proj z.snd⟩ :
        TotalSpace G (s.twist (Tensor H Q Q') μ hμ hρμ hρn hρc).P) :=
  (Extend.continuous_inl (s.fiberProd H (Tensor H Q Q')).P μ hμ).comp
    ((FiberProd.continuous_totalSpaceMk_fst.comp
      FiberProd.continuous_totalSpaceMk_fst).totalSpaceMk_fiberProdMk
      ((FiberProd.continuous_totalSpaceMk_snd.comp
        FiberProd.continuous_totalSpaceMk_fst).totalSpaceMk_tensorMk
        FiberProd.continuous_totalSpaceMk_snd))

/-- **Twisting twice is twisting by the tensor product**: for a commutative topological group `H`
acting through `μ` (`μ (μ (g, h), h') = μ (g, h h')`) and principal `H`-bundles `Q` and `Q'`,
`(s.twist Q).twist Q' ≃ s.twist (Q ⊗ Q')`, by
`[([(p, q), a], q'), b] ↦ [(p, [(q, q'), 1]), μ (a, 1) b]`
(`TauCeti.OrthonormalFrameLift.twistTwistTensorEquiv_toEquiv_mk`). -/
noncomputable def twistTwistTensorEquiv :
    ((s.twist Q μ hμ hρμ hρn hρc).twist Q' μ hμ hρμ hρn hρc).Equiv
      (s.twist (Tensor H Q Q') μ hμ hρμ hρn hρc) :=
  s.twistTwistEquivOfEquivariant μ hμ hρμ hρn hρc (s.twist (Tensor H Q Q') μ hμ hρμ hρn hρc)
    (tensorMap s Q Q' μ hμ hρμ hρn hρc) (tensorMap_smul s Q Q' μ hμ hρμ hρn hρc hμμ)
    (continuous_tensorMap s Q Q' μ hμ hρμ hρn hρc)
    (fun x _ ↦ toFrame_twist_inl s μ hμ hρμ hρn hρc x _ _)

/-- The equivalence `(s.twist Q).twist Q' ≃ s.twist (Q ⊗ Q')` sends `[([(p, q), a], q'), b]` to
`[(p, [(q, q'), 1]), μ (a, 1) b]`. -/
@[simp]
theorem twistTwistTensorEquiv_toEquiv_mk (x : X) (p : s.P x) (q : Q x) (q' : Q' x) (a b : G) :
    (s.twistTwistTensorEquiv Q Q' μ hμ hρμ hρn hρc hμμ).toEquiv x
        (Extend.mk μ hμ (P := ((s.twist Q μ hμ hρμ hρn hρc).fiberProd H Q').P)
          (FiberProd.mk (Extend.mk μ hμ (P := (s.fiberProd H Q).P) (FiberProd.mk p q) a) q') b) =
      Extend.mk μ hμ (P := (s.fiberProd H (Tensor H Q Q')).P)
        (FiberProd.mk p (Tensor.mk H q q')) (μ (a, 1) * b) :=
  (twistTwistEquivOfEquivariant_toEquiv_mk ..).trans (Extend.smul_inl μ hμ _ _)

/-- The equivalence `(s.twist Q).twist Q' ≃ s.twist (Q ⊗ Q')` sends `[([(p, q), 1], q'), 1]` to
`[(p, [(q, q'), 1]), 1]`. -/
@[simp]
theorem twistTwistTensorEquiv_toEquiv_inl (x : X) (p : s.P x) (q : Q x) (q' : Q' x) :
    (s.twistTwistTensorEquiv Q Q' μ hμ hρμ hρn hρc hμμ).toEquiv x
        (Extend.inl μ hμ (P := ((s.twist Q μ hμ hρμ hρn hρc).fiberProd H Q').P)
          (FiberProd.mk (Extend.inl μ hμ (P := (s.fiberProd H Q).P) (FiberProd.mk p q)) q')) =
      Extend.inl μ hμ (P := (s.fiberProd H (Tensor H Q Q')).P)
        (FiberProd.mk p (Tensor.mk H q q')) :=
  twistTwistEquivOfEquivariant_toEquiv_inl ..

end OrthonormalFrameLift

end TauCeti
