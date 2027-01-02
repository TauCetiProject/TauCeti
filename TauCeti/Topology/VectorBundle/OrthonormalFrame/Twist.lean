/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Extension.FiberProd
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Extension.Pullback
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.FiberProd
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Lift.Orientation

/-!
# Twisting a lift of the orthonormal frame bundle by a principal bundle

Let `s` be a lift of the orthonormal frame bundle of a real vector bundle `E → X` along
`ρ : G →* GL(ℝⁿ)`, with principal `G`-bundle `P`, and let `Q` be a principal `H`-bundle over `X`.
Given a continuous homomorphism `μ : G × H →* G` with `ρ ∘ μ = ρ ∘ fst`, the **twist**
`s.twist Q μ` (`TauCeti.OrthonormalFrameLift.twist`) is the lift along `ρ` with principal bundle

`(P ×_X Q) ×_μ G`,

the extension of structure group (`TauCeti.OrthonormalFrameLift.extend`) of the fibre product
`P ×_X Q` (`TauCeti.OrthonormalFrameLift.fiberProd`) along `μ`. Since `ρ ∘ μ = ρ ∘ fst`, the
frame map descends: the frame of `[(p, q), a]` is the frame of `p` composed with `ρ a`
(`TauCeti.OrthonormalFrameLift.toFrame_twist_mk`).

The typical `μ` is multiplication by a central subgroup of `G` acting trivially on `ℝⁿ`: for a
`Spinᶜ` structure, the central circle (`TauCeti.SpinCStructure.twist`), and for a Spin structure,
the central signs `{±1}` (`TauCeti.SpinStructure.twist`).

Twisting is functorial in the lift and in `Q` (`TauCeti.OrthonormalFrameLift.twistEquiv`). When
`μ (g, 1) = g`, twisting by the trivial bundle changes nothing
(`TauCeti.OrthonormalFrameLift.twistTrivialEquiv`), by `[(p, h), a] ↦ p • μ (1, h) a`. Twisting
commutes with pullback along a continuous map (`TauCeti.OrthonormalFrameLift.twistPullbackEquiv`)
and with transport along fibrewise isometries of `E` (`TauCeti.OrthonormalFrameLift.twist_map`).
More generally, for a lift `s'` with principal bundle `P'` and a continuous homomorphism `σ`, the
twisted extension `(s'.extend σ).twist Q'` is the extension of `P' ×_X Q'` along `μ ∘ (σ × id)`,
so a continuous equivariant frame-preserving map from `P' ×_X Q'` to a lift `t` makes it
equivalent to `t` (`TauCeti.OrthonormalFrameLift.extendTwistEquivOfEquivariant`). For instance,
an iterated twist `(s.twist Q).twist Q'` is the case `s' = s ×_X Q`, `σ = μ`
(`TauCeti.OrthonormalFrameLift.twistTwistEquivOfEquivariant`).

## Main definitions

* `TauCeti.OrthonormalFrameLift.twist`: the twist of a lift by a principal bundle.
* `TauCeti.OrthonormalFrameLift.twistEquiv`: the equivalence of twists induced by an equivalence
  of lifts and an equivalence of principal bundles.
* `TauCeti.OrthonormalFrameLift.twistTrivialEquiv`: the twist by the trivial bundle is equivalent
  to the lift.
* `TauCeti.OrthonormalFrameLift.twistPullbackEquiv`: `(g^* s).twist (g^* Q) ≃ g^* (s.twist Q)`.
* `TauCeti.OrthonormalFrameLift.extendTwistEquivOfEquivariant`: the equivalence of a twisted
  extension `(s'.extend σ).twist Q'` with a lift receiving an equivariant map from `P' ×_X Q'`.
* `TauCeti.OrthonormalFrameLift.twistTwistEquivOfEquivariant`: the equivalence of an iterated
  twist with a lift receiving an equivariant map from `(P ×_X Q) ×_X Q'`.

## Main results

* `TauCeti.OrthonormalFrameLift.toFrame_twist_mk`, `TauCeti.OrthonormalFrameLift.toFrame_twist_inl`,
  `TauCeti.OrthonormalFrameLift.frameAt_twist_inl`: the frame map of the twist.
* `TauCeti.OrthonormalFrameLift.fiberOrientation_twist`: when `G` acts by transformations of
  positive determinant, twisting preserves the induced orientation.
* `TauCeti.OrthonormalFrameLift.twistEquiv_refl`, `TauCeti.OrthonormalFrameLift.twistEquiv_symm`,
  `TauCeti.OrthonormalFrameLift.twistEquiv_trans`: twisting respects identities, inverses and
  composites.
* `TauCeti.OrthonormalFrameLift.twist_map`: twisting commutes with transport along fibrewise
  isometries.

## References

* H. B. Lawson, M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989, Chapter II,
  §1 and Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1.
-/

public section

open Bundle MulOpposite TauCeti.PrincipalBundle

universe w

namespace TauCeti

namespace OrthonormalFrameLift

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type w} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ}
  {G : Type w} [Group G] [TopologicalSpace G] {ρ : G →* (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)}

section General

variable (s : OrthonormalFrameLift F E n G ρ) {H : Type*} [Group H] [TopologicalSpace H]
  (Q : X → Type w) [TopologicalSpace (TotalSpace H Q)] [∀ x, TopologicalSpace (Q x)]
  [FiberBundle H Q] [∀ x, MulAction Hᵐᵒᵖ (Q x)] [PrincipalBundle H Q]
  (μ : G × H →* G) (hμ : Continuous μ) (hρμ : ρ.comp μ = ρ.comp (MonoidHom.fst G H))
  (hρn : ∀ g v, ‖WithLp.toLp 2 (ρ g v)‖ = ‖WithLp.toLp 2 v‖)
  (hρc : ∀ v, Continuous fun g ↦ ρ g v)

section Construction

variable [ContinuousMul G]

/-- The **twist of a lift by a principal bundle** `Q` along `μ : G × H →* G` with
`ρ ∘ μ = ρ ∘ fst`: the lift along `ρ` with principal bundle `(P ×_X Q) ×_μ G`, the extension of
structure group of the fibre product of `P` and `Q` along `μ`. The frame of `[(p, q), a]` is the
frame of `p` composed with `ρ a` (`TauCeti.OrthonormalFrameLift.toFrame_twist_mk`). Its body is
exposed so that the fibre `(s.twist Q μ …).P x` unfolds to the fibre of the extension
downstream. -/
@[expose]
noncomputable def twist : OrthonormalFrameLift F E n G ρ :=
  (s.fiberProd H Q).extend μ hμ hρμ hρn hρc

variable {Q}

/-- The principal bundle of the twist of `s` by `Q` is the extension of structure group of the
fibre product of the principal bundle of `s` with `Q` along `μ`. -/
@[simp]
theorem twist_P : (s.twist Q μ hμ hρμ hρn hρc).P = Extend (s.fiberProd H Q).P μ hμ :=
  (rfl)

/-- **The frame of `[(p, q), a]`** in the twist of a lift by `Q` sends `v` to the frame of `p`
applied to `ρ a v`. -/
theorem toFrame_twist_mk (x : X) (p : s.P x) (q : Q x) (a : G) (v : Fin n → ℝ) :
    TotalSpace.mk' F ((s.twist Q μ hμ hρμ hρn hρc).toFrame
        ⟨x, Extend.mk μ hμ (P := (s.fiberProd H Q).P) (FiberProd.mk p q) a⟩).proj
        (((s.twist Q μ hμ hρμ hρn hρc).toFrame
          ⟨x, Extend.mk μ hμ (P := (s.fiberProd H Q).P) (FiberProd.mk p q) a⟩).frame
          (WithLp.toLp 2 v)) =
      TotalSpace.mk' F (s.toFrame ⟨x, p⟩).proj
        ((s.toFrame ⟨x, p⟩).frame (WithLp.toLp 2 (ρ a v))) :=
  (s.fiberProd H Q).toFrame_extend_mk _ _ _ _ _ x (FiberProd.mk p q) a v

/-- **The frame of `[(p, q), 1]`** in the twist of a lift by `Q` is the frame of `p`. -/
@[simp]
theorem toFrame_twist_inl (x : X) (p : s.P x) (q : Q x) :
    (s.twist Q μ hμ hρμ hρn hρc).toFrame
        ⟨x, Extend.inl μ hμ (P := (s.fiberProd H Q).P) (FiberProd.mk p q)⟩ =
      s.toFrame ⟨x, p⟩ :=
  (s.fiberProd H Q).toFrame_extend_inl _ _ _ _ _ x (FiberProd.mk p q)

/-- **The frame of `E x` at `[(p, q), 1]`** in the twist of a lift by `Q` is the frame at `p`. -/
@[simp]
theorem frameAt_twist_inl {x : X} (p : s.P x) (q : Q x) :
    (s.twist Q μ hμ hρμ hρn hρc).frameAt
        (Extend.inl μ hμ (P := (s.fiberProd H Q).P) (FiberProd.mk p q)) =
      s.frameAt p :=
  OrthonormalFrameBundle.mk_eq_mk_iff.1 <|
    ((s.twist Q μ hμ hρμ hρn hρc).toFrame_mk _).symm.trans <|
      (toFrame_twist_inl s μ hμ hρμ hρn hρc x p q).trans (s.toFrame_mk p)

/-- If `G` acts by transformations of positive determinant, **twisting preserves the induced
orientation**: the twist of `s` by a principal `H`-bundle `Q` induces the same orientation of each
fibre as `s`. So twisting acts on the lifts inducing a given orientation. -/
theorem fiberOrientation_twist (hρ : ∀ g, 0 < (LinearEquiv.det (ρ g) : ℝ))
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n)) (x : X) :
    (s.twist Q μ hμ hρμ hρn hρc).fiberOrientation o x = s.fiberOrientation o x := by
  obtain ⟨p⟩ := s.nonempty_P x
  obtain ⟨q⟩ : Nonempty (Q x) := ⟨(FiberBundle.homeomorphAt H Q x).symm 1⟩
  rw [(s.twist Q μ hμ hρμ hρn hρc).fiberOrientation_eq_map_frameAt hρ o
      (Extend.inl μ hμ (P := (s.fiberProd H Q).P) (FiberProd.mk p q)),
    frameAt_twist_inl, s.fiberOrientation_eq_map_frameAt hρ o p]

end Construction

/-! ### Functoriality -/

section Functoriality

variable [IsTopologicalGroup G] {Q}
  {Q' : X → Type w} [TopologicalSpace (TotalSpace H Q')] [∀ x, TopologicalSpace (Q' x)]
  [FiberBundle H Q'] [∀ x, MulAction Hᵐᵒᵖ (Q' x)] [PrincipalBundle H Q']
  {Q'' : X → Type w} [TopologicalSpace (TotalSpace H Q'')] [∀ x, TopologicalSpace (Q'' x)]
  [FiberBundle H Q''] [∀ x, MulAction Hᵐᵒᵖ (Q'' x)] [PrincipalBundle H Q'']

/-- **Twisting is functorial**: an equivalence `φ : s ≃ t` of lifts and an equivalence
`ψ : Q ≃ Q'` of principal `H`-bundles induce an equivalence of twists
`[(p, q), a] ↦ [(φ p, ψ q), a]`. -/
noncomputable def twistEquiv {s t : OrthonormalFrameLift F E n G ρ} (φ : s.Equiv t)
    (ψ : PrincipalBundle.Equiv H Q Q') :
    (s.twist Q μ hμ hρμ hρn hρc).Equiv (t.twist Q' μ hμ hρμ hρn hρc) :=
  (φ.fiberProd ψ).extend μ hμ hρμ hρn hρc

@[simp]
theorem twistEquiv_toEquiv_mk {s t : OrthonormalFrameLift F E n G ρ} (φ : s.Equiv t)
    (ψ : PrincipalBundle.Equiv H Q Q') (x : X) (p : s.P x) (q : Q x) (a : G) :
    (twistEquiv μ hμ hρμ hρn hρc φ ψ).toEquiv x
        (Extend.mk μ hμ (P := (s.fiberProd H Q).P) (FiberProd.mk p q) a) =
      Extend.mk μ hμ (P := (t.fiberProd H Q').P)
        (FiberProd.mk (φ.toEquiv x p) (ψ.toEquiv x q)) a :=
  (Equiv.extend_toEquiv_mk μ hμ hρμ hρn hρc (φ.fiberProd ψ) x _ a).trans
    (congrArg (fun z ↦ Extend.mk μ hμ (P := (t.fiberProd H Q').P) z a)
      (φ.fiberProd_toEquiv_mk ψ x p q))

@[simp]
theorem twistEquiv_toEquiv_inl {s t : OrthonormalFrameLift F E n G ρ} (φ : s.Equiv t)
    (ψ : PrincipalBundle.Equiv H Q Q') (x : X) (p : s.P x) (q : Q x) :
    (twistEquiv μ hμ hρμ hρn hρc φ ψ).toEquiv x
        (Extend.inl μ hμ (P := (s.fiberProd H Q).P) (FiberProd.mk p q)) =
      Extend.inl μ hμ (P := (t.fiberProd H Q').P)
        (FiberProd.mk (φ.toEquiv x p) (ψ.toEquiv x q)) :=
  (Equiv.extend_toEquiv_inl μ hμ hρμ hρn hρc (φ.fiberProd ψ) x _).trans
    (congrArg (Extend.inl μ hμ (P := (t.fiberProd H Q').P)) (φ.fiberProd_toEquiv_mk ψ x p q))

/-- Twisting by the identity equivalence of `s` and the identity of `Q` gives the identity
equivalence of the twist. -/
@[simp]
theorem twistEquiv_refl :
    twistEquiv μ hμ hρμ hρn hρc (Equiv.refl s) (PrincipalBundle.Equiv.refl H Q) =
      Equiv.refl (s.twist Q μ hμ hρμ hρn hρc) := by
  rw [twistEquiv, Equiv.fiberProd_refl]
  exact Equiv.extend_refl _ _ _ _ _ _

/-- The inverse of the twist by `φ` and `ψ` is the twist by the inverses of `φ` and `ψ`. -/
@[simp]
theorem twistEquiv_symm {s t : OrthonormalFrameLift F E n G ρ} (φ : s.Equiv t)
    (ψ : PrincipalBundle.Equiv H Q Q') :
    (twistEquiv μ hμ hρμ hρn hρc φ ψ).symm = twistEquiv μ hμ hρμ hρn hρc φ.symm ψ.symm := by
  rw [twistEquiv, twistEquiv, ← Equiv.fiberProd_symm φ ψ]
  exact (Equiv.extend_symm _ _ _ _ _ _).symm

/-- The composite of the twists by `φ, ψ` and by `φ', ψ'` is the twist by the composites. -/
@[simp]
theorem twistEquiv_trans {s t u : OrthonormalFrameLift F E n G ρ} (φ : s.Equiv t)
    (φ' : t.Equiv u) (ψ : PrincipalBundle.Equiv H Q Q') (ψ' : PrincipalBundle.Equiv H Q' Q'') :
    (twistEquiv μ hμ hρμ hρn hρc φ ψ).trans (twistEquiv μ hμ hρμ hρn hρc φ' ψ') =
      twistEquiv μ hμ hρμ hρn hρc (φ.trans φ') (ψ.trans ψ') := by
  unfold twistEquiv
  rw [← Equiv.fiberProd_trans φ φ' ψ ψ']
  exact (Equiv.extend_trans _ _ _ _ _ _ _).symm

end Functoriality

end General

/-! ### The trivial bundle -/

section Trivial

variable [IsTopologicalGroup G] (s : OrthonormalFrameLift F E n G ρ)
  {H : Type w} [Group H] [TopologicalSpace H]
  (μ : G × H →* G) (hμ : Continuous μ) (hρμ : ρ.comp μ = ρ.comp (MonoidHom.fst G H))
  (hρn : ∀ g v, ‖WithLp.toLp 2 (ρ g v)‖ = ‖WithLp.toLp 2 v‖)
  (hρc : ∀ v, Continuous fun g ↦ ρ g v)
  (hμ₁ : μ.comp (MonoidHom.inl G H) = MonoidHom.id G)

include hμ₁ in
/-- **Twisting by the trivial bundle changes nothing**: if `μ (g, 1) = g`, the twist of a lift `s`
by the trivial principal `H`-bundle is equivalent to `s`, by `[(p, h), a] ↦ p • μ (1, h) a`. -/
noncomputable def twistTrivialEquiv :
    (s.twist (Bundle.Trivial X H) μ hμ hρμ hρn hρc).Equiv s :=
  (s.fiberProd H (Bundle.Trivial X H)).extendEquivOfEquivariant μ hμ hρμ hρn hρc s
    (fun _ z ↦ op (μ (1, FiberProd.snd (P := s.P) (Q := Bundle.Trivial X H) z)) •
      FiberProd.fst (P := s.P) (Q := Bundle.Trivial X H) z)
    (fun x z g ↦ by
      obtain ⟨a, h⟩ := g
      -- `a μ (1, w h) = μ (1, w) μ (a, h)`, as both are `μ (a, w h)` because `a = μ (a, 1)`.
      have key (w : H) : a * μ (1, w * h) = μ (1, w) * μ (a, h) := by
        have ha : μ (a, 1) = a := DFunLike.congr_fun hμ₁ a
        rw [← map_mul, Prod.mk_mul_mk, one_mul]
        conv_lhs => rw [← ha]
        rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
      rw [fiberProd_fst_smul, fiberProd_snd_smul, unop_op, smul_smul, smul_smul, ← op_mul,
        ← op_mul]
      exact congrArg (fun g ↦ op g • _) (key _))
    (by
      refine Continuous.totalSpaceMk_smul (G := G)
        (f := fun z : TotalSpace _ (FiberProd s.P (Bundle.Trivial X H)) ↦ z.proj)
        (p := fun z ↦ z.snd.fst) FiberProd.continuous_totalSpaceMk_fst ?_
      exact (hμ.comp (continuous_const.prodMk continuous_id)).comp
        (continuous_snd.comp ((Bundle.Trivial.homeomorphProd X H).continuous.comp
          FiberProd.continuous_totalSpaceMk_snd)))
    (fun x z ↦ s.toFrame_smul_of_map_eq_one
      ((DFunLike.congr_fun hρμ (1, _)).trans (map_one ρ)) x _)

@[simp]
theorem twistTrivialEquiv_toEquiv_mk (x : X) (p : s.P x) (h : H) (a : G) :
    (s.twistTrivialEquiv μ hμ hρμ hρn hρc hμ₁).toEquiv x
        (Extend.mk μ hμ (P := (s.fiberProd H (Bundle.Trivial X H)).P)
          (FiberProd.mk (Q := Bundle.Trivial X H) p h) a) =
      op a • op (μ (1, h)) • p :=
  extendEquivOfEquivariant_toEquiv_mk _ _ _ _ _ _ _ _ _ _ _ x _ a

@[simp]
theorem twistTrivialEquiv_toEquiv_inl (x : X) (p : s.P x) (h : H) :
    (s.twistTrivialEquiv μ hμ hρμ hρn hρc hμ₁).toEquiv x
        (Extend.inl μ hμ (P := (s.fiberProd H (Bundle.Trivial X H)).P)
          (FiberProd.mk (Q := Bundle.Trivial X H) p h)) =
      op (μ (1, h)) • p :=
  extendEquivOfEquivariant_toEquiv_inl _ _ _ _ _ _ _ _ _ _ _ x _

end Trivial

/-! ### Pullback -/

section Pullback

variable (s : OrthonormalFrameLift F E n G ρ) {H : Type*} [Group H] [TopologicalSpace H]
  {Q : X → Type w} [TopologicalSpace (TotalSpace H Q)] [∀ x, TopologicalSpace (Q x)]
  [FiberBundle H Q] [∀ x, MulAction Hᵐᵒᵖ (Q x)] [PrincipalBundle H Q]
  (μ : G × H →* G) (hμ : Continuous μ) (hρμ : ρ.comp μ = ρ.comp (MonoidHom.fst G H))
  (hρn : ∀ g v, ‖WithLp.toLp 2 (ρ g v)‖ = ‖WithLp.toLp 2 v‖)
  (hρc : ∀ v, Continuous fun g ↦ ρ g v)

variable {Y : Type*} [TopologicalSpace Y] {K : Type*} [FunLike K Y X] [ContinuousMapClass K Y X]

/-- **The frame of `[(p, q), 1]`** in the pullback of the twist of a lift `s` by `Q` is the frame
of `p` in the pullback of `s`. -/
@[simp]
theorem toFrame_pullback_twist_inl [ContinuousMul G] (g : K) (y : Y) (p : s.P (g y))
    (q : Q (g y)) :
    ((s.twist Q μ hμ hρμ hρn hρc).pullback g).toFrame
        ⟨y, Extend.inl μ hμ (P := (s.fiberProd H Q).P) (FiberProd.mk p q)⟩ =
      (s.pullback g).toFrame ⟨y, p⟩ :=
  ((s.fiberProd H Q).toFrame_pullback_extend_inl _ _ _ _ _ g y (FiberProd.mk p q)).trans
    (s.toFrame_pullback_fiberProd_mk g y p q)

variable [IsTopologicalGroup G] [∀ x, Nonempty (Q x)]

/-- **Twisting commutes with pullback**: for a continuous map `g : Y → X`,
`(g^* s).twist (g^* Q) ≃ g^* (s.twist Q)`. Over `y`, both principal bundles are
`(P_{g y} × Q_{g y}) ×_μ G`, and the equivalence is `[(p, q), a] ↦ [(p, q), a]`. Mathlib's
`FiberBundle.pullback` asks for nonempty fibres of `Q` to pull it back. -/
noncomputable def twistPullbackEquiv (g : K) :
    ((s.pullback g).twist ((g : Y → X) *ᵖ Q) μ hμ hρμ hρn hρc).Equiv
      ((s.twist Q μ hμ hρμ hρn hρc).pullback g) :=
  ((fiberProdPullbackEquiv (H := H) (Q := Q) s g).extend μ hμ _ _ _).trans
    ((s.fiberProd H Q).extendPullbackEquiv _ _ _ _ _ g)

/-- The equivalence `(g^* s).twist (g^* Q) ≃ g^* (s.twist Q)` sends `[(p, q), a]` to
`[(p, q), a]`. -/
theorem twistPullbackEquiv_toEquiv_mk (g : K) (y : Y) (p : s.P (g y)) (q : Q (g y)) (a : G) :
    (s.twistPullbackEquiv (Q := Q) μ hμ hρμ hρn hρc g).toEquiv y
        (Extend.mk μ hμ (P := ((s.pullback g).fiberProd H ((g : Y → X) *ᵖ Q)).P)
          (FiberProd.mk p q) a) =
      Extend.mk μ hμ (P := (s.fiberProd H Q).P) (FiberProd.mk p q) a := by
  unfold twistPullbackEquiv
  refine (DFunLike.congr_fun (Equiv.trans_toEquiv _ _ y) _).trans ?_
  refine (congrArg (((s.fiberProd H Q).extendPullbackEquiv _ _ _ _ _ g).toEquiv y)
    ((Equiv.extend_toEquiv_mk _ _ _ _ _ _ y _ a).trans ?_)).trans
      ((s.fiberProd H Q).extendPullbackEquiv_toEquiv_mk _ _ _ _ _ g y _ a)
  exact congrArg (Extend.mk _ _ · a) (fiberProdPullbackEquiv_toEquiv_mk s g y p q)

/-- The equivalence `(g^* s).twist (g^* Q) ≃ g^* (s.twist Q)` sends `[(p, q), 1]` to
`[(p, q), 1]`. -/
theorem twistPullbackEquiv_toEquiv_inl (g : K) (y : Y) (p : s.P (g y)) (q : Q (g y)) :
    (s.twistPullbackEquiv (Q := Q) μ hμ hρμ hρn hρc g).toEquiv y
        (Extend.inl μ hμ (P := ((s.pullback g).fiberProd H ((g : Y → X) *ᵖ Q)).P)
          (FiberProd.mk p q)) =
      Extend.inl μ hμ (P := (s.fiberProd H Q).P) (FiberProd.mk p q) :=
  (congrArg _ (Extend.inl_def _ _ _)).trans
    ((s.twistPullbackEquiv_toEquiv_mk (Q := Q) μ hμ hρμ hρn hρc g y p q 1).trans
      (Extend.inl_def _ _ _).symm)

end Pullback

/-! ### Transport along fibrewise isometries -/

section Map

variable [ContinuousMul G] (s : OrthonormalFrameLift F E n G ρ) {H : Type*} [Group H]
  [TopologicalSpace H] (Q : X → Type w) [TopologicalSpace (TotalSpace H Q)]
  [∀ x, TopologicalSpace (Q x)] [FiberBundle H Q] [∀ x, MulAction Hᵐᵒᵖ (Q x)] [PrincipalBundle H Q]
  (μ : G × H →* G) (hμ : Continuous μ) (hρμ : ρ.comp μ = ρ.comp (MonoidHom.fst G H))
  (hρn : ∀ g v, ‖WithLp.toLp 2 (ρ g v)‖ = ‖WithLp.toLp 2 v‖)
  (hρc : ∀ v, Continuous fun g ↦ ρ g v)
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {E' : X → Type w}
  [TopologicalSpace (TotalSpace F' E')] [∀ x, NormedAddCommGroup (E' x)]
  [∀ x, InnerProductSpace ℝ (E' x)] [FiberBundle F' E'] [VectorBundle ℝ F' E']
  {Φ : ∀ x, E x ≃ₗᵢ[ℝ] E' x}
  {hΦ : Continuous fun v : TotalSpace F E ↦ (⟨v.proj, Φ v.proj v.snd⟩ : TotalSpace F' E')}

/-- **Twisting commutes with transport**: twisting by `Q` the transport of `s` along fibrewise
isometries `Φ x : E x ≃ₗᵢ[ℝ] E' x` is transporting the twist of `s`. -/
theorem twist_map :
    (s.map Φ hΦ).twist Q μ hμ hρμ hρn hρc = (s.twist Q μ hμ hρμ hρn hρc).map Φ hΦ := by
  rw [twist, twist, fiberProd_map]
  exact (s.fiberProd H Q).extend_map μ hμ hρμ hρn hρc

end Map

/-! ### Twisting an extension, and twisting twice -/

section Twice

variable [IsTopologicalGroup G] (s : OrthonormalFrameLift F E n G ρ)
  {H : Type w} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {Q Q' : X → Type w} [TopologicalSpace (TotalSpace H Q)] [∀ x, TopologicalSpace (Q x)]
  [FiberBundle H Q] [∀ x, MulAction Hᵐᵒᵖ (Q x)] [PrincipalBundle H Q]
  [TopologicalSpace (TotalSpace H Q')] [∀ x, TopologicalSpace (Q' x)]
  [FiberBundle H Q'] [∀ x, MulAction Hᵐᵒᵖ (Q' x)] [PrincipalBundle H Q']
  (μ : G × H →* G) (hμ : Continuous μ) (hρμ : ρ.comp μ = ρ.comp (MonoidHom.fst G H))
  (hρn : ∀ g v, ‖WithLp.toLp 2 (ρ g v)‖ = ‖WithLp.toLp 2 v‖)
  (hρc : ∀ v, Continuous fun g ↦ ρ g v)

section Extend

variable {K : Type*} [Group K] [TopologicalSpace K] {ρ' : K →* (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)}
  (s' : OrthonormalFrameLift F E n K ρ') (σ : K →* G) (hσ : Continuous σ) (hσρ : ρ.comp σ = ρ')

/-- **Comparing a twisted extension with a lift** `t` along `ρ`: for a lift `s'` along `ρ ∘ σ`
with principal bundle `P'`, a continuous frame-preserving map `f` from `P' ×_X Q'` to the
principal bundle of `t`, equivariant along `μ ∘ (σ × id) : K × H →* G`, gives
`(s'.extend σ).twist Q' ≃ t`, by `[([p, a], q'), b] ↦ f (p, q') • μ (a, 1) b`
(`TauCeti.OrthonormalFrameLift.extendTwistEquivOfEquivariant_toEquiv_mk`). It is assembled from
`TauCeti.OrthonormalFrameLift.extendFiberProdEquiv`, `TauCeti.OrthonormalFrameLift.extendCompEquiv`
and `TauCeti.OrthonormalFrameLift.extendEquivOfEquivariant`. -/
noncomputable def extendTwistEquivOfEquivariant (t : OrthonormalFrameLift F E n G ρ)
    (f : ∀ x, (s'.fiberProd H Q').P x → t.P x)
    (hf : ∀ x z (g : K × H),
      f x (op g • z) = op (μ.comp (σ.prodMap (MonoidHom.id H)) g) • f x z)
    (hfc : Continuous fun z : TotalSpace (K × H) (s'.fiberProd H Q').P ↦
      (⟨z.proj, f z.proj z.snd⟩ : TotalSpace G t.P))
    (hff : ∀ x z, t.toFrame ⟨x, f x z⟩ = (s'.fiberProd H Q').toFrame ⟨x, z⟩) :
    ((s'.extend σ hσ hσρ hρn hρc).twist Q' μ hμ hρμ hρn hρc).Equiv t :=
  ((s'.extendFiberProdEquiv Q' σ hσ hσρ hρn hρc).symm.extend μ hμ hρμ hρn hρc).trans <|
  ((s'.fiberProd H Q').extendCompEquiv
    (ρ' := ρ.comp (MonoidHom.fst G H))
    (σ.prodMap (MonoidHom.id H)) (hσ.prodMap continuous_id)
    (MonoidHom.ext fun g ↦ DFunLike.congr_fun hσρ g.1) (fun k v ↦ hρn k.1 v)
    (fun v ↦ (hρc v).comp continuous_fst)
    μ hμ hρμ hρn hρc).symm.trans <|
  (s'.fiberProd H Q').extendEquivOfEquivariant
    (μ.comp (σ.prodMap (MonoidHom.id H))) (hμ.comp (hσ.prodMap continuous_id))
    (MonoidHom.ext fun g ↦ (DFunLike.congr_fun hρμ (σ.prodMap (MonoidHom.id H) g)).trans
      (DFunLike.congr_fun hσρ g.1)) hρn hρc t f hf hfc hff

/-- The equivalence `(s'.extend σ).twist Q' ≃ t` induced by `f` sends `[([p, a], q'), b]` to
`f (p, q') • μ (a, 1) b`. -/
@[simp]
theorem extendTwistEquivOfEquivariant_toEquiv_mk (t : OrthonormalFrameLift F E n G ρ)
    (f : ∀ x, (s'.fiberProd H Q').P x → t.P x)
    (hf : ∀ x z (g : K × H),
      f x (op g • z) = op (μ.comp (σ.prodMap (MonoidHom.id H)) g) • f x z)
    (hfc : Continuous fun z : TotalSpace (K × H) (s'.fiberProd H Q').P ↦
      (⟨z.proj, f z.proj z.snd⟩ : TotalSpace G t.P))
    (hff : ∀ x z, t.toFrame ⟨x, f x z⟩ = (s'.fiberProd H Q').toFrame ⟨x, z⟩)
    (x : X) (p : s'.P x) (q' : Q' x) (a b : G) :
    (s'.extendTwistEquivOfEquivariant μ hμ hρμ hρn hρc σ hσ hσρ t f hf hfc hff).toEquiv x
        (Extend.mk μ hμ (P := ((s'.extend σ hσ hσρ hρn hρc).fiberProd H Q').P)
          (FiberProd.mk (Extend.mk σ hσ (P := s'.P) p a) q') b) =
      op (μ (a, 1) * b) • f x (FiberProd.mk p q') := by
  -- `rw` and `simp` cannot see through the fibres of the twisted extension, so the values of the
  -- three equivalences composed in `extendTwistEquivOfEquivariant` are computed one at a time
  -- and chained by `TauCeti.OrthonormalFrameLift.Equiv.trans_toEquiv_apply_of_eq`.
  unfold extendTwistEquivOfEquivariant
  apply Equiv.trans_toEquiv_apply_of_eq
  · exact (Equiv.extend_toEquiv_mk _ _ _ _ _ _ x _ b).trans
      (congrArg (Extend.mk μ hμ · b) (Equiv.symm_toEquiv_apply_of_eq _
        ((s'.extendFiberProdEquiv_toEquiv_mk Q' σ hσ hσρ hρn hρc x p q' a 1).trans
          (congrArg _ (one_smul _ q')))))
  apply Equiv.trans_toEquiv_apply_of_eq
  · exact extendCompEquiv_symm_toEquiv_mk_mk ..
  · exact extendEquivOfEquivariant_toEquiv_mk ..

/-- The equivalence `(s'.extend σ).twist Q' ≃ t` induced by `f` sends `[([p, 1], q'), 1]` to
`f (p, q')`. -/
@[simp]
theorem extendTwistEquivOfEquivariant_toEquiv_inl (t : OrthonormalFrameLift F E n G ρ)
    (f : ∀ x, (s'.fiberProd H Q').P x → t.P x)
    (hf : ∀ x z (g : K × H),
      f x (op g • z) = op (μ.comp (σ.prodMap (MonoidHom.id H)) g) • f x z)
    (hfc : Continuous fun z : TotalSpace (K × H) (s'.fiberProd H Q').P ↦
      (⟨z.proj, f z.proj z.snd⟩ : TotalSpace G t.P))
    (hff : ∀ x z, t.toFrame ⟨x, f x z⟩ = (s'.fiberProd H Q').toFrame ⟨x, z⟩)
    (x : X) (p : s'.P x) (q' : Q' x) :
    (s'.extendTwistEquivOfEquivariant μ hμ hρμ hρn hρc σ hσ hσρ t f hf hfc hff).toEquiv x
        (Extend.inl μ hμ (P := ((s'.extend σ hσ hσρ hρn hρc).fiberProd H Q').P)
          (FiberProd.mk (Extend.inl σ hσ (P := s'.P) p) q')) =
      f x (FiberProd.mk p q') := by
  -- `rw [Extend.inl_def]` cannot see the classes `[_, 1]` through the fibres of the twisted
  -- extension, so they are unfolded to `Extend.mk _ 1` by an explicit equation.
  have h : Extend.inl μ hμ (P := ((s'.extend σ hσ hσρ hρn hρc).fiberProd H Q').P)
      (FiberProd.mk (Extend.inl σ hσ (P := s'.P) p) q') =
    Extend.mk μ hμ (P := ((s'.extend σ hσ hσρ hρn hρc).fiberProd H Q').P)
      (FiberProd.mk (Extend.mk σ hσ (P := s'.P) p 1) q') 1 :=
    (Extend.inl_def μ hμ _).trans (congrArg (fun y ↦ Extend.mk μ hμ
      (P := ((s'.extend σ hσ hσρ hρn hρc).fiberProd H Q').P) (FiberProd.mk y q') 1)
      (Extend.inl_def σ hσ (P := s'.P) p))
  rw [h, extendTwistEquivOfEquivariant_toEquiv_mk, Prod.mk_one_one, map_one, one_mul, op_one,
    one_smul]

end Extend

/-- **Comparing a twice-twisted lift with a lift** `t` along `ρ`: a continuous frame-preserving
map `f` from `(P ×_X Q) ×_X Q'` to the principal bundle of `t`, equivariant along
`μ ∘ (μ × id) : (G × H) × H →* G`, gives `(s.twist Q).twist Q' ≃ t`, by
`[([(p, q), a], q'), b] ↦ f ((p, q), q') • μ (a, 1) b`
(`TauCeti.OrthonormalFrameLift.twistTwistEquivOfEquivariant_toEquiv_mk`). It is the case
`s' = s ×_X Q`, `σ = μ` of `TauCeti.OrthonormalFrameLift.extendTwistEquivOfEquivariant`. -/
noncomputable def twistTwistEquivOfEquivariant (t : OrthonormalFrameLift F E n G ρ)
    (f : ∀ x, ((s.fiberProd H Q).fiberProd H Q').P x → t.P x)
    (hf : ∀ x z (g : (G × H) × H),
      f x (op g • z) = op (μ.comp (μ.prodMap (MonoidHom.id H)) g) • f x z)
    (hfc : Continuous fun z : TotalSpace ((G × H) × H) ((s.fiberProd H Q).fiberProd H Q').P ↦
      (⟨z.proj, f z.proj z.snd⟩ : TotalSpace G t.P))
    (hff : ∀ x z, t.toFrame ⟨x, f x z⟩ = ((s.fiberProd H Q).fiberProd H Q').toFrame ⟨x, z⟩) :
    ((s.twist Q μ hμ hρμ hρn hρc).twist Q' μ hμ hρμ hρn hρc).Equiv t :=
  (s.fiberProd H Q).extendTwistEquivOfEquivariant μ hμ hρμ hρn hρc μ hμ hρμ t f hf hfc hff

/-- The equivalence `(s.twist Q).twist Q' ≃ t` induced by `f` sends `[([(p, q), a], q'), b]` to
`f ((p, q), q') • μ (a, 1) b`. -/
@[simp]
theorem twistTwistEquivOfEquivariant_toEquiv_mk (t : OrthonormalFrameLift F E n G ρ)
    (f : ∀ x, ((s.fiberProd H Q).fiberProd H Q').P x → t.P x)
    (hf : ∀ x z (g : (G × H) × H),
      f x (op g • z) = op (μ.comp (μ.prodMap (MonoidHom.id H)) g) • f x z)
    (hfc : Continuous fun z : TotalSpace ((G × H) × H) ((s.fiberProd H Q).fiberProd H Q').P ↦
      (⟨z.proj, f z.proj z.snd⟩ : TotalSpace G t.P))
    (hff : ∀ x z, t.toFrame ⟨x, f x z⟩ = ((s.fiberProd H Q).fiberProd H Q').toFrame ⟨x, z⟩)
    (x : X) (p : s.P x) (q : Q x) (q' : Q' x) (a b : G) :
    (s.twistTwistEquivOfEquivariant μ hμ hρμ hρn hρc t f hf hfc hff).toEquiv x
        (Extend.mk μ hμ (P := ((s.twist Q μ hμ hρμ hρn hρc).fiberProd H Q').P)
          (FiberProd.mk (Extend.mk μ hμ (P := (s.fiberProd H Q).P) (FiberProd.mk p q) a) q') b) =
      op (μ (a, 1) * b) • f x (FiberProd.mk (FiberProd.mk p q) q') :=
  extendTwistEquivOfEquivariant_toEquiv_mk ..

/-- The equivalence `(s.twist Q).twist Q' ≃ t` induced by `f` sends `[([(p, q), 1], q'), 1]` to
`f ((p, q), q')`. -/
@[simp]
theorem twistTwistEquivOfEquivariant_toEquiv_inl (t : OrthonormalFrameLift F E n G ρ)
    (f : ∀ x, ((s.fiberProd H Q).fiberProd H Q').P x → t.P x)
    (hf : ∀ x z (g : (G × H) × H),
      f x (op g • z) = op (μ.comp (μ.prodMap (MonoidHom.id H)) g) • f x z)
    (hfc : Continuous fun z : TotalSpace ((G × H) × H) ((s.fiberProd H Q).fiberProd H Q').P ↦
      (⟨z.proj, f z.proj z.snd⟩ : TotalSpace G t.P))
    (hff : ∀ x z, t.toFrame ⟨x, f x z⟩ = ((s.fiberProd H Q).fiberProd H Q').toFrame ⟨x, z⟩)
    (x : X) (p : s.P x) (q : Q x) (q' : Q' x) :
    (s.twistTwistEquivOfEquivariant μ hμ hρμ hρn hρc t f hf hfc hff).toEquiv x
        (Extend.inl μ hμ (P := ((s.twist Q μ hμ hρμ hρn hρc).fiberProd H Q').P)
          (FiberProd.mk (Extend.inl μ hμ (P := (s.fiberProd H Q).P) (FiberProd.mk p q)) q')) =
      f x (FiberProd.mk (FiberProd.mk p q) q') :=
  extendTwistEquivOfEquivariant_toEquiv_inl ..

end Twice

end OrthonormalFrameLift

end TauCeti
