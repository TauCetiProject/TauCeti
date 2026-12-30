/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
public import TauCeti.Algebra.AlgebraicGroup.Pinning.RootModel.DualCenter
public import TauCeti.RepresentationTheory.Langlands.LGroup.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.Vanishing
import TauCeti.GroupTheory.SemidirectProduct

/-!
# Central elements of the L-group

Let a group `W` act on an affine group `G` over a field `k`. If `G(k)` is Zariski dense, the
elements of `G(k)` that are central in the L-group `G(k) ⋊ W` are the central points of `G` fixed
by `W`.

Let `G'` be the pinned dual group of a reductive group with algebraic fundamental group `π₁`, with
the action of `W` through automorphisms that preserve the pinning, as in
`TauCeti.Algebra.AlgebraicGroup.Pinning.RootModel.DualCenter`. Then the elements of `G'(k)` that are
central in `G'(k) ⋊ W` are the homomorphisms `(π₁)_W → kˣ`, where `(π₁)_W` is the group of
coinvariants of `W` on `π₁`. This assumes that the maximal torus of `G'` contains the centre, which
holds in characteristic zero (`TauCeti.SplitMaximalTorus.definingIdeal_le_of_isCentral`), and that
`G'(k)` is Zariski dense, which holds if `k` is algebraically closed
(`TauCeti.HopfIdeal.vanishingIdeal_top`).

## Main definitions

* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.comapInlCenterMulEquiv`: the elements of `G'(k)`
  that are central in the L-group are the homomorphisms `(π₁)_W → kˣ`.

## Main results

* `TauCeti.Langlands.LGroup.comap_inl_center`: if `G(k)` is Zariski dense, the elements of `G(k)`
  that are central in the L-group are the central points fixed by the action.
* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.inl_torusPoints_comp_mkQ_mem_center_iff`: the
  point given by `χ : π₁ → Aˣ` is central in the L-group exactly when `χ` factors through the
  coinvariants.

## References

* R. E. Kottwitz, *Stable trace formula: cuspidal tempered terms*, Duke Math. J. 51 (1984), §1.
* T. Kaletha, *Rigid inner forms of real and p-adic groups*, §5.
-/

public section

noncomputable section

open WithConv TauCeti.CommHopfAlgCat TauCeti.Langlands

/-- **The central elements of the L-group in the group.** Let a group `W` act on an affine group `G`
over a field `k` whose rational points are Zariski dense. An element of `G(k)` is central in the
L-group `G(k) ⋊ W` exactly when it is a central point of `G` and fixed by `W`. -/
theorem TauCeti.Langlands.LGroup.comap_inl_center {k : Type*} [Field k]
    {H : _root_.CommHopfAlgCat k} {W : Type*} [Group W] (σ : W →* CategoryTheory.Aut H)
    (hk : HopfIdeal.vanishingIdeal (⊤ : Subgroup (WithConv (H →ₐ[k] k))) = ⊥) :
    (Subgroup.center (LGroup σ k)).comap SemidirectProduct.inl =
      HopfAlgebra.center k H k ⊓ ⨅ w, fixedSubgroup (pointsAction σ k w : _ →* _) := by
  ext g
  simp [SemidirectProduct.inl_mem_center_iff, Subgroup.mem_iInf,
    HopfAlgebra.isCentralPoint_iff_mem_center_of_vanishingIdeal_top_eq_bot hk]

namespace TauCeti.SplitMaximalTorus.RootModel

universe u

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {k : Type u}
  {P : RootDatum ι X Y} {b : P.Base} {r : ℕ}

variable [Field k] {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] [Algebra.Smooth k H]
  {p : Pinning k H r} {N : p.torus.RootModel p.borel b.flip}
  {W : Type*} [Group W] {a : W →* b.basedAut} (L : N.PinnedAction (b.dualGaloisAction a))
include L

/-- **Central elements of the L-group.** The point of `G'(A)` given by `χ : π₁ → Aˣ` is central in
the L-group `G'(A) ⋊ W` exactly when `χ` is trivial on the kernel of the projection of `π₁` to its
coinvariants. -/
theorem PinnedAction.inl_torusPoints_comp_mkQ_mem_center_iff
    {A : Type*} [CommRing A] [Algebra k A] (χ : Multiplicative (Y ⧸ P.corootSpan ℤ) →* Aˣ) :
    (SemidirectProduct.inl
        (N.torusPoints (χ.comp (P.corootSpan ℤ).mkQ.toAddMonoidHom.toMultiplicative)) :
      LGroup L.coordinate A) ∈ Subgroup.center (LGroup L.coordinate A) ↔
      (P.fundamentalGroupRepresentation (b.basedAut.subtype.comp a)).toMulAut.coinvariantsKer ≤
        χ.ker := by
  have := p.reductive.reductiveCommHopfAlgProperty.geometricallyConnected.connectedSpace
  rw [SemidirectProduct.inl_mem_center_iff, L.forall_pointsAction_torusPoints_comp_mkQ_eq_iff]
  -- The root lattice of `P.flip` is the coroot lattice of `P` by definition, see
  -- `RootPairing.rootSpan_flip`.
  exact and_iff_right (HopfAlgebra.center_le_center
    (HopfAlgebra.mem_center.mpr (N.isCentralPoint_torusPoints_comp_mkQ χ)))

variable (hZ : p.torus.definingIdeal ≤ CommHopfAlgCat.centerDefiningIdeal H)
  (hk : HopfIdeal.vanishingIdeal (⊤ : Subgroup (WithConv (H →ₐ[k] k))) = ⊥)
include hZ hk

/-- **The central elements of the L-group in the dual group.** If the maximal torus of `G'` contains
the centre and the rational points of `G'` are Zariski dense, the group of elements of `G'(k)` that
are central in the L-group `G'(k) ⋊ W`, which is the group `Z(G')(k)^W`, is isomorphic to
`Hom((π₁)_W, kˣ)`. This is the case `A = k` of `coinvariantsPointsMulEquiv`. -/
def PinnedAction.comapInlCenterMulEquiv :
    (Multiplicative (Representation.Coinvariants
      (P.fundamentalGroupRepresentation (b.basedAut.subtype.comp a))) →* kˣ) ≃*
      (Subgroup.center (LGroup L.coordinate k)).comap SemidirectProduct.inl :=
  (L.coinvariantsPointsMulEquiv hZ k).trans
    (MulEquiv.subgroupCongr (LGroup.comap_inl_center L.coordinate hk).symm)

/-- The central element of the L-group attached to `χ : (π₁)_W → kˣ` is the point
`coinvariantsPoints` of the dual torus. -/
@[simp]
theorem PinnedAction.coe_comapInlCenterMulEquiv_apply
    (χ : Multiplicative (Representation.Coinvariants
      (P.fundamentalGroupRepresentation (b.basedAut.subtype.comp a))) →* kˣ) :
    (L.comapInlCenterMulEquiv hZ hk χ : WithConv (H →ₐ[k] k)) =
      N.coinvariantsPoints (b.basedAut.subtype.comp a) k χ := by
  rw [comapInlCenterMulEquiv, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply,
    coe_coinvariantsPointsMulEquiv_apply]

end TauCeti.SplitMaximalTorus.RootModel
