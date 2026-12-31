/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.RootModel.CocharacterTwist
public import TauCeti.RepresentationTheory.Langlands.LHom.CocycleTwist

/-!
# The L-group of a pinned action twisted by `2ρ^∨`

Let a topological group `W` act on a reductive group `G` over `k` by automorphisms that preserve a
pinning, and let `κ : W → kˣ` be a continuous character. The twist of the action by `2ρ^∨(κ)`
(`TauCeti.SplitMaximalTorus.RootModel.PinnedAction.twoWeylTwist`) has the same L-group as the pinned
action: `(g, w) ↦ (g · 2ρ^∨(κ(w)), w)` is a group isomorphism and a homeomorphism. If one of the two
L-groups is a topological group, for example if an open subgroup of `W` acts trivially through the
pinned action, then so is the other.

In geometric Satake `G` is the dual group and `κ` is a square root of the cyclotomic character. The
geometric action of the Weil group on `G` agrees with the pinned one on the torus, and it multiplies
the simple root vectors by the cyclotomic character. Over a domain of characteristic zero, the
isomorphism identifies the geometric form of the L-group with the usual one. It depends on the
choice of the square root: another choice `κ'` changes it by the central points
`2ρ^∨(κ'(w) / κ(w))`.

## Main definitions

* `TauCeti.Langlands.LGroup.twoWeylTwistContinuousMulEquiv`: the isomorphism
  `(g, w) ↦ (g · 2ρ^∨(κ(w)), w)`.

## Main results

* `TauCeti.Langlands.LGroup.exists_continuousMulEquiv_of_simpleRootVector`: the isomorphism for an
  action that is given by its effect on the torus and on the simple root vectors.
* `TauCeti.Langlands.LGroup.isTopologicalGroup_iff_of_twoWeylTwist`: the L-group of the twisted
  action is a topological group exactly when the L-group of the pinned action is.
* `TauCeti.Langlands.LGroup.twoWeylTwistContinuousMulEquiv_apply_eq_mul`: the effect of changing the
  square root.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Theorem VI.11.1 and §IX.2.
* T. Richarz, *A new approach to the geometric Satake equivalence*, Doc. Math. 19 (2014),
  209–246, Corollary 5.8.
-/

public section

noncomputable section

open CategoryTheory WithConv SemidirectProduct TauCeti.CommHopfAlgCat RootPairing

universe u

section Connected

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {k : Type u} [CommRing k] [ConnectedSpace (PrimeSpectrum k)] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [Algebra.Smooth k H] {r : ℕ}
  {P : RootDatum ι X Y} {b : P.Base} {p : TauCeti.Pinning k H r}
  {M : p.torus.RootModel p.borel b} {W : Type*} [Group W] [TopologicalSpace W]
  {a : W →* b.basedAut} [TopologicalSpace k] [IsTopologicalSemiring k]

namespace TauCeti.SplitMaximalTorus.RootModel.PinnedAction

/-- The crossed cocycle `w ↦ y(κ w)` is continuous if `κ` is. -/
theorem continuous_cocharacterCocycle (L : M.PinnedAction a) {y : Y}
    (hy : ∀ w x, P.toLinearMap ((a w : P.Aut) • x) y = P.toLinearMap x y) {κ : W →* kˣ}
    (hκ : Continuous κ) : Continuous (L.cocharacterCocycle hy κ) :=
  ((M.continuous_cocharacterPoints y).comp hκ).congr fun w ↦
    (L.cocharacterCocycle_apply hy κ w).symm

end TauCeti.SplitMaximalTorus.RootModel.PinnedAction

namespace TauCeti.Langlands.LGroup

open TauCeti.SplitMaximalTorus.RootModel

variable [Finite ι] (L : M.PinnedAction a) {ρ : W →* Aut H}

/-- **The L-group of the twist by `2ρ^∨(κ)`.** The map `(g, w) ↦ (g · 2ρ^∨(κ(w)), w)` is an
isomorphism of groups and a homeomorphism from the L-group of the twisted action `ρ` to the L-group
of the pinned action. -/
def twoWeylTwistContinuousMulEquiv {κ : W →* kˣ} (hρ : ρ = L.twoWeylTwist κ)
    (hκ : Continuous κ) : LGroup ρ k ≃ₜ* LGroup L.coordinate k :=
  cocycleTwistContinuousMulEquiv (L.twoWeylCocycle κ) (hρ.trans (L.cocharacterTwist_def _ κ))
    (L.continuous_cocharacterCocycle _ hκ)

@[simp]
theorem twoWeylTwistContinuousMulEquiv_apply {κ : W →* kˣ} (hρ : ρ = L.twoWeylTwist κ)
    (hκ : Continuous κ) (x : LGroup ρ k) :
    twoWeylTwistContinuousMulEquiv L hρ hκ x =
      ⟨x.left * M.cocharacterPoints (twoWeylVector P.flip b.flip) (κ x.right), x.right⟩ := by
  rw [twoWeylTwistContinuousMulEquiv, cocycleTwistContinuousMulEquiv_apply,
    L.cocharacterCocycle_apply]

@[simp]
theorem twoWeylTwistContinuousMulEquiv_symm_apply {κ : W →* kˣ} (hρ : ρ = L.twoWeylTwist κ)
    (hκ : Continuous κ) (x : LGroup L.coordinate k) :
    (twoWeylTwistContinuousMulEquiv L hρ hκ).symm x =
      ⟨x.left * (M.cocharacterPoints (twoWeylVector P.flip b.flip) (κ x.right))⁻¹, x.right⟩ := by
  rw [twoWeylTwistContinuousMulEquiv, cocycleTwistContinuousMulEquiv_symm_apply,
    L.cocharacterCocycle_apply]

/-- The L-group of the twist by `2ρ^∨(κ)` is a topological group exactly when the L-group of the
pinned action is. The latter holds for example if `W` is a topological group with an open subgroup
that acts trivially through the pinned action (`TauCeti.Langlands.LGroup.isTopologicalGroup`). -/
theorem isTopologicalGroup_iff_of_twoWeylTwist {κ : W →* kˣ} (hρ : ρ = L.twoWeylTwist κ)
    (hκ : Continuous κ) :
    IsTopologicalGroup (LGroup ρ k) ↔ IsTopologicalGroup (LGroup L.coordinate k) :=
  isTopologicalGroup_iff_of_cocycleTwist (L.twoWeylCocycle κ)
    (hρ.trans (L.cocharacterTwist_def _ κ)) (L.continuous_cocharacterCocycle _ hκ)

/-- **Change of the square root.** If the twists by `2ρ^∨(κ)` and `2ρ^∨(κ')` are the same action,
then the isomorphism for `κ'` is the isomorphism for `κ` multiplied by the points
`2ρ^∨(κ'(w) / κ(w))`, which are central in `G`. Over a domain of characteristic zero the twists are
the same if `κ ^ 2 = κ' ^ 2`
(`TauCeti.SplitMaximalTorus.RootModel.PinnedAction.twoWeylTwist_eq_of_sq_eq`). -/
theorem twoWeylTwistContinuousMulEquiv_apply_eq_mul {κ κ' : W →* kˣ} (hρ : ρ = L.twoWeylTwist κ)
    (hκ : Continuous κ) (hρ' : ρ = L.twoWeylTwist κ') (hκ' : Continuous κ')
    (x : LGroup ρ k) :
    twoWeylTwistContinuousMulEquiv L hρ' hκ' x =
      inl (M.cocharacterPoints (twoWeylVector P.flip b.flip) (κ' x.right / κ x.right)) *
        twoWeylTwistContinuousMulEquiv L hρ hκ x := by
  have hc := (L.cocharacterTwist_eq_cocharacterTwist_iff_isCentralPoint _ _ κ' κ).mp
    (hρ'.symm.trans hρ) x.right
  rw [← map_div] at hc
  rw [twoWeylTwistContinuousMulEquiv_apply, twoWeylTwistContinuousMulEquiv_apply]
  refine SemidirectProduct.ext ?_ (by rw [SemidirectProduct.mul_right, right_inl, one_mul])
  rw [SemidirectProduct.mul_left, left_inl, right_inl, map_one, MulAut.one_apply, ← mul_assoc,
    (hc.commute x.left).eq, mul_assoc, ← map_mul, div_mul_cancel]

end TauCeti.Langlands.LGroup

end Connected

namespace TauCeti.Langlands.LGroup

open TauCeti.SplitMaximalTorus.RootModel

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
  {k : Type u} [CommRing k] [IsDomain k] [CharZero k] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [Algebra.Smooth k H] {r : ℕ}
  {P : RootDatum ι X Y} {b : P.Base} {p : TauCeti.Pinning k H r}
  {M : p.torus.RootModel p.borel b} {W : Type*} [Group W] [TopologicalSpace W]
  {a : W →* b.basedAut} [TopologicalSpace k] [IsTopologicalSemiring k]
  (L : M.PinnedAction a) {ρ : W →* Aut H}

/-- **Comparison of the geometric and the pinned L-group.** Let `ρ` be an action that agrees with
the pinned action on the universal point of the torus and sends the simple root vector `X_i` to
`κ(w) ^ 2 • X_{w i}`. Then `(g, w) ↦ (g · 2ρ^∨(κ(w)), w)` is a group isomorphism and a
homeomorphism from the L-group of `ρ` to the L-group of the pinned action. -/
theorem exists_continuousMulEquiv_of_simpleRootVector {κ : W →* kˣ} (hκ : Continuous κ)
    (htorus : ∀ w, pointsAction ρ _ w
        (M.torusPoints (MonoidAlgebra.of k (Multiplicative X)).toHomUnits) =
      pointsAction L.coordinate _ w
        (M.torusPoints (MonoidAlgebra.of k (Multiplicative X)).toHomUnits))
    (hroot : ∀ w i, Derivation.dualCotangentMap (ρ w).asIso.inv.hom (M.simpleRootVector i) =
      κ w ^ 2 • M.simpleRootVector (b.basedAutSupportPerm (a w) i)) :
    ∃ e : LGroup ρ k ≃ₜ* LGroup L.coordinate k, ∀ x, e x =
      ⟨x.left * M.cocharacterPoints (twoWeylVector P.flip b.flip) (κ x.right), x.right⟩ :=
  ⟨_, twoWeylTwistContinuousMulEquiv_apply L (L.eq_twoWeylTwist htorus hroot) hκ⟩

end TauCeti.Langlands.LGroup
