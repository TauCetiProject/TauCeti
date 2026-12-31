/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Topology
public import TauCeti.RepresentationTheory.Langlands.LGroup.CocycleTwist

/-!
# The L-group of a pinned action twisted by `2ρ^∨`

Let a topological group `W` act on a reductive group `G` over `k` by automorphisms that preserve a
pinning, let `κ : W → kˣ` be a character, and let `K` be a topological ring and a `k`-algebra such
that `κ`, as a character with values in `Kˣ`, is continuous. The twist of the action by `2ρ^∨(κ)`
(`TauCeti.SplitMaximalTorus.RootModel.PinnedAction.twoWeylTwist`) has the same L-group `G(K) ⋊ W` as
the pinned action: `(g, w) ↦ (g · 2ρ^∨(κ(w)), w)` is a group isomorphism and a homeomorphism. If one
of the two L-groups is a topological group, for example if an open subgroup of `W` acts trivially
through the pinned action, then so is the other.

In geometric Satake `G` is the dual group and `κ` is a square root of the cyclotomic character. The
geometric action of the Weil group on `G` agrees with the pinned one on the torus, and it sends the
simple root vector `X_i` to `χ(w) • X_{w i}` for the cyclotomic character `χ = κ ^ 2`. Over a domain
of characteristic zero it is therefore the twist by `2ρ^∨(κ)`
(`TauCeti.SplitMaximalTorus.RootModel.PinnedAction.eq_twoWeylTwist`), and the isomorphism identifies
the geometric form of the L-group with the usual one. It can depend on the choice of the square
root: another choice `κ'` changes it by the central points `2ρ^∨(κ'(w) / κ(w))`.

## Main definitions

* `TauCeti.Langlands.LGroup.twoWeylTwistContinuousMulEquiv`: the isomorphism
  `(g, w) ↦ (g · 2ρ^∨(κ(w)), w)`.

## Main results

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

namespace TauCeti.Langlands.LGroup

open TauCeti.SplitMaximalTorus.RootModel

universe u

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {k : Type u} [CommRing k] [ConnectedSpace (PrimeSpectrum k)] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [Algebra.Smooth k H] {r : ℕ}
  {P : RootDatum ι X Y} {b : P.Base} {p : TauCeti.Pinning k H r}
  {M : p.torus.RootModel p.borel b} {W : Type*} [Group W] [TopologicalSpace W]
  {a : W →* b.basedAut} (L : M.PinnedAction a) {ρ : W →* Aut H}
  {K : Type*} [CommRing K] [Algebra k K] [TopologicalSpace K] [IsTopologicalSemiring K]

/-- **The L-group of the twist by `2ρ^∨(κ)`.** The map `(g, w) ↦ (g · 2ρ^∨(κ(w)), w)` is an
isomorphism of groups and a homeomorphism from the L-group of the twisted action `ρ` to the L-group
of the pinned action. Here `κ(w)` stands for its image in `Kˣ`, which has to be continuous in `w`.
If `ρ` is given by its effect on the torus and on the simple root vectors, as in geometric Satake,
then `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.eq_twoWeylTwist` gives the hypothesis `hρ`
over a domain `k` of characteristic zero. -/
def twoWeylTwistContinuousMulEquiv {κ : W →* kˣ} (hρ : ρ = L.twoWeylTwist κ)
    (hκ : Continuous fun w ↦ Units.map (algebraMap k K).toMonoidHom (κ w)) :
    LGroup ρ K ≃ₜ* LGroup L.coordinate K :=
  cocycleTwistContinuousMulEquiv _ (hρ.trans (L.cocharacterTwist_def _ κ))
    (L.continuous_cocharacterCocycle _ hκ)

/-- The isomorphism for the twist by `2ρ^∨(κ)` is the isomorphism for the twist by the crossed
cocycle `w ↦ 2ρ^∨(κ(w))`. -/
theorem twoWeylTwistContinuousMulEquiv_def {κ : W →* kˣ} (hρ : ρ = L.twoWeylTwist κ)
    (hκ : Continuous fun w ↦ Units.map (algebraMap k K).toMonoidHom (κ w)) :
    twoWeylTwistContinuousMulEquiv L hρ hκ =
      cocycleTwistContinuousMulEquiv _ (hρ.trans (L.cocharacterTwist_def _ κ))
        (L.continuous_cocharacterCocycle _ hκ) :=
  (rfl)

@[simp]
theorem twoWeylTwistContinuousMulEquiv_apply {κ : W →* kˣ} (hρ : ρ = L.twoWeylTwist κ)
    (hκ : Continuous fun w ↦ Units.map (algebraMap k K).toMonoidHom (κ w)) (x : LGroup ρ K) :
    haveI := M.finite_index
    twoWeylTwistContinuousMulEquiv L hρ hκ x =
      ⟨x.left * M.cocharacterPoints (twoWeylVector P.flip b.flip)
        (Units.map (algebraMap k K).toMonoidHom (κ x.right)), x.right⟩ := by
  rw [twoWeylTwistContinuousMulEquiv_def, cocycleTwistContinuousMulEquiv_apply,
    L.mapCocycle_cocharacterCocycle_apply]

@[simp]
theorem twoWeylTwistContinuousMulEquiv_symm_apply {κ : W →* kˣ} (hρ : ρ = L.twoWeylTwist κ)
    (hκ : Continuous fun w ↦ Units.map (algebraMap k K).toMonoidHom (κ w))
    (x : LGroup L.coordinate K) :
    haveI := M.finite_index
    (twoWeylTwistContinuousMulEquiv L hρ hκ).symm x =
      ⟨x.left * (M.cocharacterPoints (twoWeylVector P.flip b.flip)
        (Units.map (algebraMap k K).toMonoidHom (κ x.right)))⁻¹, x.right⟩ := by
  rw [twoWeylTwistContinuousMulEquiv_def, cocycleTwistContinuousMulEquiv_symm_apply,
    L.mapCocycle_cocharacterCocycle_apply]

/-- The L-group of the twist by `2ρ^∨(κ)` is a topological group exactly when the L-group of the
pinned action is. The latter holds for example if `W` is a topological group with an open subgroup
that acts trivially through the pinned action (`TauCeti.Langlands.LGroup.isTopologicalGroup`). -/
theorem isTopologicalGroup_iff_of_twoWeylTwist {κ : W →* kˣ} (hρ : ρ = L.twoWeylTwist κ)
    (hκ : Continuous fun w ↦ Units.map (algebraMap k K).toMonoidHom (κ w)) :
    IsTopologicalGroup (LGroup ρ K) ↔ IsTopologicalGroup (LGroup L.coordinate K) :=
  isTopologicalGroup_iff_of_cocycleTwist _
    (hρ.trans (L.cocharacterTwist_def _ κ)) (L.continuous_cocharacterCocycle _ hκ)

/-- **Change of the square root.** If the twists by `2ρ^∨(κ)` and `2ρ^∨(κ')` are the same action,
then the isomorphism for `κ'` is the isomorphism for `κ` multiplied by the points
`2ρ^∨(κ'(w) / κ(w))`, which are central in `G`. Over a domain `k` the twists are the same if
`κ ^ 2 = κ' ^ 2`
(`TauCeti.SplitMaximalTorus.RootModel.PinnedAction.twoWeylTwist_eq_of_sq_eq`). -/
theorem twoWeylTwistContinuousMulEquiv_apply_eq_mul {κ κ' : W →* kˣ} (hρ : ρ = L.twoWeylTwist κ)
    (hκ : Continuous fun w ↦ Units.map (algebraMap k K).toMonoidHom (κ w))
    (hρ' : ρ = L.twoWeylTwist κ')
    (hκ' : Continuous fun w ↦ Units.map (algebraMap k K).toMonoidHom (κ' w)) (x : LGroup ρ K) :
    haveI := M.finite_index
    twoWeylTwistContinuousMulEquiv L hρ' hκ' x =
      inl (M.cocharacterPoints (twoWeylVector P.flip b.flip)
        (Units.map (algebraMap k K).toMonoidHom (κ' x.right / κ x.right))) *
        twoWeylTwistContinuousMulEquiv L hρ hκ x := by
  rw [twoWeylTwistContinuousMulEquiv_def, twoWeylTwistContinuousMulEquiv_def,
    cocycleTwistContinuousMulEquiv_apply_eq_mul _ (hρ.trans (L.cocharacterTwist_def _ κ))
      (L.continuous_cocharacterCocycle _ hκ),
    L.mapCocycle_cocharacterCocycle_apply, L.mapCocycle_cocharacterCocycle_apply,
    map_div (Units.map (algebraMap k K).toMonoidHom), map_div (M.cocharacterPoints (R := K) _)]

end TauCeti.Langlands.LGroup
