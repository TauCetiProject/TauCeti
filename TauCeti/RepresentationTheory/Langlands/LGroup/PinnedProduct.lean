/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Product
public import TauCeti.RepresentationTheory.Langlands.LGroup.Product
import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.IsomorphismTheorem

/-!
# The dual group and the L-group of a product of reductive groups

Let `(P k, b k)`, for `k` in a finite type, be the based root data of reductive groups `G k`, on
which a group `Γ` acts, for example a Galois group. The based root datum `(Q, c)` of a product of
the `G k` is the orthogonal sum of the `(P k, b k)`, with the action of `Γ` factor by factor. In
this file `(Q, c)` is any based root datum with an equivariant equivalence `g` from the orthogonal
sum, so that no product of groups over the base field is needed. Let pinned groups `D k` and `D'`
realize the duals of the `(P k, b k)` and of `(Q, c)`, with lifts of the dual actions of `Γ`.

The dual of an orthogonal sum is the orthogonal sum of the duals, and the product of the `D k` is
a pinned group which realizes it. So over a field of characteristic zero, the isomorphism theorem
gives exactly one isomorphism of pinned groups `D' ≅ ∏ k, D k` over the dual of `g`. By uniqueness
of pinned isomorphisms it is equivariant. Hence `D'(K)` is the product of the `D k (K)`, with `Γ`
acting on every factor, and the L-group `D'(K) ⋊ Γ` is the fibre product over `Γ` of the L-groups
`D k (K) ⋊ Γ`.

Over a domain of characteristic zero, such as `ℤ`, the results hold for every pinned isomorphism
`D' ≅ ∏ k, D k`, and the existence is a hypothesis.

## Main results

* `TauCeti.Langlands.piAction_hom_comp`: a pinned isomorphism with a product is equivariant.
* `TauCeti.Langlands.existsUnique_isPinnedIso_dualPi`: the dual group of a product is, as a pinned
  group, the product of the dual groups, over a field of characteristic zero.
* `TauCeti.Langlands.dualGroup_prod`: the points of the dual group and the L-group of a product.

## References

* A. Borel, *Automorphic L-functions*, §2.
* K. Buzzard and T. Gee, *The conjectural connections between automorphic representations
  and Galois representations*, arXiv:1009.0785v3, §2.1.
* B. Conrad, *Reductive Group Schemes* (2014), Theorem 6.1.17.
-/

public section

open CategoryTheory SemidirectProduct TauCeti.SplitMaximalTorus TauCeti.SplitMaximalTorus.RootModel
open CommHopfAlgCat (iteratedTensorProduct piAction
  iteratedTensorProductPointsMulEquiv_apply_eq_mapDomain)
open TauCeti.CommHopfAlgCat (pointsAction quotientPointsSubgroup)

namespace TauCeti.Langlands

universe u

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {ι X Y : κ → Type*} [∀ k, AddCommGroup (X k)]
  [∀ k, AddCommGroup (Y k)] {P : ∀ k, RootDatum (ι k) (X k) (Y k)} {b : ∀ k, (P k).Base}
  {ι' X' Y' : Type*} [AddCommGroup X'] [AddCommGroup Y'] {Q : RootDatum ι' X' Y'} {c : Q.Base}
  {r : κ → ℕ} {n : ℕ}

section Domain

variable {Γ : Type*} [Monoid Γ] {R : Type u} [CommRing R] [IsDomain R] [CharZero R]
  {H : κ → _root_.CommHopfAlgCat.{u} R} [∀ k, Algebra.FiniteType R (H k)]
  [∀ k, Algebra.Smooth R (H k)] {H' : _root_.CommHopfAlgCat.{u} R} [Algebra.FiniteType R H']
  [Algebra.Smooth R H'] {p : ∀ k, Pinning R (H k) (r k)} {q : Pinning R H' n}
  {M : ∀ k, (p k).torus.RootModel (p k).borel (b k)} {N : q.torus.RootModel q.borel c}
  {φ : (∀ k, ULift.{u} (Fin (r k)) →₀ ℤ) ≃+ (ULift.{u} (Fin n) →₀ ℤ)}
  {g : (RootPairing.pi P).Equiv Q} {e : iteratedTensorProduct.{u, u} R H ≅ H'}
  (he : (pinningPi M φ).IsPinnedIso N g e)

include he in
/-- **A pinned isomorphism with a product is equivariant.** Let `e` be pinned over an equivalence
`g` of root data which carries the action of `Γ` on the orthogonal sum, given by the actions `a k`
on the factors, to the action `a'`. Then `e` intertwines the product of the lifts of the `a k` with
the lift of `a'`. -/
theorem piAction_hom_comp {a : ∀ k, Γ →* (b k).basedAut} {a' : Γ →* c.basedAut}
    (L : ∀ k, (M k).PinnedAction (a k)) (L' : N.PinnedAction a') {γ : Γ}
    (ha : (a' γ : Q.Aut) =
      g.autCongr ((RootPairing.Base.piBasedAut b).comp (MonoidHom.pi a) γ)) :
    (piAction.{u, u} (fun k ↦ (L k).coordinate) γ).asIso.hom ≫ e.hom =
      e.hom ≫ (L'.coordinate γ).asIso.hom := by
  rw [← PinnedAction.pi_coordinate (φ := φ) L]
  exact he.coordinate_hom_comp _ L' ha

end Domain

section Field

variable {R : Type u} [Field R] [CharZero R]
  {H : κ → _root_.CommHopfAlgCat.{u} R} [∀ k, Algebra.FiniteType R (H k)]
  [∀ k, Algebra.Smooth R (H k)] {H' : _root_.CommHopfAlgCat.{u} R} [Algebra.FiniteType R H']
  [Algebra.Smooth R H'] {p : ∀ k, Pinning R (H k) (r k)} {q : Pinning R H' n}
  (M : ∀ k, (p k).torus.RootModel (p k).borel (b k).flip)
  (N : q.torus.RootModel q.borel c.flip)
  (g : (RootPairing.pi P).Equiv Q) (hg : (RootPairing.Base.pi b).map g = c)

include hg in
/-- **The dual group of a product is the product of the dual groups**, as a pinned group: if `g`
is an equivalence of the orthogonal sum of the based root data `(P k, b k)` with `(Q, c)`, then
there is exactly one isomorphism between the product of the pinned groups for the duals of the
`(P k, b k)` and the pinned group for the dual of `(Q, c)` which is pinned over the dual of `g`.
The character lattice of the torus of the product can be presented by any isomorphism `φ`. -/
theorem existsUnique_isPinnedIso_dualPi
    (φ : (∀ k, ULift.{u} (Fin (r k)) →₀ ℤ) ≃+ (ULift.{u} (Fin n) →₀ ℤ)) :
    ∃! e : iteratedTensorProduct.{u, u} R H ≅ H', (pinningPi M φ).IsPinnedIso N g.dualPi e := by
  simp_rw [isPinnedIso_iff]
  exact (pinningPi M φ).existsUnique_pinning_comapOfIso_eq_reindex N g.dualPi
    (RootPairing.Base.map_dualPi g hg)

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
  {a : ∀ k, Γ →* (b k).basedAut} {a' : Γ →* c.basedAut}
  (L : ∀ k, (M k).PinnedAction ((b k).dualGaloisAction (a k)))
  (L' : N.PinnedAction (c.dualGaloisAction a'))
  (ha : ∀ γ, (a' γ : Q.Aut) =
    g.autCongr ((RootPairing.Base.piBasedAut b).comp (MonoidHom.pi a) γ))
  (K : Type*) [CommRing K] [Algebra R K] [TopologicalSpace K] [IsTopologicalSemiring K]

include hg ha in
/-- **The dual group and the L-group of a product.** Let `Γ` act on the based root data `(P k, b k)`
of reductive groups `G k`, and let `g` be an equivariant equivalence of their orthogonal sum with
`(Q, c)`, the based root datum of the product. For the pinned dual groups `D k` and `D'`, with the
lifts of the dual actions, there is an isomorphism `E : D'(K) ≃ ∏ k, D k (K)` with the following
properties.

* It is equivariant for the actions of `Γ`.
* On the dual tori it is the restriction of homomorphisms on the coweights of `Q`, along `g`, to the
  coweights of the `P k`.
* A point of `D'` lies in the Borel subgroup exactly when its components lie in the Borel subgroups
  of the `D k`.
* With the identity of `Γ` it gives an isomorphism of topological groups from the L-group
  `D'(K) ⋊ Γ` to the fibre product over `Γ` of the L-groups `D k (K) ⋊ Γ`. -/
theorem dualGroup_prod :
    ∃ E : WithConv (H' →ₐ[R] K) ≃* ∀ k, WithConv (H k →ₐ[R] K),
      (∀ γ x k, E (pointsAction L'.coordinate K γ x) k =
        pointsAction (L k).coordinate K γ (E x k)) ∧
      (∀ t k, E (N.torusPoints t) k = (M k).torusPoints
        ((t.comp g.coweightEquiv.symm.toAddMonoidHom.toMultiplicative).comp
          (AddMonoidHom.single Y k).toMultiplicative)) ∧
      (∀ x, x ∈ quotientPointsSubgroup H' q.borel (.of R K) ↔
        ∀ k, E x k ∈ quotientPointsSubgroup (H k) (p k).borel (.of R K)) ∧
      ∃ F : LGroup L'.coordinate K ≃ₜ*
          piFiberProduct fun k ↦ pointsAction (L k).coordinate K,
        ∀ x, (F x : (∀ k, LGroup (L k).coordinate K) × Γ) =
          (fun k ↦ ⟨E x.left k, x.right⟩, x.right) := by
  -- The torus of the product of the `D k` has the same character lattice as that of `D'`.
  let φ := (((LinearEquiv.piCongrRight fun k ↦ (M k).characterEquiv).symm.trans
    g.dualPi.weightEquiv).trans N.characterEquiv).toAddEquiv
  obtain ⟨e, he, -⟩ := existsUnique_isPinnedIso_dualPi M N g hg φ
  have h (γ : Γ) := piAction_hom_comp he L L'
    (RootPairing.Base.coe_dualGaloisAction_of_dualPi g (ha γ))
  refine ⟨LGroup.piPointsEquivOfIso K e, LGroup.piPointsEquivOfIso_pointsAction K e h,
    fun t k ↦ ?_, fun x ↦ ?_, LGroup.piContinuousMulEquivOfIso K e h, fun x ↦ ?_⟩
  · rw [LGroup.piPointsEquivOfIso_apply, ← RootPairing.Equiv.weightEquiv_dualPi]
    exact (iteratedTensorProductPointsMulEquiv_apply_eq_mapDomain _ _ _ _ k).symm.trans
      (he.iteratedTensorProductPointsMulEquiv_mapDomain_torusPoints t k)
  · rw [← he.mapDomain_mem_quotientPointsSubgroup_borel_iff, Pinning.pi_borel,
      HopfIdeal.mem_quotientPointsSubgroup_pi_iff]
    refine forall_congr' fun k ↦ ?_
    rw [iteratedTensorProductPointsMulEquiv_apply_eq_mapDomain, LGroup.piPointsEquivOfIso_apply]
  · rw [LGroup.coe_piContinuousMulEquivOfIso, LGroup.coe_piEquivOfIso_apply]

end Field

end TauCeti.Langlands
