/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.IndexNormal
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct.Induced
public import TauCeti.GroupTheory.GroupAction.Coinduced.Transversal
public import TauCeti.RepresentationTheory.Langlands.LGroup.Basic

/-!
# The L-group of an induced action

Let `U` be a subgroup of finite index of a group `W`, and let `U` act on an affine group
`G = Spec H` over `k` through `ρ : U →* Aut H`. This file studies the L-group
`G ^ (W ⧸ U) (K) ⋊ W` of the induced action `CommHopfAlgCat.inducedAction ρ s` of `W` on the power
of `G` with the index set `W ⧸ U`.

This is the form of the L-group of a Weil restriction. Let `K'/K` be a finite separable extension
and let `G'` be a reductive group over `K'`. Fix an embedding of `K'` in a separable closure of `K`.
Take the Galois group of `K` for `W`, its subgroup that fixes `K'` for `U`, and the dual group of
`G'` with its Galois action for `G`. Then `W ⧸ U` is the set of `K`-embeddings of `K'` in a
separable closure of `K`, and the dual group of `Res_{K'/K} G'` is the product of copies of the dual
group of `G'` indexed by these embeddings, with the induced action. The file does not define the
dual group of a reductive group, so it does not contain this last comparison.

The L-group of the induced action has a description without choices. The group of points of
`G ^ (W ⧸ U)` is the group coinduced from `G(K)`, which consists of the maps `b : W → G(K)` with
`b (u * x) = ρ u • b x` for `u` in `U`, and `W` acts on it by right translation. In particular the
L-group does not depend on the choice of representatives of the cosets.

For a subgroup `U` of index two the points of `G ^ (W ⧸ U)` are the pairs of points of `G`, and the
action of `W` is explicit. This is the shape of the L-group of `Res_{ℂ/ℝ} G'`.

## Main definitions

* `TauCeti.Langlands.LGroup.powerPointsEquiv`: the coordinates of a point of `G ^ (W ⧸ U)`.
* `TauCeti.Langlands.LGroup.inducedEquivCoind`: the isomorphism of the L-group of the induced action
  with the semidirect product of the coinduced group and `W`.
* `TauCeti.Langlands.LGroup.changeTransversal`: the isomorphism between the L-groups of the induced
  actions for two choices of representatives.
* `TauCeti.Langlands.LGroup.indexTwoPointsEquiv`: the points of `G ^ (W ⧸ U)` as pairs, for a
  subgroup `U` of index two.

## Main results

* `TauCeti.Langlands.LGroup.powerPointsEquiv_pointsAction`: the action of `W` in coordinates.
* `TauCeti.Langlands.LGroup.isTopologicalGroup_inducedAction`: the L-group of the induced action is
  a topological group if `U` is open and an open subgroup of `U` acts trivially on `G`.
* `TauCeti.Langlands.LGroup.indexTwoPointsEquiv_pointsAction_of_mem` and
  `TauCeti.Langlands.LGroup.indexTwoPointsEquiv_pointsAction_of_notMem`: the action of `W` on pairs,
  for a subgroup `U` of index two.

## References

* A. Borel, *Automorphic L-functions*, §§4–5.
* K. Buzzard and T. Gee, *The conjectural connections between automorphic representations and
  Galois representations*, §2.3.
-/

public section

noncomputable section

open CategoryTheory CommHopfAlgCat SemidirectProduct TauCeti.CommHopfAlgCat

namespace TauCeti.Langlands.LGroup

universe u v w

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} {W : Type v} [Group W]
  {U : Subgroup W} [Finite (W ⧸ U)] (ρ : U →* Aut H) (s s' s'' : U.LeftTransversal)

/-- The L-group of the induced action is a topological group if `U` is open in `W` and an open
subgroup of `U` acts trivially on `G`. -/
theorem isTopologicalGroup_inducedAction [TopologicalSpace W] [IsTopologicalGroup W]
    (hU : IsOpen (U : Set W)) (hρ : IsOpen (ρ.ker : Set U)) (K : Type w) [CommRing K] [Algebra k K]
    [TopologicalSpace K] [IsTopologicalSemiring K] :
    IsTopologicalGroup (LGroup (inducedAction.{u, u} ρ s) K) :=
  isTopologicalGroup (isOpen_ker_inducedAction.{u, u} s hU hρ) K

variable (H U) (K : Type w) [CommRing K] [Algebra k K]

/-- The coordinates of a point of the power `G ^ (W ⧸ U)`, as an isomorphism of groups. It is
`CommHopfAlgCat.iteratedTensorProductPointsMulEquiv` for the constant family `G`, with the points
written as in `TauCeti.Langlands.LGroup`. -/
def powerPointsEquiv : WithConv (tensorPower.{u, u} k H (W ⧸ U) →ₐ[k] K) ≃*
    (W ⧸ U → WithConv (H →ₐ[k] K)) :=
  iteratedTensorProductPointsMulEquiv.{u, w, u} k (CommAlgCat.of k K) fun _ : W ⧸ U ↦ H

variable {H U K}

/-- The coordinate at `t` of a point is its restriction to the factor `t` of the coordinate ring. -/
theorem powerPointsEquiv_apply (p : WithConv (tensorPower.{u, u} k H (W ⧸ U) →ₐ[k] K))
    (t : W ⧸ U) :
    powerPointsEquiv H U K p t =
      BialgHom.mapDomain (includeFactor.{u, u} k (fun _ : W ⧸ U ↦ H) t).hom p :=
  (iteratedTensorProductPointsMulEquiv_apply.{u, w, u} k (CommAlgCat.of k K) _ p t).trans
    (mapDomain_eq_pointsFunctor_map _ _ _).symm

/-- **The induced action on points, in coordinates.** The coordinate of `w • p` at `t` is
`ρ (r t⁻¹ * w * r (w⁻¹ • t)) • p (w⁻¹ • t)`, where `r` gives the representatives in `s`. -/
@[simp]
theorem powerPointsEquiv_pointsAction (w : W)
    (p : WithConv (tensorPower.{u, u} k H (W ⧸ U) →ₐ[k] K)) (t : W ⧸ U) :
    powerPointsEquiv H U K (pointsAction (inducedAction.{u, u} ρ s) K w p) t =
      pointsAction ρ K ((U.monomialHom s w).left t) (powerPointsEquiv H U K p (w⁻¹ • t)) :=
  pointsAction_inducedAction.{u, w, u} ρ s w p t

variable (K) in
/-- **The L-group of the induced action without choices.** It is the semidirect product of `W` with
the group coinduced from the action of `U` on `G(K)`. -/
def inducedEquivCoind : LGroup (inducedAction.{u, u} ρ s) K ≃*
    (pointsAction ρ K).coindSubgroup ⋊[(pointsAction ρ K).coindAction] W :=
  SemidirectProduct.congr
    ((powerPointsEquiv H U K).trans ((pointsAction ρ K).coindEquivPi s).symm) (.refl W) fun w ↦ by
    refine MulEquiv.ext fun p ↦ ((pointsAction ρ K).coindEquivPi s).injective ?_
    simp only [MulEquiv.trans_apply, MulEquiv.apply_symm_apply, MulEquiv.refl_apply,
      MonoidHom.coindEquivPi_coindAction]
    ext t : 1
    simp only [powerPointsEquiv_pointsAction, WreathProduct.product_smul, WreathProduct.map_left,
      WreathProduct.map_right, Subgroup.monomialHom_right_inv, MulAut.smul_def]

@[simp]
theorem inducedEquivCoind_right (x : LGroup (inducedAction.{u, u} ρ s) K) :
    (inducedEquivCoind ρ s K x).right = x.right :=
  (rfl)

/-- The first component of the isomorphism, as a map from `W` to `G(K)`. -/
@[simp]
theorem inducedEquivCoind_left_coe (x : LGroup (inducedAction.{u, u} ρ s) K) (y : W) :
    ((inducedEquivCoind ρ s K x).left : W → WithConv (H →ₐ[k] K)) y =
      pointsAction ρ K ⟨_, U.mul_leftTransversalRep_inv_mem s y⟩
        (powerPointsEquiv H U K x.left (y⁻¹ : W)) :=
  (pointsAction ρ K).coindEquivPi_symm_apply_coe s _ y

@[simp]
theorem inducedEquivCoind_symm_right
    (y : (pointsAction ρ K).coindSubgroup ⋊[(pointsAction ρ K).coindAction] W) :
    ((inducedEquivCoind ρ s K).symm y).right = y.right :=
  (rfl)

/-- The coordinates of the inverse isomorphism are the values at the inverses of the
representatives. -/
@[simp]
theorem powerPointsEquiv_inducedEquivCoind_symm_left
    (y : (pointsAction ρ K).coindSubgroup ⋊[(pointsAction ρ K).coindAction] W) (t : W ⧸ U) :
    powerPointsEquiv H U K ((inducedEquivCoind ρ s K).symm y).left t =
      (y.left : W → WithConv (H →ₐ[k] K)) (U.leftTransversalRep s t)⁻¹ := by
  obtain ⟨x, rfl⟩ := (inducedEquivCoind ρ s K).surjective y
  rw [MulEquiv.symm_apply_apply]
  exact (congrFun (((pointsAction ρ K).coindEquivPi s).apply_symm_apply
    (powerPointsEquiv H U K x.left)) t).symm.trans ((pointsAction ρ K).coindEquivPi_apply s _ t)

variable (K) in
/-- **The L-group of the induced action does not depend on the representatives.** This is the
isomorphism of the L-groups for two transversals that is the identity on `W` and that corresponds
to the identity of the coinduced group. -/
def changeTransversal :
    LGroup (inducedAction.{u, u} ρ s) K ≃* LGroup (inducedAction.{u, u} ρ s') K :=
  (inducedEquivCoind ρ s K).trans (inducedEquivCoind ρ s' K).symm

@[simp]
theorem changeTransversal_right (x : LGroup (inducedAction.{u, u} ρ s) K) :
    (changeTransversal ρ s s' K x).right = x.right :=
  (rfl)

/-- In coordinates the change of transversal acts on the factor `t` through `r' t⁻¹ * r t`, where
`r` and `r'` give the representatives in the two transversals. -/
@[simp]
theorem powerPointsEquiv_changeTransversal_left (x : LGroup (inducedAction.{u, u} ρ s) K)
    (t : W ⧸ U) :
    powerPointsEquiv H U K (changeTransversal ρ s s' K x).left t =
      pointsAction ρ K ((U.monomialChangeTransversal s' s).left t)
        (powerPointsEquiv H U K x.left t) := by
  rw [changeTransversal, MulEquiv.trans_apply, powerPointsEquiv_inducedEquivCoind_symm_left,
    inducedEquivCoind_left_coe]
  refine congrArg₂ (fun (u : U) p ↦ pointsAction ρ K u p) (Subtype.ext ?_)
    (congrArg (powerPointsEquiv H U K x.left) ?_) <;> simp [transversalDiff_def]

@[simp]
theorem changeTransversal_self : changeTransversal ρ s s K = .refl _ :=
  MulEquiv.self_trans_symm _

@[simp]
theorem changeTransversal_symm :
    (changeTransversal ρ s s' K).symm = changeTransversal ρ s' s K :=
  (rfl)

@[simp]
theorem changeTransversal_trans :
    (changeTransversal ρ s s' K).trans (changeTransversal ρ s' s'' K) =
      changeTransversal ρ s s'' K := by
  refine MulEquiv.ext fun x ↦ ?_
  simp [changeTransversal]

/-! ### Subgroups of index two -/

section IndexTwo

variable (hU : U.index = 2) {c : W} (hc : c ∉ U)

variable (H K) in
/-- For a subgroup `U` of index two and `c ∉ U`, the points of `G ^ (W ⧸ U)` are the pairs of points
of `G`: the coordinates at the coset of `1` and at the coset of `c`. -/
def indexTwoPointsEquiv : WithConv (tensorPower.{u, u} k H (W ⧸ U) →ₐ[k] K) ≃*
    WithConv (H →ₐ[k] K) × WithConv (H →ₐ[k] K) :=
  (powerPointsEquiv H U K).trans <| .ofBijective
    ((Pi.evalMonoidHom _ ((1 : W) : W ⧸ U)).prod (Pi.evalMonoidHom _ (c : W ⧸ U))) <| by
    refine ⟨fun p q h ↦ funext fun t ↦ ?_, fun p ↦ ?_⟩
    · rcases eq_mk_one_or_eq_mk_of_index_two hU hc t with rfl | rfl
      exacts [congrArg Prod.fst h, congrArg Prod.snd h]
    · classical
      refine ⟨fun t ↦ if t = ((1 : W) : W ⧸ U) then p.1 else p.2, Prod.ext ?_ ?_⟩
      · simp
      · exact ite_eq_right (mk_ne_mk_one_of_notMem hc)

@[simp]
theorem indexTwoPointsEquiv_apply (p : WithConv (tensorPower.{u, u} k H (W ⧸ U) →ₐ[k] K)) :
    indexTwoPointsEquiv H K hU hc p =
      (powerPointsEquiv H U K p ((1 : W) : W ⧸ U), powerPointsEquiv H U K p (c : W ⧸ U)) :=
  (rfl)

variable {s} (h₁ : U.leftTransversalRep s ((1 : W) : W ⧸ U) = 1)
  (h₂ : U.leftTransversalRep s (c : W ⧸ U) = c)

include h₁ h₂

/-- For the representatives `1` and `c`, as in `Subgroup.indexTwoTransversal`, an element `w` of the
subgroup `U` of index two acts on the pairs of points by `(p, q) ↦ (w • p, (c⁻¹ * w * c) • q)`. -/
theorem indexTwoPointsEquiv_pointsAction_of_mem {w : W} (hw : w ∈ U)
    (p : WithConv (tensorPower.{u, u} k H (W ⧸ U) →ₐ[k] K)) :
    indexTwoPointsEquiv H K hU hc (pointsAction (inducedAction.{u, u} ρ s) K w p) =
      (pointsAction ρ K ⟨w, hw⟩ (indexTwoPointsEquiv H K hU hc p).1,
        pointsAction ρ K ⟨c⁻¹ * w * c, (Subgroup.normal_of_index_eq_two hU).conj_mem' w hw c⟩
          (indexTwoPointsEquiv H K hU hc p).2) := by
  have h1 : w⁻¹ • ((1 : W) : W ⧸ U) = (1 : W) := by simpa [QuotientGroup.eq] using hw
  have h2 : w⁻¹ • (c : W ⧸ U) = c := by
    simpa [QuotientGroup.eq, mul_assoc] using
      (Subgroup.normal_of_index_eq_two hU).conj_mem' w hw c
  simp only [indexTwoPointsEquiv_apply, powerPointsEquiv_pointsAction, Subgroup.monomialHom_left,
    lWord_def, h1, h2, h₁, h₂, inv_one, one_mul, mul_one]

/-- For the representatives `1` and `c`, an element `w` outside the subgroup `U` of index two acts
on the pairs of points by `(p, q) ↦ ((w * c) • q, (c⁻¹ * w) • p)`. In particular it exchanges the
two factors. -/
theorem indexTwoPointsEquiv_pointsAction_of_notMem {w : W} (hw : w ∉ U)
    (p : WithConv (tensorPower.{u, u} k H (W ⧸ U) →ₐ[k] K)) :
    indexTwoPointsEquiv H K hU hc (pointsAction (inducedAction.{u, u} ρ s) K w p) =
      (pointsAction ρ K ⟨w * c, (Subgroup.mul_mem_iff_of_index_two hU).2 (iff_of_false hw hc)⟩
          (indexTwoPointsEquiv H K hU hc p).2,
        pointsAction ρ K ⟨c⁻¹ * w, (Subgroup.mul_mem_iff_of_index_two hU).2
          (iff_of_false (mt U.inv_mem_iff.1 hc) hw)⟩ (indexTwoPointsEquiv H K hU hc p).1) := by
  have hw' := mt U.inv_mem_iff.1 hw
  have h1 : w⁻¹ • ((1 : W) : W ⧸ U) = c := smul_mk_one_of_notMem_of_index_two hU hc hw'
  have h2 : w⁻¹ • (c : W ⧸ U) = (1 : W) := smul_mk_of_notMem_of_index_two hU hc hw'
  simp only [indexTwoPointsEquiv_apply, powerPointsEquiv_pointsAction, Subgroup.monomialHom_left,
    lWord_def, h1, h2, h₁, h₂, inv_one, one_mul, mul_one]

end IndexTwo

end TauCeti.Langlands.LGroup
