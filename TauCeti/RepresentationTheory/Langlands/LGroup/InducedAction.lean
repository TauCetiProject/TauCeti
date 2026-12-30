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
import TauCeti.GroupTheory.GroupAction.Quotient.Basic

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

* `TauCeti.Langlands.LGroup.powerPointsEquiv`: the coordinates of a point of a finite power
  `G ^ κ`.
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
* `TauCeti.Langlands.LGroup.toMonoidHom_changeTransversal` and
  `TauCeti.Langlands.LGroup.continuous_changeTransversal`: the change of transversal is induced by
  an automorphism of `G ^ (W ⧸ U)`, and it is continuous.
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

variable (H) (κ : Type*) [Finite κ] (K : Type w) [CommRing K] [Algebra k K]

/-- The coordinates of a point of the finite power `G ^ κ`, as an isomorphism of groups. It is
`CommHopfAlgCat.iteratedTensorProductPointsMulEquiv` for the constant family `G`, with the points
written as in `TauCeti.Langlands.LGroup`. -/
def powerPointsEquiv : WithConv (tensorPower.{u, u} k H κ →ₐ[k] K) ≃*
    (κ → WithConv (H →ₐ[k] K)) :=
  iteratedTensorProductPointsMulEquiv.{u, w, u} k (CommAlgCat.of k K) fun _ : κ ↦ H

variable {H κ K}

/-- The coordinate at `t` of a point is its restriction to the factor `t` of the coordinate ring. -/
theorem powerPointsEquiv_apply (p : WithConv (tensorPower.{u, u} k H κ →ₐ[k] K)) (t : κ) :
    powerPointsEquiv H κ K p t =
      BialgHom.mapDomain (includeFactor.{u, u} k (fun _ : κ ↦ H) t).hom p := by
  rw [powerPointsEquiv, iteratedTensorProductPointsMulEquiv_apply, ← mapDomain_eq_pointsFunctor_map]

/-- **The induced action on points, in coordinates.** The coordinate of `w • p` at `t` is
`ρ (r t⁻¹ * w * r (w⁻¹ • t)) • p (w⁻¹ • t)`, where `r` gives the representatives in `s`. -/
@[simp]
theorem powerPointsEquiv_pointsAction (w : W)
    (p : WithConv (tensorPower.{u, u} k H (W ⧸ U) →ₐ[k] K)) (t : W ⧸ U) :
    powerPointsEquiv H (W ⧸ U) K (pointsAction (inducedAction.{u, u} ρ s) K w p) t =
      pointsAction ρ K ((U.monomialHom s w).left t) (powerPointsEquiv H (W ⧸ U) K p (w⁻¹ • t)) := by
  rw [powerPointsEquiv, pointsAction_inducedAction]

variable (K) in
/-- **The L-group of the induced action without choices.** It is the semidirect product of `W` with
the group coinduced from the action of `U` on `G(K)`. -/
def inducedEquivCoind : LGroup (inducedAction.{u, u} ρ s) K ≃*
    (pointsAction ρ K).coindSubgroup ⋊[(pointsAction ρ K).coindAction] W :=
  SemidirectProduct.congr
    ((powerPointsEquiv H (W ⧸ U) K).trans ((pointsAction ρ K).coindEquivPi s).symm) (.refl W)
    fun w ↦ by
    refine MulEquiv.ext fun p ↦ ((pointsAction ρ K).coindEquivPi s).injective ?_
    simp only [MulEquiv.trans_apply, MulEquiv.apply_symm_apply, MulEquiv.refl_apply,
      MonoidHom.coindEquivPi_coindAction]
    ext t : 1
    simp only [powerPointsEquiv_pointsAction, WreathProduct.product_smul, WreathProduct.map_left,
      WreathProduct.map_right, Subgroup.monomialHom_right_inv, MulAut.smul_def]

@[simp]
theorem inducedEquivCoind_right (x : LGroup (inducedAction.{u, u} ρ s) K) :
    (inducedEquivCoind ρ s K x).right = x.right := by
  rw [inducedEquivCoind, SemidirectProduct.congr_apply_right, MulEquiv.refl_apply]

private theorem inducedEquivCoind_left (x : LGroup (inducedAction.{u, u} ρ s) K) :
    (inducedEquivCoind ρ s K x).left =
      ((pointsAction ρ K).coindEquivPi s).symm (powerPointsEquiv H (W ⧸ U) K x.left) := by
  rw [inducedEquivCoind, SemidirectProduct.congr_apply_left, MulEquiv.trans_apply]

/-- The first component of the isomorphism, as a map from `W` to `G(K)`. -/
@[simp]
theorem inducedEquivCoind_left_coe (x : LGroup (inducedAction.{u, u} ρ s) K) (y : W) :
    ((inducedEquivCoind ρ s K x).left : W → WithConv (H →ₐ[k] K)) y =
      pointsAction ρ K ⟨_, U.mul_leftTransversalRep_inv_mem s y⟩
        (powerPointsEquiv H (W ⧸ U) K x.left (y⁻¹ : W)) := by
  rw [inducedEquivCoind_left, MonoidHom.coindEquivPi_symm_apply_coe]

@[simp]
theorem inducedEquivCoind_symm_right
    (y : (pointsAction ρ K).coindSubgroup ⋊[(pointsAction ρ K).coindAction] W) :
    ((inducedEquivCoind ρ s K).symm y).right = y.right := by
  rw [inducedEquivCoind, SemidirectProduct.congr_symm_apply_right, MulEquiv.refl_symm,
    MulEquiv.refl_apply]

/-- The coordinates of the inverse isomorphism are the values at the inverses of the
representatives. -/
@[simp]
theorem powerPointsEquiv_inducedEquivCoind_symm_left
    (y : (pointsAction ρ K).coindSubgroup ⋊[(pointsAction ρ K).coindAction] W) (t : W ⧸ U) :
    powerPointsEquiv H (W ⧸ U) K ((inducedEquivCoind ρ s K).symm y).left t =
      (y.left : W → WithConv (H →ₐ[k] K)) (U.leftTransversalRep s t)⁻¹ := by
  obtain ⟨x, rfl⟩ := (inducedEquivCoind ρ s K).surjective y
  rw [MulEquiv.symm_apply_apply, ← MonoidHom.coindEquivPi_apply, inducedEquivCoind_left,
    MulEquiv.apply_symm_apply]

variable (K) in
/-- **The L-group of the induced action does not depend on the representatives.** This is the
isomorphism of the L-groups for two transversals that is the identity on `W` and that corresponds
to the identity of the coinduced group. -/
def changeTransversal :
    LGroup (inducedAction.{u, u} ρ s) K ≃* LGroup (inducedAction.{u, u} ρ s') K :=
  (inducedEquivCoind ρ s K).trans (inducedEquivCoind ρ s' K).symm

@[simp]
theorem changeTransversal_right (x : LGroup (inducedAction.{u, u} ρ s) K) :
    (changeTransversal ρ s s' K x).right = x.right := by
  simp [changeTransversal]

/-- In coordinates the change of transversal acts on the factor `t` through `r' t⁻¹ * r t`, where
`r` and `r'` give the representatives in the two transversals. -/
@[simp]
theorem powerPointsEquiv_changeTransversal_left (x : LGroup (inducedAction.{u, u} ρ s) K)
    (t : W ⧸ U) :
    powerPointsEquiv H (W ⧸ U) K (changeTransversal ρ s s' K x).left t =
      pointsAction ρ K ((U.monomialChangeTransversal s' s).left t)
        (powerPointsEquiv H (W ⧸ U) K x.left t) := by
  rw [changeTransversal, MulEquiv.trans_apply, powerPointsEquiv_inducedEquivCoind_symm_left,
    inducedEquivCoind_left_coe]
  refine congrArg₂ (fun (u : U) p ↦ pointsAction ρ K u p) (Subtype.ext ?_)
    (congrArg (powerPointsEquiv H (W ⧸ U) K x.left) ?_) <;> simp [transversalDiff_def]

@[simp]
theorem changeTransversal_self : changeTransversal ρ s s K = .refl _ := by
  rw [changeTransversal, MulEquiv.self_trans_symm]

@[simp]
theorem changeTransversal_symm :
    (changeTransversal ρ s s' K).symm = changeTransversal ρ s' s K := by
  rw [changeTransversal, changeTransversal, MulEquiv.symm_trans, MulEquiv.symm_symm]

@[simp]
theorem changeTransversal_trans :
    (changeTransversal ρ s s' K).trans (changeTransversal ρ s' s'' K) =
      changeTransversal ρ s s'' K := by
  refine MulEquiv.ext fun x ↦ ?_
  simp [changeTransversal]

/-- **The change of transversal comes from an automorphism of `G ^ (W ⧸ U)`.** It is the map of
L-groups that is induced by the automorphism of the coordinate ring which conjugates the induced
actions for the two transversals. -/
theorem toMonoidHom_changeTransversal :
    (changeTransversal ρ s s' K).toMonoidHom =
      map (wreathTensorPower.{u, u} k H (W ⧸ U)
          (WreathProduct.map ρ (U.monomialChangeTransversal s s'))).asIso.hom (.id W)
        (fun w ↦ by
          simpa using congr(($(wreathTensorPower_monomialChangeTransversal_mul_inducedAction.{u, u}
            ρ s s' w)).asIso.hom)) K := by
  refine MonoidHom.ext fun x ↦ SemidirectProduct.ext ?_ (by simp)
  refine (powerPointsEquiv H (W ⧸ U) K).injective (funext fun t ↦ ?_)
  have h : U.monomialChangeTransversal s' s = (U.monomialChangeTransversal s s')⁻¹ :=
    eq_inv_of_mul_eq_one_left (by simp [Subgroup.monomialChangeTransversal_mul])
  rw [MulEquiv.coe_toMonoidHom, powerPointsEquiv_changeTransversal_left, map_left,
    ← pointsAction_symm_apply, ← MulAut.inv_def, ← map_inv, ← map_inv, ← h, powerPointsEquiv,
    pointsAction_wreathTensorPower, WreathProduct.map_left, WreathProduct.map_right,
    Subgroup.monomialChangeTransversal_right, inv_one, Equiv.Perm.one_apply]
  exact DFunLike.congr_fun (pointsAction_congr (by simp) K) _

/-- The change of transversal is continuous. So is its inverse, by `changeTransversal_symm`. -/
theorem continuous_changeTransversal [TopologicalSpace K] [TopologicalSpace W] :
    Continuous (changeTransversal ρ s s' K) := by
  rw [← MulEquiv.coe_toMonoidHom, toMonoidHom_changeTransversal]
  exact continuous_map _ _ _ K continuous_id

/-! ### Subgroups of index two -/

section IndexTwo

variable (hU : U.index = 2) {c : W} (hc : c ∉ U)

variable (H K) in
/-- For a subgroup `U` of index two and `c ∉ U`, the points of `G ^ (W ⧸ U)` are the pairs of points
of `G`: the coordinates at the coset of `1` and at the coset of `c`. -/
def indexTwoPointsEquiv : WithConv (tensorPower.{u, u} k H (W ⧸ U) →ₐ[k] K) ≃*
    WithConv (H →ₐ[k] K) × WithConv (H →ₐ[k] K) :=
  (powerPointsEquiv H (W ⧸ U) K).trans <| .ofBijective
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
      (powerPointsEquiv H (W ⧸ U) K p ((1 : W) : W ⧸ U),
        powerPointsEquiv H (W ⧸ U) K p (c : W ⧸ U)) :=
  (rfl)

/-- The coordinate at the coset of `1` of the point that belongs to a pair. -/
@[simp]
theorem powerPointsEquiv_indexTwoPointsEquiv_symm_mk_one
    (x : WithConv (H →ₐ[k] K) × WithConv (H →ₐ[k] K)) :
    powerPointsEquiv H (W ⧸ U) K ((indexTwoPointsEquiv H K hU hc).symm x) ((1 : W) : W ⧸ U) =
      x.1 := by
  have h := (indexTwoPointsEquiv H K hU hc).apply_symm_apply x
  rw [indexTwoPointsEquiv_apply] at h
  exact congrArg Prod.fst h

/-- The coordinate at the coset of `c` of the point that belongs to a pair. -/
@[simp]
theorem powerPointsEquiv_indexTwoPointsEquiv_symm_mk
    (x : WithConv (H →ₐ[k] K) × WithConv (H →ₐ[k] K)) :
    powerPointsEquiv H (W ⧸ U) K ((indexTwoPointsEquiv H K hU hc).symm x) (c : W ⧸ U) = x.2 := by
  have h := (indexTwoPointsEquiv H K hU hc).apply_symm_apply x
  rw [indexTwoPointsEquiv_apply] at h
  exact congrArg Prod.snd h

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
  have := Subgroup.normal_of_index_eq_two hU
  have h (t : W ⧸ U) : w⁻¹ • t = t :=
    QuotientGroup.smul_eq_self_of_mem_normalCore (by simpa [U.normalCore_eq_self] using hw) t
  simp only [indexTwoPointsEquiv_apply, powerPointsEquiv_pointsAction, Subgroup.monomialHom_left,
    lWord_def, h, h₁, h₂, inv_one, one_mul, mul_one]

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
