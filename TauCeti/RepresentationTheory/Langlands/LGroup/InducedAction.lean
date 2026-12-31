/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct.Induced
public import TauCeti.GroupTheory.GroupAction.Coinduced.Transversal
public import TauCeti.RepresentationTheory.Langlands.LGroup.Diagonalizable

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
dual group of a reductive group, so it does not contain this last comparison. It contains the
comparison for diagonalizable groups: if the character group of `D(N)` is the module induced from
the character group of `D(M)`, the L-group of `D(N)` is the L-group of the induced action on
`D(M) ^ (W ⧸ U)`. The file `TauCeti.RepresentationTheory.Langlands.LGroup.WeilRestriction` applies
this to the Weil restriction of a torus.

The L-group of the induced action has a description without choices. The group of points of
`G ^ (W ⧸ U)` is the group coinduced from `G(K)`, which consists of the maps `b : W → G(K)` with
`b (u * x) = ρ u • b x` for `u` in `U`, and `W` acts on it by right translation. In particular the
L-group does not depend on the choice of representatives of the cosets.

For a subgroup `U` of index two, `CommHopfAlgCat.indexTwoPointsEquiv` identifies the points
of `G ^ (W ⧸ U)` with the pairs of points of `G`, and the action of `W` is explicit. This is the
shape of the L-group of `Res_{ℂ/ℝ} G'`.

## Main definitions

* `TauCeti.Langlands.LGroup.inducedEquivCoind`: the isomorphism of the L-group of the induced action
  with the semidirect product of the coinduced group and `W`.
* `TauCeti.Langlands.LGroup.changeTransversal`: the isomorphism between the L-groups of the induced
  actions for two choices of representatives.
* `TauCeti.Langlands.LGroup.diagonalizableMulEquivInducedAction`: the isomorphism of the L-group of
  a diagonalizable group with induced character group and the L-group of the induced action.

## Main results

* `TauCeti.Langlands.LGroup.isTopologicalGroup_inducedAction`: the L-group of the induced action is
  a topological group if `U` is open and an open subgroup of `U` acts trivially on `G`.
* `TauCeti.Langlands.LGroup.toMonoidHom_changeTransversal` and
  `TauCeti.Langlands.LGroup.continuous_changeTransversal`: the change of transversal is induced by
  an automorphism of `G ^ (W ⧸ U)`, and it is continuous.
* `TauCeti.Langlands.LGroup.continuous_diagonalizableMulEquivInducedAction` and
  `TauCeti.Langlands.LGroup.continuous_diagonalizableMulEquivInducedAction_symm`: the isomorphism
  for diagonalizable groups is continuous in both directions.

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

variable {K : Type w} [CommRing K] [Algebra k K]

variable (K) in
/-- **The L-group of the induced action without choices.** It is the semidirect product of `W` with
the group coinduced from the action of `U` on `G(K)`. -/
def inducedEquivCoind : LGroup (inducedAction.{u, u} ρ s) K ≃*
    (pointsAction ρ K).coindSubgroup ⋊[(pointsAction ρ K).coindAction] W :=
  SemidirectProduct.congr
    ((iteratedTensorProductPointsMulEquiv.{u, w, u} k (CommAlgCat.of k K) fun _ : W ⧸ U ↦ H).trans
      ((pointsAction ρ K).coindEquivPi s).symm) (.refl W) fun w ↦ by
    refine MulEquiv.ext fun p ↦ ((pointsAction ρ K).coindEquivPi s).injective ?_
    simp only [MulEquiv.trans_apply, MulEquiv.apply_symm_apply, MulEquiv.refl_apply,
      MonoidHom.coindEquivPi_coindAction]
    ext t : 1
    simp only [iteratedTensorProductPointsMulEquiv_pointsAction_inducedAction.{u, w, u},
      WreathProduct.product_smul, WreathProduct.map_left, WreathProduct.map_right,
      Subgroup.monomialHom_right_inv, MulAut.smul_def]

@[simp]
theorem inducedEquivCoind_right (x : LGroup (inducedAction.{u, u} ρ s) K) :
    (inducedEquivCoind ρ s K x).right = x.right := by
  rw [inducedEquivCoind, SemidirectProduct.congr_apply_right, MulEquiv.refl_apply]

private theorem inducedEquivCoind_left (x : LGroup (inducedAction.{u, u} ρ s) K) :
    (inducedEquivCoind ρ s K x).left =
      ((pointsAction ρ K).coindEquivPi s).symm
        (iteratedTensorProductPointsMulEquiv k (CommAlgCat.of k K) (fun _ : W ⧸ U ↦ H) x.left) := by
  rw [inducedEquivCoind, SemidirectProduct.congr_apply_left, MulEquiv.trans_apply]

/-- The first component of the isomorphism, as a map from `W` to `G(K)`. -/
@[simp]
theorem inducedEquivCoind_left_coe (x : LGroup (inducedAction.{u, u} ρ s) K) (y : W) :
    ((inducedEquivCoind ρ s K x).left : W → WithConv (H →ₐ[k] K)) y =
      pointsAction ρ K ⟨_, U.mul_leftTransversalRep_inv_mem s y⟩
        (iteratedTensorProductPointsMulEquiv k (CommAlgCat.of k K) (fun _ : W ⧸ U ↦ H) x.left
          (y⁻¹ : W)) := by
  rw [inducedEquivCoind_left, MonoidHom.coindEquivPi_symm_apply_coe]

@[simp]
theorem inducedEquivCoind_symm_right
    (y : (pointsAction ρ K).coindSubgroup ⋊[(pointsAction ρ K).coindAction] W) :
    ((inducedEquivCoind ρ s K).symm y).right = y.right := by
  rw [inducedEquivCoind, SemidirectProduct.congr_symm_apply_right, MulEquiv.refl_symm,
    MulEquiv.refl_apply]

/-- The coordinates of the inverse isomorphism are the values at the inverses of the
representatives. -/
@[simp↓]
theorem iteratedTensorProductPointsMulEquiv_inducedEquivCoind_symm_left
    (y : (pointsAction ρ K).coindSubgroup ⋊[(pointsAction ρ K).coindAction] W) (t : W ⧸ U) :
    iteratedTensorProductPointsMulEquiv k (CommAlgCat.of k K) (fun _ : W ⧸ U ↦ H)
        ((inducedEquivCoind ρ s K).symm y).left t =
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

/-- The change of transversal corresponds to the identity of the coinduced group. -/
@[simp]
theorem inducedEquivCoind_changeTransversal (x : LGroup (inducedAction.{u, u} ρ s) K) :
    inducedEquivCoind ρ s' K (changeTransversal ρ s s' K x) = inducedEquivCoind ρ s K x := by
  rw [changeTransversal, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]

/-- In coordinates the change of transversal acts on the factor `t` through `r' t⁻¹ * r t`, where
`r` and `r'` give the representatives in the two transversals. -/
@[simp↓]
theorem iteratedTensorProductPointsMulEquiv_changeTransversal_left
    (x : LGroup (inducedAction.{u, u} ρ s) K) (t : W ⧸ U) :
    iteratedTensorProductPointsMulEquiv k (CommAlgCat.of k K) (fun _ : W ⧸ U ↦ H)
        (changeTransversal ρ s s' K x).left t =
      pointsAction ρ K ((U.monomialChangeTransversal s' s).left t)
        (iteratedTensorProductPointsMulEquiv k (CommAlgCat.of k K) (fun _ : W ⧸ U ↦ H) x.left
          t) := by
  rw [changeTransversal, MulEquiv.trans_apply,
    iteratedTensorProductPointsMulEquiv_inducedEquivCoind_symm_left, inducedEquivCoind_left_coe]
  refine congrArg₂ (fun (u : U) p ↦ pointsAction ρ K u p) (Subtype.ext ?_)
    (congrArg
      (iteratedTensorProductPointsMulEquiv k (CommAlgCat.of k K) (fun _ : W ⧸ U ↦ H) x.left) ?_) <;>
    simp [transversalDiff_def]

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
  refine (iteratedTensorProductPointsMulEquiv k (CommAlgCat.of k K) (fun _ : W ⧸ U ↦ H)).injective
    (funext fun t ↦ ?_)
  have h : ((U.monomialChangeTransversal s' s).left t)⁻¹ =
      (U.monomialChangeTransversal s s').left t := by
    rw [← U.monomialChangeTransversal_inv s' s, PermutationWreathProduct.inv_left,
      Subgroup.monomialChangeTransversal_right, one_smul]
  -- On points both sides restrict along the automorphism `ρ (r t⁻¹ * r' t)` of the factor `t`.
  simp only [map_left, iteratedTensorProductPointsMulEquiv_mapDomain_wreathTensorPower.{u, w, u}]
  rw [MulEquiv.coe_toMonoidHom, iteratedTensorProductPointsMulEquiv_changeTransversal_left,
    pointsAction_apply, ← map_inv, h]
  simp

/-- The change of transversal is continuous. So is its inverse, by `changeTransversal_symm`. -/
theorem continuous_changeTransversal [TopologicalSpace K] [TopologicalSpace W] :
    Continuous (changeTransversal ρ s s' K) := by
  rw [← MulEquiv.coe_toMonoidHom, toMonoidHom_changeTransversal]
  exact continuous_map _ _ _ K continuous_id

/-! ### Diagonalizable groups with induced character group -/

section Diagonalizable

variable {R : Type u} [CommRing R] {W : Type v} [Group W] {U : Subgroup W} [Finite (W ⧸ U)]
  {M N : Type u} [CommGroup M] [CommGroup N] (e : N ≃* (W ⧸ U → M))
  (A : Type w) [CommRing A] [Algebra R A]

/-- The points of `D(N)` as the points of the power `D(M) ^ (W ⧸ U)`, for an isomorphism `e` of
`N` with the families of elements of `M` indexed by `W ⧸ U`. -/
private def pointsMulEquivOfPi : WithConv (MonoidAlgebra R N →ₐ[R] A) ≃* WithConv
    (tensorPower R (.of R (MonoidAlgebra R M)) (W ⧸ U) →ₐ[R] A) :=
  letI := Fintype.ofFinite (W ⧸ U)
  letI := Classical.decEq (W ⧸ U)
  (DiagonalizableGroup.pointsMulEquiv (R := R)).trans <|
    (e.monoidHomCongrLeft).trans <| (Pi.monoidHomMulEquiv (fun _ ↦ M) Aˣ).trans <|
      (MulEquiv.piCongrRight fun _ ↦ (DiagonalizableGroup.pointsMulEquiv (R := R)).symm).trans
        (iteratedTensorProductPointsMulEquiv R (CommAlgCat.of R A) fun _ : W ⧸ U ↦
          .of R (MonoidAlgebra R M)).symm

/-- The components of the point of `D(M) ^ (W ⧸ U)` attached to a point `p` of `D(N)`. -/
private theorem pointsMulEquiv_pointsMulEquivOfPi [DecidableEq (W ⧸ U)]
    (p : WithConv (MonoidAlgebra R N →ₐ[R] A)) (t : W ⧸ U) (m : M) :
    DiagonalizableGroup.pointsMulEquiv (R := R) (iteratedTensorProductPointsMulEquiv R
      (CommAlgCat.of R A) (fun _ : W ⧸ U ↦ .of R (MonoidAlgebra R M))
        (pointsMulEquivOfPi e A p) t) m =
      DiagonalizableGroup.pointsMulEquiv p (e.symm (Pi.mulSingle t m)) := by
  rw [pointsMulEquivOfPi]
  simp only [MulEquiv.trans_apply, MulEquiv.apply_symm_apply, MulEquiv.piCongrRight_apply]
  simp only [Pi.monoidHomMulEquiv, MulEquiv.coe_mk, Equiv.coe_fn_mk]
  simp only [DiagonalizableGroup.pointsMulEquiv_apply, MulEquiv.monoidHomCongrLeft_apply,
    MonoidHom.coe_comp, MonoidHom.coe_ofClass, MonoidHom.coe_mulSingle, Function.comp_apply]
  congr!

/-- The map of coordinate rings that induces `pointsMulEquivOfPi`. It sends the character `m` of the
factor `t` to the character of `D(N)` attached to the family that is `m` at `t` and trivial
elsewhere. -/
private def tensorPowerHomOfPi :
    tensorPower R (.of R (MonoidAlgebra R M)) (W ⧸ U) ⟶ .of R (MonoidAlgebra R N) :=
  open scoped Classical in
  iteratedTensorProductDesc R (fun _ : W ⧸ U ↦ .of R (MonoidAlgebra R M)) fun t ↦
    CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom R
      (e.symm.toMonoidHom.comp (MonoidHom.mulSingle (fun _ : W ⧸ U ↦ M) t)))

/-- On points, `pointsMulEquivOfPi` is restriction along `tensorPowerHomOfPi`. -/
private theorem pointsMulEquivOfPi_eq_mapDomain (p : WithConv (MonoidAlgebra R N →ₐ[R] A)) :
    pointsMulEquivOfPi e A p = BialgHom.mapDomain (tensorPowerHomOfPi e).hom p := by
  classical
  refine (iteratedTensorProductPointsMulEquiv R (CommAlgCat.of R A)
    (fun _ : W ⧸ U ↦ .of R (MonoidAlgebra R M))).injective (funext fun t ↦ ?_)
  refine (DiagonalizableGroup.pointsMulEquiv (R := R)).injective (MonoidHom.ext fun m ↦ ?_)
  rw [pointsMulEquiv_pointsMulEquivOfPi, tensorPowerHomOfPi,
    iteratedTensorProductPointsMulEquiv_mapDomain_iteratedTensorProductDesc]
  ext
  simp

/-- The inverse of `pointsMulEquivOfPi` is also restriction along a map of coordinate rings, since
`pointsMulEquivOfPi` is natural in `A`. -/
private theorem exists_pointsMulEquivOfPi_symm_eq_comp :
    ∃ ψ : MonoidAlgebra R N →ₐ[R] tensorPower R (.of R (MonoidAlgebra R M)) (W ⧸ U),
      ∀ y, (pointsMulEquivOfPi (R := R) e A).symm y = WithConv.toConv (y.ofConv.comp ψ) := by
  -- the point `ψ` over the coordinate ring of `D(M) ^ (W ⧸ U)` that corresponds to the identity
  obtain ⟨ψ, hψ⟩ := (pointsMulEquivOfPi (R := R) e _).surjective (WithConv.toConv (.id R
    (tensorPower R (.of R (MonoidAlgebra R M)) (W ⧸ U))))
  rw [pointsMulEquivOfPi_eq_mapDomain] at hψ
  refine ⟨ψ.ofConv, fun y ↦ (MulEquiv.symm_apply_eq _).2 (WithConv.ext (AlgHom.ext fun x ↦ ?_))⟩
  rw [pointsMulEquivOfPi_eq_mapDomain, BialgHom.mapDomain_apply_apply, WithConv.ofConv_toConv,
    AlgHom.comp_apply, ← BialgHom.mapDomain_apply_apply, hψ, WithConv.ofConv_toConv,
    AlgHom.id_apply]

variable {Δ : Type*} [Group Δ] {β : W →* MulAut N} {δ : Δ →* MulAut M} {f : U →* Δ}
  (s : U.LeftTransversal)
  (he : ∀ w n t, e (β w n) t = δ (f ((U.monomialHom s w).left t)) (e n (w⁻¹ • t)))

/-- **The L-group of a diagonalizable group with induced character group.** Let `W` act on the
group `N` through `β`, and let `U` act on `M` through `δ ∘ f`. If `e` identifies `N` with the
families of elements of `M` indexed by `W ⧸ U`, such that `W` acts by the formula for the induced
module, the L-group of `D(N)` is the L-group of the induced action on `D(M) ^ (W ⧸ U)`. -/
def diagonalizableMulEquivInducedAction : LGroup (β.diagonalizableAction R) A ≃*
    LGroup (inducedAction.{u, u} ((δ.diagonalizableAction R).comp f) s) A :=
  SemidirectProduct.congr (pointsMulEquivOfPi e A) (.refl W) fun w ↦ by
    classical
    refine MulEquiv.ext fun p ↦ (iteratedTensorProductPointsMulEquiv R (CommAlgCat.of R A)
      (fun _ : W ⧸ U ↦ .of R (MonoidAlgebra R M))).injective (funext fun t ↦ ?_)
    refine (DiagonalizableGroup.pointsMulEquiv (R := R)).injective (MonoidHom.ext fun m ↦ ?_)
    rw [MulEquiv.trans_apply, MulEquiv.trans_apply, MulEquiv.refl_apply,
      ← MonoidHom.diagonalizableAction_comp, pointsMulEquiv_pointsMulEquivOfPi,
      β.pointsMulEquiv_pointsAction_diagonalizableAction,
      iteratedTensorProductPointsMulEquiv_pointsAction_inducedAction.{u, w, u},
      (δ.comp f).pointsMulEquiv_pointsAction_diagonalizableAction, MonoidHom.dualAction_apply,
      MonoidHom.dualAction_apply, pointsMulEquiv_pointsMulEquivOfPi]
    refine congrArg _ ((MulEquiv.symm_apply_eq _).2 (e.injective (funext fun t' ↦ ?_)))
    rw [he, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    obtain rfl | h := eq_or_ne t' t
    · simp
    · rw [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne (by simpa using h), map_one]

@[simp]
theorem diagonalizableMulEquivInducedAction_right (x : LGroup (β.diagonalizableAction R) A) :
    (diagonalizableMulEquivInducedAction e A s he x).right = x.right := (rfl)

/-- The component at `t` of the point of `D(M) ^ (W ⧸ U)` attached to a point `p` of `D(N)` sends
`m` to the value of `p` at the family that is `m` at `t` and trivial elsewhere. -/
@[simp↓]
theorem pointsMulEquiv_diagonalizableMulEquivInducedAction_left [DecidableEq (W ⧸ U)]
    (x : LGroup (β.diagonalizableAction R) A) (t : W ⧸ U) (m : M) :
    DiagonalizableGroup.pointsMulEquiv (R := R) (iteratedTensorProductPointsMulEquiv R
      (CommAlgCat.of R A) (fun _ : W ⧸ U ↦ .of R (MonoidAlgebra R M))
        (diagonalizableMulEquivInducedAction e A s he x).left t) m =
      DiagonalizableGroup.pointsMulEquiv x.left (e.symm (Pi.mulSingle t m)) :=
  pointsMulEquiv_pointsMulEquivOfPi e A x.left t m

@[simp]
theorem diagonalizableMulEquivInducedAction_symm_right
    (y : LGroup (inducedAction.{u, u} ((δ.diagonalizableAction R).comp f) s) A) :
    ((diagonalizableMulEquivInducedAction e A s he).symm y).right = y.right := (rfl)

/-- The value at `n` of the point of `D(N)` attached to a point of `D(M) ^ (W ⧸ U)` is the product
of the values of its components at the members of the family of `n`. -/
theorem pointsMulEquiv_diagonalizableMulEquivInducedAction_symm_left [Fintype (W ⧸ U)]
    (y : LGroup (inducedAction.{u, u} ((δ.diagonalizableAction R).comp f) s) A) (n : N) :
    DiagonalizableGroup.pointsMulEquiv
        ((diagonalizableMulEquivInducedAction e A s he).symm y).left n =
      ∏ t, DiagonalizableGroup.pointsMulEquiv (R := R) (iteratedTensorProductPointsMulEquiv R
        (CommAlgCat.of R A) (fun _ : W ⧸ U ↦ .of R (MonoidAlgebra R M)) y.left t) (e n t) := by
  classical
  obtain ⟨x, rfl⟩ := (diagonalizableMulEquivInducedAction e A s he).surjective y
  rw [MulEquiv.symm_apply_apply]
  refine Eq.trans ?_ (Finset.prod_congr rfl fun t _ ↦
    (pointsMulEquiv_diagonalizableMulEquivInducedAction_left e A s he x t _).symm)
  rw [← map_prod, ← map_prod, Finset.univ_prod_mulSingle, MulEquiv.symm_apply_apply]

section Topology

variable [TopologicalSpace W] [TopologicalSpace A]

/-- The isomorphism `diagonalizableMulEquivInducedAction` is continuous. -/
@[fun_prop]
theorem continuous_diagonalizableMulEquivInducedAction :
    Continuous (diagonalizableMulEquivInducedAction (R := R) e A s he) := by
  refine SemidirectProduct.continuous_iff.2 ⟨?_, by simpa using continuous_right⟩
  exact ((BialgHom.continuous_mapDomain (tensorPowerHomOfPi e).hom).comp continuous_left).congr
    fun x ↦ (pointsMulEquivOfPi_eq_mapDomain e A x.left).symm

/-- The inverse of `diagonalizableMulEquivInducedAction` is continuous. -/
@[fun_prop]
theorem continuous_diagonalizableMulEquivInducedAction_symm :
    Continuous (diagonalizableMulEquivInducedAction (R := R) e A s he).symm := by
  refine SemidirectProduct.continuous_iff.2 ⟨?_, by simpa using continuous_right⟩
  obtain ⟨ψ, hψ⟩ := exists_pointsMulEquivOfPi_symm_eq_comp (R := R) e A
  refine PointTopology.continuous_withConv_iff.2 fun a ↦ ?_
  refine ((PointTopology.continuous_eval_ofConv (ψ a)).comp continuous_left).congr fun y ↦ ?_
  exact (DFunLike.congr_fun (congrArg WithConv.ofConv (hψ y.left)) a).symm

end Topology

end Diagonalizable

end TauCeti.Langlands.LGroup
