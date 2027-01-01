/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct.Action
public import TauCeti.GroupTheory.SemidirectProduct.Pi
public import TauCeti.RepresentationTheory.Langlands.LGroup.Semisimple
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct.Topology
import TauCeti.Algebra.AlgebraicGroup.Representation.SemisimplePoint.IteratedTensorProduct

/-!
# The L-group of a product

Let `G i = Spec (H i)`, for `i` in a finite type, be affine groups over `k` on which a group `W`
acts through `σ i`. The L-group of the product `∏ i, G i`, with the factorwise action of `W`, is
the fibre product over `W` of the L-groups `G i (K) ⋊ W`. If `G i` is the dual group of a
reductive group `G' i` with its Galois action, then `∏ i, G i` is the dual group of `∏ i, G' i`,
and this is the usual description of the L-group of a product of reductive groups. For the proof
that `∏ i, G i` is the dual group, in terms of root data, see `TauCeti.Langlands.dualGroup_prod`.
For two groups take `ι` to be `Fin 2`.

The fibre product has the usual consequences: a homomorphism to the L-group of the product is a
family of homomorphisms to the L-groups of the factors over the same homomorphism to `W`. If `K` is
a topological semiring, it is continuous exactly when these homomorphisms, including the one to `W`,
are. If `k` is a field, `K` is a perfect field and `W` acts on every factor through a finite
quotient, then an element is semisimple exactly when its images in the L-groups of the factors are.

## Main definitions

* `TauCeti.Langlands.LGroup.piProj`: the projection to the L-group of a factor.
* `TauCeti.Langlands.LGroup.piIncl`: the inclusion of the L-group of a factor.
* `TauCeti.Langlands.LGroup.piEquiv`: the isomorphism from the L-group of a product to the fibre
  product of the L-groups of the factors.
* `TauCeti.Langlands.LGroup.piContinuousMulEquiv`: the same isomorphism for topological groups.
* `TauCeti.Langlands.LGroup.piLift`: the homomorphism to the L-group of a product given by
  homomorphisms to the L-groups of the factors.
* `TauCeti.Langlands.LGroup.piEquivOfIso` and
  `TauCeti.Langlands.LGroup.piContinuousMulEquivOfIso`: the L-group of a group that is equivariantly
  isomorphic to the product, as a fibre product.

## Main results

* `TauCeti.Langlands.LGroup.pi_ext`: an element of the L-group of a product is determined by its
  projections to the L-groups of the factors and to `W`.
* `TauCeti.Langlands.LGroup.continuous_iff_forall_piProj`: continuity is tested on the projections
  to the L-groups of the factors and to `W`.
* `TauCeti.Langlands.LGroup.isSemisimple_iff_forall_piProj`: semisimplicity is tested on the
  projections to the L-groups of the factors.

The L-group of a product is a topological group if an open subgroup of `W` acts trivially on every
factor, by `TauCeti.Langlands.LGroup.isTopologicalGroup` and `CommHopfAlgCat.isOpen_ker_piAction`.

## References

* A. Borel, *Automorphic L-functions*, §2.
-/

public section

noncomputable section

open CategoryTheory WithConv SemidirectProduct TauCeti.CommHopfAlgCat _root_.CommHopfAlgCat

namespace TauCeti.Langlands.LGroup

universe u v

section CommRing

variable {k : Type u} [CommRing k] {ι : Type*} [Finite ι] {H : ι → _root_.CommHopfAlgCat.{u} k}
  {W : Type*} [Group W] (σ : ∀ i, W →* Aut (H i)) (K : Type v) [CommRing K] [Algebra k K]

/-- **The projection of the L-group of a product to the L-group of a factor.** -/
def piProj (i : ι) : LGroup (piAction.{u, u} σ) K →* LGroup (σ i) K :=
  map (includeFactor.{u, u} k H i) (.id W) (fun w ↦ (includeFactor_piAction.{u, u} σ w i).symm) K

theorem piProj_def (i : ι) : piProj σ K i = map (includeFactor.{u, u} k H i) (.id W)
    (fun w ↦ (includeFactor_piAction.{u, u} σ w i).symm) K :=
  (rfl)

@[simp]
theorem piProj_left (i : ι) (x : LGroup (piAction.{u, u} σ) K) :
    (piProj σ K i x).left = BialgHom.mapDomain (includeFactor.{u, u} k H i).hom x.left :=
  map_left ..

@[simp]
theorem piProj_right (i : ι) (x : LGroup (piAction.{u, u} σ) K) :
    (piProj σ K i x).right = x.right :=
  map_right ..

@[simp]
theorem piProj_inl (i : ι) (g : WithConv (iteratedTensorProduct.{u, u} k H →ₐ[k] K)) :
    piProj σ K i (inl g) = inl (BialgHom.mapDomain (includeFactor.{u, u} k H i).hom g) :=
  map_inl ..

@[simp]
theorem piProj_inr (i : ι) (w : W) : piProj σ K i (inr w) = inr w :=
  map_inr ..

@[simp]
theorem rightHom_comp_piProj (i : ι) : rightHom.comp (piProj σ K i) = rightHom :=
  MonoidHom.ext (piProj_right σ K i)

/-- **The inclusion of the L-group of a factor in the L-group of the product.** -/
def piIncl (i : ι) : LGroup (σ i) K →* LGroup (piAction.{u, u} σ) K :=
  map (projectFactor.{u, u} k H i) (.id W) (fun w ↦ piAction_projectFactor.{u, u} σ w i) K

theorem piIncl_def (i : ι) : piIncl σ K i = map (projectFactor.{u, u} k H i) (.id W)
    (fun w ↦ piAction_projectFactor.{u, u} σ w i) K :=
  (rfl)

@[simp]
theorem piIncl_left (i : ι) (x : LGroup (σ i) K) :
    (piIncl σ K i x).left = BialgHom.mapDomain (projectFactor.{u, u} k H i).hom x.left :=
  map_left ..

@[simp]
theorem piIncl_right (i : ι) (x : LGroup (σ i) K) : (piIncl σ K i x).right = x.right :=
  map_right ..

@[simp]
theorem piIncl_inl (i : ι) (g : WithConv (H i →ₐ[k] K)) :
    piIncl σ K i (inl g) = inl (BialgHom.mapDomain (projectFactor.{u, u} k H i).hom g) :=
  map_inl ..

@[simp]
theorem piIncl_inr (i : ι) (w : W) : piIncl σ K i (inr w) = inr w :=
  map_inr ..

@[simp]
theorem rightHom_comp_piIncl (i : ι) : rightHom.comp (piIncl σ K i) = rightHom :=
  MonoidHom.ext (piIncl_right σ K i)

/-- The inclusion of the L-group of a factor followed by the projection to it is the identity. -/
@[simp]
theorem piProj_comp_piIncl (i : ι) : (piProj σ K i).comp (piIncl σ K i) = .id _ := by
  rw [piProj_def, piIncl_def, map_comp_map]
  simp

@[simp]
theorem piProj_piIncl (i : ι) (x : LGroup (σ i) K) : piProj σ K i (piIncl σ K i x) = x :=
  DFunLike.congr_fun (piProj_comp_piIncl σ K i) x

/-- The inclusion of the L-group of a factor followed by the projection to the L-group of another
factor is the projection to `W`, followed by the inclusion of `W`. -/
@[simp]
theorem piProj_comp_piIncl_of_ne {i j : ι} (h : j ≠ i) :
    (piProj σ K j).comp (piIncl σ K i) = inr.comp rightHom := by
  classical
  refine MonoidHom.ext fun x ↦ SemidirectProduct.ext ?_ (by simp)
  have := congrFun (iteratedTensorProductPointsMulEquiv_mapDomain_projectFactor.{u, v, u} k H
    (CommAlgCat.of k K) i x.left) j
  rw [iteratedTensorProductPointsMulEquiv_apply_eq_mapDomain, Pi.mulSingle_eq_of_ne h] at this
  simpa using this

@[simp]
theorem piProj_piIncl_of_ne {i j : ι} (h : j ≠ i) (x : LGroup (σ i) K) :
    piProj σ K j (piIncl σ K i x) = inr x.right :=
  DFunLike.congr_fun (piProj_comp_piIncl_of_ne σ K h) x

/-- The L-group of a product is the semidirect product of `W` with the product of the groups of
points of the factors. This carries the results on `(∀ i, N i) ⋊ W` over to the L-group. -/
private def piPointsEquiv : LGroup (piAction.{u, u} σ) K ≃*
    (∀ i, WithConv (H i →ₐ[k] K)) ⋊[MonoidHom.piMulAut fun i ↦ pointsAction (σ i) K] W :=
  SemidirectProduct.congr (iteratedTensorProductPointsMulEquiv.{u, v, u} k (CommAlgCat.of k K) H)
    (.refl W) fun w ↦ MulEquiv.ext fun p ↦ funext fun i ↦ by
      rw [MulEquiv.trans_apply, MulEquiv.trans_apply, MonoidHom.piMulAut_apply_apply]
      exact iteratedTensorProductPointsMulEquiv_pointsAction_piAction.{u, v, u} σ w p i

private theorem piPointsEquiv_right (x : LGroup (piAction.{u, u} σ) K) :
    (piPointsEquiv σ K x).right = x.right :=
  SemidirectProduct.congr_apply_right ..

private theorem piProj_piPointsEquiv (x : LGroup (piAction.{u, u} σ) K) (i : ι) :
    SemidirectProduct.piProj _ i (piPointsEquiv σ K x) = piProj σ K i x := by
  refine SemidirectProduct.ext ?_ (by simp [piPointsEquiv_right])
  rw [SemidirectProduct.piProj_left, piProj_left, piPointsEquiv, SemidirectProduct.congr_apply_left]
  exact iteratedTensorProductPointsMulEquiv_apply_eq_mapDomain.{u, v, u} k (CommAlgCat.of k K) H
    x.left i

/-- **The L-group of a product is a fibre product**: `^L(∏ i, G i)` is the fibre product over `W` of
the L-groups `^L(G i)`. -/
def piEquiv : LGroup (piAction.{u, u} σ) K ≃* piFiberProduct fun i ↦ pointsAction (σ i) K :=
  (piPointsEquiv σ K).trans (SemidirectProduct.piEquiv _)

/-- The element of the fibre product given by `x` consists of the projections of `x` to the L-groups
of the factors and to `W`. -/
@[simp]
theorem coe_piEquiv_apply (x : LGroup (piAction.{u, u} σ) K) :
    (piEquiv σ K x : (∀ i, LGroup (σ i) K) × W) = (fun i ↦ piProj σ K i x, x.right) := by
  rw [piEquiv, MulEquiv.trans_apply, SemidirectProduct.coe_piEquiv_apply, piPointsEquiv_right]
  simp only [piProj_piPointsEquiv]

/-- The projection to the L-group of a factor of the element given by a point `y` of the fibre
product is the corresponding coordinate of `y`. -/
@[simp]
theorem piProj_piEquiv_symm (y : piFiberProduct fun i ↦ pointsAction (σ i) K) (i : ι) :
    piProj σ K i ((piEquiv σ K).symm y) = y.val.1 i := by
  have h := congr(($((piEquiv σ K).apply_symm_apply y)).val.1 i)
  rwa [coe_piEquiv_apply] at h

/-- The point of the product group in the element given by a point `y` of the fibre product has the
points of the factor groups in the coordinates of `y` as its coordinates. -/
@[simp↓]
theorem mapDomain_includeFactor_piEquiv_symm_left
    (y : piFiberProduct fun i ↦ pointsAction (σ i) K) (i : ι) :
    BialgHom.mapDomain (includeFactor.{u, u} k H i).hom ((piEquiv σ K).symm y).left =
      (y.val.1 i).left := by
  rw [← piProj_left, piProj_piEquiv_symm]

@[simp]
theorem piEquiv_symm_right (y : piFiberProduct fun i ↦ pointsAction (σ i) K) :
    ((piEquiv σ K).symm y).right = y.val.2 := by
  have h := congr(($((piEquiv σ K).apply_symm_apply y)).val.2)
  rwa [coe_piEquiv_apply] at h

variable {σ K}

/-- An element of the L-group of a product is determined by its projections to the L-groups of the
factors and to `W`. The hypothesis on the projections to `W` adds something only if the product is
empty. -/
theorem pi_ext {x y : LGroup (piAction.{u, u} σ) K} (h : ∀ i, piProj σ K i x = piProj σ K i y)
    (hr : x.right = y.right) : x = y :=
  (piPointsEquiv σ K).injective <| SemidirectProduct.pi_ext
    (by simpa only [piProj_piPointsEquiv] using h) (by simpa only [piPointsEquiv_right] using hr)

section Lift

variable {Γ : Type*} [MulOneClass Γ] (p : Γ →* W) (f : ∀ i, Γ →* LGroup (σ i) K)
  (hf : ∀ i, rightHom.comp (f i) = p)

/-- **The universal property of the L-group of a product.** Homomorphisms `f i` to the L-groups of
the factors with the same projection `p` to `W` give a homomorphism to the L-group of the product.
For instance, L-parameters of the factors give an L-parameter of the product. -/
def piLift : Γ →* LGroup (piAction.{u, u} σ) K :=
  (piPointsEquiv σ K).symm.toMonoidHom.comp (SemidirectProduct.piLift p f hf)

private theorem piPointsEquiv_piLift (γ : Γ) :
    piPointsEquiv σ K (piLift p f hf γ) = SemidirectProduct.piLift p f hf γ :=
  (piPointsEquiv σ K).apply_symm_apply _

@[simp]
theorem piProj_piLift (i : ι) (γ : Γ) : piProj σ K i (piLift p f hf γ) = f i γ := by
  rw [← piProj_piPointsEquiv, piPointsEquiv_piLift, SemidirectProduct.piProj_piLift]

/-- The point of the product group in `piLift p f hf γ` has the points of the factor groups in the
elements `f i γ` as its coordinates. -/
@[simp↓]
theorem mapDomain_includeFactor_piLift_left (i : ι) (γ : Γ) :
    BialgHom.mapDomain (includeFactor.{u, u} k H i).hom (piLift p f hf γ).left = (f i γ).left := by
  rw [← piProj_left, piProj_piLift]

@[simp]
theorem piLift_right (γ : Γ) : (piLift p f hf γ).right = p γ := by
  rw [← piPointsEquiv_right, piPointsEquiv_piLift, SemidirectProduct.piLift_right]

@[simp]
theorem piProj_comp_piLift (i : ι) : (piProj σ K i).comp (piLift p f hf) = f i :=
  MonoidHom.ext (piProj_piLift p f hf i)

@[simp]
theorem rightHom_comp_piLift : rightHom.comp (piLift p f hf) = p :=
  MonoidHom.ext (piLift_right p f hf)

/-- Every homomorphism to the L-group of a product is given by its projections. -/
theorem piLift_piProj_comp (g : Γ →* LGroup (piAction.{u, u} σ) K) :
    piLift (rightHom.comp g) (fun i ↦ (piProj σ K i).comp g)
      (fun i ↦ by rw [← MonoidHom.comp_assoc, rightHom_comp_piProj]) = g :=
  MonoidHom.ext fun γ ↦ pi_ext (fun i ↦ by simp) (by simp)

end Lift

/-- **Naturality of the projections.** A family of equivariant homomorphisms `G i ⟶ G' i` along
`f : W →* W'` induces on the L-groups of the products the homomorphism that is the given one on
every factor. -/
theorem piProj_map {H' : ι → _root_.CommHopfAlgCat.{u} k} {W' : Type*} [Group W']
    {σ' : ∀ i, W' →* Aut (H' i)} (φ : ∀ i, H' i ⟶ H i) (f : W →* W')
    (h : ∀ i w, (σ' i (f w)).asIso.hom ≫ φ i = φ i ≫ (σ i w).asIso.hom) (i : ι)
    (x : LGroup (piAction.{u, u} σ) K) :
    piProj σ' K i (map (iteratedTensorProductMap.{u, u} k φ) f
        (fun w ↦ piAction_iteratedTensorProductMap.{u, u} σ fun i ↦ h i w) K x) =
      map (φ i) f (h i) K (piProj σ K i x) := by
  simp only [piProj_def, ← MonoidHom.comp_apply, map_comp_map,
    includeFactor_iteratedTensorProductMap, MonoidHom.id_comp, MonoidHom.comp_id]

/-- **Naturality of the inclusions.** The homomorphism of `piProj_map` restricts to the given one on
the L-group of every factor. -/
theorem map_piIncl {H' : ι → _root_.CommHopfAlgCat.{u} k} {W' : Type*} [Group W']
    {σ' : ∀ i, W' →* Aut (H' i)} (φ : ∀ i, H' i ⟶ H i) (f : W →* W')
    (h : ∀ i w, (σ' i (f w)).asIso.hom ≫ φ i = φ i ≫ (σ i w).asIso.hom) (i : ι)
    (x : LGroup (σ i) K) :
    map (iteratedTensorProductMap.{u, u} k φ) f
        (fun w ↦ piAction_iteratedTensorProductMap.{u, u} σ fun i ↦ h i w) K (piIncl σ K i x) =
      piIncl σ' K i (map (φ i) f (h i) K x) := by
  simp only [piIncl_def, ← MonoidHom.comp_apply, map_comp_map,
    iteratedTensorProductMap_projectFactor, MonoidHom.id_comp, MonoidHom.comp_id]

section Topology

variable [TopologicalSpace K] [TopologicalSpace W]

/-- The projection from the L-group of a product to the L-group of a factor is continuous. -/
@[fun_prop]
theorem continuous_piProj (i : ι) : Continuous (piProj σ K i) :=
  continuous_map _ _ _ K continuous_id

/-- The inclusion of the L-group of a factor in the L-group of a product is continuous. -/
@[fun_prop]
theorem continuous_piIncl (i : ι) : Continuous (piIncl σ K i) :=
  continuous_map _ _ _ K continuous_id

variable [IsTopologicalSemiring K]

/-- A map to the L-group of a product is continuous exactly when its projections to the L-groups of
the factors and to `W` are. The condition on the projection to `W` adds something only if the
product is empty. -/
theorem continuous_iff_forall_piProj {X : Type*} [TopologicalSpace X]
    {f : X → LGroup (piAction.{u, u} σ) K} :
    Continuous f ↔ (∀ i, Continuous fun x ↦ piProj σ K i (f x)) ∧
      Continuous fun x ↦ (f x).right := by
  simp only [SemidirectProduct.continuous_iff, piProj_left, piProj_right,
    continuous_points_iteratedTensorProduct_iff.{u, v, u}]
  exact ⟨fun h ↦ ⟨fun i ↦ ⟨h.1 i, h.2⟩, h.2⟩, fun h ↦ ⟨fun i ↦ (h.1 i).1, h.2⟩⟩

/-- The homomorphism to the L-group of a product given by continuous homomorphisms is continuous. -/
theorem continuous_piLift {Γ : Type*} [MulOneClass Γ] [TopologicalSpace Γ] {p : Γ →* W}
    {f : ∀ i, Γ →* LGroup (σ i) K} (hf : ∀ i, rightHom.comp (f i) = p) (hp : Continuous p)
    (hc : ∀ i, Continuous (f i)) : Continuous (piLift p f hf) :=
  continuous_iff_forall_piProj.2 ⟨by simpa using hc, by simpa using hp⟩

variable (σ K) in
/-- **The L-group of a product is a fibre product of topological groups.** -/
def piContinuousMulEquiv :
    LGroup (piAction.{u, u} σ) K ≃ₜ* piFiberProduct fun i ↦ pointsAction (σ i) K where
  toMulEquiv := piEquiv σ K
  continuous_toFun := Topology.IsInducing.subtypeVal.continuous_iff.2 <|
    ((continuous_pi continuous_piProj).prodMk SemidirectProduct.continuous_right).congr
      fun x ↦ (coe_piEquiv_apply σ K x).symm
  continuous_invFun := continuous_iff_forall_piProj.2
    ⟨fun i ↦ ((continuous_apply i).comp (continuous_fst.comp continuous_subtypeVal)).congr
      fun y ↦ (piProj_piEquiv_symm σ K y i).symm,
    (continuous_snd.comp continuous_subtypeVal).congr fun y ↦ (piEquiv_symm_right σ K y).symm⟩

/-- The isomorphism of topological groups is `piEquiv` as a function. -/
@[simp]
theorem coe_piContinuousMulEquiv :
    ⇑(piContinuousMulEquiv σ K) = piEquiv σ K :=
  (rfl)

@[simp]
theorem coe_piContinuousMulEquiv_symm :
    ⇑(piContinuousMulEquiv σ K).symm = (piEquiv σ K).symm :=
  (rfl)

end Topology

/-! ### Groups that are isomorphic to a product -/

section OfIso

variable (K) {G : _root_.CommHopfAlgCat.{u} k} (e : iteratedTensorProduct.{u, u} k H ≅ G)

/-- **The points of a group that is isomorphic to a product**: an isomorphism `e` of the coordinate
rings, so an isomorphism `G ≅ ∏ i, G i` of affine groups, identifies `G(K)` with the product of the
groups `G i (K)`. -/
def piPointsEquivOfIso : WithConv (G →ₐ[k] K) ≃* ∀ i, WithConv (H i →ₐ[k] K) :=
  (_root_.CommHopfAlgCat.ofIso e).mapDomainMulEquiv.trans
    (iteratedTensorProductPointsMulEquiv.{u, v, u} k (CommAlgCat.of k K) H)

@[simp]
theorem piPointsEquivOfIso_apply (x : WithConv (G →ₐ[k] K)) (i : ι) :
    piPointsEquivOfIso K e x i =
      BialgHom.mapDomain (includeFactor.{u, u} k H i).hom (BialgHom.mapDomain e.hom.hom x) :=
  (iteratedTensorProductPointsMulEquiv_apply_eq_mapDomain.{u, v, u} k (CommAlgCat.of k K) H _
    i).trans (congrArg _ (BialgEquiv.mapDomainMulEquiv_apply _ x))

/-- The point of `G` with the components `y i` is the image of the point of the product with these
components. This is not a simp lemma: it would rewrite the inverse before
`MulEquiv.apply_symm_apply` applies. -/
theorem piPointsEquivOfIso_symm_apply (y : ∀ i, WithConv (H i →ₐ[k] K)) :
    (piPointsEquivOfIso K e).symm y = BialgHom.mapDomain e.inv.hom
      ((iteratedTensorProductPointsMulEquiv.{u, v, u} k (CommAlgCat.of k K) H).symm y) :=
  BialgEquiv.mapDomainMulEquiv_symm_apply _ _

variable {τ : W →* Aut G}

/-- If the isomorphism `G ≅ ∏ i, G i` intertwines the actions of `w`, then `w` acts on the points of
`G` factor by factor. -/
theorem piPointsEquivOfIso_pointsAction {w : W}
    (h : (piAction.{u, u} σ w).asIso.hom ≫ e.hom = e.hom ≫ (τ w).asIso.hom)
    (x : WithConv (G →ₐ[k] K)) (i : ι) :
    piPointsEquivOfIso K e (pointsAction τ K w x) i =
      pointsAction (σ i) K w (piPointsEquivOfIso K e x i) := by
  rw [piPointsEquivOfIso_apply, piPointsEquivOfIso_apply, mapDomain_pointsAction e.hom h]
  exact mapDomain_includeFactor_pointsAction_piAction.{u, v, u} σ w
    (BialgHom.mapDomain e.hom.hom x) i

variable (h : ∀ w, (piAction.{u, u} σ w).asIso.hom ≫ e.hom = e.hom ≫ (τ w).asIso.hom)

/-- The L-group of a product is that of every group that is equivariantly isomorphic to it. -/
private def congrOfIso : LGroup (piAction.{u, u} σ) K ≃* LGroup τ K :=
  congr e (.refl W) (fun w ↦ (h w).trans (by rw [MulEquiv.refl_apply])) K

private theorem congrOfIso_symm_left (x : LGroup τ K) :
    ((congrOfIso K e h).symm x).left = BialgHom.mapDomain e.hom.hom x.left := by
  rw [congrOfIso, congr_symm, congr_left, Iso.symm_inv]

private theorem congrOfIso_symm_right (x : LGroup τ K) :
    ((congrOfIso K e h).symm x).right = x.right := by
  rw [congrOfIso, congr_symm, congr_right, MulEquiv.refl_symm, MulEquiv.refl_apply]

/-- **The L-group of a group that is equivariantly isomorphic to a product** is the fibre product
over `W` of the L-groups of the factors. -/
def piEquivOfIso : LGroup τ K ≃* piFiberProduct fun i ↦ pointsAction (σ i) K :=
  (congrOfIso K e h).symm.trans (piEquiv σ K)

/-- The isomorphism with the fibre product is `LGroup.piPointsEquivOfIso` on the points and the
identity on `W`. -/
@[simp]
theorem coe_piEquivOfIso_apply (x : LGroup τ K) :
    (piEquivOfIso K e h x : (∀ i, LGroup (σ i) K) × W) =
      (fun i ↦ ⟨piPointsEquivOfIso K e x.left i, x.right⟩, x.right) := by
  rw [piEquivOfIso, MulEquiv.trans_apply, coe_piEquiv_apply]
  refine Prod.ext (funext fun i ↦ SemidirectProduct.ext ?_ ?_) (congrOfIso_symm_right K e h x)
  · rw [piProj_left, congrOfIso_symm_left]
    exact (piPointsEquivOfIso_apply K e x.left i).symm
  · rw [piProj_right, congrOfIso_symm_right]

/-- The point of `G` in the element given by a point `y` of the fibre product is the one whose
components are the points in the coordinates of `y`. -/
@[simp]
theorem piEquivOfIso_symm_left (y : piFiberProduct fun i ↦ pointsAction (σ i) K) :
    ((piEquivOfIso K e h).symm y).left =
      (piPointsEquivOfIso K e).symm fun i ↦ (y.val.1 i).left := by
  refine (MulEquiv.eq_symm_apply _).2 (funext fun i ↦ ?_)
  have hy := congr(($((piEquivOfIso K e h).apply_symm_apply y)).val.1 i)
  rw [coe_piEquivOfIso_apply] at hy
  exact congrArg SemidirectProduct.left hy

@[simp]
theorem piEquivOfIso_symm_right (y : piFiberProduct fun i ↦ pointsAction (σ i) K) :
    ((piEquivOfIso K e h).symm y).right = y.val.2 := by
  have hy := congr(($((piEquivOfIso K e h).apply_symm_apply y)).val.2)
  rwa [coe_piEquivOfIso_apply] at hy

variable [TopologicalSpace K] [TopologicalSpace W] [IsTopologicalSemiring K]

/-- The isomorphism of `LGroup.piEquivOfIso` is one of topological groups. -/
def piContinuousMulEquivOfIso : LGroup τ K ≃ₜ* piFiberProduct fun i ↦ pointsAction (σ i) K :=
  ContinuousMulEquiv.trans
    { toMulEquiv := (congrOfIso K e h).symm
      continuous_toFun := (continuous_map e.hom (.id W) (fun w ↦ h w) K continuous_id).congr
        fun x ↦ SemidirectProduct.ext
          ((map_left ..).trans (congrOfIso_symm_left K e h x).symm)
          ((map_right ..).trans (congrOfIso_symm_right K e h x).symm)
      continuous_invFun := continuous_congr _ _ _ K continuous_id }
    (piContinuousMulEquiv σ K)

/-- The isomorphism of topological groups is `piEquivOfIso` as a function. -/
@[simp]
theorem coe_piContinuousMulEquivOfIso :
    ⇑(piContinuousMulEquivOfIso K e h) = piEquivOfIso K e h :=
  funext fun x ↦ congrFun (coe_piContinuousMulEquiv (σ := σ) (K := K)) ((congrOfIso K e h).symm x)

@[simp]
theorem coe_piContinuousMulEquivOfIso_symm :
    ⇑(piContinuousMulEquivOfIso K e h).symm = (piEquivOfIso K e h).symm :=
  funext fun y ↦ (piContinuousMulEquivOfIso K e h).symm_apply_eq.2 <| by
    rw [coe_piContinuousMulEquivOfIso, MulEquiv.apply_symm_apply]

end OfIso

end CommRing

section Semisimple

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [PerfectField K] {ι : Type*} [Finite ι]
  {H : ι → _root_.CommHopfAlgCat.{u} k} {W : Type*} [Group W] {σ : ∀ i, W →* Aut (H i)}
  [∀ i, Finite (σ i).range]

/-- **Semisimplicity in the L-group of a product** is tested on the projections to the L-groups of
the factors. -/
theorem isSemisimple_iff_forall_piProj {x : LGroup (piAction.{u, u} σ) K} :
    IsSemisimple x ↔ ∀ i, IsSemisimple (piProj σ K i x) := by
  -- If `n` is the order of the action of `w = x.right` on the product, then `w ^ n` acts trivially
  -- on every factor.
  let n := orderOf (piAction.{u, u} σ x.right)
  have hσ (i : ι) : σ i x.right ^ n = 1 := by
    rw [← map_pow]
    exact (piAction_apply_eq_one_iff.{u, u} σ).1 (by rw [map_pow, pow_orderOf_eq_one]) i
  -- If `n` is nonzero in `K`, both sides can be tested on twisted norms of length `n`.
  have key (hn : (n : K) ≠ 0) : IsSemisimple x ↔ ∀ i, IsSemisimple (piProj σ K i x) := by
    rw [isSemisimple_iff_twistedNorm hn (pow_orderOf_eq_one _),
      HopfAlgebra.isSemisimplePoint_iteratedTensorProduct_iff.{u, u, u}]
    refine forall_congr' fun i ↦ ?_
    rw [piProj_def]
    exact (isSemisimple_map_iff_twistedNorm _ hn (hσ i)).symm
  -- Each side implies that `n` is nonzero in `K`, because `n` divides the product of the orders of
  -- the actions on the factors.
  refine ⟨fun h ↦ (key h.natCast_orderOf_apply_right_ne_zero).1 h, fun h ↦ (key ?_).2 h⟩
  cases nonempty_fintype ι
  have hdvd : n ∣ ∏ i, orderOf (σ i x.right) := by
    refine orderOf_dvd_of_pow_eq_one ?_
    rw [← map_pow, piAction_apply_eq_one_iff]
    exact fun i ↦ (map_pow ..).trans <|
      orderOf_dvd_iff_pow_eq_one.1 (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  refine ne_zero_of_dvd_ne_zero ?_ (Nat.cast_dvd_cast hdvd)
  rw [Nat.cast_prod]
  exact Finset.prod_ne_zero_iff.2 fun i _ ↦ by
    simpa using (h i).natCast_orderOf_apply_right_ne_zero

end Semisimple

end TauCeti.Langlands.LGroup
