/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Category.TopCat.Limits.Basic
public import TauCeti.Topology.Algebra.Group.CompactOpenSubgroup
public import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Topology.Algebra.GroupAction.Orbit.Limit

/-!
# A space with a group action as the limit of its orbit spaces

Let a topological group `G` act on a space `X`. A monotone family of subgroups `H i` of `G`, the
levels, gives a tower of orbit spaces `X ⧸ H i` with transition maps `X ⧸ H i → X ⧸ H j` for
`i ≤ j`. This file shows that `X` is the inverse limit of the tower when the action is continuous,
`X` is a T0 space, and the levels are open subgroups which form a neighbourhood basis of `1`, any
two containing a third, one of them being compact.

The statements about points and continuous maps behind this, which need no category theory, are in
`TauCeti.Topology.Algebra.GroupAction.Orbit.Limit`. The space `X` need not be Hausdorff.

Every locally profinite group has such levels: all of its compact open subgroups
(`TauCeti.isLimitLevelTowerConeCompactOpen`), or any codirected family of them which is a
neighbourhood basis of `1`. For the right translation action of `H i` on `X = G` the levels are the
coset spaces `G ⧸ H i`. A compatible family of continuous maps `S → G ⧸ H i` is then the same as a
continuous map `S → G`, which need not be locally constant even though each `G ⧸ H i` is discrete
(`TauCeti.existsUnique_continuousMap_forall_quotientGroupMk_eq`, in
`TauCeti.Topology.Algebra.Group.OpenSubgroup.Limit`).

## Main definitions

* `TauCeti.levelTower X hmono`: the tower of orbit spaces `X ⧸ H i` as a functor to `TopCat`.
* `TauCeti.levelTowerCone X hmono`: the cone on it with point `X`.
* `TauCeti.isLimitLevelTowerCone`: this cone is a limit cone.
* `TauCeti.levelTowerConjIso X g`: translation by `g`, as an isomorphism from the tower of the
  levels `H i` to the tower of the levels `g (H i) g⁻¹`. It is functorial in `g`
  (`TauCeti.levelTowerConjIso_one`, `TauCeti.levelTowerConjIso_symm`,
  `TauCeti.levelTowerConjIso_trans`), and on the limit `X` it is the action of `g`
  (`TauCeti.levelTowerCone_π_app_comp_levelTowerConjIso_hom_app`).

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, §IX.3,
  pp. 324–326, for the towers of moduli of local shtukas, which have this shape.
-/

public section

open CategoryTheory Limits Topology
open scoped Pointwise

namespace TauCeti

universe u

section Tower

variable {G ι : Type*} (X : Type u) [Group G] [MulAction G X] [TopologicalSpace X] [Preorder ι]
  {H : ι → Subgroup G}

/-- **The tower of orbit spaces** of a monotone family of subgroups `H i` of a group acting on `X`:
the functor sending `i` to `X ⧸ H i` and `i ≤ j` to the projection `X ⧸ H i → X ⧸ H j`. -/
@[expose] def levelTower (hmono : Monotone H) : ι ⥤ TopCat.{u} where
  obj i := .of (MulAction.orbitRel.Quotient (H i) X)
  map f := TopCat.ofHom ⟨Setoid.map_of_le (MulAction.orbitRel_le_of_subgroup_le (hmono f.le)),
    continuous_map_of_le _⟩
  map_id i := by ext ⟨x⟩; rfl
  map_comp f g := by ext ⟨x⟩; rfl

/-- The level `i` of the tower of orbit spaces is `X ⧸ H i`. -/
theorem levelTower_obj (hmono : Monotone H) (i : ι) :
    (levelTower X hmono).obj i = .of (MulAction.orbitRel.Quotient (H i) X) :=
  rfl

/-- The transition maps of the tower of orbit spaces are the projections `Setoid.map_of_le` of
orbit spaces. -/
theorem levelTower_map (hmono : Monotone H) {i j : ι} (f : i ⟶ j) :
    (levelTower X hmono).map f =
      TopCat.ofHom ⟨Setoid.map_of_le (MulAction.orbitRel_le_of_subgroup_le (hmono f.le)),
        continuous_map_of_le _⟩ :=
  rfl

/-- As functions, the transition maps of the tower of orbit spaces are the projections
`Setoid.map_of_le` of orbit spaces. -/
@[simp]
theorem coe_levelTower_map (hmono : Monotone H) {i j : ι} (f : i ⟶ j) :
    ⇑((levelTower X hmono).map f) =
      Setoid.map_of_le (MulAction.orbitRel_le_of_subgroup_le (X := X) (hmono f.le)) :=
  rfl

/-- The transition maps of the tower of orbit spaces send the `H i`-orbit of a point to its
`H j`-orbit. -/
theorem levelTower_map_mk (hmono : Monotone H) {i j : ι} (f : i ⟶ j) (x : X) :
    (levelTower X hmono).map f (Quotient.mk _ x : MulAction.orbitRel.Quotient (H i) X) =
      (Quotient.mk _ x : MulAction.orbitRel.Quotient (H j) X) :=
  rfl

/-- The cone on the tower of orbit spaces with point `X`, given by the projections
`X → X ⧸ H i`. -/
@[expose] def levelTowerCone (hmono : Monotone H) : Cone (levelTower X hmono) where
  pt := .of X
  π :=
    { app i := TopCat.ofHom ⟨Quotient.mk _, continuous_quot_mk⟩
      naturality i j f := by ext x; rfl }

/-- The point of `levelTowerCone` is `X`. -/
@[simp]
theorem levelTowerCone_pt (hmono : Monotone H) : (levelTowerCone X hmono).pt = .of X :=
  rfl

/-- The projection of `levelTowerCone` to the level `i` sends a point to its `H i`-orbit. -/
@[simp]
theorem levelTowerCone_π_app (hmono : Monotone H) (i : ι) :
    (levelTowerCone X hmono).π.app i =
      TopCat.ofHom ⟨Quotient.mk (MulAction.orbitRel (H i) X), continuous_quot_mk⟩ :=
  rfl

/-- **A space with a continuous group action is the inverse limit of its orbit spaces.** Let `G`
act continuously on a T0 space `X`, and let `H` be a monotone codirected family of open subgroups of
`G`, at least one of them compact, such that every neighbourhood of `1` contains one. Then `X` is
the limit of the tower of the orbit spaces `X ⧸ H i`. -/
noncomputable def isLimitLevelTowerCone [IsCodirectedOrder ι] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [ContinuousSMul G X] [T0Space X] (hmono : Monotone H)
    (hopen : ∀ i, IsOpen (H i : Set G)) {i₀ : ι} (hcomp : IsCompact (H i₀ : Set G))
    (hbasis : ∀ s ∈ 𝓝 (1 : G), ∃ i, (H i : Set G) ⊆ s) : IsLimit (levelTowerCone X hmono) :=
  IsLimit.ofExistsUnique fun s ↦ by
    -- The levels, the transition maps and the projections of the cone are by definition the orbit
    -- spaces, `Setoid.map_of_le` and `Quotient.mk` (`levelTower_obj`, `coe_levelTower_map`,
    -- `levelTowerCone_π_app`), so equations of morphisms in `TopCat` are applied at points below.
    let φ (i : ι) : C(s.pt, MulAction.orbitRel.Quotient (H i) X) := (s.π.app i).hom
    obtain ⟨f, hf, huniq⟩ := MulAction.existsUnique_continuousMap_forall_mk_eq hmono hopen hcomp
      hbasis φ fun i j hij p ↦ ConcreteCategory.congr_hom (s.w (homOfLE hij)) p
    refine ⟨TopCat.ofHom f, fun i ↦ ?_, fun g hg ↦ ?_⟩
    · ext p
      exact hf i p
    · exact TopCat.hom_ext (huniq g.hom fun i p ↦ ConcreteCategory.congr_hom (hg i) p)

/-- **A space with a continuous action of a locally profinite group is the inverse limit of its
quotients by all compact open subgroups**, provided that it is T0. -/
noncomputable def isLimitLevelTowerConeCompactOpen [TopologicalSpace G] [NonarchimedeanGroup G]
    [WeaklyLocallyCompactSpace G] [ContinuousSMul G X] [T0Space X] :
    IsLimit (levelTowerCone X (H := fun K : CompactOpenSubgroup G ↦ K.toSubgroup)
      fun _ _ h ↦ h) :=
  isLimitLevelTowerCone X _ (fun K ↦ K.isOpen)
    (Classical.arbitrary (CompactOpenSubgroup G)).isCompact fun _ hs ↦
    let ⟨K, _, hK⟩ := CompactOpenSubgroup.nhds_one_hasBasis.mem_iff.1 hs
    ⟨K, hK⟩

section Conj

variable [ContinuousConstSMul G X] {K L : ι → Subgroup G}

/-- **Translation by `g` is an isomorphism of towers** from the tower of the orbit spaces `X ⧸ H i`
to that of the orbit spaces `X ⧸ K i`, where `K i = g (H i) g⁻¹`. The equations are taken as a
hypothesis so that `K` may be any expression for the conjugate levels. At each level the isomorphism
is the homeomorphism `MulAction.orbitRelQuotientSMulHomeomorph`. -/
noncomputable def levelTowerConjIso (g : G) (hHK : ∀ i, ConjAct.toConjAct g • H i = K i)
    (hmono : Monotone H) :
    levelTower X hmono ≅ levelTower X (H := K) fun i j hij ↦
      hHK i ▸ hHK j ▸ Subgroup.pointwise_smul_le_pointwise_smul_iff.2 (hmono hij) :=
  NatIso.ofComponents
    (fun i ↦ TopCat.isoOfHomeo (MulAction.orbitRelQuotientSMulHomeomorph g (hHK i))) fun f ↦ by
      obtain rfl : (fun i ↦ ConjAct.toConjAct g • H i) = K := funext hHK
      dsimp only [levelTower]
      ext q
      simpa using (MulAction.map_of_le_orbitRelQuotientSMulEquiv g (hmono f.le) q).symm

/-- At each level, `levelTowerConjIso X g` is the homeomorphism given by translation by `g`. -/
theorem levelTowerConjIso_app (g : G) (hHK : ∀ i, ConjAct.toConjAct g • H i = K i)
    (hmono : Monotone H) (i : ι) :
    (levelTowerConjIso X g hHK hmono).app i =
      TopCat.isoOfHomeo (X := .of (MulAction.orbitRel.Quotient (H i) X))
        (Y := .of (MulAction.orbitRel.Quotient (K i) X))
        (MulAction.orbitRelQuotientSMulHomeomorph g (hHK i)) :=
  NatIso.ofComponents.app _ _ i

/-- At each level, `levelTowerConjIso X g` is translation by `g` on orbits. -/
@[simp]
theorem levelTowerConjIso_hom_app_apply (g : G) (hHK : ∀ i, ConjAct.toConjAct g • H i = K i)
    (hmono : Monotone H) (i : ι) (q : MulAction.orbitRel.Quotient (H i) X) :
    (levelTowerConjIso X g hHK hmono).hom.app i q =
      MulAction.orbitRelQuotientSMulEquiv g (hHK i) q := by
  rw [← Iso.app_hom, levelTowerConjIso_app, TopCat.isoOfHomeo_hom]
  -- As a function, `TopCat.ofHom` of a homeomorphism is that homeomorphism by definition.
  exact congrFun (MulAction.coe_orbitRelQuotientSMulHomeomorph g (hHK i)) q

/-- At each level, the inverse of `levelTowerConjIso X g` is the inverse of translation by `g` on
orbits. -/
@[simp]
theorem levelTowerConjIso_inv_app_apply (g : G) (hHK : ∀ i, ConjAct.toConjAct g • H i = K i)
    (hmono : Monotone H) (i : ι) (q : MulAction.orbitRel.Quotient (K i) X) :
    (levelTowerConjIso X g hHK hmono).inv.app i q =
      (MulAction.orbitRelQuotientSMulEquiv g (hHK i)).symm q := by
  rw [← Iso.app_inv, levelTowerConjIso_app, TopCat.isoOfHomeo_inv]
  -- As a function, `TopCat.ofHom` of a homeomorphism is that homeomorphism by definition.
  exact congrFun (MulAction.coe_orbitRelQuotientSMulHomeomorph_symm g (hHK i)) q

/-- **On the limit, the isomorphism of towers is the action of `g`.** The projections from `X` to
the levels carry `levelTowerConjIso X g` to translation by `g` on `X`. -/
@[reassoc]
theorem levelTowerCone_π_app_comp_levelTowerConjIso_hom_app (g : G)
    (hHK : ∀ i, ConjAct.toConjAct g • H i = K i) (hmono : Monotone H) (hmono' : Monotone K)
    (i : ι) :
    (levelTowerCone X hmono).π.app i ≫ (levelTowerConjIso X g hHK hmono).hom.app i =
      (TopCat.ofHom ⟨fun x : X ↦ g • x, continuous_const_smul g⟩ : TopCat.of X ⟶ TopCat.of X) ≫
        (levelTowerCone X hmono').π.app i := by
  ext x
  -- The point of the cone, the levels and the projections are by definition `X`, the orbit spaces
  -- and `Quotient.mk` (`levelTowerCone_pt`, `levelTower_obj`, `levelTowerCone_π_app`).
  exact (levelTowerConjIso_hom_app_apply X g hHK hmono i _).trans
    (MulAction.orbitRelQuotientSMulEquiv_mk (X := X) g (hHK i) x)

/-- Translation by `1` is the identity of the tower of orbit spaces. -/
@[simp]
theorem levelTowerConjIso_one (hH : ∀ i, ConjAct.toConjAct (1 : G) • H i = H i)
    (hmono : Monotone H) : levelTowerConjIso X 1 hH hmono = Iso.refl _ := by
  refine Iso.ext (NatTrans.ext (funext fun i ↦ ?_))
  rw [← Iso.app_hom, levelTowerConjIso_app, MulAction.orbitRelQuotientSMulHomeomorph_one]
  -- `TopCat.isoOfHomeo` sends the identity to the identity by definition.
  rfl

/-- The inverse of translation by `g`, as an isomorphism of towers, is translation by `g⁻¹`. -/
theorem levelTowerConjIso_symm (g : G) (hHK : ∀ i, ConjAct.toConjAct g • H i = K i)
    (hKH : ∀ i, ConjAct.toConjAct g⁻¹ • K i = H i) (hmono : Monotone H) (hmono' : Monotone K) :
    (levelTowerConjIso X g hHK hmono).symm = levelTowerConjIso X g⁻¹ hKH hmono' := by
  refine Iso.ext (NatTrans.ext (funext fun i ↦ ?_))
  rw [Iso.symm_hom, ← Iso.app_inv, ← Iso.app_hom, levelTowerConjIso_app, levelTowerConjIso_app,
    ← MulAction.orbitRelQuotientSMulHomeomorph_symm g (hHK i) (hKH i)]
  -- `TopCat.isoOfHomeo` sends an inverse to the inverse by definition.
  rfl

/-- **Composition law.** Translating by `g` and then by `k` is translating by `k * g`, as
isomorphisms between the towers of the levels `H i`, `g (H i) g⁻¹` and `k g (H i) g⁻¹ k⁻¹`. -/
theorem levelTowerConjIso_trans (g k : G) (hHK : ∀ i, ConjAct.toConjAct g • H i = K i)
    (hKL : ∀ i, ConjAct.toConjAct k • K i = L i)
    (hHL : ∀ i, ConjAct.toConjAct (k * g) • H i = L i) (hmono : Monotone H)
    (hmono' : Monotone K) :
    levelTowerConjIso X g hHK hmono ≪≫ levelTowerConjIso X k hKL hmono' =
      levelTowerConjIso X (k * g) hHL hmono := by
  refine Iso.ext (NatTrans.ext (funext fun i ↦ ?_))
  rw [Iso.trans_hom, NatTrans.comp_app, ← Iso.app_hom, ← Iso.app_hom, ← Iso.app_hom,
    levelTowerConjIso_app, levelTowerConjIso_app, levelTowerConjIso_app,
    ← MulAction.orbitRelQuotientSMulHomeomorph_trans g k (hHK i) (hKL i) (hHL i)]
  -- `TopCat.isoOfHomeo` sends a composite to the composite by definition.
  rfl

end Conj

end Tower
end TauCeti
