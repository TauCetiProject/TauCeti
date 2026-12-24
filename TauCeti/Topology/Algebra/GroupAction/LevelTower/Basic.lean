/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.Cones
public import Mathlib.Topology.Category.TopCat.Basic
public import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# The tower of orbit spaces of a family of subgroups

Let a group `G` act on a space `X`. A monotone family of subgroups `H i` of `G`, the levels, gives a
tower of orbit spaces `X ⧸ H i` with transition maps `X ⧸ H i → X ⧸ H j` for `i ≤ j`. This file
defines the tower as a functor to `TopCat`, with the cone on it given by the projections
`X → X ⧸ H i`. An element `g` of `G` gives an isomorphism from the tower of the levels `H i` to that
of the levels `g (H i) g⁻¹`.

Two results on the tower need further hypotheses, which are stated there:

* `TauCeti.isLimitLevelTowerCone`, in `TauCeti.Topology.Algebra.GroupAction.LevelTower.Limit`: the
  cone is a limit cone if `G` has separately continuous multiplication, the action is continuous,
  `X` is T0, and the levels are a codirected family of open subgroups, one of them compact, which is
  a neighbourhood basis of `1`.
* `TauCeti.isFiniteCover_levelTower_map`, in
  `TauCeti.Topology.Algebra.GroupAction.LevelTower.Covering`: a transition map `X ⧸ H i → X ⧸ H j`
  is a finite cover if `X` is Hausdorff, `H j` is compact with separately continuous multiplication
  and acts continuously, and `H i` is open in `H j` and contains the stabilizers in `H j` of all
  points.

## Main definitions

* `TauCeti.levelTower X hmono`: the tower of orbit spaces `X ⧸ H i` as a functor to `TopCat`.
* `TauCeti.levelTowerCone X hmono`: the cone on it with point `X`.
* `TauCeti.levelTowerConjIso X g`: translation by `g`, as an isomorphism from the tower of the
  levels `H i` to the tower of the levels `g (H i) g⁻¹`. It is functorial in `g`
  (`TauCeti.levelTowerConjIso_one`, `TauCeti.levelTowerConjIso_symm`,
  `TauCeti.levelTowerConjIso_trans`), and on the cone point `X` it is the action of `g`
  (`TauCeti.levelTowerCone_π_app_comp_levelTowerConjIso_hom_app`).

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, §IX.3,
  pp. 324–326, for the towers of moduli of local shtukas, which have this shape.
-/

public section

open CategoryTheory Limits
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
      -- `map_of_le_orbitRelQuotientSMulEquiv` is about the subgroups `g (H i) g⁻¹` themselves.
      obtain rfl : (fun i ↦ ConjAct.toConjAct g • H i) = K := funext hHK
      -- Write the levels as orbit spaces, the form in which the lemmas on homeomorphisms apply.
      dsimp only [levelTower]
      ext q
      simpa only [TopCat.isoOfHomeo_hom, TopCat.hom_comp, ConcreteCategory.hom_ofHom,
        ContinuousMap.comp_apply, ContinuousMap.coe_mk, Homeomorph.coe_toContinuousMap,
        MulAction.coe_orbitRelQuotientSMulHomeomorph] using
        (MulAction.map_of_le_orbitRelQuotientSMulEquiv g (hmono f.le) q).symm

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
  ext i q
  rw [Iso.refl_hom, NatTrans.id_app, ConcreteCategory.id_apply]
  -- The points of the level `i` are orbits, by `levelTower_obj`.
  change MulAction.orbitRel.Quotient (H i) X at q
  rw [levelTowerConjIso_hom_app_apply, MulAction.orbitRelQuotientSMulEquiv_one, Equiv.refl_apply]

/-- The inverse of translation by `g`, as an isomorphism of towers, is translation by `g⁻¹`. -/
theorem levelTowerConjIso_symm (g : G) (hHK : ∀ i, ConjAct.toConjAct g • H i = K i)
    (hKH : ∀ i, ConjAct.toConjAct g⁻¹ • K i = H i) (hmono : Monotone H) (hmono' : Monotone K) :
    (levelTowerConjIso X g hHK hmono).symm = levelTowerConjIso X g⁻¹ hKH hmono' := by
  ext i q
  -- The points of the level `i` are orbits, by `levelTower_obj`.
  change MulAction.orbitRel.Quotient (K i) X at q
  rw [Iso.symm_hom, levelTowerConjIso_inv_app_apply, levelTowerConjIso_hom_app_apply,
    MulAction.orbitRelQuotientSMulEquiv_symm g (hHK i) (hKH i)]

/-- **Composition law.** Translating by `g` and then by `k` is translating by `k * g`, as
isomorphisms between the towers of the levels `H i`, `g (H i) g⁻¹` and `k g (H i) g⁻¹ k⁻¹`. -/
theorem levelTowerConjIso_trans (g k : G) (hHK : ∀ i, ConjAct.toConjAct g • H i = K i)
    (hKL : ∀ i, ConjAct.toConjAct k • K i = L i)
    (hHL : ∀ i, ConjAct.toConjAct (k * g) • H i = L i) (hmono : Monotone H)
    (hmono' : Monotone K) :
    levelTowerConjIso X g hHK hmono ≪≫ levelTowerConjIso X k hKL hmono' =
      levelTowerConjIso X (k * g) hHL hmono := by
  ext i q
  rw [Iso.trans_hom, NatTrans.comp_app, ConcreteCategory.comp_apply]
  -- The points of the level `i` are orbits, by `levelTower_obj`.
  change MulAction.orbitRel.Quotient (H i) X at q
  rw [levelTowerConjIso_hom_app_apply, levelTowerConjIso_hom_app_apply,
    levelTowerConjIso_hom_app_apply, ← Equiv.trans_apply,
    MulAction.orbitRelQuotientSMulEquiv_trans g k (hHK i) (hKL i) (hHL i)]

end Conj

end Tower

end TauCeti
