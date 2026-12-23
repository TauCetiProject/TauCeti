/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Category.TopCat.Limits.Basic
public import TauCeti.Topology.Algebra.Group.CompactOpenSubgroup
public import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# A space with a group action as the limit of its orbit spaces

Let a topological group `G` act on a space `X`. A monotone family of subgroups `H i` of `G`, the
levels, gives a tower of orbit spaces `X ⧸ H i` with transition maps `X ⧸ H i → X ⧸ H j` for
`i ≤ j`. This file shows that `X` is the inverse limit of the tower when the action is continuous,
`X` is a T0 space, and the levels are open subgroups which form a neighbourhood basis of `1`, any
two containing a third, one of them being compact.

The two halves of the statement use different hypotheses:

* a compatible family of orbits comes from a point of `X` because one level is compact and all are
  open. This uses no topology on `X` (`TauCeti.MulAction.exists_forall_mk_eq`);
* the topology of `X` is induced from the orbit spaces because the levels shrink to `1`, without any
  compactness (`TauCeti.MulAction.isInducing_pi_mk`). In particular a map to `X` is continuous
  exactly when its composites with the projections to all `X ⧸ H i` are.

The space `X` need not be Hausdorff. Two points with the same orbit at every level are inseparable,
so the T0 axiom is what makes the point above a compatible family unique.

Every locally profinite group has such levels: all of its compact open subgroups
(`TauCeti.isLimitLevelTowerConeCompactOpen`), or any codirected family of them which is a
neighbourhood basis of `1`. For the right translation action of `H i` on `X = G` the levels are the
coset spaces `G ⧸ H i`. A compatible family of continuous maps `S → G ⧸ H i` is then the same as a
continuous map `S → G`, which need not be locally constant even though each `G ⧸ H i` is discrete
(`TauCeti.existsUnique_continuousMap_forall_quotientGroupMk_eq`).

## Main definitions

* `TauCeti.levelTower X hmono`: the tower of orbit spaces `X ⧸ H i` as a functor to `TopCat`.
* `TauCeti.levelTowerCone X hmono`: the cone on it with point `X`.
* `TauCeti.isLimitLevelTowerCone`: this cone is a limit cone.
* `TauCeti.levelTowerConjIso X g`: translation by `g`, as an isomorphism from the tower of the
  levels `H i` to the tower of the levels `g (H i) g⁻¹`. It is functorial in `g`
  (`TauCeti.levelTowerConjIso_one`, `TauCeti.levelTowerConjIso_symm`,
  `TauCeti.levelTowerConjIso_trans`).

## Main results

* `TauCeti.MulAction.exists_forall_mk_eq`: a compatible family of orbits comes from a point.
* `TauCeti.MulAction.inseparable_of_forall_mk_eq`: points with the same orbits are inseparable.
* `TauCeti.MulAction.isInducing_pi_mk`, `TauCeti.MulAction.isEmbedding_pi_mk`,
  `TauCeti.MulAction.continuous_iff_forall_continuous_mk`: the topology of `X` in terms of the
  orbit spaces.
* `TauCeti.MulAction.existsUnique_continuousMap_forall_mk_eq`: a compatible family of continuous
  maps to the orbit spaces comes from a unique continuous map to `X`.
* `TauCeti.existsUnique_continuousMap_forall_quotientGroupMk_eq`: the same for coset spaces.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, §IX.3,
  pp. 324–326, for the towers of moduli of local shtukas, which have this shape.
-/

public section

open CategoryTheory Limits Topology
open scoped Pointwise

namespace TauCeti

namespace MulAction

variable {G X ι : Type*} [Group G] [TopologicalSpace G] [MulAction G X] {H : ι → Subgroup G}

section Points

variable [TopologicalSpace X]

/-- **Points with the same orbit at every level are inseparable**, for a continuous action of `G`
and a family of subgroups `H i` such that every neighbourhood of `1` contains one of them. -/
theorem inseparable_of_forall_mk_eq (hbasis : ∀ s ∈ 𝓝 (1 : G), ∃ i, (H i : Set G) ⊆ s)
    [ContinuousSMul G X] {x y : X}
    (h : ∀ i, (Quotient.mk _ x : MulAction.orbitRel.Quotient (H i) X) = Quotient.mk _ y) :
    Inseparable x y := by
  suffices key : ∀ x y : X, (∀ i, (Quotient.mk _ x : MulAction.orbitRel.Quotient (H i) X) =
      Quotient.mk _ y) → x ⤳ y from
    (key x y h).antisymm (key y x fun i ↦ (h i).symm)
  intro x y h
  rw [specializes_iff_pure, Filter.pure_le_iff]
  intro U hU
  have hU' : {g : G | g • y ∈ U} ∈ 𝓝 1 :=
    (continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨i, hi⟩ := hbasis _ hU'
  obtain ⟨g, rfl⟩ := Quotient.exact (h i)
  exact hi g.property

/-- **The topology of `X` is induced from the orbit spaces.** For a continuous action of `G` on `X`
and a family of subgroups `H i`, every neighbourhood of `1` containing one of them, the map from `X`
to the product of the orbit spaces `X ⧸ H i` is inducing. -/
theorem isInducing_pi_mk (hbasis : ∀ s ∈ 𝓝 (1 : G), ∃ i, (H i : Set G) ⊆ s) [ContinuousSMul G X] :
    IsInducing fun (x : X) i ↦ (Quotient.mk _ x : MulAction.orbitRel.Quotient (H i) X) := by
  refine isInducing_iff_nhds.2 fun x ↦ le_antisymm ?_ fun U hU ↦ ?_
  · exact (continuous_pi fun i ↦ continuous_quot_mk).continuousAt.tendsto.le_comap
  have hU' : (fun p : G × X ↦ p.1 • p.2) ⁻¹' U ∈ 𝓝 ((1 : G), x) :=
    continuous_smul.continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨s, hs, W, hW, hsW⟩ := mem_nhds_prod_iff.1 hU'
  obtain ⟨i, hi⟩ := hbasis s hs
  have hopen : IsOpenMap (Quotient.mk (MulAction.orbitRel (H i) X)) :=
    MulAction.isOpenQuotientMap_quotientMk.isOpenMap
  refine Filter.mem_comap.2 ⟨_, (continuous_apply i).continuousAt.preimage_mem_nhds
    (hopen.image_mem_nhds hW), ?_⟩
  rintro y ⟨w, hw, hwy⟩
  obtain ⟨g, rfl⟩ := Quotient.exact hwy.symm
  exact hsW (Set.mk_mem_prod (hi g.property) hw)

/-- **A T0 space embeds into the product of its orbit spaces**, for a continuous action of `G` and
a family of subgroups `H i` such that every neighbourhood of `1` contains one of them. -/
theorem isEmbedding_pi_mk (hbasis : ∀ s ∈ 𝓝 (1 : G), ∃ i, (H i : Set G) ⊆ s) [ContinuousSMul G X]
    [T0Space X] :
    IsEmbedding fun (x : X) i ↦ (Quotient.mk _ x : MulAction.orbitRel.Quotient (H i) X) :=
  ⟨isInducing_pi_mk hbasis, fun _ _ h ↦ (inseparable_of_forall_mk_eq hbasis (congrFun h)).eq⟩

/-- **Continuity is detected on the orbit spaces.** For a continuous action of `G` on `X` and a
family of subgroups `H i`, every neighbourhood of `1` containing one of them, a map to `X` is
continuous exactly when all its composites with the projections `X → X ⧸ H i` are. -/
theorem continuous_iff_forall_continuous_mk
    (hbasis : ∀ s ∈ 𝓝 (1 : G), ∃ i, (H i : Set G) ⊆ s) [ContinuousSMul G X]
    {S : Type*} [TopologicalSpace S] {f : S → X} :
    Continuous f ↔
      ∀ i, Continuous fun s ↦ (Quotient.mk _ (f s) : MulAction.orbitRel.Quotient (H i) X) :=
  (isInducing_pi_mk hbasis).continuous_iff.trans continuous_pi_iff

end Points

variable [Preorder ι] [IsCodirectedOrder ι]

/-- **A compatible family of orbits comes from a point.** Let `H` be a monotone codirected family
of open subgroups of `G`, at least one of them compact. Then every family of orbits
`φ i ∈ X ⧸ H i` compatible with the projections is the family of orbits of some point of `X`. There
is no topology on `X`. -/
theorem exists_forall_mk_eq [SeparatelyContinuousMul G] (hmono : Monotone H)
    (hopen : ∀ i, IsOpen (H i : Set G)) {i₀ : ι} (hcomp : IsCompact (H i₀ : Set G))
    (φ : ∀ i, MulAction.orbitRel.Quotient (H i) X)
    (hφ : ∀ ⦃i j⦄ (hij : i ≤ j),
      Setoid.map_of_le (orbitRel_le_of_subgroup_le (hmono hij)) (φ i) = φ j) :
    ∃ x : X, ∀ i, Quotient.mk _ x = φ i := by
  obtain ⟨x₀, hx₀⟩ := Quotient.exists_rep (φ i₀)
  have hmap {i j : ι} (hij : i ≤ j) {x : X} (hx : Quotient.mk _ x = φ i) :
      Quotient.mk _ x = φ j := by
    rw [← hφ hij, ← hx]
    exact (Setoid.map_of_le_mk _ x).symm
  -- The elements of `H i₀` which move `x₀` into the orbit prescribed at the level `i`.
  let S (i : Set.Iic i₀) : Set G := {g | Quotient.mk _ (g • x₀) = φ i} ∩ H i₀
  have hclosed (i : ι) : IsClosed {g : G | Quotient.mk _ (g • x₀) = φ i} := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun g hg ↦ ?_)
    have hnhds : (· * g⁻¹) ⁻¹' (H i : Set G) ∈ 𝓝 g :=
      ((hopen i).preimage (continuous_mul_const _)).mem_nhds (by simp)
    refine Filter.mem_of_superset hnhds fun k hk hkφ ↦ hg (.trans ?_ hkφ)
    exact quotientMk_eq_quotientMk_iff_exists_smul_eq.2
      ⟨⟨k * g⁻¹, hk⟩, by simp [Subgroup.smul_def, smul_smul]⟩
  have hne (i : Set.Iic i₀) : (S i).Nonempty := by
    obtain ⟨y, hy⟩ := Quotient.exists_rep (φ i)
    obtain ⟨g, hg⟩ := Quotient.exact ((hmap i.property hy).trans hx₀.symm)
    exact ⟨g, (congrArg _ hg).trans hy, g.property⟩
  have hdir : Directed (· ⊇ ·) S := by
    intro i j
    obtain ⟨k, hki, hkj⟩ := exists_le_le (i : ι) j
    exact ⟨⟨k, hki.trans i.property⟩, fun g hg ↦ ⟨hmap hki hg.1, hg.2⟩,
      fun g hg ↦ ⟨hmap hkj hg.1, hg.2⟩⟩
  have : Nonempty (Set.Iic i₀) := ⟨⟨i₀, le_rfl⟩⟩
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S hdir hne
    (fun i ↦ hcomp.inter_left (hclosed i))
    (fun i ↦ (hclosed i).inter ((H i₀).isClosed_of_isOpen (hopen i₀)))
  refine ⟨g • x₀, fun i ↦ ?_⟩
  obtain ⟨k, hki, hk₀⟩ := exists_le_le i i₀
  exact hmap hki (Set.mem_iInter.1 hg ⟨k, hk₀⟩).1

variable [TopologicalSpace X]

/-- **The universal property of the tower of orbit spaces.** Let `G` act continuously on a T0 space
`X`, and let `H` be a monotone codirected family of open subgroups of `G`, at least one of them
compact, such that every neighbourhood of `1` contains one. Then every compatible family of
continuous maps `φ i : S → X ⧸ H i` comes from a unique continuous map `S → X`. -/
theorem existsUnique_continuousMap_forall_mk_eq [SeparatelyContinuousMul G] [ContinuousSMul G X]
    [T0Space X] (hmono : Monotone H) (hopen : ∀ i, IsOpen (H i : Set G)) {i₀ : ι}
    (hcomp : IsCompact (H i₀ : Set G)) (hbasis : ∀ s ∈ 𝓝 (1 : G), ∃ i, (H i : Set G) ⊆ s)
    {S : Type*} [TopologicalSpace S] (φ : ∀ i, C(S, MulAction.orbitRel.Quotient (H i) X))
    (hφ : ∀ ⦃i j⦄ (hij : i ≤ j) (s : S),
      Setoid.map_of_le (orbitRel_le_of_subgroup_le (hmono hij)) (φ i s) = φ j s) :
    ∃! f : C(S, X), ∀ i s, Quotient.mk _ (f s) = φ i s := by
  choose f hf using fun s ↦
    exists_forall_mk_eq hmono hopen hcomp (φ · s) fun _ _ hij ↦ hφ hij s
  refine ⟨⟨f, (continuous_iff_forall_continuous_mk hbasis).2 fun i ↦ ?_⟩, fun i s ↦ hf s i,
    fun f' hf' ↦ ?_⟩
  · simpa only [hf] using (φ i).continuous
  · ext s
    exact (inseparable_of_forall_mk_eq hbasis fun i ↦ (hf' i s).trans (hf s i).symm).eq

end MulAction

/-- **The universal property of the tower of coset spaces.** Let `H` be a monotone codirected
family of open subgroups of a T0 group `G`, at least one of them compact, such that every
neighbourhood of `1` contains one. Then every compatible family of continuous maps
`φ i : S → G ⧸ H i` comes from a unique continuous map `S → G`. -/
theorem existsUnique_continuousMap_forall_quotientGroupMk_eq {G ι : Type*} [Group G]
    [TopologicalSpace G] [ContinuousMul G] [T0Space G] [Preorder ι] [IsCodirectedOrder ι]
    {H : ι → Subgroup G} (hmono : Monotone H) (hopen : ∀ i, IsOpen (H i : Set G)) {i₀ : ι}
    (hcomp : IsCompact (H i₀ : Set G)) (hbasis : ∀ s ∈ 𝓝 (1 : G), ∃ i, (H i : Set G) ⊆ s)
    {S : Type*} [TopologicalSpace S] (φ : ∀ i, C(S, G ⧸ H i))
    (hφ : ∀ ⦃i j⦄ (hij : i ≤ j) (s : S), Subgroup.quotientMapOfLE (hmono hij) (φ i s) = φ j s) :
    ∃! f : C(S, G), ∀ i s, (f s : G ⧸ H i) = φ i s := by
  -- `G ⧸ H i` is by definition the orbit space of the right translation action of `H i` on `G`.
  refine MulAction.existsUnique_continuousMap_forall_mk_eq (G := Gᵐᵒᵖ) (H := fun i ↦ (H i).op)
    (fun i j hij ↦ Subgroup.op_le_op_iff.2 (hmono hij))
    (fun i ↦ (hopen i).preimage MulOpposite.continuous_unop)
    (MulOpposite.opHomeomorph.symm.isCompact_preimage.2 hcomp) (fun s hs ↦ ?_) φ hφ
  obtain ⟨i, hi⟩ := hbasis _ (MulOpposite.continuous_op.continuousAt.preimage_mem_nhds hs)
  exact ⟨i, fun g hg ↦ hi hg⟩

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
  exact congrFun (MulAction.coe_orbitRelQuotientSMulHomeomorph g (hHK i)) q

/-- At each level, the inverse of `levelTowerConjIso X g` is the inverse of translation by `g` on
orbits. -/
@[simp]
theorem levelTowerConjIso_inv_app_apply (g : G) (hHK : ∀ i, ConjAct.toConjAct g • H i = K i)
    (hmono : Monotone H) (i : ι) (q : MulAction.orbitRel.Quotient (K i) X) :
    (levelTowerConjIso X g hHK hmono).inv.app i q =
      (MulAction.orbitRelQuotientSMulEquiv g (hHK i)).symm q := by
  rw [← Iso.app_inv, levelTowerConjIso_app, TopCat.isoOfHomeo_inv]
  exact congrFun (MulAction.coe_orbitRelQuotientSMulHomeomorph_symm g (hHK i)) q

/-- Translation by `1` is the identity of the tower of orbit spaces. -/
@[simp]
theorem levelTowerConjIso_one (hH : ∀ i, ConjAct.toConjAct (1 : G) • H i = H i)
    (hmono : Monotone H) : levelTowerConjIso X 1 hH hmono = Iso.refl _ := by
  ext i q
  exact (levelTowerConjIso_hom_app_apply X 1 hH hmono i q).trans
    (DFunLike.congr_fun (MulAction.orbitRelQuotientSMulEquiv_one (hH i)) q)

/-- The inverse of translation by `g`, as an isomorphism of towers, is translation by `g⁻¹`. -/
theorem levelTowerConjIso_symm (g : G) (hHK : ∀ i, ConjAct.toConjAct g • H i = K i)
    (hKH : ∀ i, ConjAct.toConjAct g⁻¹ • K i = H i) (hmono : Monotone H) (hmono' : Monotone K) :
    (levelTowerConjIso X g hHK hmono).symm = levelTowerConjIso X g⁻¹ hKH hmono' := by
  ext i q
  exact (levelTowerConjIso_inv_app_apply X g hHK hmono i q).trans <|
    (DFunLike.congr_fun (MulAction.orbitRelQuotientSMulEquiv_symm g (hHK i) (hKH i)) q).trans
      (levelTowerConjIso_hom_app_apply X g⁻¹ hKH hmono' i q).symm

/-- **Composition law.** Translating by `g` and then by `k` is translating by `k * g`, as
isomorphisms between the towers of the levels `H i`, `g (H i) g⁻¹` and `k g (H i) g⁻¹ k⁻¹`. -/
theorem levelTowerConjIso_trans (g k : G) (hHK : ∀ i, ConjAct.toConjAct g • H i = K i)
    (hKL : ∀ i, ConjAct.toConjAct k • K i = L i)
    (hHL : ∀ i, ConjAct.toConjAct (k * g) • H i = L i) (hmono : Monotone H)
    (hmono' : Monotone K) :
    levelTowerConjIso X g hHK hmono ≪≫ levelTowerConjIso X k hKL hmono' =
      levelTowerConjIso X (k * g) hHL hmono := by
  ext i q
  rw [Iso.trans_hom, NatTrans.comp_app, TopCat.comp_app]
  exact (congrArg _ (levelTowerConjIso_hom_app_apply X g hHK hmono i q)).trans <|
    (levelTowerConjIso_hom_app_apply X k hKL hmono' i _).trans <|
      (DFunLike.congr_fun
        (MulAction.orbitRelQuotientSMulEquiv_trans g k (hHK i) (hKL i) (hHL i)) q).trans
        (levelTowerConjIso_hom_app_apply X (k * g) hHL hmono i q).symm

end Conj

end Tower
end TauCeti
