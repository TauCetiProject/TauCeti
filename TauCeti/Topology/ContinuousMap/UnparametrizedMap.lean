/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Metrizable.ContinuousMap

/-!
# Nonconstant maps and their reparametrization quotients

Let a group `G` act on a space `Y` by homeomorphisms. Then `G` acts on the continuous maps
`u : Y → X` by **reparametrization**, the left action `g • u = u ∘ (g⁻¹ • ·)`
(`TauCeti.NonconstantMap.smul_apply`); its orbits are those of the right action `u ↦ u ∘ (g • ·)`
by precomposition. A constant map is fixed by every element of `G`, so no action containing it can
be free or proper, and this file restricts the action to the **nonconstant** maps
(`TauCeti.NonconstantMap Y X`), with the compact-open topology.

The **unparametrized maps** `TauCeti.UnparametrizedMap G Y X` form the orbit space of this action
and the **one-marked unparametrized maps** `TauCeti.MarkedUnparametrizedMap G Y X` the orbit space
of the diagonal action `g • (u, z) = (g • u, g • z)` on pairs of a map and a point of `Y`. The
evaluation `(u, z) ↦ u z` is invariant, since `(g • u) (g • z) = u z`, so it descends to a
continuous **evaluation map** `TauCeti.MarkedUnparametrizedMap.eval` on one-marked unparametrized
maps. Forgetting the marked point gives a continuous surjection
`TauCeti.MarkedUnparametrizedMap.forget` onto unparametrized maps.

For a target `Y × M`, the **horizontal leaves** `[y ↦ (y, t), w]`
(`TauCeti.MarkedUnparametrizedMap.horizontalLeaf`) are the marked classes of the slices
`Y × {t}`. A class `[u, z]` is a horizontal leaf exactly when `u` is a reparametrized slice
`y ↦ (g • y, t)` (`TauCeti.MarkedUnparametrizedMap.mk_mem_range_horizontalLeaf_iff`), and the
evaluation map is a homeomorphism from the horizontal leaves onto `Y × M`, inverse to
`horizontalLeaf` (`TauCeti.MarkedUnparametrizedMap.rangeHorizontalLeafHomeomorph`). Forgetting the
marked points, two horizontal leaves agree exactly when they lie on the same slice
(`TauCeti.MarkedUnparametrizedMap.forget_horizontalLeaf_eq_forget_horizontalLeaf_iff`). The same
holds for the **vertical leaves** `[y ↦ (t, y), w]` of a target `M × Y`
(`TauCeti.MarkedUnparametrizedMap.verticalLeaf`), the marked classes of the slices `{t} × Y`.

**Change of target.** Composing with an injective continuous map `φ : X → X'` keeps maps
nonconstant and commutes with reparametrization, so it acts on all three spaces
(`TauCeti.NonconstantMap.map`, `TauCeti.UnparametrizedMap.map`,
`TauCeti.MarkedUnparametrizedMap.map`), continuously, injectively and functorially in `φ`. On
one-marked maps it commutes with evaluation, `eval [φ ∘ u, z] = φ (u z)`
(`TauCeti.MarkedUnparametrizedMap.eval_map`), and with forgetting the marked point
(`TauCeti.MarkedUnparametrizedMap.forget_map`). A homeomorphism of targets induces homeomorphisms
of the three spaces (`TauCeti.MarkedUnparametrizedMap.mapHomeomorph` and its companions). For a
symplectomorphism or diffeomorphism of the target, this is the map by which it acts on moduli
spaces of spheres. The factor swap `Y × M ≃ₜ M × Y` exchanges the marked horizontal and vertical
leaves (`TauCeti.MarkedUnparametrizedMap.mapHomeomorph_prodComm_horizontalLeaf`).

The main example is the group `PSL(2, 𝕜)` of Möbius transformations acting on the projective line
`OnePoint 𝕜`; for `𝕜 = ℂ` the two orbit spaces are the spaces of unparametrized and one-marked
continuous spheres. That action on nonconstant maps is proper, so both orbit spaces are Hausdorff
(`OnePoint.instProperSMulNonconstantMap`).

## Main definitions

* `TauCeti.NonconstantMap Y X`: the nonconstant continuous maps `Y → X`, with the
  reparametrization action of any group acting on `Y`.
* `TauCeti.UnparametrizedMap G Y X`: its orbit space.
* `TauCeti.MarkedUnparametrizedMap G Y X`: the orbit space of pairs of a nonconstant map and a
  point.
* `TauCeti.MarkedUnparametrizedMap.eval`: the evaluation `[u, z] ↦ u z`.
* `TauCeti.MarkedUnparametrizedMap.forget`: the map `[u, z] ↦ [u]`.
* `TauCeti.MarkedUnparametrizedMap.horizontalLeaf`: the marked horizontal leaf `[y ↦ (y, t), w]`
  in `Y × M`.
* `TauCeti.MarkedUnparametrizedMap.verticalLeaf`: the marked vertical leaf `[y ↦ (t, y), w]` in
  `M × Y`.
* `TauCeti.NonconstantMap.map`, `TauCeti.UnparametrizedMap.map`,
  `TauCeti.MarkedUnparametrizedMap.map`: change of target along an injective continuous map.
* `TauCeti.NonconstantMap.mapHomeomorph`, `TauCeti.UnparametrizedMap.mapHomeomorph`,
  `TauCeti.MarkedUnparametrizedMap.mapHomeomorph`: the homeomorphisms induced by a homeomorphism
  of targets.

## Main results

* `TauCeti.NonconstantMap.instContinuousSMul`: the reparametrization action is continuous when the
  action on `Y` is, as composition is continuous for the compact-open topology.
* `TauCeti.MarkedUnparametrizedMap.continuous_eval`: the evaluation map is continuous.
* `TauCeti.MarkedUnparametrizedMap.mk_mem_range_horizontalLeaf_iff`: the marked horizontal leaves
  are the classes of the reparametrized slices `y ↦ (g • y, t)`.
* `TauCeti.MarkedUnparametrizedMap.rangeHorizontalLeafHomeomorph`: the evaluation map identifies
  the horizontal leaves with `Y × M`.
* `TauCeti.MarkedUnparametrizedMap.forget_horizontalLeaf_eq_forget_horizontalLeaf_iff`: two
  horizontal leaves are the same unparametrized map exactly when they lie on the same slice.
* `TauCeti.MarkedUnparametrizedMap.mk_mem_range_verticalLeaf_iff`,
  `TauCeti.MarkedUnparametrizedMap.rangeVerticalLeafHomeomorph`,
  `TauCeti.MarkedUnparametrizedMap.forget_verticalLeaf_eq_forget_verticalLeaf_iff`: the same for
  the vertical leaves of `M × Y`.
* `TauCeti.MarkedUnparametrizedMap.continuous_forget`,
  `TauCeti.MarkedUnparametrizedMap.forget_surjective`: forgetting the marked point is a continuous
  surjection.
* `TauCeti.MarkedUnparametrizedMap.exists_coe_eq_comp_smul_of_mk_eq_mk`: two representatives of
  one class differ by a reparametrization.
* `TauCeti.MarkedUnparametrizedMap.eval_map`, `TauCeti.MarkedUnparametrizedMap.forget_map`:
  change of target commutes with evaluation and with forgetting the marked point.
* `TauCeti.UnparametrizedMap.map_injective`, `TauCeti.MarkedUnparametrizedMap.map_injective`:
  change of target along an injective map is injective on the orbit spaces.
* `TauCeti.MarkedUnparametrizedMap.mapHomeomorph_prodComm_horizontalLeaf`,
  `TauCeti.MarkedUnparametrizedMap.mapHomeomorph_prodComm_verticalLeaf`: the factor swap exchanges
  horizontal and vertical leaves.
-/

public section

open Function Topology TopologicalSpace

namespace TauCeti

section Maps

variable (Y X : Type*) [TopologicalSpace Y] [TopologicalSpace X]

/-- The nonconstant continuous maps `Y → X`, with the compact-open topology. For `Y` the projective
line `OnePoint ℂ` these are the nonconstant parametrized spheres in `X`. -/
structure NonconstantMap where
  /-- The underlying continuous map of a nonconstant map. -/
  toContinuousMap : C(Y, X)
  /-- A nonconstant map takes two different values. -/
  exists_apply_ne' : ∃ z w, toContinuousMap z ≠ toContinuousMap w

namespace NonconstantMap

variable {Y X}

instance : FunLike (NonconstantMap Y X) Y X where
  coe u := u.toContinuousMap
  coe_injective := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩ h
    congr
    exact DFunLike.coe_injective h

instance : ContinuousMapClass (NonconstantMap Y X) Y X where
  map_continuous u := u.toContinuousMap.continuous

@[simp]
theorem coe_toContinuousMap (u : NonconstantMap Y X) : ⇑u.toContinuousMap = u :=
  (rfl)

@[simp]
theorem mk_apply (u : C(Y, X)) (hu : ∃ z w, u z ≠ u w) (z : Y) : mk u hu z = u z :=
  (rfl)

theorem toContinuousMap_injective :
    Injective (toContinuousMap : NonconstantMap Y X → C(Y, X)) := by
  rintro ⟨u, hu⟩ ⟨v, hv⟩ rfl
  rfl

@[ext]
theorem ext {u v : NonconstantMap Y X} (h : ∀ z, u z = v z) : u = v :=
  DFunLike.ext _ _ h

/-- A nonconstant map takes two different values. -/
theorem exists_apply_ne (u : NonconstantMap Y X) : ∃ z w, u z ≠ u w :=
  u.exists_apply_ne'

/-- The compact-open topology on nonconstant maps, induced from all continuous maps. -/
instance : TopologicalSpace (NonconstantMap Y X) :=
  .induced toContinuousMap inferInstance

/-- The topology of the nonconstant maps is induced by the compact-open topology. -/
theorem isEmbedding_toContinuousMap :
    IsEmbedding (toContinuousMap : NonconstantMap Y X → C(Y, X)) :=
  ⟨⟨rfl⟩, toContinuousMap_injective⟩

@[fun_prop]
theorem continuous_toContinuousMap :
    Continuous (toContinuousMap : NonconstantMap Y X → C(Y, X)) :=
  isEmbedding_toContinuousMap.continuous

/-- For a Hausdorff target the nonconstant maps form an open subspace of the continuous maps: two
values which are different remain different under a small change of the map. -/
theorem isOpenEmbedding_toContinuousMap [T2Space X] :
    IsOpenEmbedding (toContinuousMap : NonconstantMap Y X → C(Y, X)) := by
  refine ⟨isEmbedding_toContinuousMap, ?_⟩
  have h : Set.range (toContinuousMap : NonconstantMap Y X → C(Y, X)) =
      ⋃ (z : Y) (w : Y), {u : C(Y, X) | u z ≠ u w} := by
    ext u
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun ⟨v, hv⟩ ↦ hv ▸ v.exists_apply_ne, fun hu ↦ ⟨mk u hu, rfl⟩⟩
  rw [h]
  exact isOpen_iUnion fun z ↦ isOpen_iUnion fun w ↦
    isOpen_ne_fun (ContinuousEvalConst.continuous_eval_const z)
      (ContinuousEvalConst.continuous_eval_const w)

instance [T2Space X] : T2Space (NonconstantMap Y X) :=
  isEmbedding_toContinuousMap.t2Space

instance [WeaklyLocallyCompactSpace Y] [SigmaCompactSpace Y] [MetrizableSpace X] :
    MetrizableSpace (NonconstantMap Y X) :=
  isEmbedding_toContinuousMap.metrizableSpace

/-- The evaluation `(u, z) ↦ u z` is jointly continuous. -/
instance [LocallyCompactPair Y X] : ContinuousEval (NonconstantMap Y X) Y X where
  continuous_eval :=
    (ContinuousEval.continuous_eval (F := C(Y, X))).comp
      (continuous_toContinuousMap.prodMap continuous_id)

variable {G : Type*} [Group G] [MulAction G Y]

section ContinuousConstSMul

variable [ContinuousConstSMul G Y]

/-- The **reparametrization action** of `G` on nonconstant maps, `g • u = u ∘ (g⁻¹ • ·)`.
Its orbits are those of the right action `u ↦ u ∘ (g • ·)` by precomposition. -/
instance : SMul G (NonconstantMap Y X) where
  smul g u := ⟨u.toContinuousMap.comp ⟨(g⁻¹ • ·), continuous_const_smul _⟩, by
    obtain ⟨z, w, h⟩ := u.exists_apply_ne
    exact ⟨g • z, g • w, by simpa using h⟩⟩

@[simp]
theorem smul_apply (g : G) (u : NonconstantMap Y X) (z : Y) : (g • u) z = u (g⁻¹ • z) :=
  (rfl)

@[simp]
theorem toContinuousMap_smul (g : G) (u : NonconstantMap Y X) :
    (g • u).toContinuousMap = u.toContinuousMap.comp ⟨(g⁻¹ • ·), continuous_const_smul _⟩ :=
  (rfl)

instance : MulAction G (NonconstantMap Y X) where
  one_smul u := ext fun z ↦ by simp
  mul_smul g h u := ext fun z ↦ by simp [mul_smul]

theorem smul_apply_smul (g : G) (u : NonconstantMap Y X) (z : Y) : (g • u) (g • z) = u z := by
  simp

/-- A reparametrization does not change the image of a map. -/
@[simp]
theorem range_smul (g : G) (u : NonconstantMap Y X) : Set.range (g • u) = Set.range u :=
  Set.ext fun _ ↦ ⟨fun ⟨z, hz⟩ ↦ ⟨g⁻¹ • z, by simpa using hz⟩, fun ⟨z, hz⟩ ↦ ⟨g • z, by simpa⟩⟩

end ContinuousConstSMul

section ContinuousSMul

variable [TopologicalSpace G] [ContinuousSMul G Y]

/-- The homeomorphism `z ↦ g • z` depends continuously on `g`, as a continuous map of `Y`. -/
private theorem continuous_smulMap :
    Continuous fun g : G ↦ (⟨(g • ·), continuous_const_smul g⟩ : C(Y, Y)) :=
  (ContinuousMap.curry ⟨fun p : G × Y ↦ p.1 • p.2, continuous_smul⟩).continuous

/-- The reparametrization action is continuous when the action on `Y` is: composition of maps out
of `Y` is continuous for the compact-open topology. -/
instance instContinuousSMul [ContinuousInv G] [LocallyCompactPair Y X] :
    ContinuousSMul G (NonconstantMap Y X) where
  continuous_smul := by
    refine isEmbedding_toContinuousMap.continuous_iff.2 ?_
    exact ContinuousMap.continuous_comp'.comp
      ((continuous_smulMap.comp continuous_inv.fst').prodMk continuous_toContinuousMap.snd')

end ContinuousSMul

section ProdMkLeft

variable [Nontrivial Y] {M : Type*} [TopologicalSpace M]

/-- The inclusion `y ↦ (y, t)` of `Y` onto the horizontal slice `Y × {t}` of `Y × M`, a
nonconstant map since `Y` has two points. -/
def prodMkLeft (t : M) : NonconstantMap Y (Y × M) :=
  mk ((ContinuousMap.id Y).prodMk (ContinuousMap.const Y t)) <| by
    obtain ⟨z, w, h⟩ := exists_pair_ne Y
    exact ⟨z, w, fun h' ↦ h (congrArg Prod.fst h')⟩

@[simp]
theorem prodMkLeft_apply (t : M) (y : Y) : prodMkLeft t y = (y, t) :=
  (rfl)

/-- The horizontal slice `y ↦ (y, t)` depends continuously on `t`. -/
@[fun_prop]
theorem continuous_prodMkLeft : Continuous (prodMkLeft : M → NonconstantMap Y (Y × M)) :=
  isEmbedding_toContinuousMap.continuous_iff.2 <|
    (ContinuousMap.curry ⟨fun p : M × Y ↦ (p.2, p.1), continuous_swap⟩).continuous

end ProdMkLeft

section ProdMkRight

variable [Nontrivial Y] {M : Type*} [TopologicalSpace M]

/-- The inclusion `y ↦ (w, y)` of `Y` onto the vertical slice `{w} × Y` of `M × Y`, a
nonconstant map since `Y` has two points. -/
def prodMkRight (w : M) : NonconstantMap Y (M × Y) :=
  mk ((ContinuousMap.const Y w).prodMk (ContinuousMap.id Y)) <| by
    obtain ⟨z, z', h⟩ := exists_pair_ne Y
    exact ⟨z, z', fun h' ↦ h (congrArg Prod.snd h')⟩

@[simp]
theorem prodMkRight_apply (w : M) (y : Y) : prodMkRight w y = (w, y) :=
  (rfl)

/-- The vertical slice `y ↦ (w, y)` depends continuously on `w`. -/
@[fun_prop]
theorem continuous_prodMkRight : Continuous (prodMkRight : M → NonconstantMap Y (M × Y)) :=
  isEmbedding_toContinuousMap.continuous_iff.2 <|
    (ContinuousMap.curry ⟨fun p : M × Y ↦ p, continuous_id⟩).continuous

end ProdMkRight

section Map

variable {X' X'' : Type*} [TopologicalSpace X'] [TopologicalSpace X''] (φ : C(X, X'))
  (hφ : Injective φ)

/-- **Change of target.** The composite `φ ∘ u` of a nonconstant map `u : Y → X` with an injective
continuous map `φ : X → X'`, which is again nonconstant. -/
def map (u : NonconstantMap Y X) : NonconstantMap Y X' :=
  mk (φ.comp u.toContinuousMap) <| by
    obtain ⟨z, w, h⟩ := u.exists_apply_ne
    exact ⟨z, w, hφ.ne h⟩

@[simp]
theorem map_apply (u : NonconstantMap Y X) (z : Y) : map φ hφ u z = φ (u z) :=
  (rfl)

@[simp]
theorem toContinuousMap_map (u : NonconstantMap Y X) :
    (map φ hφ u).toContinuousMap = φ.comp u.toContinuousMap :=
  (rfl)

@[simp]
theorem map_id (u : NonconstantMap Y X) : map (ContinuousMap.id X) injective_id u = u :=
  ext fun _ ↦ rfl

theorem map_comp (ψ : C(X', X'')) (hψ : Injective ψ) (u : NonconstantMap Y X) :
    map (ψ.comp φ) (hψ.comp hφ) u = map ψ hψ (map φ hφ u) :=
  ext fun _ ↦ rfl

theorem map_injective : Injective (map (Y := Y) φ hφ) := fun _ _ h ↦
  ext fun z ↦ hφ (DFunLike.congr_fun h z)

/-- The image of `φ ∘ u` is the image under `φ` of the image of `u`. -/
@[simp]
theorem range_map (u : NonconstantMap Y X) : Set.range (map φ hφ u) = φ '' Set.range u :=
  Set.range_comp φ u

/-- Change of target is continuous, as composition is for the compact-open topology. -/
@[fun_prop]
theorem continuous_map : Continuous (map (Y := Y) φ hφ) :=
  isEmbedding_toContinuousMap.continuous_iff.2 <|
    (ContinuousMap.continuous_postcomp φ).comp continuous_toContinuousMap

/-- Change of target commutes with reparametrization. -/
theorem map_smul [ContinuousConstSMul G Y] (g : G) (u : NonconstantMap Y X) :
    map φ hφ (g • u) = g • map φ hφ u :=
  ext fun _ ↦ rfl

/-- Change of target along `φ.symm` undoes change of target along a homeomorphism `φ`. -/
@[simp]
theorem map_symm_map (φ : X ≃ₜ X') (u : NonconstantMap Y X) :
    map φ.symm.toContinuousMap φ.symm.injective (map φ.toContinuousMap φ.injective u) = u :=
  ext fun z ↦ φ.symm_apply_apply (u z)

/-- Change of target along a homeomorphism `φ` undoes change of target along `φ.symm`. -/
@[simp]
theorem map_map_symm (φ : X ≃ₜ X') (u : NonconstantMap Y X') :
    map φ.toContinuousMap φ.injective (map φ.symm.toContinuousMap φ.symm.injective u) = u :=
  ext fun z ↦ φ.apply_symm_apply (u z)

variable (Y) in
/-- A homeomorphism of targets `X ≃ₜ X'` induces a homeomorphism of nonconstant maps,
`u ↦ φ ∘ u`. -/
def mapHomeomorph (φ : X ≃ₜ X') : NonconstantMap Y X ≃ₜ NonconstantMap Y X' where
  toFun := map φ.toContinuousMap φ.injective
  invFun := map φ.symm.toContinuousMap φ.symm.injective
  left_inv := map_symm_map φ
  right_inv := map_map_symm φ
  continuous_toFun := continuous_map _ _
  continuous_invFun := continuous_map _ _

/-- The homeomorphism induced by `φ : X ≃ₜ X'` is change of target along `φ`, so the lemmas about
`TauCeti.NonconstantMap.map` apply to it. -/
theorem coe_mapHomeomorph (φ : X ≃ₜ X') :
    ⇑(mapHomeomorph Y φ) = map φ.toContinuousMap φ.injective :=
  (rfl)

@[simp]
theorem mapHomeomorph_apply (φ : X ≃ₜ X') (u : NonconstantMap Y X) (z : Y) :
    mapHomeomorph Y φ u z = φ (u z) :=
  (rfl)

@[simp]
theorem mapHomeomorph_symm (φ : X ≃ₜ X') : (mapHomeomorph Y φ).symm = mapHomeomorph Y φ.symm :=
  (rfl)

end Map

end NonconstantMap

end Maps

variable (G Y X : Type*) [Group G] [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]
  [TopologicalSpace X]

/-- The **unparametrized maps** `Y → X`: the orbit space of the nonconstant maps under
reparametrization by `G`. -/
abbrev UnparametrizedMap : Type _ :=
  MulAction.orbitRel.Quotient G (NonconstantMap Y X)

/-- The **one-marked unparametrized maps** `Y → X`: the orbit space of pairs `(u, z)` of a
nonconstant map and a point under `g • (u, z) = (g • u, g • z)`, which identifies
`(u ∘ (g • ·), z)` with `(u, g • z)`. -/
abbrev MarkedUnparametrizedMap : Type _ :=
  MulAction.orbitRel.Quotient G (NonconstantMap Y X × Y)

namespace UnparametrizedMap

variable {G Y X} {X' X'' : Type*} [TopologicalSpace X'] [TopologicalSpace X''] (φ : C(X, X'))
  (hφ : Injective φ)

/-- **Change of target** for unparametrized maps, `[u] ↦ [φ ∘ u]`, for an injective continuous map
`φ : X → X'`. It is well defined since composing with `φ` commutes with reparametrization. -/
def map : UnparametrizedMap G Y X → UnparametrizedMap G Y X' :=
  Quotient.map' (NonconstantMap.map φ hφ) <| by
    rintro _ u ⟨g, rfl⟩
    exact ⟨g, (NonconstantMap.map_smul φ hφ g u).symm⟩

@[simp]
theorem map_mk (u : NonconstantMap Y X) :
    map φ hφ (Quotient.mk _ u : UnparametrizedMap G Y X) = Quotient.mk _ (u.map φ hφ) :=
  (rfl)

@[simp]
theorem map_id (x : UnparametrizedMap G Y X) : map (ContinuousMap.id X) injective_id x = x := by
  induction x using Quotient.inductionOn with | h u => rfl

theorem map_comp (ψ : C(X', X'')) (hψ : Injective ψ) (x : UnparametrizedMap G Y X) :
    map (ψ.comp φ) (hψ.comp hφ) x = map ψ hψ (map φ hφ x) := by
  induction x using Quotient.inductionOn with | h u => rfl

/-- Change of target is injective on unparametrized maps: if `φ ∘ u` and `φ ∘ v` are
reparametrizations of each other, then so are `u` and `v`. -/
theorem map_injective : Injective (map (G := G) (Y := Y) φ hφ) := by
  intro x y h
  induction x using Quotient.inductionOn with | h u =>
  induction y using Quotient.inductionOn with | h v =>
  obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 (Quotient.exact h)
  refine Quotient.sound ⟨g, NonconstantMap.map_injective φ hφ ?_⟩
  rwa [NonconstantMap.map_smul]

@[fun_prop]
theorem continuous_map : Continuous (map (G := G) (Y := Y) φ hφ) :=
  isQuotientMap_quotient_mk'.continuous_iff.2 <|
    continuous_quotient_mk'.comp (NonconstantMap.continuous_map φ hφ)

variable (G Y) in
/-- A homeomorphism of targets `X ≃ₜ X'` induces a homeomorphism of unparametrized maps,
`[u] ↦ [φ ∘ u]`. -/
def mapHomeomorph (φ : X ≃ₜ X') : UnparametrizedMap G Y X ≃ₜ UnparametrizedMap G Y X' where
  toFun := map φ.toContinuousMap φ.injective
  invFun := map φ.symm.toContinuousMap φ.symm.injective
  left_inv x := by
    induction x using Quotient.inductionOn with | h u =>
    rw [map_mk φ.toContinuousMap φ.injective, map_mk φ.symm.toContinuousMap φ.symm.injective,
      NonconstantMap.map_symm_map]
  right_inv x := by
    induction x using Quotient.inductionOn with | h u =>
    rw [map_mk φ.symm.toContinuousMap φ.symm.injective, map_mk φ.toContinuousMap φ.injective,
      NonconstantMap.map_map_symm]
  continuous_toFun := continuous_map _ _
  continuous_invFun := continuous_map _ _

/-- The homeomorphism induced by `φ : X ≃ₜ X'` is change of target along `φ`, so the lemmas about
`TauCeti.UnparametrizedMap.map` apply to it. -/
theorem coe_mapHomeomorph (φ : X ≃ₜ X') :
    ⇑(mapHomeomorph G Y φ) = map φ.toContinuousMap φ.injective :=
  (rfl)

@[simp]
theorem mapHomeomorph_mk (φ : X ≃ₜ X') (u : NonconstantMap Y X) :
    mapHomeomorph G Y φ (Quotient.mk _ u : UnparametrizedMap G Y X) =
      Quotient.mk _ (NonconstantMap.mapHomeomorph Y φ u) :=
  (rfl)

@[simp]
theorem mapHomeomorph_symm (φ : X ≃ₜ X') :
    (mapHomeomorph G Y φ).symm = mapHomeomorph G Y φ.symm :=
  (rfl)

end UnparametrizedMap

namespace MarkedUnparametrizedMap

variable {G Y X}

/-- The **evaluation map** `[u, z] ↦ u z` on one-marked unparametrized maps. -/
def eval : MarkedUnparametrizedMap G Y X → X :=
  Quotient.lift (fun p ↦ p.1 p.2) <| by
    rintro _ ⟨u, z⟩ ⟨g, rfl⟩
    exact NonconstantMap.smul_apply_smul g u z

@[simp]
theorem eval_mk (u : NonconstantMap Y X) (z : Y) :
    eval (Quotient.mk _ (u, z) : MarkedUnparametrizedMap G Y X) = u z :=
  (rfl)

/-- The evaluation map is continuous. -/
@[fun_prop]
theorem continuous_eval [LocallyCompactPair Y X] :
    Continuous (eval : MarkedUnparametrizedMap G Y X → X) :=
  isQuotientMap_quotient_mk'.continuous_iff.2 <|
    ContinuousEval.continuous_eval.congr fun p : NonconstantMap Y X × Y ↦ (eval_mk p.1 p.2).symm

/-- Forgetting the marked point, `[u, z] ↦ [u]`. -/
def forget : MarkedUnparametrizedMap G Y X → UnparametrizedMap G Y X :=
  Quotient.map' Prod.fst <| by
    rintro _ ⟨u, z⟩ ⟨g, rfl⟩
    exact ⟨g, rfl⟩

@[simp]
theorem forget_mk (u : NonconstantMap Y X) (z : Y) :
    forget (Quotient.mk _ (u, z) : MarkedUnparametrizedMap G Y X) = Quotient.mk _ u :=
  (rfl)

@[fun_prop]
theorem continuous_forget : Continuous (forget : MarkedUnparametrizedMap G Y X → _) :=
  isQuotientMap_quotient_mk'.continuous_iff.2 <|
    (continuous_quotient_mk'.comp continuous_fst).congr fun p : NonconstantMap Y X × Y ↦
      (forget_mk p.1 p.2).symm

theorem forget_surjective : Surjective (forget : MarkedUnparametrizedMap G Y X → _) := by
  rintro ⟨u⟩
  obtain ⟨z, -, -⟩ := u.exists_apply_ne
  exact ⟨Quotient.mk _ (u, z), rfl⟩

/-- **Representatives of one class are reparametrizations of each other.** If `(v, w)` and
`(u, z)` represent the same one-marked unparametrized map, then `u = v ∘ (g • ·)` for some
`g ∈ G`. -/
theorem exists_coe_eq_comp_smul_of_mk_eq_mk {u v : NonconstantMap Y X} {z w : Y}
    (h : (Quotient.mk _ (v, w) : MarkedUnparametrizedMap G Y X) = Quotient.mk _ (u, z)) :
    ∃ g : G, ⇑u = v ∘ (g • ·) := by
  obtain ⟨g, hg⟩ : (v, w) ∈ MulAction.orbit G (u, z) := Quotient.exact h
  have hgu : g • u = v := congrArg Prod.fst hg
  refine ⟨g, funext fun y ↦ ?_⟩
  rw [comp_apply, ← hgu, NonconstantMap.smul_apply_smul]

section Map

variable {X' X'' : Type*} [TopologicalSpace X'] [TopologicalSpace X''] (φ : C(X, X'))
  (hφ : Injective φ)

/-- **Change of target** for one-marked unparametrized maps, `[u, z] ↦ [φ ∘ u, z]`, for an
injective continuous map `φ : X → X'`. -/
def map : MarkedUnparametrizedMap G Y X → MarkedUnparametrizedMap G Y X' :=
  Quotient.map' (Prod.map (NonconstantMap.map φ hφ) id) <| by
    rintro _ ⟨u, z⟩ ⟨g, rfl⟩
    exact ⟨g, Prod.ext (NonconstantMap.map_smul φ hφ g u).symm rfl⟩

@[simp]
theorem map_mk (u : NonconstantMap Y X) (z : Y) :
    map φ hφ (Quotient.mk _ (u, z) : MarkedUnparametrizedMap G Y X) =
      Quotient.mk _ (u.map φ hφ, z) :=
  (rfl)

/-- **Evaluation is natural**: `φ ∘ u` evaluates at the marked point to `φ (u z)`. -/
@[simp]
theorem eval_map (x : MarkedUnparametrizedMap G Y X) : eval (map φ hφ x) = φ (eval x) := by
  induction x using Quotient.inductionOn with | h p => rfl

/-- Forgetting the marked point commutes with change of target. -/
@[simp]
theorem forget_map (x : MarkedUnparametrizedMap G Y X) :
    forget (map φ hφ x) = UnparametrizedMap.map φ hφ (forget x) := by
  induction x using Quotient.inductionOn with | h p => rfl

@[simp]
theorem map_id (x : MarkedUnparametrizedMap G Y X) :
    map (ContinuousMap.id X) injective_id x = x := by
  induction x using Quotient.inductionOn with | h p => rfl

theorem map_comp (ψ : C(X', X'')) (hψ : Injective ψ) (x : MarkedUnparametrizedMap G Y X) :
    map (ψ.comp φ) (hψ.comp hφ) x = map ψ hψ (map φ hφ x) := by
  induction x using Quotient.inductionOn with | h p => rfl

/-- Change of target is injective on one-marked unparametrized maps. -/
theorem map_injective : Injective (map (G := G) (Y := Y) φ hφ) := by
  intro x y h
  induction x using Quotient.inductionOn with | h p =>
  induction y using Quotient.inductionOn with | h q =>
  obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 (Quotient.exact h)
  refine Quotient.sound ⟨g, Prod.ext (NonconstantMap.map_injective φ hφ ?_) ?_⟩
  · simpa [NonconstantMap.map_smul] using congrArg Prod.fst hg
  · simpa using congrArg Prod.snd hg

@[fun_prop]
theorem continuous_map : Continuous (map (G := G) (Y := Y) φ hφ) :=
  isQuotientMap_quotient_mk'.continuous_iff.2 <|
    continuous_quotient_mk'.comp ((NonconstantMap.continuous_map φ hφ).prodMap continuous_id)

variable (G Y) in
/-- A homeomorphism of targets `X ≃ₜ X'` induces a homeomorphism of one-marked unparametrized
maps, `[u, z] ↦ [φ ∘ u, z]`. -/
def mapHomeomorph (φ : X ≃ₜ X') :
    MarkedUnparametrizedMap G Y X ≃ₜ MarkedUnparametrizedMap G Y X' where
  toFun := map φ.toContinuousMap φ.injective
  invFun := map φ.symm.toContinuousMap φ.symm.injective
  left_inv x := by
    induction x using Quotient.inductionOn with | h p =>
    obtain ⟨u, z⟩ := p
    rw [map_mk φ.toContinuousMap φ.injective, map_mk φ.symm.toContinuousMap φ.symm.injective,
      NonconstantMap.map_symm_map]
  right_inv x := by
    induction x using Quotient.inductionOn with | h p =>
    obtain ⟨u, z⟩ := p
    rw [map_mk φ.symm.toContinuousMap φ.symm.injective, map_mk φ.toContinuousMap φ.injective,
      NonconstantMap.map_map_symm]
  continuous_toFun := continuous_map _ _
  continuous_invFun := continuous_map _ _

/-- The homeomorphism induced by `φ : X ≃ₜ X'` is change of target along `φ`, so the lemmas about
`TauCeti.MarkedUnparametrizedMap.map` apply to it. -/
theorem coe_mapHomeomorph (φ : X ≃ₜ X') :
    ⇑(mapHomeomorph G Y φ) = map φ.toContinuousMap φ.injective :=
  (rfl)

@[simp]
theorem mapHomeomorph_mk (φ : X ≃ₜ X') (u : NonconstantMap Y X) (z : Y) :
    mapHomeomorph G Y φ (Quotient.mk _ (u, z) : MarkedUnparametrizedMap G Y X) =
      Quotient.mk _ (NonconstantMap.mapHomeomorph Y φ u, z) :=
  (rfl)

@[simp]
theorem eval_mapHomeomorph (φ : X ≃ₜ X') (x : MarkedUnparametrizedMap G Y X) :
    eval (mapHomeomorph G Y φ x) = φ (eval x) :=
  eval_map φ.toContinuousMap φ.injective x

@[simp]
theorem forget_mapHomeomorph (φ : X ≃ₜ X') (x : MarkedUnparametrizedMap G Y X) :
    forget (mapHomeomorph G Y φ x) = UnparametrizedMap.mapHomeomorph G Y φ (forget x) :=
  forget_map φ.toContinuousMap φ.injective x

@[simp]
theorem mapHomeomorph_symm (φ : X ≃ₜ X') :
    (mapHomeomorph G Y φ).symm = mapHomeomorph G Y φ.symm :=
  (rfl)

end Map

section HorizontalLeaf

variable [Nontrivial Y] {M : Type*} [TopologicalSpace M]

variable (G) in
/-- The **horizontal leaf** through `p = (w, t)`: the class `[y ↦ (y, t), w]` of the horizontal
slice `Y × {t}` of `Y × M`, marked at `w`. -/
def horizontalLeaf (p : Y × M) : MarkedUnparametrizedMap G Y (Y × M) :=
  Quotient.mk _ (NonconstantMap.prodMkLeft p.2, p.1)

/-- The horizontal leaf through `p` is the class of the horizontal slice through `p.2`, marked
at `p.1`. -/
theorem horizontalLeaf_def (p : Y × M) :
    horizontalLeaf G p = Quotient.mk _ (NonconstantMap.prodMkLeft p.2, p.1) :=
  (rfl)

/-- The horizontal leaf through `p` evaluates to `p` at its marked point. -/
@[simp]
theorem eval_horizontalLeaf (p : Y × M) : eval (horizontalLeaf G p) = p :=
  (rfl)

theorem leftInverse_eval_horizontalLeaf :
    LeftInverse (eval : MarkedUnparametrizedMap G Y (Y × M) → Y × M) (horizontalLeaf G) :=
  eval_horizontalLeaf

theorem horizontalLeaf_injective : Injective (horizontalLeaf G : Y × M → _) :=
  leftInverse_eval_horizontalLeaf.injective

@[fun_prop]
theorem continuous_horizontalLeaf : Continuous (horizontalLeaf G : Y × M → _) :=
  continuous_quotient_mk'.comp
    ((NonconstantMap.continuous_prodMkLeft.comp continuous_snd).prodMk continuous_fst)

/-- **The classes of horizontal leaves.** The class of a marked map `(u, z)` is a horizontal leaf
exactly when `u` is a reparametrized horizontal slice `y ↦ (g • y, t)`. -/
theorem mk_mem_range_horizontalLeaf_iff (u : NonconstantMap Y (Y × M)) (z : Y) :
    (Quotient.mk _ (u, z) : MarkedUnparametrizedMap G Y (Y × M)) ∈ Set.range (horizontalLeaf G) ↔
      ∃ (g : G) (t : M), ∀ y, u y = (g • y, t) := by
  constructor
  · rintro ⟨p, hp⟩
    -- Some `g` carries `(u, z)` to the horizontal slice `(y ↦ (y, p.2), p.1)`.
    obtain ⟨g, hg⟩ : (NonconstantMap.prodMkLeft p.2, p.1) ∈ MulAction.orbit G (u, z) :=
      Quotient.exact hp
    refine ⟨g, p.2, fun y ↦ ?_⟩
    have := DFunLike.congr_fun (congrArg Prod.fst hg) (g • y)
    rwa [Prod.smul_fst, NonconstantMap.smul_apply, inv_smul_smul,
      NonconstantMap.prodMkLeft_apply] at this
  · rintro ⟨g, t, hu⟩
    refine ⟨(g • z, t), Quotient.sound ⟨g, Prod.ext (NonconstantMap.ext fun y ↦ ?_) rfl⟩⟩
    rw [Prod.smul_fst, NonconstantMap.smul_apply, hu, smul_inv_smul,
      NonconstantMap.prodMkLeft_apply]

/-- **Two horizontal leaves are the same unparametrized map exactly when they lie on the same
slice.** Forgetting the marked points, the horizontal leaves through `p` and `q` agree exactly
when `p.2 = q.2`. -/
@[simp]
theorem forget_horizontalLeaf_eq_forget_horizontalLeaf_iff {p q : Y × M} :
    forget (horizontalLeaf G p) = forget (horizontalLeaf G q) ↔ p.2 = q.2 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [horizontalLeaf_def, horizontalLeaf_def, forget_mk,
    forget_mk, h]⟩
  -- Some `g` reparametrizes the slice through `q.2` into the slice through `p.2`.
  obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 (Quotient.exact h)
  obtain ⟨y⟩ := ‹Nontrivial Y›.to_nonempty
  simpa using (congrArg Prod.snd (DFunLike.congr_fun hg y)).symm

variable [LocallyCompactPair Y (Y × M)]

variable (G Y M) in
/-- **Evaluation identifies the horizontal leaves with `Y × M`.** The evaluation map restricts to a
homeomorphism from the horizontal leaves onto `Y × M`, inverse to `horizontalLeaf`: through every
point of `Y × M` passes exactly one marked horizontal leaf. -/
def rangeHorizontalLeafHomeomorph : Set.range (horizontalLeaf G : Y × M → _) ≃ₜ Y × M where
  toFun x := eval x.val
  invFun p := ⟨horizontalLeaf G p, p, rfl⟩
  left_inv := by
    rintro ⟨_, p, rfl⟩
    rfl
  right_inv := eval_horizontalLeaf
  continuous_toFun := continuous_eval.comp continuous_subtypeVal
  continuous_invFun := continuous_horizontalLeaf.subtype_mk _

@[simp]
theorem rangeHorizontalLeafHomeomorph_apply (x : Set.range (horizontalLeaf G : Y × M → _)) :
    rangeHorizontalLeafHomeomorph G Y M x = eval x.val :=
  (rfl)

@[simp]
theorem coe_rangeHorizontalLeafHomeomorph_symm_apply (p : Y × M) :
    ((rangeHorizontalLeafHomeomorph G Y M).symm p : MarkedUnparametrizedMap G Y (Y × M)) =
      horizontalLeaf G p :=
  (rfl)

end HorizontalLeaf

section VerticalLeaf

variable [Nontrivial Y] {M : Type*} [TopologicalSpace M]

variable (G) in
/-- The **vertical leaf** through `p = (t, w)`: the class `[y ↦ (t, y), w]` of the vertical
slice `{t} × Y` of `M × Y`, marked at `w`. -/
def verticalLeaf (p : M × Y) : MarkedUnparametrizedMap G Y (M × Y) :=
  Quotient.mk _ (NonconstantMap.prodMkRight p.1, p.2)

/-- The vertical leaf through `p` is the class of the vertical slice through `p.1`, marked at
`p.2`. -/
theorem verticalLeaf_def (p : M × Y) :
    verticalLeaf G p = Quotient.mk _ (NonconstantMap.prodMkRight p.1, p.2) :=
  (rfl)

/-- The vertical leaf through `p` evaluates to `p` at its marked point. -/
@[simp]
theorem eval_verticalLeaf (p : M × Y) : eval (verticalLeaf G p) = p :=
  (rfl)

theorem leftInverse_eval_verticalLeaf :
    LeftInverse (eval : MarkedUnparametrizedMap G Y (M × Y) → M × Y) (verticalLeaf G) :=
  eval_verticalLeaf

theorem verticalLeaf_injective : Injective (verticalLeaf G : M × Y → _) :=
  leftInverse_eval_verticalLeaf.injective

@[fun_prop]
theorem continuous_verticalLeaf : Continuous (verticalLeaf G : M × Y → _) :=
  continuous_quotient_mk'.comp
    ((NonconstantMap.continuous_prodMkRight.comp continuous_fst).prodMk continuous_snd)

/-- **The classes of vertical leaves.** The class of a marked map `(u, z)` is a vertical leaf
exactly when `u` is a reparametrized vertical slice `y ↦ (t, g • y)`. -/
theorem mk_mem_range_verticalLeaf_iff (u : NonconstantMap Y (M × Y)) (z : Y) :
    (Quotient.mk _ (u, z) : MarkedUnparametrizedMap G Y (M × Y)) ∈ Set.range (verticalLeaf G) ↔
      ∃ (t : M) (g : G), ∀ y, u y = (t, g • y) := by
  constructor
  · rintro ⟨p, hp⟩
    -- Some `g` carries `(u, z)` to the vertical slice `(y ↦ (p.1, y), p.2)`.
    obtain ⟨g, hg⟩ : (NonconstantMap.prodMkRight p.1, p.2) ∈ MulAction.orbit G (u, z) :=
      Quotient.exact hp
    refine ⟨p.1, g, fun y ↦ ?_⟩
    have := DFunLike.congr_fun (congrArg Prod.fst hg) (g • y)
    rwa [Prod.smul_fst, NonconstantMap.smul_apply, inv_smul_smul,
      NonconstantMap.prodMkRight_apply] at this
  · rintro ⟨t, g, hu⟩
    refine ⟨(t, g • z), Quotient.sound ⟨g, Prod.ext (NonconstantMap.ext fun y ↦ ?_) rfl⟩⟩
    rw [Prod.smul_fst, NonconstantMap.smul_apply, hu, smul_inv_smul,
      NonconstantMap.prodMkRight_apply]

/-- **Two vertical leaves are the same unparametrized map exactly when they lie on the same
slice.** Forgetting the marked points, the vertical leaves through `p` and `q` agree exactly when
`p.1 = q.1`. -/
@[simp]
theorem forget_verticalLeaf_eq_forget_verticalLeaf_iff {p q : M × Y} :
    forget (verticalLeaf G p) = forget (verticalLeaf G q) ↔ p.1 = q.1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [verticalLeaf_def, verticalLeaf_def, forget_mk,
    forget_mk, h]⟩
  -- Some `g` reparametrizes the slice through `q.1` into the slice through `p.1`.
  obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 (Quotient.exact h)
  obtain ⟨y⟩ := ‹Nontrivial Y›.to_nonempty
  simpa using (congrArg Prod.fst (DFunLike.congr_fun hg y)).symm

variable [LocallyCompactPair Y (M × Y)]

variable (G Y M) in
/-- **Evaluation identifies the vertical leaves with `M × Y`.** The evaluation map restricts to a
homeomorphism from the vertical leaves onto `M × Y`, inverse to `verticalLeaf`: through every
point of `M × Y` passes exactly one marked vertical leaf. -/
def rangeVerticalLeafHomeomorph : Set.range (verticalLeaf G : M × Y → _) ≃ₜ M × Y where
  toFun x := eval x.val
  invFun p := ⟨verticalLeaf G p, p, rfl⟩
  left_inv := by
    rintro ⟨_, p, rfl⟩
    rfl
  right_inv := eval_verticalLeaf
  continuous_toFun := continuous_eval.comp continuous_subtypeVal
  continuous_invFun := continuous_verticalLeaf.subtype_mk _

@[simp]
theorem rangeVerticalLeafHomeomorph_apply (x : Set.range (verticalLeaf G : M × Y → _)) :
    rangeVerticalLeafHomeomorph G Y M x = eval x.val :=
  (rfl)

@[simp]
theorem coe_rangeVerticalLeafHomeomorph_symm_apply (p : M × Y) :
    ((rangeVerticalLeafHomeomorph G Y M).symm p : MarkedUnparametrizedMap G Y (M × Y)) =
      verticalLeaf G p :=
  (rfl)

end VerticalLeaf

/-- **The factor swap exchanges horizontal and vertical leaves.** Composing the marked horizontal
leaf through `p` of `Y × M` with the swap `Y × M ≃ₜ M × Y` gives the marked vertical leaf through
`p.swap`. -/
@[simp]
theorem mapHomeomorph_prodComm_horizontalLeaf [Nontrivial Y] {M : Type*} [TopologicalSpace M]
    (p : Y × M) :
    mapHomeomorph G Y (Homeomorph.prodComm Y M) (horizontalLeaf G p) = verticalLeaf G p.swap := by
  have h : NonconstantMap.mapHomeomorph Y (Homeomorph.prodComm Y M)
      (NonconstantMap.prodMkLeft p.2) = NonconstantMap.prodMkRight p.2 := by
    ext <;> simp
  simp [horizontalLeaf_def, verticalLeaf_def, h]

/-- **The factor swap exchanges vertical and horizontal leaves.** Composing the marked vertical
leaf through `p` of `M × Y` with the swap `M × Y ≃ₜ Y × M` gives the marked horizontal leaf
through `p.swap`. -/
@[simp]
theorem mapHomeomorph_prodComm_verticalLeaf [Nontrivial Y] {M : Type*} [TopologicalSpace M]
    (p : M × Y) :
    mapHomeomorph G Y (Homeomorph.prodComm M Y) (verticalLeaf G p) = horizontalLeaf G p.swap := by
  have h : NonconstantMap.mapHomeomorph Y (Homeomorph.prodComm M Y)
      (NonconstantMap.prodMkRight p.1) = NonconstantMap.prodMkLeft p.1 := by
    ext <;> simp
  simp [horizontalLeaf_def, verticalLeaf_def, h]

end MarkedUnparametrizedMap

end TauCeti
