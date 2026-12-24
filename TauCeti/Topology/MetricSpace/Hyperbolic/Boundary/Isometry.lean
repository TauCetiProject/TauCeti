/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import TauCeti.Topology.MetricSpace.Hyperbolic.Boundary.Topology

/-!
# Isometries and the Gromov boundary

An isometric embedding `f : X → Y` carries sequences converging at infinity to such sequences, and
so induces maps of the Gromov boundaries and of the Gromov bordifications. If `Y` is Gromov
hyperbolic, these maps are continuous and the map of boundaries is injective. An isometric
equivalence preserves the extended Gromov product and induces homeomorphisms, without any
hyperbolicity. Hence a group that acts on `X` by isometries acts by homeomorphisms on the boundary
and on the bordification of `X`.

## Main definitions

* `Metric.GromovBoundary.map`, `Metric.GromovBordification.map`: the maps induced by an isometric
  embedding.
* `IsometryEquiv.gromovBoundaryHomeomorph`, `IsometryEquiv.gromovBordificationHomeomorph`: the
  homeomorphisms induced by an isometric equivalence.
* The actions on `Metric.GromovBoundary X` and `Metric.GromovBordification X` induced by an
  isometric action on `X`, as instances.

## Main results

* `Metric.GromovBordification.continuous_map`: the map of bordifications induced by an isometric
  embedding into a Gromov hyperbolic space is continuous.
* `Metric.extGromovProduct_smul_smul_smul`: isometric group actions preserve the extended
  Gromov product.

## References

* C. Drutu and M. Kapovich, *Geometric Group Theory*, §11.12 and §11.15.
-/

public section

open Filter Topology
open scoped ENNReal

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
  {x y : ℕ → X} {f : X → Y} {g : Y → Z}

/-! ### Sequences -/

/-- An isometric embedding preserves and reflects convergence at infinity. -/
theorem Isometry.convergesAtInfinity_comp_iff (hf : Isometry f) :
    Metric.ConvergesAtInfinity (f ∘ x) ↔ Metric.ConvergesAtInfinity x := by
  simp only [Metric.convergesAtInfinity_iff (x 0), Metric.convergesAtInfinity_iff (f (x 0)),
    Function.comp_apply, hf.gromovProduct_eq]

/-- An isometric embedding preserves and reflects equivalence at infinity. -/
theorem Isometry.equivalentAtInfinity_comp_iff (hf : Isometry f) :
    Metric.EquivalentAtInfinity (f ∘ x) (f ∘ y) ↔ Metric.EquivalentAtInfinity x y := by
  simp only [Metric.equivalentAtInfinity_iff (x 0), Metric.equivalentAtInfinity_iff (f (x 0)),
    Function.comp_apply, hf.gromovProduct_eq]

namespace Metric

/-! ### The induced map of boundaries -/

namespace GromovBoundary

/-- The map of Gromov boundaries induced by an isometric embedding. -/
def map (f : X → Y) (hf : Isometry f) : GromovBoundary X → GromovBoundary Y :=
  lift (fun x hx ↦ mk (f ∘ x) (hf.convergesAtInfinity_comp_iff.2 hx))
    fun _ _ _ _ hxy ↦ mk_eq_mk (hf.equivalentAtInfinity_comp_iff.2 hxy)

@[simp]
theorem map_mk (hf : Isometry f) (hx : ConvergesAtInfinity x) :
    map f hf (mk x hx) = mk (f ∘ x) (hf.convergesAtInfinity_comp_iff.2 hx) :=
  lift_mk ..

@[simp]
theorem map_id (ξ : GromovBoundary X) : map id isometry_id ξ = ξ := by
  cases ξ with | mk x hx => simp

@[simp]
theorem map_map (hg : Isometry g) (hf : Isometry f) (ξ : GromovBoundary X) :
    map g hg (map f hf ξ) = map (g ∘ f) (hg.comp hf) ξ := by
  cases ξ with | mk x hx => simp [Function.comp_assoc]

/-- An isometric embedding into a Gromov hyperbolic space is injective on the boundary. -/
theorem map_injective (h : IsGromovHyperbolic Y) (hf : Isometry f) :
    Function.Injective (map f hf) := fun ξ η hξη ↦ by
  cases ξ with | mk x hx
  cases η with | mk y hy
  rw [map_mk, map_mk, mk_eq_mk_iff h, hf.equivalentAtInfinity_comp_iff] at hξη
  exact mk_eq_mk hξη

end GromovBoundary

/-! ### The induced map of bordifications -/

namespace GromovBordification

/-- The map of Gromov bordifications induced by an isometric embedding. -/
def map (f : X → Y) (hf : Isometry f) : GromovBordification X → GromovBordification Y
  | ofSpace x => ofSpace (f x)
  | ofBoundary ξ => ofBoundary (ξ.map f hf)

@[simp]
theorem map_ofSpace (hf : Isometry f) (x : X) : map f hf (ofSpace x) = ofSpace (f x) := (rfl)

@[simp]
theorem map_ofBoundary (hf : Isometry f) (ξ : GromovBoundary X) :
    map f hf (ofBoundary ξ) = ofBoundary (ξ.map f hf) :=
  (rfl)

@[simp]
theorem map_id (a : GromovBordification X) : map id isometry_id a = a := by
  cases a <;> simp

@[simp]
theorem map_map (hg : Isometry g) (hf : Isometry f) (a : GromovBordification X) :
    map g hg (map f hf a) = map (g ∘ f) (hg.comp hf) a := by
  cases a <;> simp

/-- If a sequence represents a point, its image represents the image of the point. -/
theorem IsRepresentedBy.map {a : GromovBordification X} (hx : a.IsRepresentedBy x)
    (hf : Isometry f) : (a.map f hf).IsRepresentedBy (f ∘ x) := by
  cases a with
  | ofSpace y =>
    exact isRepresentedBy_ofSpace.2 ((hf.continuous.tendsto y).comp (isRepresentedBy_ofSpace.1 hx))
  | ofBoundary ξ =>
    obtain ⟨hx, rfl⟩ := isRepresentedBy_ofBoundary.1 hx
    rw [map_ofBoundary, GromovBoundary.map_mk]
    exact isRepresentedBy_mk _

end GromovBordification

open GromovBordification

/-- An isometric embedding does not increase extended Gromov products. -/
theorem _root_.Isometry.extGromovProduct_map_le (hf : Isometry f) (p : X)
    (a b : GromovBordification X) :
    extGromovProduct (f p) (a.map f hf) (b.map f hf) ≤ extGromovProduct p a b :=
  le_extGromovProduct_iff.2 fun x y hx hy ↦ by
    simpa only [Function.comp_apply, hf.gromovProduct_eq] using
      extGromovProduct_le_liminf (p := f p) (hx.map hf) (hy.map hf)

/-- An isometric embedding into a `δ`-hyperbolic space decreases extended Gromov products by at most
`2δ`. -/
theorem IsHyperbolicWith.extGromovProduct_le_map_add {δ : ℝ} (h : IsHyperbolicWith Y δ)
    (hf : Isometry f) (p : X) (a b : GromovBordification X) :
    extGromovProduct p a b ≤
      extGromovProduct (f p) (a.map f hf) (b.map f hf) + ENNReal.ofReal (2 * δ) := by
  obtain ⟨x, hx⟩ := a.exists_isRepresentedBy
  obtain ⟨y, hy⟩ := b.exists_isRepresentedBy
  refine (extGromovProduct_le_liminf hx hy).trans ?_
  simpa only [Function.comp_apply, hf.gromovProduct_eq] using
    h.liminf_le_extGromovProduct_add (hx.map hf) (hy.map hf) (f p)

/-- An isometric equivalence preserves extended Gromov products. -/
@[simp]
theorem _root_.IsometryEquiv.extGromovProduct_map (e : X ≃ᵢ Y) (p : X)
    (a b : GromovBordification X) :
    extGromovProduct (e p) (a.map e e.isometry) (b.map e e.isometry) = extGromovProduct p a b := by
  refine (e.isometry.extGromovProduct_map_le p a b).antisymm ?_
  simpa [e.symm_comp_self] using e.symm.isometry.extGromovProduct_map_le (e p)
    (a.map e e.isometry) (b.map e e.isometry)

/-- An isometric equivalence preserves the extended Gromov products of two boundary points. -/
@[simp]
theorem _root_.IsometryEquiv.extGromovProduct_ofBoundary_map_ofBoundary_map (e : X ≃ᵢ Y) (p : X)
    (ξ η : GromovBoundary X) :
    extGromovProduct (e p) (ofBoundary (ξ.map e e.isometry)) (ofBoundary (η.map e e.isometry)) =
      extGromovProduct p (ofBoundary ξ) (ofBoundary η) := by
  simpa only [map_ofBoundary] using e.extGromovProduct_map p (ofBoundary ξ) (ofBoundary η)

/-- An isometric equivalence preserves the extended Gromov products of a boundary point with a point
of the space. -/
@[simp]
theorem _root_.IsometryEquiv.extGromovProduct_ofBoundary_map_ofSpace_apply (e : X ≃ᵢ Y) (p : X)
    (ξ : GromovBoundary X) (y : X) :
    extGromovProduct (e p) (ofBoundary (ξ.map e e.isometry)) (ofSpace (e y)) =
      extGromovProduct p (ofBoundary ξ) (ofSpace y) := by
  simpa only [map_ofBoundary, map_ofSpace] using
    e.extGromovProduct_map p (ofBoundary ξ) (ofSpace y)

/-- An isometric equivalence preserves the extended Gromov products of a point of the space with a
boundary point. -/
@[simp]
theorem _root_.IsometryEquiv.extGromovProduct_ofSpace_apply_ofBoundary_map (e : X ≃ᵢ Y) (p y : X)
    (ξ : GromovBoundary X) :
    extGromovProduct (e p) (ofSpace (e y)) (ofBoundary (ξ.map e e.isometry)) =
      extGromovProduct p (ofSpace y) (ofBoundary ξ) := by
  simpa only [map_ofBoundary, map_ofSpace] using
    e.extGromovProduct_map p (ofSpace y) (ofBoundary ξ)

/-! ### Continuity -/

/-- The map of bordifications induced by an isometric embedding into a Gromov hyperbolic space is
continuous. -/
theorem GromovBordification.continuous_map (h : IsGromovHyperbolic Y) (hf : Isometry f) :
    Continuous (map f hf) := by
  refine continuous_iff_continuousAt.2 fun a ↦ ?_
  cases a with
  | ofSpace x =>
    rw [ContinuousAt, nhds_ofSpace, tendsto_map'_iff]
    simpa only [Function.comp_def, map_ofSpace] using
      (continuous_ofSpace.comp hf.continuous).tendsto x
  | ofBoundary ξ =>
    obtain ⟨x, -⟩ := (ofBoundary ξ).exists_isRepresentedBy
    obtain ⟨δ, hδ⟩ := isGromovHyperbolic_iff.1 h
    rw [ContinuousAt, map_ofBoundary, tendsto_nhds_ofBoundary_iff h (f (x 0))]
    refine ENNReal.tendsto_nhds_top fun R ↦ ?_
    filter_upwards [(hasBasis_nhds_ofBoundary (h.of_isometry hf) (x 0) ξ).mem_of_mem
      (ENNReal.add_lt_top.2 ⟨ENNReal.natCast_lt_top R, ENNReal.ofReal_lt_top (r := 2 * δ)⟩)]
      with a ha
    exact lt_of_add_lt_add_right (ha.trans_le (hδ.extGromovProduct_le_map_add hf (x 0) _ a))

/-- The map of boundaries induced by an isometric embedding into a Gromov hyperbolic space is
continuous. -/
theorem GromovBoundary.continuous_map (h : IsGromovHyperbolic Y) (hf : Isometry f) :
    Continuous (map f hf) :=
  isClosedEmbedding_ofBoundary.continuous_iff.2
    ((GromovBordification.continuous_map h hf).comp continuous_ofBoundary)

/-- The map of bordifications induced by an isometric equivalence is continuous. The spaces need not
be hyperbolic. -/
private theorem continuous_map_isometryEquiv (e : X ≃ᵢ Y) :
    Continuous (GromovBordification.map e e.isometry) := by
  refine ⟨fun U hU ↦ ?_⟩
  rcases isEmpty_or_nonempty X with hX | ⟨⟨p⟩⟩
  · convert isOpen_empty
    refine Set.eq_empty_of_forall_notMem fun a ↦ ?_
    obtain ⟨x, -⟩ := a.exists_isRepresentedBy
    exact hX.elim (x 0)
  · obtain ⟨hU, hU'⟩ := (GromovBordification.isOpen_iff (e p)).1 hU
    refine (GromovBordification.isOpen_iff p).2 ⟨?_, fun ξ hξ ↦ ?_⟩
    · simpa only [Set.preimage_preimage, map_ofSpace] using hU.preimage e.continuous
    rw [Set.mem_preimage, map_ofBoundary] at hξ
    obtain ⟨V, hV, hVU⟩ := hU' _ hξ
    refine ⟨V, hV, fun a ha ↦ hVU ?_⟩
    rwa [Set.mem_preimage, ← map_ofBoundary, e.extGromovProduct_map]

private theorem continuous_boundaryMap_isometryEquiv (e : X ≃ᵢ Y) :
    Continuous (GromovBoundary.map e e.isometry) :=
  GromovBoundary.isClosedEmbedding_ofBoundary.continuous_iff.2
    ((continuous_map_isometryEquiv e).comp GromovBoundary.continuous_ofBoundary)

end Metric

open Metric GromovBordification

/-- The homeomorphism of Gromov bordifications induced by an isometric equivalence. -/
noncomputable def IsometryEquiv.gromovBordificationHomeomorph (e : X ≃ᵢ Y) :
    GromovBordification X ≃ₜ GromovBordification Y where
  toFun := .map e e.isometry
  invFun := .map e.symm e.symm.isometry
  left_inv a := by simp [e.symm_comp_self]
  right_inv a := by simp [e.self_comp_symm]
  continuous_toFun := continuous_map_isometryEquiv e
  continuous_invFun := continuous_map_isometryEquiv e.symm

@[simp]
theorem IsometryEquiv.gromovBordificationHomeomorph_apply (e : X ≃ᵢ Y)
    (a : GromovBordification X) : e.gromovBordificationHomeomorph a = a.map e e.isometry :=
  (rfl)

@[simp]
theorem IsometryEquiv.gromovBordificationHomeomorph_symm (e : X ≃ᵢ Y) :
    e.gromovBordificationHomeomorph.symm = e.symm.gromovBordificationHomeomorph :=
  (rfl)

/-- The homeomorphism of Gromov boundaries induced by an isometric equivalence. -/
noncomputable def IsometryEquiv.gromovBoundaryHomeomorph (e : X ≃ᵢ Y) :
    GromovBoundary X ≃ₜ GromovBoundary Y where
  toFun := .map e e.isometry
  invFun := .map e.symm e.symm.isometry
  left_inv ξ := by simp [e.symm_comp_self]
  right_inv ξ := by simp [e.self_comp_symm]
  continuous_toFun := continuous_boundaryMap_isometryEquiv e
  continuous_invFun := continuous_boundaryMap_isometryEquiv e.symm

@[simp]
theorem IsometryEquiv.gromovBoundaryHomeomorph_apply (e : X ≃ᵢ Y) (ξ : GromovBoundary X) :
    e.gromovBoundaryHomeomorph ξ = ξ.map e e.isometry :=
  (rfl)

@[simp]
theorem IsometryEquiv.gromovBoundaryHomeomorph_symm (e : X ≃ᵢ Y) :
    e.gromovBoundaryHomeomorph.symm = e.symm.gromovBoundaryHomeomorph :=
  (rfl)

/-! ### Isometric actions -/

namespace Metric

section SMul

variable {M : Type*} [SMul M X] [IsIsometricSMul M X]

/-- An isometric scalar multiplication on a space induces one on its Gromov boundary. -/
@[to_additive
/-- An isometric vector addition on a space induces one on its Gromov boundary. -/]
instance : SMul M (GromovBoundary X) where
  smul m := .map (m • ·) (isometry_smul X m)

@[to_additive]
theorem GromovBoundary.smul_def (m : M) (ξ : GromovBoundary X) :
    m • ξ = ξ.map (m • ·) (isometry_smul X m) :=
  (rfl)

@[to_additive (attr := simp)]
theorem GromovBoundary.smul_mk (m : M) (hx : ConvergesAtInfinity x) :
    m • GromovBoundary.mk x hx =
      .mk ((m • ·) ∘ x) ((isometry_smul X m).convergesAtInfinity_comp_iff.2 hx) := by
  rw [smul_def, map_mk]

/-- An isometric scalar multiplication on a space induces one on its Gromov bordification. -/
@[to_additive
/-- An isometric vector addition on a space induces one on its Gromov bordification. -/]
instance : SMul M (GromovBordification X) where
  smul m := .map (m • ·) (isometry_smul X m)

@[to_additive]
theorem GromovBordification.smul_def (m : M) (a : GromovBordification X) :
    m • a = a.map (m • ·) (isometry_smul X m) :=
  (rfl)

@[to_additive (attr := simp)]
theorem GromovBordification.smul_ofSpace (m : M) (x : X) : m • ofSpace x = ofSpace (m • x) := by
  rw [smul_def, map_ofSpace]

@[to_additive (attr := simp)]
theorem GromovBordification.smul_ofBoundary (m : M) (ξ : GromovBoundary X) :
    m • ofBoundary ξ = ofBoundary (m • ξ) := by
  rw [smul_def, map_ofBoundary, GromovBoundary.smul_def]

end SMul

section Monoid

variable {M : Type*} [Monoid M] [MulAction M X] [IsIsometricSMul M X]

/-- An isometric monoid action on a space induces an action on its Gromov boundary. -/
@[to_additive
/-- An isometric additive monoid action on a space induces an action on its Gromov boundary. -/]
instance : MulAction M (GromovBoundary X) where
  one_smul ξ := by
    cases ξ with | mk x hx => simp [Function.comp_def]
  mul_smul m n ξ := by
    cases ξ with | mk x hx => simp [Function.comp_def, mul_smul]

/-- An isometric monoid action on a space induces an action on its Gromov bordification. -/
@[to_additive
/-- An isometric additive monoid action on a space induces an action on its Gromov
bordification. -/]
instance : MulAction M (GromovBordification X) where
  one_smul a := by cases a <;> simp
  mul_smul m n a := by cases a <;> simp [mul_smul]

end Monoid

section Group

variable {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X]

/-- An element `g` of a group acts on the Gromov boundary as the map induced by the isometric
equivalence `IsometryEquiv.constSMul g`. -/
@[to_additive
/-- An element `g` of an additive group acts on the Gromov boundary as the map induced by the
isometric equivalence `IsometryEquiv.constVAdd g`. -/]
theorem GromovBoundary.smul_eq_map_constSMul (g : G) (ξ : GromovBoundary X) :
    g • ξ = ξ.map (IsometryEquiv.constSMul g) (IsometryEquiv.constSMul g).isometry := by
  cases ξ with | mk x hx => simp [Function.comp_def]

/-- An element `g` of a group acts on the Gromov bordification as the map induced by the isometric
equivalence `IsometryEquiv.constSMul g`. -/
@[to_additive
/-- An element `g` of an additive group acts on the Gromov bordification as the map induced by the
isometric equivalence `IsometryEquiv.constVAdd g`. -/]
theorem GromovBordification.smul_eq_map_constSMul (g : G) (a : GromovBordification X) :
    g • a = a.map (IsometryEquiv.constSMul g) (IsometryEquiv.constSMul g).isometry := by
  cases a <;> simp [GromovBoundary.smul_eq_map_constSMul]

/-- An isometric group action preserves extended Gromov products. -/
@[to_additive (attr := simp)
/-- An isometric additive group action preserves extended Gromov products. -/]
theorem extGromovProduct_smul_smul_smul (g : G) (p : X) (a b : GromovBordification X) :
    extGromovProduct (g • p) (g • a) (g • b) = extGromovProduct p a b := by
  simpa only [GromovBordification.smul_eq_map_constSMul, IsometryEquiv.constSMul_apply] using
    (IsometryEquiv.constSMul g).extGromovProduct_map p a b

/-- An isometric group action preserves the extended Gromov products of two boundary points. -/
@[to_additive (attr := simp)
/-- An isometric additive group action preserves the extended Gromov products of two boundary
points. -/]
theorem extGromovProduct_smul_ofBoundary_smul_ofBoundary_smul (g : G) (p : X)
    (ξ η : GromovBoundary X) :
    extGromovProduct (g • p) (ofBoundary (g • ξ)) (ofBoundary (g • η)) =
      extGromovProduct p (ofBoundary ξ) (ofBoundary η) := by
  simpa only [smul_ofBoundary] using
    extGromovProduct_smul_smul_smul g p (ofBoundary ξ) (ofBoundary η)

/-- An isometric group action preserves the extended Gromov products of a boundary point with a
point of the space. -/
@[to_additive (attr := simp)
/-- An isometric additive group action preserves the extended Gromov products of a boundary point
with a point of the space. -/]
theorem extGromovProduct_smul_ofBoundary_smul_ofSpace_smul (g : G) (p : X) (ξ : GromovBoundary X)
    (y : X) :
    extGromovProduct (g • p) (ofBoundary (g • ξ)) (ofSpace (g • y)) =
      extGromovProduct p (ofBoundary ξ) (ofSpace y) := by
  simpa only [smul_ofBoundary, smul_ofSpace] using
    extGromovProduct_smul_smul_smul g p (ofBoundary ξ) (ofSpace y)

/-- An isometric group action preserves the extended Gromov products of a point of the space with a
boundary point. -/
@[to_additive (attr := simp)
/-- An isometric additive group action preserves the extended Gromov products of a point of the
space with a boundary point. -/]
theorem extGromovProduct_smul_ofSpace_smul_ofBoundary_smul (g : G) (p y : X)
    (ξ : GromovBoundary X) :
    extGromovProduct (g • p) (ofSpace (g • y)) (ofBoundary (g • ξ)) =
      extGromovProduct p (ofSpace y) (ofBoundary ξ) := by
  simpa only [smul_ofBoundary, smul_ofSpace] using
    extGromovProduct_smul_smul_smul g p (ofSpace y) (ofBoundary ξ)

/-- A group that acts on a space by isometries acts on its Gromov bordification by
homeomorphisms. -/
@[to_additive
/-- An additive group that acts on a space by isometries acts on its Gromov bordification by
homeomorphisms. -/]
instance : ContinuousConstSMul G (GromovBordification X) where
  continuous_const_smul g := by
    simpa only [GromovBordification.smul_eq_map_constSMul,
      ← IsometryEquiv.gromovBordificationHomeomorph_apply] using
      (IsometryEquiv.constSMul g).gromovBordificationHomeomorph.continuous

/-- A group that acts on a space by isometries acts on its Gromov boundary by homeomorphisms. -/
@[to_additive
/-- An additive group that acts on a space by isometries acts on its Gromov boundary by
homeomorphisms. -/]
instance : ContinuousConstSMul G (GromovBoundary X) where
  continuous_const_smul g := by
    simpa only [GromovBoundary.smul_eq_map_constSMul,
      ← IsometryEquiv.gromovBoundaryHomeomorph_apply] using
      (IsometryEquiv.constSMul g).gromovBoundaryHomeomorph.continuous

end Group

end Metric
