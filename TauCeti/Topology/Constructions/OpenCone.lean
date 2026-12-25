/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homeomorph.Quotient
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Open topological cone

`TauCeti.OpenCone X` is the topological pushout that identifies the height-zero slice of
`X × NNReal` with an explicit apex. The radial coordinate has no upper endpoint. This
construction gives an apex even when `X` is empty. Maps out of the cone are determined by
their values on the apex and the rays.

The pushout has the quotient topology. For compact `X`, every neighbourhood of the apex
contains all rays up to some common positive height, as in the uniform cone topology.
For noncompact `X`, a common height need not exist.

See Ayala, Francis and Tanaka, *Local structures on stratified spaces*, Definition 2.1.14.
-/

public section

open CategoryTheory CategoryTheory.Limits.Types TopologicalSpace Topology

namespace TauCeti

private def openConeZeroSection (X : Type u) : X ⟶ (X × NNReal) :=
  TypeCat.ofHom fun q ↦ (q, 0)

@[simp] private theorem openConeZeroSection_apply (X : Type u) (q : X) :
    openConeZeroSection X q = (q, 0) := rfl

private def openConeApexMap (X : Type u) : X ⟶ PUnit.{u + 1} :=
  TypeCat.ofHom fun _ ↦ PUnit.unit

private instance (X : Type u) : Mono (openConeZeroSection X) :=
  (mono_iff_injective _).mpr fun _ _ h ↦ by simpa using congrArg Prod.fst h

/-- The **open topological cone** over `X`, obtained from `(X × NNReal) ⊕ PUnit` by
collapsing all height-zero points `(q, 0)` to the explicit apex. (When `X` is empty, the
cone consists of the apex alone.) -/
def OpenCone (X : Type u) : Type u := Pushout (openConeZeroSection X) (openConeApexMap X)

namespace OpenCone

variable {X : Type u}

/-- The apex of the open topological cone `OpenCone X`. -/
def apex (X : Type u) : OpenCone X :=
  Pushout.inr (openConeZeroSection X) (openConeApexMap X) PUnit.unit

/-- The point of `OpenCone X` at base `q : X` and height `r : NNReal`. -/
def mk (q : X) (r : NNReal) : OpenCone X := Pushout.inl (openConeZeroSection X) (openConeApexMap X)
  (q, r)

/-- Every height-zero point in `OpenCone X` equals the apex. -/
@[simp] theorem mk_zero (q : X) : mk q 0 = apex X :=
  types_congr_hom (Pushout.condition (openConeZeroSection X) (openConeApexMap X)) q

-- Both equations below use the quotient implementation of Pushout. The two inclusions
-- wrap the corresponding sum injections followed by Quot.mk.
private theorem quot_mk_inl (qr : X × NNReal) :
    Quot.mk (Pushout.Rel (openConeZeroSection X) (openConeApexMap X)) (.inl qr) =
      mk qr.1 qr.2 := rfl

private theorem quot_mk_inr (u : PUnit.{u + 1}) :
    Quot.mk (Pushout.Rel (openConeZeroSection X) (openConeApexMap X)) (.inr u) = apex X := rfl

/-- Eliminate a cone point by checking the apex and each ray. -/
@[elab_as_elim, induction_eliminator, cases_eliminator]
protected theorem induction {P : OpenCone X → Prop} (ha : P (apex X))
    (hm : ∀ q r, P (mk q r)) (x : OpenCone X) : P x := by
  induction x using Quot.ind with
  | mk y =>
    cases y with
    | inr u => rw [quot_mk_inr]; exact ha
    | inl qr => rw [quot_mk_inl]; exact hm _ _

instance : Inhabited (OpenCone X) := ⟨apex X⟩

@[simp] theorem default_eq_apex : (default : OpenCone X) = apex X := (rfl)

instance [IsEmpty X] : Subsingleton (OpenCone X) where
  allEq x y := by
    have h (z : OpenCone X) : z = apex X :=
      OpenCone.induction rfl (fun q ↦ isEmptyElim q) z
    exact (h x).trans (h y).symm

/-- Every point of `OpenCone X` is either `apex` or `mk q r` with `0 < r`. -/
theorem eq_apex_or_exists_pos (x : OpenCone X) :
    x = apex X ∨ ∃ (q : X) (r : NNReal), 0 < r ∧ x = mk q r := by
  refine OpenCone.induction (P := fun y ↦ y = apex X ∨ ∃ q r, 0 < r ∧ y = mk q r)
    (Or.inl rfl) (fun q r ↦ ?_) x
  rcases eq_zero_or_pos r with rfl | hpos
  · exact Or.inl (mk_zero q)
  · exact Or.inr ⟨q, r, hpos, rfl⟩

/-- Universal property of `OpenCone X` on sets. -/
def lift {Z : Sort*} (z₀ : Z) (g : X → NNReal → Z) (hg : ∀ q, g q 0 = z₀) :
    OpenCone X → Z :=
  Quot.lift (Sum.elim (fun qr ↦ g qr.1 qr.2) (fun _ ↦ z₀)) fun _ _ h ↦ by
    cases h with
    | inl_inr q => exact hg q

/-- Evaluating `OpenCone.lift` at the apex. -/
@[simp] theorem lift_apex {Z : Sort*} (z₀ : Z) (g : X → NNReal → Z)
    (hg : ∀ q, g q 0 = z₀) : lift z₀ g hg (apex X) = z₀ := by
  rw [← quot_mk_inr (X := X) PUnit.unit]
  rfl

/-- Evaluating `OpenCone.lift` on a cone ray `mk q r`. -/
@[simp] theorem lift_mk {Z : Sort*} (z₀ : Z) (g : X → NNReal → Z)
    (hg : ∀ q, g q 0 = z₀) (q : X) (r : NNReal) :
    lift z₀ g hg (mk q r) = g q r := by
  rw [← quot_mk_inl (q, r)]
  rfl

/-- A point on a cone ray equals the apex exactly at height zero. -/
@[simp] theorem mk_eq_apex_iff (q : X) (r : NNReal) : mk q r = apex X ↔ r = 0 := by
  refine (Pushout.inl_eq_inr_iff (openConeZeroSection X) (openConeApexMap X)
    (q, r) PUnit.unit).trans ?_
  exact ⟨fun ⟨_, h, _⟩ ↦ by simpa using (congrArg Prod.snd h).symm,
    fun h ↦ ⟨q, by simp [h], rfl⟩⟩

@[simp] theorem apex_eq_mk_iff (q : X) (r : NNReal) : apex X = mk q r ↔ r = 0 :=
  eq_comm.trans (mk_eq_apex_iff q r)

private theorem rel_inl_iff (q q' : X) (r r' : NNReal) :
    Pushout.Rel' (openConeZeroSection X) (openConeApexMap X)
      (.inl (q, r)) (.inl (q', r')) ↔ (r = 0 ∧ r' = 0) ∨ (q = q' ∧ r = r') := by
  rw [Pushout.inl_rel'_inl_iff]
  simp [openConeApexMap, or_comm]

/-- Two points on cone rays agree when both heights vanish, or both bases and heights agree. -/
@[simp] theorem mk_eq_mk_iff (q q' : X) (r r' : NNReal) :
    mk q r = mk q' r' ↔ (r = 0 ∧ r' = 0) ∨ (q = q' ∧ r = r') := by
  rw [← quot_mk_inl (q, r), ← quot_mk_inl (q', r')]
  refine (Pushout.quot_mk_eq_iff (openConeZeroSection X) (openConeApexMap X)
    (.inl (q, r)) (.inl (q', r'))).trans ?_
  exact rel_inl_iff q q' r r'

/-- Extensionality for functions out of `OpenCone X`. -/
protected theorem funext {Z : Sort*} {f g : OpenCone X → Z}
    (ha : f (apex X) = g (apex X)) (hm : ∀ q r, f (mk q r) = g (mk q r)) : f = g := by
  exact _root_.funext (OpenCone.induction ha hm)

/-- The map out of `OpenCone X` induced by `g` is the only one sending the apex to `z₀` and
`mk q r` to `g q r`. -/
theorem lift_unique {Z : Sort*} (z₀ : Z) (g : X → NNReal → Z) (hg : ∀ q, g q 0 = z₀)
    {f : OpenCone X → Z} (ha : f (apex X) = z₀) (hm : ∀ q r, f (mk q r) = g q r) :
    f = lift z₀ g hg :=
  OpenCone.funext (by rw [ha, lift_apex]) fun q r ↦ by rw [hm, lift_mk]

/-- The open cone on the empty space is the single point `apex`. -/
instance instUniqueOfIsEmpty [IsEmpty X] : Unique (OpenCone X) :=
  Unique.mk' _

variable (X) in
/-- The presentation `(X × NNReal) ⊕ Unit → OpenCone X` of the open cone, sending `inl (q, r)` to
`mk q r` and the extra point to the apex. -/
def proj : (X × NNReal) ⊕ Unit → OpenCone X :=
  Sum.elim (fun qr ↦ mk qr.1 qr.2) fun _ ↦ apex X

@[simp] theorem proj_inl (qr : X × NNReal) : proj X (.inl qr) = mk qr.1 qr.2 := (rfl)

@[simp] theorem proj_inr (u : Unit) : proj X (.inr u) = apex X := (rfl)

variable (X) in
theorem surjective_proj : Function.Surjective (proj X) := fun x ↦ by
  induction x using OpenCone.induction with
  | ha => exact ⟨.inr (), rfl⟩
  | hm q r => exact ⟨.inl (q, r), rfl⟩

/-- Apply a function to the base coordinate while preserving height. -/
def map {Y : Type*} (f : X → Y) : OpenCone X → OpenCone Y :=
  lift (apex Y) (fun q r ↦ mk (f q) r) (fun _ ↦ mk_zero _)

@[simp] theorem map_mk {Y : Type*} (f : X → Y) (q : X) (r : NNReal) :
    map f (mk q r) = mk (f q) r := lift_mk ..

@[simp] theorem map_apex {Y : Type*} (f : X → Y) :
    map f (apex X) = apex Y := lift_apex ..

@[simp] theorem map_id : map (id : X → X) = id :=
  OpenCone.funext (by simp) (by simp)

theorem map_comp {X Y Z : Type*} (g : Y → Z) (f : X → Y) :
    map (g ∘ f) = map g ∘ map f :=
  OpenCone.funext (by simp) (by simp)

@[simp] theorem map_map {X Y Z : Type*} (g : Y → Z) (f : X → Y) (x : OpenCone X) :
    map g (map f x) = map (g ∘ f) x := (congrFun (map_comp g f) x).symm

/-- The nonnegative radial coordinate, zero at the apex. -/
def height : OpenCone X → NNReal :=
  lift 0 (fun _ r ↦ r) (fun _ ↦ rfl)

@[simp] theorem height_apex : height (apex X) = 0 := lift_apex ..

@[simp] theorem height_mk (q : X) (r : NNReal) : height (mk q r) = r := lift_mk ..

@[simp] theorem height_map {X Y : Type*} (f : X → Y) (x : OpenCone X) :
    height (map f x) = height x := by
  induction x using OpenCone.induction <;> simp

/-- Scale each ray by multiplying its height, fixing the apex. -/
noncomputable instance : SMul NNReal (OpenCone X) where
  smul a := lift (apex X) (fun q r ↦ mk q (a * r)) (by simp)

@[simp] theorem smul_apex (a : NNReal) : a • apex X = apex X := lift_apex ..

@[simp] theorem smul_mk (a : NNReal) (q : X) (r : NNReal) :
    a • mk q r = mk q (a * r) := lift_mk ..

@[simp] theorem height_smul (a : NNReal) (x : OpenCone X) :
    height (a • x) = a * height x := by
  induction x using OpenCone.induction <;> simp

noncomputable instance : MulAction NNReal (OpenCone X) where
  one_smul x := by induction x using OpenCone.induction <;> simp
  mul_smul a b x := by induction x using OpenCone.induction <;> simp [mul_assoc]

@[simp] theorem height_eq_zero_iff (x : OpenCone X) : height x = 0 ↔ x = apex X := by
  induction x <;> simp

@[simp] protected theorem zero_smul (x : OpenCone X) : (0 : NNReal) • x = apex X := by
  induction x <;> simp

@[simp] protected theorem map_smul {Y : Type*} (f : X → Y) (a : NNReal) (x : OpenCone X) :
    map f (a • x) = a • map f x := by
  induction x <;> simp

variable [TopologicalSpace X]

/-- Quotient topology on `OpenCone X` coinduced from `PUnit ⊕ (X × NNReal)`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (OpenCone X) :=
  coinduced (Sum.elim (fun _ : PUnit.{u + 1} ↦ apex X)
    (fun qr : X × NNReal ↦ mk qr.1 qr.2)) inferInstance

/-- The quotient map `PUnit ⊕ (X × NNReal) → OpenCone X`. -/
theorem isQuotientMap_sumElim_apex_mk (X : Type u) [TopologicalSpace X] :
    IsQuotientMap (Sum.elim (fun _ : PUnit.{u + 1} ↦ apex X)
      (fun qr : X × NNReal ↦ mk qr.1 qr.2)) :=
  { isCoinducing := ⟨rfl⟩
    surjective := fun x ↦ by
      induction x using OpenCone.induction with
      | ha => exact ⟨Sum.inl PUnit.unit, Sum.elim_inl ..⟩
      | hm q r => exact ⟨Sum.inr (q, r), Sum.elim_inr ..⟩ }

/-- A map out of `OpenCone X` is continuous iff `q, r ↦ f (mk q r)` is continuous. -/
theorem continuous_iff {Z : Type*} [TopologicalSpace Z] {f : OpenCone X → Z} :
    Continuous f ↔ Continuous (fun qr : X × NNReal ↦ f (mk qr.1 qr.2)) := by
  rw [(isQuotientMap_sumElim_apex_mk X).continuous_iff, continuous_sum_dom]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨continuous_of_discreteTopology, h⟩⟩

/-- Openness can be tested on the family of rays, even for an empty base. -/
theorem isOpen_iff {s : Set (OpenCone X)} :
    IsOpen s ↔ IsOpen ((fun qr : X × NNReal ↦ mk qr.1 qr.2) ⁻¹' s) := by
  rw [← (isQuotientMap_sumElim_apex_mk X).isCoinducing.isOpen_preimage, isOpen_sum_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨isOpen_discrete _, h⟩⟩

theorem isClosed_iff {s : Set (OpenCone X)} :
    IsClosed s ↔ IsClosed ((fun qr : X × NNReal ↦ mk qr.1 qr.2) ⁻¹' s) := by
  rw [← isOpen_compl_iff, isOpen_iff, Set.preimage_compl, isOpen_compl_iff]

/-- The radial coordinate is continuous. -/
@[continuity, fun_prop]
theorem continuous_height : Continuous (height (X := X)) := by
  rw [continuous_iff]
  simp only [height_mk]
  exact continuous_snd

/-- The cone ray map `(q, r) ↦ mk q r` is continuous. -/
@[continuity, fun_prop]
theorem continuous_mk : Continuous (fun qr : X × NNReal ↦ mk qr.1 qr.2) :=
  continuous_iff.mp continuous_id

@[continuity, fun_prop]
theorem _root_.Continuous.openConeMk {Y : Type*} [TopologicalSpace Y] {f : Y → X}
    {g : Y → NNReal} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun y ↦ mk (f y) (g y)) :=
  continuous_mk.comp (hf.prodMk hg)

/-- **Neighbourhoods of the apex.** Over a compact base, the sets of points of height less than
`δ`, for `δ > 0`, form a basis of neighbourhoods of the apex. -/
theorem hasBasis_nhds_apex (X : Type u) [TopologicalSpace X] [CompactSpace X] :
    (𝓝 (apex X)).HasBasis (fun δ : NNReal ↦ 0 < δ) fun δ ↦ {x | x.height < δ} := by
  refine ⟨fun s ↦ ⟨fun hs ↦ ?_, fun ⟨δ, hδ, hs⟩ ↦ Filter.mem_of_superset
    ((isOpen_Iio.preimage continuous_height).mem_nhds (by simpa using hδ)) hs⟩⟩
  obtain ⟨t, hts, ht, hat⟩ := mem_nhds_iff.1 hs
  -- The preimage of `t` contains `X × {0}`, hence `X × [0, δ)` by compactness of `X`.
  obtain ⟨u, v, -, hv, hu, h0v, huv⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := (0 : NNReal))) (isOpen_iff.1 ht) fun ⟨q, r⟩ ⟨_, hr⟩ ↦ by
      obtain rfl : r = 0 := hr
      simpa using hat
  obtain ⟨δ, hδ, hδv⟩ := NNReal.nhds_zero_basis.mem_iff.1
    (hv.mem_nhds (Set.singleton_subset_iff.1 h0v))
  refine ⟨δ, hδ, fun x hx ↦ hts ?_⟩
  induction x with
  | ha => exact hat
  | hm q r =>
    have hr : r ∈ Set.Iio δ := by simpa using hx
    have hqr : (q, r) ∈ u ×ˢ v := ⟨hu (Set.mem_univ q), hδv hr⟩
    exact huv hqr

instance : ContinuousSMul NNReal (OpenCone X) where
  continuous_smul := by
    apply (isQuotientMap_sumElim_apex_mk X).continuous_lift_prod_right
    rw [Homeomorph.prodSumDistrib.symm.isQuotientMap.continuous_iff, continuous_sum_dom]
    -- Expose the two composites through prodSumDistrib and the quotient map. Their
    -- nested projections hide the apex and ray constructors from the smul simp lemmas.
    constructor
    · change Continuous (fun p : NNReal × PUnit.{u + 1} ↦ p.1 • apex X)
      simp only [smul_apex]
      exact continuous_const
    · change Continuous (fun p : NNReal × X × NNReal ↦ p.1 • mk p.2.1 p.2.2)
      simp only [smul_mk]
      exact continuous_snd.fst.openConeMk (continuous_fst.mul continuous_snd.snd)

@[continuity, fun_prop]
theorem continuous_map {Y : Type*} [TopologicalSpace Y] {f : X → Y} (hf : Continuous f) :
    Continuous (map f) := by
  rw [continuous_iff]
  simp only [map_mk]
  exact continuous_mk.comp ((hf.comp continuous_fst).prodMk continuous_snd)

@[continuity, fun_prop]
theorem continuous_lift {Z : Type*} [TopologicalSpace Z] (z₀ : Z) (g : X → NNReal → Z)
    (hg : ∀ q, g q 0 = z₀) (h : Continuous (Function.uncurry g)) :
    Continuous (lift z₀ g hg) := by
  rw [continuous_iff]
  simp only [lift_mk]
  exact h

/-- A continuous map on the base induces a continuous map of open cones. -/
noncomputable def mapContinuousMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : C(OpenCone X, OpenCone Y) where
  toFun := map f
  continuous_toFun := continuous_map f.continuous

@[simp] theorem coe_mapContinuousMap {Y : Type*} [TopologicalSpace Y] (f : C(X, Y)) :
    ⇑(mapContinuousMap f) = map f := (rfl)

@[simp] theorem mapContinuousMap_id :
    mapContinuousMap (ContinuousMap.id X) = ContinuousMap.id (OpenCone X) :=
  ContinuousMap.ext fun x ↦ congrFun (map_id (X := X)) x

theorem mapContinuousMap_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) :
    mapContinuousMap (g.comp f) = (mapContinuousMap g).comp (mapContinuousMap f) :=
  ContinuousMap.ext fun x ↦ congrFun (map_comp g f) x

/-- Universal property of `OpenCone X` for continuous maps. -/
noncomputable def liftContinuousMap {Z : Type*} [TopologicalSpace Z] (z₀ : Z)
    (g : C(X × NNReal, Z)) (hg : ∀ q, g (q, 0) = z₀) : C(OpenCone X, Z) where
  toFun := lift z₀ (fun q r ↦ g (q, r)) hg
  continuous_toFun := continuous_lift _ _ hg g.continuous

@[simp] theorem liftContinuousMap_apply {Z : Type*} [TopologicalSpace Z] (z₀ : Z)
    (g : C(X × NNReal, Z)) (hg : ∀ q, g (q, 0) = z₀) (x : OpenCone X) :
    liftContinuousMap z₀ g hg x = lift z₀ (fun q r ↦ g (q, r)) hg x := (rfl)

/-- Evaluating `OpenCone.liftContinuousMap` at the apex. -/
theorem liftContinuousMap_apex {Z : Type*} [TopologicalSpace Z] (z₀ : Z)
    (g : C(X × NNReal, Z)) (hg : ∀ q, g (q, 0) = z₀) :
    liftContinuousMap z₀ g hg (apex X) = z₀ :=
  lift_apex z₀ (fun q r ↦ g (q, r)) hg

/-- Evaluating `OpenCone.liftContinuousMap` on a cone ray `mk q r`. -/
theorem liftContinuousMap_mk {Z : Type*} [TopologicalSpace Z] (z₀ : Z)
    (g : C(X × NNReal, Z)) (hg : ∀ q, g (q, 0) = z₀) (q : X)
    (r : NNReal) : liftContinuousMap z₀ g hg (mk q r) = g (q, r) :=
  lift_mk z₀ (fun q r ↦ g (q, r)) hg q r

/-- Extensionality for bundled continuous maps out of `OpenCone X`. -/
theorem continuousMap_ext {Z : Type*} [TopologicalSpace Z] {f g : C(OpenCone X, Z)}
    (ha : f (apex X) = g (apex X)) (hm : ∀ q r, f (mk q r) = g (mk q r)) : f = g :=
  DFunLike.coe_injective (OpenCone.funext ha hm)

section Proj

variable (X) in
theorem isQuotientMap_proj : IsQuotientMap (proj X) := by
  refine ⟨isCoinducing_iff.2 fun s ↦ ?_, surjective_proj X⟩
  rw [isOpen_iff, isOpen_sum_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, isOpen_discrete _⟩⟩

variable (X) in
@[fun_prop]
theorem continuous_proj : Continuous (proj X) :=
  (isQuotientMap_proj X).continuous

variable {Y : Type*} [TopologicalSpace Y] {f : (X × NNReal) ⊕ Unit → Y}

/-- **A quotient map with the fibres of the cone presents the open cone.** If a quotient map
`f : (X × NNReal) ⊕ Unit → Y` identifies two points exactly when `TauCeti.OpenCone.proj` does,
then `Y` is homeomorphic to `OpenCone X`, by the map sending `proj X p` to `f p`. -/
noncomputable def homeomorphOfIsQuotientMap (hf : IsQuotientMap f)
    (h : ∀ a b, f a = f b ↔ proj X a = proj X b) : OpenCone X ≃ₜ Y :=
  ((isQuotientMap_proj X).homeomorph (f := ⟨proj X, continuous_proj X⟩)).symm.trans <|
    (Homeomorph.Quotient.congrRight (r := Setoid.ker (proj X)) (r' := Setoid.ker f)
      fun a b ↦ (h a b).symm).trans (hf.homeomorph (f := ⟨f, hf.continuous⟩))

@[simp]
theorem homeomorphOfIsQuotientMap_proj (hf : IsQuotientMap f)
    (h : ∀ a b, f a = f b ↔ proj X a = proj X b) (p : (X × NNReal) ⊕ Unit) :
    homeomorphOfIsQuotientMap hf h (proj X p) = f p := by
  have hp : ((isQuotientMap_proj X).homeomorph (f := ⟨proj X, continuous_proj X⟩)).symm
      (proj X p) = Quotient.mk _ p := by
    rw [Homeomorph.symm_apply_eq]
    rfl
  rw [homeomorphOfIsQuotientMap, Homeomorph.trans_apply, hp]
  rfl

@[simp]
theorem homeomorphOfIsQuotientMap_mk (hf : IsQuotientMap f)
    (h : ∀ a b, f a = f b ↔ proj X a = proj X b) (q : X) (r : NNReal) :
    homeomorphOfIsQuotientMap hf h (mk q r) = f (.inl (q, r)) :=
  homeomorphOfIsQuotientMap_proj hf h (.inl (q, r))

@[simp]
theorem homeomorphOfIsQuotientMap_apex (hf : IsQuotientMap f)
    (h : ∀ a b, f a = f b ↔ proj X a = proj X b) :
    homeomorphOfIsQuotientMap hf h (apex X) = f (.inr ()) :=
  homeomorphOfIsQuotientMap_proj hf h (.inr ())

end Proj

end OpenCone

end TauCeti
