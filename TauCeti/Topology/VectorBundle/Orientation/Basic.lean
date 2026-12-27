/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Topology.VectorBundle.Pullback
public import TauCeti.LinearAlgebra.Orientation.Basic

import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.Analysis.Normed.Module.Orientation
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Orientations of real vector bundles

An orientation of a real vector bundle `E → B` with finite-dimensional model fibre `F` is a choice
of an orientation of every fibre `E b` that varies continuously with `b`. Continuity is read in
local trivializations: a linear trivialization `e` identifies the fibre over each point of its base
set with `F`, so it reads a family of fibre orientations as a family of orientations of the single
space `F` (`Bundle.Trivialization.mapOrientation`), and the family is continuous when these
readings are locally constant.

A `TauCeti.VectorBundleOrientation F E ι` asks for this in the preferred trivialization at every
point. When `ι` has cardinality the rank of the bundle, the coordinate changes between arbitrary
linear trivializations have continuous, nowhere-vanishing determinants, so local constancy in one
linear trivialization implies it in every other
(`Bundle.Trivialization.eventually_mapOrientation_eq_of_eventually`): in particular, an orientation
is locally constant in every linear trivialization
(`TauCeti.VectorBundleOrientation.eventually_mapOrientation_eq`), and conversely it suffices to
check local constancy in any chosen trivializations of the atlas
(`TauCeti.VectorBundleOrientation.ofEventually`).

An orientation of a plane bundle (`ι = Fin 2`) is the data on which the Euler class of the bundle
in `H²(B; ℤ)` depends, the opposite orientation giving the opposite class. Over a preconnected
base an orientation is determined by its value at a single point: two orientations either agree
or are opposite (`TauCeti.VectorBundleOrientation.eq_or_eq_neg`). The trivial bundle `B × F`
carries the constant orientations (`TauCeti.VectorBundleOrientation.trivial`), and over a
preconnected base these are all of its orientations
(`TauCeti.VectorBundleOrientation.eq_trivial`).

## Main definitions

* `Bundle.Trivialization.mapOrientation`: an orientation of a fibre, read in a trivialization as
  an orientation of the model fibre.
* `TauCeti.VectorBundleOrientation F E ι`: an orientation of the vector bundle `E`.
* `TauCeti.VectorBundleOrientation.ofEventually`: an orientation from local constancy in chosen
  trivializations of the atlas.
* `TauCeti.VectorBundleOrientation.trivial`: the constant orientations of a trivial bundle.
* `TauCeti.VectorBundleOrientation.pullback`: the pullback of an orientation along a continuous
  map of bases.
* `TauCeti.VectorBundleOrientation.reindex`: an orientation reindexed along an equivalence of
  index types.
* `TauCeti.VectorBundleOrientation.positive`: the positive orientation of a bundle oriented by an
  empty index type, such as a bundle of rank zero.

## Main results

* `TauCeti.VectorBundleOrientation.eventually_mapOrientation_eq`: an orientation is locally
  constant when read in any linear trivialization.
* `TauCeti.VectorBundleOrientation.mapOrientation_eq_of_isPreconnected`: on a preconnected part of
  the base set of such a trivialization, it reads as a single orientation of the model fibre.
* `TauCeti.VectorBundleOrientation.isEmpty_of_det_coordChangeL_pos_of_neg`: a bundle with two
  such trivializations over preconnected sets, whose coordinate change has positive determinant at
  one common point and negative determinant at another, is not orientable.
* `TauCeti.VectorBundleOrientation.apply_eq_of_isPreconnected`: two orientations which agree at a
  point of a preconnected set agree on the whole set.
* `TauCeti.VectorBundleOrientation.eq_or_eq_neg`: over a preconnected base, two orientations of
  a bundle are equal or opposite.
* `TauCeti.VectorBundleOrientation.eq_trivial`: over a preconnected base, every orientation of a
  trivial bundle is constant.
* `TauCeti.VectorBundleOrientation.isClopen_setOf_eq_positiveOrientation`: an orientation indexed
  by an empty type is positive or negative at every point
  (`TauCeti.VectorBundleOrientation.eq_positiveOrientation_or_eq_neg`), and positive on a clopen
  set.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §9 (oriented vector bundles and the Euler class).
-/

public section

noncomputable section

open Bundle Filter Module Set
open scoped Topology

variable {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] (ι : Type*)

namespace Bundle.Trivialization

/-- An orientation of the fibre over a point `b` of the base set of a linear trivialization `e`,
read as an orientation of the model fibre: its transport along the linear equivalence `E b ≃ F`
given by `e`. -/
def mapOrientation (e : Trivialization F (π F E)) [e.IsLinear ℝ] {b : B} (hb : b ∈ e.baseSet) :
    Orientation ℝ (E b) ι ≃ Orientation ℝ F ι :=
  Orientation.map ι (e.linearEquivAt ℝ b hb)

variable {ι}

-- Keep this lemma for explicit rewriting: a simp attribute unfolds the left-hand side of
-- `mapOrientation_neg`, making that simp lemma fail the `simpNF` linter.
theorem mapOrientation_apply (e : Trivialization F (π F E)) [e.IsLinear ℝ] {b : B}
    (hb : b ∈ e.baseSet) (o : Orientation ℝ (E b) ι) :
    e.mapOrientation ι hb o = Orientation.map ι (e.linearEquivAt ℝ b hb) o :=
  (rfl)

/-- Reading an orientation in a pulled-back chart agrees with reading it in the original
chart at the image point. -/
@[simp]
theorem mapOrientation_pullback {B' : Type*} [TopologicalSpace B']
    {K : Type*} [FunLike K B' B] [ContinuousMapClass K B' B]
    (e : Trivialization F (π F E)) [e.IsLinear ℝ] (f : K) {b : B'}
    (hb : b ∈ (e.pullback f).baseSet) (o : Orientation ℝ (E (f b)) ι) :
    (e.pullback f).mapOrientation ι hb o =
      e.mapOrientation ι (by simpa only [pullback_baseSet, Set.mem_preimage] using hb) o := by
  exact congrArg (fun L ↦ Orientation.map ι L o) (e.linearEquivAt_pullback f b hb)

@[simp]
theorem mapOrientation_neg (e : Trivialization F (π F E)) [e.IsLinear ℝ] {b : B}
    (hb : b ∈ e.baseSet) (o : Orientation ℝ (E b) ι) :
    e.mapOrientation ι hb (-o) = -e.mapOrientation ι hb o :=
  Module.Ray.map_neg _ o

/-- Transporting an orientation of the model fibre back to the fibre commutes with negation. -/
@[simp]
theorem mapOrientation_symm_neg (e : Trivialization F (π F E)) [e.IsLinear ℝ] {b : B}
    (hb : b ∈ e.baseSet) (o : Orientation ℝ F ι) :
    (e.mapOrientation ι hb).symm (-o) = -(e.mapOrientation ι hb).symm o := by
  rw [Equiv.symm_apply_eq, mapOrientation_neg, Equiv.apply_symm_apply]

/-- A trivialization reading `o` as `-ω` reads `-o` as `ω`. -/
theorem mapOrientation_symm_eq_neg_of_eq_neg (e : Trivialization F (π F E)) [e.IsLinear ℝ] {b : B}
    (hb : b ∈ e.baseSet) {o : Orientation ℝ (E b) ι} {ω : Orientation ℝ F ι}
    (h : e.mapOrientation ι hb o = -ω) :
    (e.mapOrientation ι hb).symm ω = -o := by
  rw [← neg_neg ω, ← h, mapOrientation_symm_neg, Equiv.symm_apply_apply]

/-- Reading a fibre orientation in a trivialization commutes with reindexing its index type. -/
@[simp]
theorem mapOrientation_reindex {ι' : Type*} (e : Trivialization F (π F E)) [e.IsLinear ℝ] {b : B}
    (hb : b ∈ e.baseSet) (f : ι ≃ ι') (o : Orientation ℝ (E b) ι) :
    e.mapOrientation ι' hb (Orientation.reindex ℝ (E b) f o) =
      Orientation.reindex ℝ F f (e.mapOrientation ι hb o) :=
  Orientation.map_reindex _ f o

/-- Reading a fibre orientation in a second trivialization applies the coordinate change to its
reading in the first. -/
theorem mapOrientation_eq_map_coordChangeL (e e' : Trivialization F (π F E)) [e.IsLinear ℝ]
    [e'.IsLinear ℝ] {b : B} (hb : b ∈ e.baseSet) (hb' : b ∈ e'.baseSet)
    (o : Orientation ℝ (E b) ι) :
    e'.mapOrientation ι hb' o =
      Orientation.map ι (e.coordChangeL ℝ e' b).toLinearEquiv (e.mapOrientation ι hb o) := by
  have hcomp : (e.linearEquivAt ℝ b hb).trans (e.coordChangeL ℝ e' b).toLinearEquiv =
      e'.linearEquivAt ℝ b hb' := by
    rw [coe_coordChangeL' e e' ⟨hb, hb'⟩]
    calc
      _ = ((e.linearEquivAt ℝ b hb).trans (e.linearEquivAt ℝ b hb).symm).trans
          (e'.linearEquivAt ℝ b hb') := (LinearEquiv.trans_assoc _ _ _).symm
      _ = _ := by rw [LinearEquiv.self_trans_symm, LinearEquiv.refl_trans]
  simp only [mapOrientation_apply, ← Orientation.map_trans, hcomp]

/-- A linear equivalence `A` between fibres of two bundles, read in linear trivializations of them,
transports the reading of an orientation to the reading of its transport along `A`. -/
theorem mapOrientation_map {B' : Type*} [TopologicalSpace B']
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {E' : B' → Type*} [TopologicalSpace (TotalSpace F' E')] [∀ b, AddCommMonoid (E' b)]
    [∀ b, Module ℝ (E' b)] (e : Trivialization F (π F E)) [e.IsLinear ℝ]
    (e' : Trivialization F' (π F' E')) [e'.IsLinear ℝ] {b : B} {b' : B'} (hb : b ∈ e.baseSet)
    (hb' : b' ∈ e'.baseSet) (A : E b ≃ₗ[ℝ] E' b') (o : Orientation ℝ (E b) ι) :
    e'.mapOrientation ι hb' (Orientation.map ι A o) =
      Orientation.map ι (((e.linearEquivAt ℝ b hb).symm.trans A).trans (e'.linearEquivAt ℝ b' hb'))
        (e.mapOrientation ι hb o) := by
  simp only [mapOrientation_apply, Orientation.map_trans, ← Orientation.map_symm,
    Equiv.symm_apply_apply]

/-- `Bundle.Trivialization.mapOrientation_map` for a continuous linear equivalence `A`, read in the
continuous linear equivalences of the two trivializations. -/
theorem mapOrientation_map_continuousLinearEquiv {B' : Type*} [TopologicalSpace B']
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {E' : B' → Type*} [TopologicalSpace (TotalSpace F' E')] [∀ b, AddCommMonoid (E' b)]
    [∀ b, Module ℝ (E' b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
    [∀ b, TopologicalSpace (E' b)] [FiberBundle F' E'] (e : Trivialization F (π F E)) [e.IsLinear ℝ]
    (e' : Trivialization F' (π F' E')) [e'.IsLinear ℝ] {b : B} {b' : B'} (hb : b ∈ e.baseSet)
    (hb' : b' ∈ e'.baseSet) (A : E b ≃L[ℝ] E' b') (o : Orientation ℝ (E b) ι) :
    e'.mapOrientation ι hb' (Orientation.map ι A.toLinearEquiv o) =
      Orientation.map ι (((e.continuousLinearEquivAt ℝ b hb).symm.trans A).trans
        (e'.continuousLinearEquivAt ℝ b' hb')).toLinearEquiv (e.mapOrientation ι hb o) := by
  rw [mapOrientation_map e e' hb hb', ContinuousLinearEquiv.trans_toLinearEquiv,
    ContinuousLinearEquiv.trans_toLinearEquiv, ContinuousLinearEquiv.toLinearEquiv_symm,
    continuousLinearEquivAt_toLinearEquiv, continuousLinearEquivAt_toLinearEquiv]

section Determinant

variable [Fintype ι] (e e' : Trivialization F (π F E)) [e.IsLinear ℝ] [e'.IsLinear ℝ]
  {b : B} (hb : b ∈ e.baseSet) (hb' : b ∈ e'.baseSet) {o : Orientation ℝ (E b) ι}

/-- If two linear trivializations read a top-degree fibre orientation identically, their coordinate
change has positive determinant. -/
theorem sign_det_coordChangeL_eq_one_of_mapOrientation_eq (hι : Fintype.card ι = finrank ℝ F)
    (h : e'.mapOrientation ι hb' o = e.mapOrientation ι hb o) :
    SignType.sign (e.coordChangeL ℝ e' b : F →L[ℝ] F).det = 1 := by
  rw [mapOrientation_eq_map_coordChangeL e e' hb hb',
    Orientation.map_eq_iff_det_pos_of_card_eq_finrank _ _ hι] at h
  -- The continuous linear map has the determinant of its underlying linear map.
  exact sign_pos h

/-- If two linear trivializations read a top-degree fibre orientation oppositely, their coordinate
change has negative determinant. -/
theorem sign_det_coordChangeL_eq_neg_one_of_mapOrientation_eq_neg
    (hι : Fintype.card ι = finrank ℝ F)
    (h : e'.mapOrientation ι hb' o = -e.mapOrientation ι hb o) :
    SignType.sign (e.coordChangeL ℝ e' b : F →L[ℝ] F).det = -1 := by
  rw [mapOrientation_eq_map_coordChangeL e e' hb hb', Orientation.map_eq_neg_iff_det_neg _ _ hι]
    at h
  -- The continuous linear map has the determinant of its underlying linear map.
  exact sign_neg h

end Determinant

section AddCommGroup

variable {E' : B → Type*} [TopologicalSpace (TotalSpace F E')] [∀ b, AddCommGroup (E' b)]
  [∀ b, Module ℝ (E' b)]

/-- Reading an orientation of a fibre in a linear trivialization `e` gives the orientation of a
basis `β` of the model fibre exactly when the orientation is that of the basis of the fibre carried
from `β` by `e`. -/
theorem mapOrientation_eq_orientation_iff [Fintype ι] [DecidableEq ι]
    (e : Trivialization F (π F E')) [e.IsLinear ℝ] {b : B} (hb : b ∈ e.baseSet)
    (β : Basis ι ℝ F) (o : Orientation ℝ (E' b) ι) :
    e.mapOrientation ι hb o = β.orientation ↔
      o = (β.map (e.linearEquivAt ℝ b hb).symm).orientation := by
  rw [mapOrientation_apply, Basis.orientation_map, ← Orientation.map_symm]
  exact (Equiv.eq_symm_apply _).symm

/-- A linear trivialization carries the orientation of the one-vector basis `(v)` of a fibre of a
line bundle to the orientation of the one-vector basis `(e v)` of the model fibre. -/
theorem mapOrientation_orientation_basisSingleton [Unique ι] [Fintype ι] [DecidableEq ι]
    (e : Trivialization F (π F E')) [e.IsLinear ℝ] {b : B} (hb : b ∈ e.baseSet)
    (hE : finrank ℝ (E' b) = 1) (hF : finrank ℝ F = 1) {v : E' b} (hv : v ≠ 0)
    (hev : (e ⟨b, v⟩).2 ≠ 0) :
    e.mapOrientation ι hb (FiniteDimensional.basisSingleton ι hE v hv).orientation =
      (FiniteDimensional.basisSingleton ι hF (e ⟨b, v⟩).2 hev).orientation := by
  rw [mapOrientation_apply, ← Basis.orientation_map]
  congr 1
  exact Basis.eq_of_apply_eq fun i ↦ by
    simp only [Basis.map_apply, FiniteDimensional.basisSingleton_apply, linearEquivAt_apply]

end AddCommGroup

variable [Fintype ι]

/-- The fibre orientations read as a fixed orientation `o` of the model fibre in one linear
trivialization `e` are locally constant when read in any other linear trivialization `e'`, provided
`ι` has cardinality the rank of the bundle. -/
theorem eventually_mapOrientation_symm_eq (hι : Fintype.card ι = finrank ℝ F)
    (e e' : Trivialization F (π F E)) [e.IsLinear ℝ] [e'.IsLinear ℝ]
    {b : B} (hb : b ∈ e.baseSet) (hb' : b ∈ e'.baseSet) (o : Orientation ℝ F ι) :
    ∀ᶠ x in 𝓝 b, ∀ (hx : x ∈ e.baseSet) (hx' : x ∈ e'.baseSet),
      e'.mapOrientation ι hx' ((e.mapOrientation ι hx).symm o) =
        e'.mapOrientation ι hb' ((e.mapOrientation ι hb).symm o) := by
  have hmem : e.baseSet ∩ e'.baseSet ∈ 𝓝 b :=
    (e.open_baseSet.inter e'.open_baseSet).mem_nhds ⟨hb, hb'⟩
  filter_upwards [Orientation.eventually_map_eq_map_of_continuousAt hι o
      (f₀ := e.coordChangeL ℝ e' b) (L := fun x ↦ (e.coordChangeL ℝ e' x : F →L[ℝ] F))
      (fun _ ↦ (e.continuousOn_coordChangeL ℝ e').continuousAt hmem) rfl] with x hx hxe hxe'
  rw [mapOrientation_eq_map_coordChangeL e e' hxe hxe', Equiv.apply_symm_apply,
    mapOrientation_eq_map_coordChangeL e e' hb hb', Equiv.apply_symm_apply]
  exact hx (e.coordChangeL ℝ e' x) rfl

/-- If a family of fibre orientations is locally constant near `b` when read in one linear
trivialization, then it is locally constant near `b` when read in any other, provided `ι` has
cardinality the rank of the bundle: the coordinate change has continuous nonvanishing
determinant, whose sign is therefore locally constant. -/
theorem eventually_mapOrientation_eq_of_eventually (hι : Fintype.card ι = finrank ℝ F)
    (e e' : Trivialization F (π F E)) [e.IsLinear ℝ] [e'.IsLinear ℝ]
    {o : ∀ b, Orientation ℝ (E b) ι} {b : B} (hb : b ∈ e.baseSet) (hb' : b ∈ e'.baseSet)
    (h : ∀ᶠ x in 𝓝 b, ∀ hx : x ∈ e.baseSet,
      e.mapOrientation ι hx (o x) = e.mapOrientation ι hb (o b)) :
    ∀ᶠ x in 𝓝 b, ∀ hx : x ∈ e'.baseSet,
      e'.mapOrientation ι hx (o x) = e'.mapOrientation ι hb' (o b) := by
  have hmem : e.baseSet ∈ 𝓝 b := e.open_baseSet.mem_nhds hb
  filter_upwards [h, hmem, e.eventually_mapOrientation_symm_eq hι e' hb hb'
    (e.mapOrientation ι hb (o b))] with x hx hxe hsymm hx'
  have hsymm' := hsymm hxe hx'
  rw [Equiv.symm_apply_apply, ← hx hxe, Equiv.symm_apply_apply] at hsymm'
  exact hsymm'

end Bundle.Trivialization

namespace TauCeti

variable (F E) [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- An orientation of the real vector bundle `E` with model fibre `F`, indexed by `ι`: an
orientation of every fibre, such that near each point `b` the orientations of the fibres, read in
the preferred trivialization at `b`, all agree with that of the fibre over `b`. This is meaningful
when `ι` has cardinality the rank of the bundle; it is the condition that the fibre orientations
vary continuously with the base point. -/
structure VectorBundleOrientation where
  /-- The orientation of the fibre over each point. -/
  toFun : ∀ b, Orientation ℝ (E b) ι
  /-- The fibre orientations are locally constant in the preferred trivializations. -/
  eventually_mapOrientation_eq' : ∀ b, ∀ᶠ x in 𝓝 b,
    ∀ hx : x ∈ (trivializationAt F E b).baseSet,
      (trivializationAt F E b).mapOrientation ι hx (toFun x) =
        (trivializationAt F E b).mapOrientation ι (FiberBundle.mem_baseSet_trivializationAt' b)
          (toFun b)

namespace VectorBundleOrientation

variable {F E ι}

instance : DFunLike (VectorBundleOrientation F E ι) B (fun b ↦ Orientation ℝ (E b) ι) where
  coe := toFun
  coe_injective o o' h := by cases o; cases o'; congr

@[simp]
theorem coe_mk (o : ∀ b, Orientation ℝ (E b) ι) (ho) :
    ⇑(⟨o, ho⟩ : VectorBundleOrientation F E ι) = o :=
  rfl

@[ext]
theorem ext {o o' : VectorBundleOrientation F E ι} (h : ∀ b, o b = o' b) : o = o' :=
  DFunLike.ext _ _ h

/-- The opposite orientation, reversing the orientation of every fibre. -/
instance : Neg (VectorBundleOrientation F E ι) where
  neg o := ⟨fun b ↦ -o.toFun b, fun b ↦ (o.eventually_mapOrientation_eq' b).mono fun _ hx hx' ↦ by
    rw [Trivialization.mapOrientation_neg, Trivialization.mapOrientation_neg, hx hx']⟩

@[simp]
theorem neg_apply (o : VectorBundleOrientation F E ι) (b : B) : (-o) b = -o b :=
  (rfl)

protected theorem neg_neg (o : VectorBundleOrientation F E ι) : - -o = o := by
  ext b
  rw [neg_apply, neg_apply]
  -- `rw [neg_neg]` does not find the pattern: the negation on `Orientation` reached through
  -- `InvolutiveNeg` is only reducibly, not syntactically, the one in the goal.
  exact _root_.neg_neg (o b)

instance : InvolutiveNeg (VectorBundleOrientation F E ι) where
  neg_neg := VectorBundleOrientation.neg_neg

/-- Over a nonempty base, an orientation differs from the opposite orientation. -/
theorem ne_neg [Nonempty B] (o : VectorBundleOrientation F E ι) : o ≠ -o := fun h ↦
  Module.Ray.ne_neg_self (o (Classical.arbitrary B)) congr($h (Classical.arbitrary B))

variable (B) in
/-- The constant orientation `o` of the fibres of the trivial bundle `B × F`. -/
def trivial (o : Orientation ℝ F ι) : VectorBundleOrientation F (Bundle.Trivial B F) ι where
  toFun _ := o
  eventually_mapOrientation_eq' b := Eventually.of_forall fun x hx ↦ by
    have h (y : B) (hy : y ∈ (trivializationAt F (Bundle.Trivial B F) b).baseSet) :
        (trivializationAt F (Bundle.Trivial B F) b).linearEquivAt ℝ y hy =
          LinearEquiv.refl ℝ F := by
      ext v
      simp [Trivialization.linearEquivAt_apply]
    rw [Trivialization.mapOrientation_apply, Trivialization.mapOrientation_apply, h, h]

@[simp]
theorem trivial_apply (o : Orientation ℝ F ι) (b : B) : trivial B o b = o :=
  (rfl)

@[simp]
theorem neg_trivial (o : Orientation ℝ F ι) : -trivial B o = trivial B (-o) :=
  ext fun _ ↦ (rfl)

variable (B) in
/-- The trivialization of the trivial bundle `B × F` reads every orientation of a fibre as the same
orientation of `F`. -/
@[simp]
theorem _root_.Bundle.Trivial.mapOrientation_trivialization {b : B}
    (hb : b ∈ (Bundle.Trivial.trivialization B F).baseSet) (o : Orientation ℝ F ι) :
    (Bundle.Trivial.trivialization B F).mapOrientation ι hb o = o := by
  have h : (Bundle.Trivial.trivialization B F).linearEquivAt ℝ b hb = LinearEquiv.refl ℝ F := by
    ext v
    simp [Trivialization.linearEquivAt_apply]
  rw [Trivialization.mapOrientation_apply, h, Orientation.map_refl, Equiv.refl_apply]

section Pullback

variable {B' : Type*} [TopologicalSpace B'] (f : C(B', B))

/-- **The pullback of an orientation** along a continuous map `f : B' → B`: the orientation of the
pullback bundle `f*E` whose fibre over `b'` is oriented as the fibre of `E` over `f b'`. -/
def pullback (o : VectorBundleOrientation F E ι) : VectorBundleOrientation F ((⇑f) *ᵖ E) ι where
  toFun b' := o (f b')
  eventually_mapOrientation_eq' b' := by
    -- The preferred trivialization of `f*E` at `b'` is the pullback of that of `E` at `f b'`,
    -- in which fibre orientations read as in the original trivialization.
    filter_upwards [f.continuous.continuousAt.eventually (o.eventually_mapOrientation_eq' (f b'))]
      with x hx hx'
    exact ((trivializationAt F E (f b')).mapOrientation_pullback f hx' _).trans <|
      (hx _).trans ((trivializationAt F E (f b')).mapOrientation_pullback f _ _).symm

@[simp]
theorem pullback_apply (o : VectorBundleOrientation F E ι) (b' : B') : o.pullback f b' = o (f b') :=
  (rfl)

@[simp]
theorem pullback_neg (o : VectorBundleOrientation F E ι) : (-o).pullback f = -o.pullback f :=
  ext fun _ ↦ (rfl)

end Pullback

section Reindex

variable {ι' ι'' : Type*}

/-- **Reindexing an orientation** along an equivalence `ι ≃ ι'` of index types: the orientation of
every fibre is reindexed by `Orientation.reindex`. -/
def reindex (f : ι ≃ ι') : VectorBundleOrientation F E ι ≃ VectorBundleOrientation F E ι' where
  toFun o := ⟨fun b ↦ Orientation.reindex ℝ (E b) f (o b), fun b ↦
    (o.eventually_mapOrientation_eq' b).mono fun _ hx hx' ↦ by
      rw [Trivialization.mapOrientation_reindex, Trivialization.mapOrientation_reindex]
      exact congrArg _ (hx hx')⟩
  invFun o := ⟨fun b ↦ Orientation.reindex ℝ (E b) f.symm (o b), fun b ↦
    (o.eventually_mapOrientation_eq' b).mono fun _ hx hx' ↦ by
      rw [Trivialization.mapOrientation_reindex, Trivialization.mapOrientation_reindex]
      exact congrArg _ (hx hx')⟩
  left_inv o := ext fun b ↦ by
    simp only [coe_mk, ← Orientation.reindex_symm, Equiv.symm_apply_apply]
  right_inv o := ext fun b ↦ by
    simp only [coe_mk, ← Orientation.reindex_symm, Equiv.apply_symm_apply]

@[simp]
theorem reindex_apply (f : ι ≃ ι') (o : VectorBundleOrientation F E ι) (b : B) :
    reindex f o b = Orientation.reindex ℝ (E b) f (o b) :=
  (rfl)

@[simp]
theorem reindex_symm (f : ι ≃ ι') :
    (reindex f : VectorBundleOrientation F E ι ≃ _).symm = reindex f.symm :=
  (rfl)

@[simp]
theorem reindex_refl :
    (reindex (Equiv.refl ι) : VectorBundleOrientation F E ι ≃ _) = Equiv.refl _ :=
  Equiv.ext fun o ↦ ext fun b ↦ by
    rw [reindex_apply, Orientation.reindex_refl, Equiv.refl_apply, Equiv.refl_apply]

theorem reindex_trans (f : ι ≃ ι') (f' : ι' ≃ ι'') (o : VectorBundleOrientation F E ι) :
    reindex (f.trans f') o = reindex f' (reindex f o) :=
  ext fun b ↦ Orientation.reindex_trans f f' (o b)

/-- Reindexing commutes with reversing the orientation. -/
@[simp]
theorem reindex_neg (f : ι ≃ ι') (o : VectorBundleOrientation F E ι) :
    reindex f (-o) = -reindex f o :=
  ext fun b ↦ Module.Ray.map_neg _ (o b)

/-- Reindexing commutes with pullback along a continuous map of bases. -/
@[simp]
theorem pullback_reindex {B' : Type*} [TopologicalSpace B'] (g : C(B', B)) (f : ι ≃ ι')
    (o : VectorBundleOrientation F E ι) : (reindex f o).pullback g = reindex f (o.pullback g) :=
  ext fun _ ↦ (rfl)

/-- Reindexing a constant orientation of a trivial bundle reindexes the constant. -/
@[simp]
theorem reindex_trivial (f : ι ≃ ι') (o : Orientation ℝ F ι) :
    reindex f (trivial B o) = trivial B (Orientation.reindex ℝ F f o) :=
  ext fun _ ↦ (rfl)

end Reindex

/-- The set of points where two orientations agree is clopen. -/
theorem isClopen_setOf_eq (o o' : VectorBundleOrientation F E ι) :
    IsClopen {b | o b = o' b} := by
  -- Near `b`, both orientations are constant in the preferred trivialization at `b`, so whether
  -- they agree does not change.
  have h (b : B) : ∀ᶠ x in 𝓝 b, (o x = o' x ↔ o b = o' b) := by
    have hb := FiberBundle.mem_baseSet_trivializationAt' (F := F) (E := E) b
    filter_upwards [o.eventually_mapOrientation_eq' b, o'.eventually_mapOrientation_eq' b,
      (trivializationAt F E b).open_baseSet.mem_nhds hb] with x hx hx' hxs
    exact ((trivializationAt F E b).mapOrientation ι hxs).injective.eq_iff.symm.trans <|
      (Eq.congr (hx hxs) (hx' hxs)).trans
        ((trivializationAt F E b).mapOrientation ι hb).injective.eq_iff
  refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun b hb ↦ ?_),
    isOpen_iff_mem_nhds.2 fun b hb ↦ (h b).mono fun _ hx ↦ hx.2 hb⟩
  exact (h b).mono fun _ hx hxs ↦ hb (hx.1 hxs)

/-- **Agreement of orientations propagates along preconnected sets.** Two orientations of a bundle
which agree at a point of a preconnected set agree on the whole set. -/
theorem apply_eq_of_isPreconnected (o o' : VectorBundleOrientation F E ι) {s : Set B}
    (hs : IsPreconnected s) {x y : B} (hx : x ∈ s) (hy : y ∈ s) (h : o x = o' x) : o y = o' y :=
  hs.subset_isClopen (o.isClopen_setOf_eq o') ⟨x, hx, h⟩ hy

section Positive

variable [IsEmpty ι]

variable (F E ι) in
/-- **The positive orientation** of a bundle oriented by an empty index type: every fibre carries
its positive orientation `positiveOrientation`, the orientation of its empty basis. For a bundle of
rank zero this is the canonical orientation. -/
def positive : VectorBundleOrientation F E ι where
  toFun _ := positiveOrientation
  eventually_mapOrientation_eq' _ := Filter.Eventually.of_forall fun _ _ ↦ by
    rw [Trivialization.mapOrientation_apply, Trivialization.mapOrientation_apply,
      Orientation.map_positiveOrientation_of_isEmpty,
      Orientation.map_positiveOrientation_of_isEmpty]

variable (F E ι) in
@[simp]
theorem positive_apply (b : B) : positive F E ι b = positiveOrientation :=
  (rfl)

/-- The pullback of the positive orientation is the positive orientation of the pullback bundle. -/
@[simp]
theorem pullback_positive {B' : Type*} [TopologicalSpace B'] (f : C(B', B)) :
    (positive F E ι).pullback f = positive F ((⇑f) *ᵖ E) ι :=
  ext fun _ ↦ (rfl)

/-- At every point, an orientation indexed by an empty type is the positive orientation of the
fibre or its opposite. -/
theorem eq_positiveOrientation_or_eq_neg (o : VectorBundleOrientation F E ι) (b : B) :
    o b = positiveOrientation ∨ o b = -positiveOrientation := by
  -- Read the orientation in a trivialization, where the model fibre is an additive group.
  have hb := FiberBundle.mem_baseSet_trivializationAt' (F := F) (E := E) b
  have hpos := Orientation.map_positiveOrientation_of_isEmpty (R := ℝ) (ι := ι)
    ((trivializationAt F E b).linearEquivAt ℝ b hb)
  refine (Orientation.eq_or_eq_neg_of_isEmpty
    ((trivializationAt F E b).mapOrientation ι hb (o b))).imp (fun h ↦ ?_) fun h ↦ ?_ <;>
    refine ((trivializationAt F E b).mapOrientation ι hb).injective ?_
  · rw [h, Trivialization.mapOrientation_apply, hpos]
  · rw [h, Trivialization.mapOrientation_neg, Trivialization.mapOrientation_apply, hpos]

/-- An orientation indexed by an empty type is positive on a clopen set of the base, and negative,
`-positiveOrientation`, on its complement. -/
theorem isClopen_setOf_eq_positiveOrientation (o : VectorBundleOrientation F E ι) :
    IsClopen {b | o b = positiveOrientation} :=
  o.isClopen_setOf_eq (positive F E ι)

end Positive

section Fintype

variable [Fintype ι]

/-- An orientation is locally constant when read in any linear trivialization. -/
theorem eventually_mapOrientation_eq (hι : Fintype.card ι = finrank ℝ F)
    (o : VectorBundleOrientation F E ι) (e : Trivialization F (π F E)) [e.IsLinear ℝ]
    {b : B} (hb : b ∈ e.baseSet) :
    ∀ᶠ x in 𝓝 b, ∀ hx : x ∈ e.baseSet, e.mapOrientation ι hx (o x) = e.mapOrientation ι hb (o b) :=
  (trivializationAt F E b).eventually_mapOrientation_eq_of_eventually hι e
    (FiberBundle.mem_baseSet_trivializationAt' b) hb (o.eventually_mapOrientation_eq' b)

/-- On a preconnected subset of the base set of a linear trivialization, an orientation reads
as a single orientation of the model fibre. -/
theorem mapOrientation_eq_of_isPreconnected (hι : Fintype.card ι = finrank ℝ F)
    (o : VectorBundleOrientation F E ι) (e : Trivialization F (π F E)) [e.IsLinear ℝ]
    {s : Set B} (hs : IsPreconnected s) (hse : s ⊆ e.baseSet) {x y : B} (hx : x ∈ s)
    (hy : y ∈ s) :
    e.mapOrientation ι (hse hx) (o x) = e.mapOrientation ι (hse hy) (o y) := by
  have := Subtype.preconnectedSpace hs
  -- Read on the subtype `s`, the orientation is locally constant.
  have hlc : IsLocallyConstant fun z : s ↦ e.mapOrientation ι (hse z.property) (o z) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun z ↦
      ((continuous_subtypeVal.tendsto z).eventually
        (o.eventually_mapOrientation_eq hι e (hse z.property))).mono fun w hw ↦ hw (hse w.property)
  exact hlc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

/-- **A criterion for non-orientability.** If two linear trivializations `e` and `e'` are
defined over preconnected sets `s` and `s'` that both contain points `x` and `y`, and the
coordinate change from `e` to `e'` has positive determinant at `x` but negative determinant at
`y`, then the bundle has no orientation: each chart reads an orientation as a single orientation
of the model fibre, and these two readings would have to agree at `x` and be opposite at `y`. -/
theorem isEmpty_of_det_coordChangeL_pos_of_neg
    (hι : Fintype.card ι = finrank ℝ F) (e e' : Trivialization F (π F E))
    [e.IsLinear ℝ] [e'.IsLinear ℝ] {s s' : Set B} (hs : IsPreconnected s)
    (hs' : IsPreconnected s') (hse : s ⊆ e.baseSet) (hse' : s' ⊆ e'.baseSet) {x y : B}
    (hx : x ∈ s) (hx' : x ∈ s') (hy : y ∈ s) (hy' : y ∈ s')
    (hpos : 0 < LinearMap.det ((e.coordChangeL ℝ e' x).toLinearEquiv : F →ₗ[ℝ] F))
    (hneg : LinearMap.det ((e.coordChangeL ℝ e' y).toLinearEquiv : F →ₗ[ℝ] F) < 0) :
    IsEmpty (VectorBundleOrientation F E ι) := by
  refine ⟨fun o ↦ ?_⟩
  have h := o.mapOrientation_eq_of_isPreconnected hι e hs hse hx hy
  have h' := o.mapOrientation_eq_of_isPreconnected hι e' hs' hse' hx' hy'
  rw [Trivialization.mapOrientation_eq_map_coordChangeL e e' (hse hx) (hse' hx'),
    Trivialization.mapOrientation_eq_map_coordChangeL e e' (hse hy) (hse' hy'),
    (Orientation.map_eq_iff_det_pos_of_card_eq_finrank _ _ hι).2 hpos,
    (Orientation.map_eq_neg_iff_det_neg _ _ hι).2 hneg, h] at h'
  exact Module.Ray.ne_neg_self _ h'

/-- An orientation of the bundle from fibre orientations that are locally constant near each
point `b` when read in some trivialization `e b` of the atlas whose base set contains `b`. -/
def ofEventually (hι : Fintype.card ι = finrank ℝ F) (o : ∀ b, Orientation ℝ (E b) ι)
    (e : B → Trivialization F (π F E)) [∀ b, MemTrivializationAtlas (e b)]
    (he : ∀ b, b ∈ (e b).baseSet)
    (ho : ∀ b, ∀ᶠ x in 𝓝 b, ∀ hx : x ∈ (e b).baseSet,
      (e b).mapOrientation ι hx (o x) = (e b).mapOrientation ι (he b) (o b)) :
    VectorBundleOrientation F E ι where
  toFun := o
  eventually_mapOrientation_eq' b :=
    (e b).eventually_mapOrientation_eq_of_eventually hι (trivializationAt F E b) (he b)
      (FiberBundle.mem_baseSet_trivializationAt' b) (ho b)

@[simp]
theorem coe_ofEventually (hι : Fintype.card ι = finrank ℝ F) (o : ∀ b, Orientation ℝ (E b) ι)
    (e : B → Trivialization F (π F E)) [∀ b, MemTrivializationAtlas (e b)]
    (he : ∀ b, b ∈ (e b).baseSet) (ho) : ⇑(ofEventually hι o e he ho) = o :=
  (rfl)

/-- Over a preconnected base, two orientations of a bundle of rank `card ι` either agree or are
opposite. -/
theorem eq_or_eq_neg [PreconnectedSpace B] (hι : Fintype.card ι = finrank ℝ F)
    (o o' : VectorBundleOrientation F E ι) : o = o' ∨ o = -o' := by
  -- Read in a trivialization, the fibre orientations are orientations of `F`, whose rank is
  -- `card ι`, so they are equal or opposite.
  have hfib (b : B) : o b = o' b ∨ o b = -o' b := by
    have hb := FiberBundle.mem_baseSet_trivializationAt' (F := F) (E := E) b
    have hinj := ((trivializationAt F E b).mapOrientation ι hb).injective
    rcases Orientation.eq_or_eq_neg_of_card_eq_finrank
        (((trivializationAt F E b).mapOrientation ι hb) (o b))
        (((trivializationAt F E b).mapOrientation ι hb) (o' b)) hι with h | h
    · exact .inl (hinj h)
    · exact .inr (hinj (by rwa [Trivialization.mapOrientation_neg]))
  rcases isClopen_iff.1 (o.isClopen_setOf_eq o') with h | h
  · right
    ext b
    exact (hfib b).resolve_left fun h' ↦ (h.subset h' : b ∈ (∅ : Set B))
  · left
    ext b
    exact (h.symm.subset (mem_univ b) : o b = o' b)

end Fintype

/-- Over a preconnected base, an orientation of a trivial bundle is the constant orientation given
by its value at any point. -/
theorem eq_trivial [PreconnectedSpace B]
    (o : VectorBundleOrientation F (Bundle.Trivial B F) ι) (b : B) : o = trivial B (o b) :=
  ext fun x ↦ o.apply_eq_of_isPreconnected (trivial B (o b)) isPreconnected_univ (mem_univ b)
    (mem_univ x) (trivial_apply _ b).symm

end VectorBundleOrientation

end TauCeti
