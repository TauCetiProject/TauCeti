/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Coset.Defs
public import TauCeti.Topology.Homotopy.HomotopyGroup.LoopSpace
public import TauCeti.Topology.Homotopy.HurewiczFibration.Transport
public import TauCeti.Topology.Homotopy.MappingPath.Homotopy
public import TauCeti.Topology.Homotopy.MappingPath.Lift
public import TauCeti.Topology.Homotopy.MappingPath.LiftingFunction
public import TauCeti.Topology.Homotopy.MappingPath.Loop
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.Topology.Homotopy.MappingPath.PathFibration
import TauCeti.Topology.UnitInterval.Contractible

/-!
# Transport of homotopy fibres along paths in the base

Let `f : B → K` be a continuous map. The homotopy fibre of `f` over `k` is the mapping-path fibre
`MappingPathFiber f k`, of the pairs `(x, γ)` of a point `x` of `B` and a path `γ` from `f x` to
`k`. A path `ω` from `k` to `k'` gives the **transport** `TauCeti.MappingPathFiber.transport f ω`
to the homotopy fibre over `k'`, `(x, γ) ↦ (x, γ.trans ω)`.

Transport keeps the source point `x`, and so do the homotopies describing its dependence on the
path: transport depends only on the path-homotopy class of `ω`, is the identity for a constant path
and is compatible with concatenation, up to homotopies over `B`. Hence transport along `ω` is a
fibre homotopy equivalence over `B`, with inverse the transport along `ω.symm`.

The homotopy fibres of `f` are the fibres of the endpoint fibration `MappingPathSpace f → K`, and
transport is the transport of that Hurewicz fibration for its explicit lifting function
(`TauCeti.MappingPathFiber.endpointHomeomorph_transport`). The general theory of
`TauCeti.LiftingFunction.transport` gives the same laws up to homotopies that may move the source
point; the versions here fix it. If `f` is itself a Hurewicz fibration, the transport of its
ordinary fibres agrees with the transport of its homotopy fibres, along the inclusion by constant
paths (`TauCeti.LiftingFunction.ofFiber_comp_transport_homotopic`). This comparison holds only up to
free homotopy, because transport in the ordinary fibres moves the source point. The counterpart for
loops acting on the Moore-path model of the homotopy fibre is
`TauCeti.LiftingFunction.actLoop_comp_preimageFiberIncl_homotopic`.

Transport commutes with the map of homotopy fibres induced by a square, strictly for a commutative
square and up to homotopy for a square commuting up to a chosen homotopy. These homotopies again fix
the source point.

On path components transport is usually not the identity. For the inclusion of a point `k`, where
the homotopy fibre is the loop space `Ω K k`, transport along a loop `ω` takes the class of
`γ` in `π₁(K, k)` to the class of `γ.trans ω`. This is left multiplication by the class of `ω` in
Mathlib's convention, where `p * q` is `q` followed by `p`. For any `f`, transport along a loop `ω`
at `f x` fixes the path component of `x` with the constant path exactly when the class of `ω` is in
the image of `π₁(B, x)`.

## Main definitions

* `TauCeti.MappingPathFiber.transport f ω`: the map `(x, γ) ↦ (x, γ.trans ω)`.
* `TauCeti.MappingPathFiber.Lift.transport l ω`: the transport of a lift `l` to the homotopy fibre
  of a map to the source of `f`. It respects homotopies of lifts and of paths, constant paths and
  concatenation (`TauCeti.MappingPathFiber.Lift.Homotopic.transport`,
  `TauCeti.MappingPathFiber.Lift.homotopic_transport_refl`,
  `TauCeti.MappingPathFiber.Lift.homotopic_transport_trans`).
* `TauCeti.MappingPathFiber.transportEquiv f ω`: transport as a fibre homotopy equivalence over
  the source of `f`.
* `TauCeti.MappingPathFiber.transportHomotopyEquiv f ω`: the underlying homotopy equivalence.

## Main results

* `TauCeti.MappingPathFiber.transport_homotopicWith`,
  `TauCeti.MappingPathFiber.transport_refl_homotopicWith`,
  `TauCeti.MappingPathFiber.transport_trans_homotopicWith`: dependence on the path.
* `TauCeti.MappingPathFiber.map_comp_transport`,
  `ContinuousMap.Homotopy.mappingPathFiberMap_comp_transport_homotopicWith`,
  `ContinuousMap.Homotopy.mappingPathFiberSqMap_comp_transport_homotopicWith`: naturality.
* `ContinuousMap.Homotopy.transport_comp_mappingPathFiberMap_comp_map_homotopicWith`: homotopic maps
  of the target induce the same map of homotopy fibres, up to transport along the tracks.
* `TauCeti.MappingPathFiber.exists_map_comp_homotopic_id`,
  `TauCeti.MappingPathFiber.exists_comp_map_homotopic_id`: homotopy retractions of the source and of
  the target induce homotopy retractions of homotopy fibres.
* `TauCeti.MappingPathFiber.zerothHomotopyLoopSpaceEquivFundamentalGroup_transport`: transport of
  loop spaces takes the class of `γ` to the class of `γ.trans ω`, which is left multiplication on
  `π₁` in Mathlib's convention.
* `TauCeti.MappingPathFiber.joined_transport_toPath_ofFiber`: every point is joined to the
  transport of a constant path.
* `TauCeti.MappingPathFiber.joined_mk_iff_mem_range`: when two points of the homotopy fibre with the
  same source point are in one path component.
* `TauCeti.MappingPathFiber.joined_transport_mk_iff`,
  `TauCeti.MappingPathFiber.joined_transport_mk_refl_iff`: the loops whose transport fixes a given
  path component, and the component of a constant path.
* `TauCeti.MappingPathFiber.quotientRangeEquivZerothHomotopy`: for a path-connected source, the path
  components of the homotopy fibre are the left cosets of the image of `π₁(B, x)` in `π₁(K, k)`.
* `TauCeti.MappingPathFiber.pathConnectedSpace_iff_surjective_mapOfEq`: for a path-connected source,
  the homotopy fibre is path-connected exactly when the map is surjective on `π₁`.

## References

* A. Hatcher, *Algebraic Topology*, Proposition 4.61.
* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter I.7.
-/

public noncomputable section

open unitInterval Topology.Homotopy
open scoped ContinuousMap

universe u v u' v'

namespace TauCeti.MappingPathFiber

variable {B : Type u} {K : Type v} [TopologicalSpace B] [TopologicalSpace K] (f : C(B, K))
  {k k' k'' : K}

/-- **Reparametrizing the paths is a homotopy over the source.** Let `g₀` and `g₁` be maps to the
mapping-path fibre with the same source points, such that the paths of `g₁` are those of `g₀`
reparametrized by a fixed map `r` of the unit interval preserving its ends. Then `g₀` and `g₁` are
homotopic through maps with the same source points. -/
theorem homotopicWith_of_reparam {A : Type*} [TopologicalSpace A] {p : C(A, B)}
    {g₀ g₁ : C(A, MappingPathFiber f k)} (h₀ : (proj f k).comp g₀ = p)
    (h₁ : (proj f k).comp g₁ = p) {r : I → I} (hr : Continuous r) (hr₀ : r 0 = 0) (hr₁ : r 1 = 1)
    (h : ∀ a t, toPath f k (g₁ a) t = toPath f k (g₀ a) (r t)) :
    g₀.HomotopicWith g₁ fun g ↦ (proj f k).comp g = p := by
  let P (q : I × A) : Path (f (g₀ q.2).val.1) k :=
    (Path.Homotopy.reparam (toPath f k (g₀ q.2)) r hr hr₀ hr₁).eval q.1
  have hP : Continuous ↿P :=
    Path.reparamHomotopy_continuous_family (fun q : I × A ↦ toPath f k (g₀ q.2))
      (by simp only [Function.HasUncurry.uncurry, coe_toPath]; fun_prop)
      continuous_fst hr hr₀ hr₁
  exact ⟨{
    toFun q := ⟨((g₀ q.2).val.1, (P q).toContinuousMap), (P q).source, (P q).target⟩
    continuous_toFun := by
      refine Continuous.subtype_mk (Continuous.prodMk (by fun_prop) ?_) _
      exact ContinuousMap.continuous_of_continuous_uncurry _ hP
    map_zero_left a := ext f k (by simp) fun t ↦ by simp [P]
    map_one_left a := by
      refine ext f k ?_ fun t ↦ ?_
      · simpa using (DFunLike.congr_fun (h₀.trans h₁.symm) a)
      · simp only [h, coe_toPath]
        simp [P]
    prop' s := by
      rw [← h₀]
      ext a
      simp }⟩

/-! ### Transport -/

/-- **Transport of homotopy fibres** along a path `ω` from `k` to `k'`: the map from the homotopy
fibre of `f` over `k` to the one over `k'` sending `(x, γ)` to `(x, γ.trans ω)`. -/
def transport (ω : Path k k') : C(MappingPathFiber f k, MappingPathFiber f k') :=
  (transPath f k k').comp ((ContinuousMap.id _).prodMk (.const _ ω))

@[simp]
theorem transport_apply (ω : Path k k') (q : MappingPathFiber f k) :
    transport f ω q = transPath f k k' (q, ω) :=
  (rfl)

/-- The path of the transport of `q` is the path of `q` followed by `ω`. -/
theorem toPath_transport_apply (ω : Path k k') (q : MappingPathFiber f k) (t : I) :
    toPath f k' (transport f ω q) t = (toPath f k q).trans ω t := by
  rw [coe_toPath, transport_apply, transPath_val_snd, Path.coe_toContinuousMap]

/-- Transport keeps the source point. -/
@[simp]
theorem proj_comp_transport (ω : Path k k') : (proj f k').comp (transport f ω) = proj f k := by
  ext q
  simp

/-- Transport of homotopy fibres is transport in the fibres of the endpoint fibration of the
mapping-path replacement of `f`, for its explicit lifting function. -/
theorem endpointHomeomorph_transport (ω : Path k k') (q : MappingPathFiber f k) :
    (endpointHomeomorph f k' (transport f ω q)).val =
      ((MappingPathSpace.endpointLiftingFunction f).transport ω
        ⟨(endpointHomeomorph f k q).val, (endpointHomeomorph f k q).property⟩).val := by
  rw [LiftingFunction.transport_apply_coe]
  refine Subtype.ext (Prod.ext (by simp) (ContinuousMap.ext fun t ↦ ?_))
  rw [MappingPathSpace.endpointLiftingFunction_lift_val_snd, endpointHomeomorph_val,
    transport_apply, transPath_val_snd, endpointHomeomorph_val, Path.coe_toContinuousMap,
    Path.trans_apply]
  simp only [Set.Icc.coe_one]
  have ht := t.property
  split_ifs with h₁ h₂ h₂
  · rw [Set.IccExtend_of_mem _ _ ⟨by linarith [ht.1], by linarith⟩, coe_toPath]
    exact congrArg _ (Subtype.ext (by ring))
  · exact absurd (by linarith) h₂
  · exact absurd (by linarith) h₁
  · rw [Set.IccExtend_of_mem _ _ ⟨by linarith, by linarith [ht.2]⟩, Path.coe_toContinuousMap]
    exact congrArg _ (Subtype.ext (by ring))

/-! ### Dependence on the path -/

/-- Homotopic paths have homotopic transports, over the source of `f`. -/
theorem transport_homotopicWith {ω ω' : Path k k'} (h : ω.Homotopic ω') :
    (transport f ω).HomotopicWith (transport f ω') fun g ↦ (proj f k').comp g = proj f k := by
  obtain ⟨F⟩ := h
  have hF : Continuous F.eval := Path.continuous_uncurry_iff.mp F.continuous
  exact ⟨{
    toFun q := transPath f k k' (q.2, F.eval q.1)
    continuous_toFun := by fun_prop
    map_zero_left q := by simp
    map_one_left q := by simp
    prop' s := by ext q; simp }⟩

/-- Transport along a constant path is homotopic to the identity, over the source of `f`. -/
theorem transport_refl_homotopicWith (k : K) :
    (transport f (Path.refl k)).HomotopicWith (.id _) fun g ↦ (proj f k).comp g = proj f k :=
  .symm <| homotopicWith_of_reparam f (ContinuousMap.comp_id _) (proj_comp_transport f _)
    (r := fun t ↦ ⟨_, Path.Homotopy.transReflReparamAux_mem_I t⟩) (by fun_prop)
    (Subtype.ext Path.Homotopy.transReflReparamAux_zero)
    (Subtype.ext Path.Homotopy.transReflReparamAux_one) fun q t ↦
      (toPath_transport_apply f _ q t).trans
        (DFunLike.congr_fun (Path.Homotopy.trans_refl_reparam (toPath f k q)) t)

/-- Transport along a concatenation is homotopic to the composite of the transports, over the
source of `f`. -/
theorem transport_trans_homotopicWith (ω : Path k k') (ω' : Path k' k'') :
    (transport f (ω.trans ω')).HomotopicWith ((transport f ω').comp (transport f ω))
      fun g ↦ (proj f k'').comp g = proj f k :=
  homotopicWith_of_reparam f (proj_comp_transport f _)
    (by rw [← ContinuousMap.comp_assoc, proj_comp_transport, proj_comp_transport])
    Path.continuous_transAssocReparam Path.transAssocReparam_zero Path.transAssocReparam_one
    fun q t ↦ by
      simpa [Path.trans_apply] using
        DFunLike.congr_fun (Path.Homotopy.trans_assoc_reparam (toPath f k q) ω ω') t

/-- Transport along `ω` followed by transport along `ω.symm` is homotopic to the identity, over
the source of `f`. -/
theorem transport_symm_comp_transport_homotopicWith (ω : Path k k') :
    ((transport f ω.symm).comp (transport f ω)).HomotopicWith (.id _)
      fun g ↦ (proj f k).comp g = proj f k :=
  (transport_trans_homotopicWith f ω ω.symm).symm.trans <|
    (transport_homotopicWith f ⟨(Path.Homotopy.reflTransSymm ω).symm⟩).trans
      (transport_refl_homotopicWith f k)

/-! ### Lifts -/

namespace Lift

variable {f} {X : Type*} [TopologicalSpace X] {c : C(X, B)}

/-- Transport along `ω` of a lift of `c : X → B` to the homotopy fibre of `f` over `k`. -/
def transport (l : Lift f k c) (ω : Path k k') : Lift f k' c :=
  ⟨(MappingPathFiber.transport f ω).comp l.val, by
    rw [← ContinuousMap.comp_assoc, proj_comp_transport, l.property]⟩

@[simp]
theorem val_transport (l : Lift f k c) (ω : Path k k') :
    (l.transport ω).val = (MappingPathFiber.transport f ω).comp l.val :=
  (rfl)

/-- The path of the transport of a lift is the path of the lift followed by `ω`. -/
@[simp]
theorem path_transport (l : Lift f k c) (ω : Path k k') (x : X) :
    (l.transport ω).path x = (l.path x).trans ω := by
  ext t
  rw [path_apply, val_transport, ContinuousMap.comp_apply, transport_apply, transPath_val_snd,
    Path.coe_toContinuousMap, Path.trans_apply, Path.trans_apply]
  simp only [path_apply, coe_toPath]

/-- The nullhomotopy of the transport of a lift is the nullhomotopy of the lift followed by the
homotopy of constant maps along `ω`. -/
@[simp]
theorem liftEquivHomotopy_transport (l : Lift f k c) (ω : Path k k') :
    liftEquivHomotopy f k' c (l.transport ω) =
      (liftEquivHomotopy f k c l).trans
        (ContinuousMap.Homotopy.evalAtEquiv.symm (.const X ω)) := by
  ext ⟨t, x⟩
  rw [liftEquivHomotopy_apply, path_transport, ContinuousMap.Homotopy.trans_apply,
    Path.trans_apply]
  split_ifs <;> simp

/-- Restricting a lift along `g` commutes with transport. -/
@[simp]
theorem transport_comp {X' : Type*} [TopologicalSpace X'] (l : Lift f k c) (ω : Path k k')
    (g : C(X', X)) : (l.transport ω).comp g = (l.comp g).transport ω :=
  ext fun x ↦ by simp

/-- Transport of homotopic lifts along homotopic paths gives homotopic lifts. -/
theorem Homotopic.transport {l₀ l₁ : Lift f k c} {ω ω' : Path k k'} (hl : l₀.Homotopic l₁)
    (hω : ω.Homotopic ω') : (l₀.transport ω).Homotopic (l₁.transport ω') := by
  have h : (l₀.transport ω).Homotopic (l₁.transport ω) := homotopic_iff.2 <| by
    simpa using ContinuousMap.Homotopy.Homotopic.hcomp (homotopic_iff.1 hl) (.refl _)
  exact h.trans (.of_homotopicWith (transport_homotopicWith f hω) (val_transport _ _).symm
    (val_transport _ _).symm)

/-- Transport of a lift along a constant path is homotopic to the lift. -/
theorem homotopic_transport_refl (l : Lift f k c) : (l.transport (Path.refl k)).Homotopic l :=
  .of_homotopicWith (transport_refl_homotopicWith f k) (val_transport _ _).symm
    (ContinuousMap.id_comp _)

/-- Transport of a lift along a concatenation is homotopic to transport along the two paths in
turn. -/
theorem homotopic_transport_trans (l : Lift f k c) (ω : Path k k') (ω' : Path k' k'') :
    (l.transport (ω.trans ω')).Homotopic ((l.transport ω).transport ω') :=
  .of_homotopicWith (transport_trans_homotopicWith f ω ω') (val_transport _ _).symm (by
    rw [val_transport, val_transport, ContinuousMap.comp_assoc])

end Lift

/-! ### Transport as an equivalence -/

/-- **Transport is a fibre homotopy equivalence** over the source of `f`, with inverse the
transport along the reversed path. -/
def transportEquiv (ω : Path k k') : FiberHomotopyEquiv (proj f k) (proj f k') where
  toFun := transport f ω
  invFun := transport f ω.symm
  comp_toFun := proj_comp_transport f ω
  comp_invFun := proj_comp_transport f ω.symm
  left_inv := transport_symm_comp_transport_homotopicWith f ω
  right_inv := by simpa using transport_symm_comp_transport_homotopicWith f ω.symm

@[simp]
theorem transportEquiv_toFun (ω : Path k k') : (transportEquiv f ω).toFun = transport f ω :=
  (rfl)

@[simp]
theorem transportEquiv_invFun (ω : Path k k') :
    (transportEquiv f ω).invFun = transport f ω.symm :=
  (rfl)

/-- The homotopy fibres of `f` over the ends of a path in the base are homotopy equivalent, by
transport along the path. -/
def transportHomotopyEquiv (ω : Path k k') : MappingPathFiber f k ≃ₕ MappingPathFiber f k' :=
  (transportEquiv f ω).toHomotopyEquiv

/-- The underlying map of `transportHomotopyEquiv f ω` is `transport f ω`. -/
@[simp]
theorem transportHomotopyEquiv_toFun (ω : Path k k') :
    (transportHomotopyEquiv f ω).toFun = transport f ω :=
  ContinuousMap.ext (FiberHomotopyEquiv.toHomotopyEquiv_apply _)

theorem transportHomotopyEquiv_apply (ω : Path k k') (q : MappingPathFiber f k) :
    transportHomotopyEquiv f ω q = transport f ω q :=
  FiberHomotopyEquiv.toHomotopyEquiv_apply _ q

@[simp]
theorem transportHomotopyEquiv_symm_apply (ω : Path k k') (q : MappingPathFiber f k') :
    (transportHomotopyEquiv f ω).symm q = transport f ω.symm q :=
  FiberHomotopyEquiv.toHomotopyEquiv_symm_apply _ q

/-! ### Naturality -/

/-- Transport commutes with the map of homotopy fibres induced by a commutative square. -/
theorem map_comp_transport {B' : Type u'} {K' : Type v'} [TopologicalSpace B']
    [TopologicalSpace K'] {f' : C(B', K')} (a : C(B, B')) (c : C(K, K'))
    (h : c.comp f = f'.comp a) (ω : Path k k') :
    (map a c h rfl).comp (transport f ω) =
      (transport f' (ω.map c.continuous)).comp (map a c h rfl) := by
  refine ContinuousMap.ext fun q ↦ ext f' _ (by simp) fun t ↦ ?_
  simp only [ContinuousMap.comp_apply, coe_toPath, transport_apply, map_val, transPath_val_snd,
    Path.coe_toContinuousMap, Path.trans_apply]
  split_ifs <;> simp

end TauCeti.MappingPathFiber

namespace ContinuousMap.Homotopy

open TauCeti TauCeti.MappingPathFiber

/-- Transport commutes with the comparison of the homotopy fibres of homotopic maps, up to
homotopy over their common source. -/
theorem mappingPathFiberMap_comp_transport_homotopicWith {B : Type u} {K : Type v}
    [TopologicalSpace B] [TopologicalSpace K] {f g : C(B, K)} (H : f.Homotopy g) {k k' : K}
    (ω : Path k k') :
    ((H.mappingPathFiberMap k').comp (transport f ω)).HomotopicWith
      ((transport g ω).comp (H.mappingPathFiberMap k)) fun a ↦ (proj g k').comp a = proj f k :=
  homotopicWith_of_reparam g
    (by rw [← ContinuousMap.comp_assoc, proj_comp_mappingPathFiberMap, proj_comp_transport])
    (by rw [← ContinuousMap.comp_assoc, proj_comp_transport, proj_comp_mappingPathFiberMap])
    Path.continuous_transAssocReparam Path.transAssocReparam_zero Path.transAssocReparam_one
    fun q t ↦ by
      simpa [Path.trans_apply] using DFunLike.congr_fun
        (Path.Homotopy.trans_assoc_reparam (H.evalAt q.val.1).symm (toPath f k q) ω) t

/-- Transport commutes with the map of homotopy fibres induced by a square commuting up to a
chosen homotopy, up to homotopy over the source of the target map. -/
theorem mappingPathFiberSqMap_comp_transport_homotopicWith {E : Type u} {B : Type v} {E' : Type u'}
    {B' : Type v'} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace E']
    [TopologicalSpace B'] {α : C(E', E)} {p : C(E, B)} {p' : C(E', B')} {h : C(B', B)}
    (H : (p.comp α).Homotopy (h.comp p')) {b₀ b₁ : B'} (ω : Path b₀ b₁) :
    ((H.mappingPathFiberSqMap b₁).comp (transport p' ω)).HomotopicWith
      ((transport p (ω.map h.continuous)).comp (H.mappingPathFiberSqMap b₀))
      fun a ↦ (proj p (h b₁)).comp a = α.comp (proj p' b₀) :=
  homotopicWith_of_reparam p
    (by rw [← ContinuousMap.comp_assoc, proj_comp_mappingPathFiberSqMap, ContinuousMap.comp_assoc,
      proj_comp_transport])
    (by rw [← ContinuousMap.comp_assoc, proj_comp_transport, proj_comp_mappingPathFiberSqMap])
    Path.continuous_transAssocReparam Path.transAssocReparam_zero Path.transAssocReparam_one
    fun q t ↦ by
      simpa [Path.trans_apply, apply_dite h] using DFunLike.congr_fun
        (Path.Homotopy.trans_assoc_reparam (H.evalAt q.val.1)
          ((toPath p' b₀ q).map h.continuous) (ω.map h.continuous)) t

/-- **Homotopic maps of the target induce the same map of homotopy fibres, up to transport.** Let
`H` be a homotopy between `a c : K → K'`. The map from the homotopy fibre of `f` over `k` to that of
`c ∘ f` over `c k` which applies `a` to the paths, prepends the reversed track of `H` at the source
point and appends the track of `H` at `k` is homotopic, over the source of `f`, to the map which
applies `c` to the paths. -/
theorem transport_comp_mappingPathFiberMap_comp_map_homotopicWith {B : Type u} {K : Type v}
    {K' : Type v'} [TopologicalSpace B] [TopologicalSpace K] [TopologicalSpace K'] {a c : C(K, K')}
    (H : a.Homotopy c) (f : C(B, K)) (k : K) :
    (((transport (c.comp f) (H.evalAt k)).comp
        ((H.compContinuousMap f).mappingPathFiberMap (a k))).comp
      (map (.id B) a (ContinuousMap.comp_id _).symm rfl)).HomotopicWith
      (map (.id B) c (ContinuousMap.comp_id _).symm rfl)
      fun m ↦ (proj (c.comp f) (c k)).comp m = proj f k := by
  -- The paths on the left are the images of the path along three sides of the unit square, under
  -- the maps `(s, t) ↦ H (s, γ t)`; those on the right are the images of the fourth side.
  let e : Path (0 : I) 1 := ⟨.id I, rfl, rfl⟩
  have he (t : I) : e t = t := rfl -- the definition of `e`
  let side (s : I) : Path (s, (0 : I)) (s, 1) := (Path.refl s).prod e
  let base (t : I) : Path ((0 : I), t) (1, t) := e.prod (.refl t)
  obtain ⟨P⟩ : (((base 0).symm.trans (side 0)).trans (base 1)).Homotopic (side 1) :=
    SimplyConnectedSpace.paths_homotopic _ _
  have hL (q : MappingPathFiber f k) (t : I) :
      ((transport (c.comp f) (H.evalAt k)) ((H.compContinuousMap f).mappingPathFiberMap (a k)
        (map (.id B) a (ContinuousMap.comp_id _).symm rfl q))).val.2 t =
      (((H.evalAt (f q.val.1)).symm.trans ((toPath f k q).map a.continuous)).trans
        (H.evalAt k)) t := by
    simp only [transport_apply, transPath_val_snd, Path.coe_toContinuousMap, Path.trans_apply,
      coe_toPath, mappingPathFiberMap_val_snd]
    split_ifs <;> simp
  refine ⟨{
    toFun z := ⟨(z.2.val.1, ⟨fun t ↦ H ((P (z.1, t)).1, z.2.val.2 (P (z.1, t)).2), by fun_prop⟩),
      by simp [z.2.property.1], by simp [z.2.property.2]⟩
    continuous_toFun := by
      refine (continuous_subtypeVal.fst.comp continuous_snd |>.prodMk ?_).subtype_mk _
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      simp only [Function.uncurry_def, ContinuousMap.coe_mk]
      fun_prop
    map_zero_left q := by
      refine Subtype.ext (Prod.ext (by simp) (ContinuousMap.ext fun t ↦ ?_))
      refine Eq.trans ?_ (hL q t).symm
      simp only [side, base, P.apply_zero, Path.coe_toContinuousMap, ContinuousMap.coe_mk]
      simp only [Path.trans_apply]
      split_ifs <;> simp [he, q.property.1, q.property.2]
    map_one_left q := Subtype.ext <| Prod.ext (by simp) <| ContinuousMap.ext fun t ↦ by
      simp [side, he]
    prop' s := by ext q; simp }⟩

end ContinuousMap.Homotopy

namespace TauCeti.MappingPathFiber

variable {B : Type u} {K : Type v} [TopologicalSpace B] [TopologicalSpace K]

/-! ### Homotopy retracts -/

variable {U : Type*} [TopologicalSpace U]

/-- **A homotopy retraction of the source is one of homotopy fibres.** If `s ∘ j ≃ id` for maps
`j : B → U` and `s : U → B`, then the map from the homotopy fibre of `f ∘ s` to that of `f` induced
by `s` has a right inverse up to homotopy. -/
theorem exists_map_comp_homotopic_id {j : C(B, U)} {s : C(U, B)} (h : (s.comp j).Homotopic (.id B))
    (f : C(B, K)) (k : K) :
    ∃ u : C(MappingPathFiber f k, MappingPathFiber (f.comp s) k),
      ((map s (.id K) (ContinuousMap.id_comp _) (ContinuousMap.id_apply k)).comp u).Homotopic
        (.id _) := by
  -- Lift the homotopy from `s ∘ j` to the identity along the source projection.
  obtain ⟨Ψ, hΨ, hΨj⟩ := ((isHurewiczFibration_proj f k).hasHomotopyLiftingProperty
    _).exists_homotopic_comp_eq (.id _) (g := (s.comp j).comp (proj f k))
      (h.symm.comp (.refl (proj f k)))
  let e := compPullbackHomeomorph f k s
  let u : C(MappingPathFiber f k, MappingPathFiber (f.comp s) k) :=
    ⟨fun q ↦ e.symm ⟨(Ψ q, j (proj f k q)), DFunLike.congr_fun hΨj q⟩,
      e.symm.continuous.comp (by fun_prop)⟩
  have hu : (map s (.id K) (ContinuousMap.id_comp _) (ContinuousMap.id_apply k)).comp u = Ψ := by
    refine ContinuousMap.ext fun q ↦ Subtype.ext <| Prod.ext ?_ ?_
    · simpa [u, e] using (DFunLike.congr_fun hΨj q).symm
    · simp [u, e]
  exact ⟨u, hu ▸ hΨ.symm⟩

/-- **A homotopy retraction of the target is one of homotopy fibres.** If `r ∘ i ≃ id` for maps
`i : K → U` and `r : U → K`, then the map from the homotopy fibre of `f` to that of `i ∘ f` induced
by `i` has a left inverse up to homotopy. -/
theorem exists_comp_map_homotopic_id {i : C(K, U)} {r : C(U, K)} (h : (r.comp i).Homotopic (.id K))
    (f : C(B, K)) (k : K) :
    ∃ v : C(MappingPathFiber (i.comp f) (i k), MappingPathFiber f k),
      (v.comp (map (.id B) i (ContinuousMap.comp_id _).symm rfl)).Homotopic (.id _) := by
  obtain ⟨H⟩ := h
  -- Apply `r`, prepend and append the tracks of the homotopy, and forget the identity of `K`.
  let ρ : C(MappingPathFiber (i.comp f) (i k), MappingPathFiber ((r.comp i).comp f) (r.comp i k)) :=
    map (.id B) r (ContinuousMap.comp_id _).symm rfl
  let ε : C(MappingPathFiber ((ContinuousMap.id K).comp f) (ContinuousMap.id K k),
      MappingPathFiber f k) := map (.id B) (.id K) (by simp) rfl
  obtain ⟨G⟩ := H.transport_comp_mappingPathFiberMap_comp_map_homotopicWith f k
  refine ⟨(ε.comp ((transport _ (H.evalAt k)).comp
    ((H.compContinuousMap f).mappingPathFiberMap _))).comp ρ, ?_⟩
  have hρ : ρ.comp (map (.id B) i (ContinuousMap.comp_id _).symm rfl) =
      map (.id B) (r.comp i) (ContinuousMap.comp_id _).symm rfl :=
    ContinuousMap.ext fun q ↦ Subtype.ext (by simp [ρ, ContinuousMap.comp_assoc])
  have hε : ε.comp (map (.id B) (.id K) (ContinuousMap.comp_id _).symm rfl) = .id _ :=
    (map_comp _ _ _ _ _ _ _ _).trans map_id
  rw [ContinuousMap.comp_assoc, hρ, ContinuousMap.comp_assoc, ← hε]
  exact (ContinuousMap.Homotopic.refl ε).comp ⟨G.toHomotopy⟩

end TauCeti.MappingPathFiber

namespace TauCeti

/-- **The two transports of a fibration agree.** For a map `p` with a lifting function `Λ`,
transporting in the ordinary fibres of `p` and then including by constant paths is homotopic to
including and then transporting in the homotopy fibres of `p`. -/
theorem LiftingFunction.ofFiber_comp_transport_homotopic {E : Type u} {B : Type v}
    [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)} (Λ : LiftingFunction p) {b₀ b₁ : B}
    (γ : Path b₀ b₁) :
    ((MappingPathFiber.ofFiber p b₁).comp (Λ.transport γ)).Homotopic
      ((MappingPathFiber.transport p γ).comp (MappingPathFiber.ofFiber p b₀)) := by
  let e (b : B) := MappingPathFiber.endpointHomeomorph p b
  -- Naturality of transport for the inclusion of `E` in its mapping-path replacement, over `B`.
  have h := (MappingPathSpace.endpointLiftingFunction p).transport_comp_homotopic Λ
    (g := MappingPathSpace.incl p) (f := .id B)
    (fun x ↦ DFunLike.congr_fun (MappingPathSpace.endpoint_comp_incl p) x) γ
    (g₀ := .comp ⟨e b₀, (e b₀).continuous⟩ (MappingPathFiber.ofFiber p b₀))
    (g₁ := .comp ⟨e b₁, (e b₁).continuous⟩ (MappingPathFiber.ofFiber p b₁))
    (MappingPathFiber.endpointHomeomorph_ofFiber_val p b₀)
    (MappingPathFiber.endpointHomeomorph_ofFiber_val p b₁)
  have hγ : γ.map (ContinuousMap.id B).continuous = γ := Path.map_id γ
  rw [hγ] at h
  -- Undo the identification of the homotopy fibre over `b₁` with the endpoint fibre.
  convert (ContinuousMap.Homotopic.refl ⟨(e b₁).symm, (e b₁).symm.continuous⟩).comp h.symm using 1
  · ext x : 1
    exact ((e b₁).symm_apply_apply _).symm
  · ext x : 1
    refine (e b₁).eq_symm_apply.mpr (Subtype.ext ?_)
    exact MappingPathFiber.endpointHomeomorph_transport p γ _

namespace MappingPathFiber

variable {B : Type u} {K : Type v} [TopologicalSpace B] [TopologicalSpace K] (f : C(B, K))
  {k k' : K}

/-! ### Path components -/

/-- Transport along `ω` takes `(x, γ)` to `(x, γ.trans ω)`. -/
theorem transport_mk {x : B} (γ : Path (f x) k) (ω : Path k k') :
    transport f ω ⟨(x, γ.toContinuousMap), γ.source, γ.target⟩ =
      ⟨(x, (γ.trans ω).toContinuousMap), Path.source _, Path.target _⟩ :=
  ext f k' (by simp) fun t ↦ (toPath_transport_apply f ω _ t).trans <|
    (congrArg (fun δ : Path (f x) k ↦ δ.trans ω t) (Path.ext (coe_toPath f k _))).trans
      (congrFun (coe_toPath f k' ⟨(x, (γ.trans ω).toContinuousMap), Path.source _, Path.target _⟩)
        t).symm

/-- Every point `q = (x, γ)` of the homotopy fibre is joined by a path to the transport along `γ` of
the point `x` of the fibre over `f x`, included by constant paths. -/
theorem joined_transport_toPath_ofFiber (q : MappingPathFiber f k) :
    Joined (transport f (toPath f k q) (ofFiber f (f q.val.1) ⟨q.val.1, rfl⟩)) q := by
  have h₁ : ofFiber f (f q.val.1) ⟨q.val.1, rfl⟩ =
      ⟨(q.val.1, (Path.refl (f q.val.1)).toContinuousMap), Path.source _, Path.target _⟩ :=
    Subtype.ext (ofFiber_val _ _ _)
  have h₂ : q = ⟨(q.val.1, (toPath f k q).toContinuousMap), Path.source _, Path.target _⟩ :=
    Subtype.ext (Prod.ext rfl (toContinuousMap_toPath f k q).symm)
  conv_rhs => rw [h₂]
  rw [h₁, transport_mk, joined_mk_iff]
  exact ⟨Path.refl _, by rw [Path.map_refl]⟩

/-- For paths `γ` and `γ'` from `f x` to `k`, the points `(x, γ)` and `(x, γ')` of the homotopy
fibre are joined by a path exactly when the class of the loop `γ · γ'⁻¹` at `f x` is in the image of
`π₁(B, x)`. -/
theorem joined_mk_iff_mem_range {x : B} (γ γ' : Path (f x) k) :
    Joined (⟨(x, γ.toContinuousMap), γ.source, γ.target⟩ : MappingPathFiber f k)
        ⟨(x, γ'.toContinuousMap), γ'.source, γ'.target⟩ ↔
      FundamentalGroup.fromPath (.mk (γ.trans γ'.symm)) ∈ (FundamentalGroup.map f x).range := by
  have key (ρ : Path x x) : γ.Homotopic ((ρ.map f.continuous).trans γ') ↔
      (Path.Homotopic.Quotient.mk (ρ.map f.continuous) : Path.Homotopic.Quotient _ _) =
        .mk (γ.trans γ'.symm) := by
    rw [← Path.Homotopic.Quotient.eq, Path.Homotopic.Quotient.mk_trans (ρ.map f.continuous),
      Path.Homotopic.Quotient.mk_trans γ, Path.Homotopic.Quotient.mk_symm]
    constructor <;> intro h <;> simp [h, Path.Homotopic.Quotient.trans_assoc]
  rw [joined_mk_iff]
  simp only [key]
  constructor
  · rintro ⟨ρ, hρ⟩
    exact ⟨FundamentalGroup.fromPath (.mk ρ), by rw [FundamentalGroup.map_fromPath, hρ]⟩
  · rintro ⟨g, hg⟩
    obtain ⟨ρ, rfl⟩ : ∃ ρ : Path x x, FundamentalGroup.fromPath (.mk ρ) = g :=
      ⟨_, _root_.FundamentalGroup.fromPath_mk_out g⟩
    rw [FundamentalGroup.map_fromPath] at hg
    exact ⟨ρ, by simpa using congrArg FundamentalGroup.toPath hg⟩

/-- **The loops whose transport fixes a path component.** Transport along a loop `ω` at `k` keeps
`(x, γ)` in its path component exactly when the class of the loop `γ · ω · γ⁻¹` at `f x` is in the
image of `π₁(B, x)`. -/
theorem joined_transport_mk_iff {x : B} (γ : Path (f x) k) (ω : Path k k) :
    Joined (transport f ω ⟨(x, γ.toContinuousMap), γ.source, γ.target⟩)
        ⟨(x, γ.toContinuousMap), γ.source, γ.target⟩ ↔
      FundamentalGroup.fromPath (.mk ((γ.trans ω).trans γ.symm)) ∈
        (FundamentalGroup.map f x).range := by
  rw [transport_mk, joined_mk_iff_mem_range]

/-- Transport along a loop `ω` at `f x` keeps the point `x` with the constant path in its path
component exactly when the class of `ω` is in the image of `π₁(B, x)`. -/
theorem joined_transport_mk_refl_iff (x : B) (ω : Path (f x) (f x)) :
    Joined (transport f ω ⟨(x, .const I (f x)), rfl, rfl⟩) ⟨(x, .const I (f x)), rfl, rfl⟩ ↔
      FundamentalGroup.fromPath (.mk ω) ∈ (FundamentalGroup.map f x).range := by
  refine (joined_transport_mk_iff f (Path.refl (f x)) ω).trans ?_
  simp

variable {f} in
/-- Let `f x = k`. For loops `ω` and `ω'` at `k`, the points `(x, ω)` and `(x, ω')` of the homotopy
fibre are joined by a path exactly when the classes of `ω` and `ω'` are in the same left coset of
the image of `π₁(B, x)`. The image acts on the right because of Mathlib's convention, where `p * q`
is `q` followed by `p` (`FundamentalGroup.mul_def`). -/
theorem joined_mk_cast_iff {x : B} (h : f x = k) (ω ω' : Path k k) :
    Joined (⟨(x, (ω.cast h rfl).toContinuousMap), Path.source _, Path.target _⟩ :
        MappingPathFiber f k)
      ⟨(x, (ω'.cast h rfl).toContinuousMap), Path.source _, Path.target _⟩ ↔
      (FundamentalGroup.fromPath (.mk ω) :
          FundamentalGroup K k ⧸ (FundamentalGroup.mapOfEq f h).range) =
        FundamentalGroup.fromPath (.mk ω') := by
  subst h
  -- By definition, `π₁` multiplies and inverts classes of loops by `Quotient.trans` and
  -- `Quotient.symm` (`FundamentalGroup.mul_def` and `FundamentalGroup.inv_def`).
  have hmul : (FundamentalGroup.fromPath (.mk ω'))⁻¹ * FundamentalGroup.fromPath (.mk ω) =
      FundamentalGroup.fromPath (.mk (ω.trans ω'.symm)) := by
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
    exact FundamentalGroup.mul_def
  refine (joined_mk_iff_mem_range f _ _).trans ?_
  rw [Path.cast_rfl_rfl, Path.cast_rfl_rfl, eq_comm, QuotientGroup.eq,
    FundamentalGroup.mapOfEq_rfl, hmul]

/-- **The path components of a homotopy fibre are cosets.** Let `f : B → K` be a map out of a
path-connected space, and `f x = k`. The path components of the homotopy fibre of `f` over `k` are
the left cosets of the image of `π₁(B, x)` in `π₁(K, k)`. The coset of the class of a loop `ω`
corresponds to the component of `(x, ω)`. -/
def quotientRangeEquivZerothHomotopy [PathConnectedSpace B] {x : B} (h : f x = k) :
    FundamentalGroup K k ⧸ (FundamentalGroup.mapOfEq f h).range ≃
      ZerothHomotopy (MappingPathFiber f k) :=
  .ofBijective (fun c ↦ ⟦⟨(x, (c.out.toPath.out.cast h rfl).toContinuousMap),
      Path.source _, Path.target _⟩⟧) <| by
    refine ⟨fun c c' hc ↦ by simpa using (joined_mk_cast_iff h _ _).1 (Quotient.exact hc),
      Quotient.ind fun q ↦ ?_⟩
    -- A path `ρ` from `x` to the point under `q` gives the loop `f(ρ)` followed by the path of `q`.
    let ρ : Path x q.val.1 := PathConnectedSpace.somePath x q.val.1
    let ω : Path k k := ((ρ.map f.continuous).trans (toPath f k q)).cast h.symm rfl
    refine ⟨(FundamentalGroup.fromPath (.mk ω) : FundamentalGroup K k), Quotient.sound ?_⟩
    refine ((joined_mk_cast_iff h _ ω).2 (by simp)).trans ?_
    have hq : q = ⟨(q.val.1, (toPath f k q).toContinuousMap), Path.source _, Path.target _⟩ :=
      Subtype.ext (Prod.ext rfl (toContinuousMap_toPath f k q).symm)
    have hω : ω.cast h rfl = (ρ.map f.continuous).trans (toPath f k q) := by
      ext
      simp only [ω, Path.cast_coe]
    rw [hq, hω]
    exact (joined_mk_iff f _ _).2 ⟨ρ, .refl _⟩

/-- The coset of the class of a loop `ω` corresponds to the path component of `(x, ω)`. -/
@[simp]
theorem quotientRangeEquivZerothHomotopy_mk [PathConnectedSpace B] {x : B} (h : f x = k)
    (ω : Path k k) :
    quotientRangeEquivZerothHomotopy f h (FundamentalGroup.fromPath (.mk ω)) =
      ⟦⟨(x, (ω.cast h rfl).toContinuousMap), Path.source _, Path.target _⟩⟧ := by
  rw [quotientRangeEquivZerothHomotopy]
  -- `rw` does not see that `Path.Homotopic.Quotient` is a quotient by definition, so
  -- `Equiv.ofBijective_apply` is applied as a term.
  refine (Equiv.ofBijective_apply _ _ _).trans
    (Quotient.sound ((joined_mk_cast_iff h _ _).2 ?_))
  simp

variable {f} in
/-- The homotopy fibre of a map `f` out of a path-connected space, over a point `k = f x`, is
path-connected exactly when `f` is surjective on fundamental groups. -/
theorem pathConnectedSpace_iff_surjective_mapOfEq [PathConnectedSpace B] {x : B} (h : f x = k) :
    PathConnectedSpace (MappingPathFiber f k) ↔
      Function.Surjective (FundamentalGroup.mapOfEq f h) := by
  rw [pathConnectedSpace_iff_zerothHomotopy, ← MonoidHom.range_eq_top,
    ← QuotientGroup.subsingleton_iff, (quotientRangeEquivZerothHomotopy f h).subsingleton_congr]
  exact ⟨And.right, fun h' ↦ ⟨(quotientRangeEquivZerothHomotopy f h).symm.nonempty, h'⟩⟩

/-- **Transport of a loop space is left multiplication on `π₁`.** For the inclusion of the point
`k`, whose homotopy fibre is the loop space `Ω K k`, transport along a loop `ω` acts on the path
components, identified with `π₁(K, k)`, by left multiplication by the class of `ω`. This is in
Mathlib's convention, where `p * q` is `q` followed by `p` (`FundamentalGroup.mul_def`): the class
of `γ` goes to the class of `γ.trans ω`. -/
theorem zerothHomotopyLoopSpaceEquivFundamentalGroup_transport (ω : Path k k)
    (q : MappingPathFiber (.const Unit k) k) :
    HomotopyGroup.zerothHomotopyLoopSpaceEquivFundamentalGroup
        (⟦mappingPathFiberConstHomeomorphLoopSpace k (transport _ ω q)⟧ : ZerothHomotopy (Ω K k)) =
      FundamentalGroup.fromPath (.mk ω) *
        HomotopyGroup.zerothHomotopyLoopSpaceEquivFundamentalGroup
          (⟦mappingPathFiberConstHomeomorphLoopSpace k q⟧ : ZerothHomotopy (Ω K k)) := by
  rw [transport_apply, mappingPathFiberConstHomeomorphPath_transPath,
    HomotopyGroup.zerothHomotopyLoopSpaceEquivFundamentalGroup_mk,
    HomotopyGroup.zerothHomotopyLoopSpaceEquivFundamentalGroup_mk, FundamentalGroup.mul_def,
    Path.Homotopic.Quotient.mk_trans]

end MappingPathFiber

end TauCeti
