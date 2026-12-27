/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.HomotopyGroup.LoopSpace
public import TauCeti.Topology.Homotopy.HurewiczFibration.Transport
public import TauCeti.Topology.Homotopy.MappingPath.Homotopy
public import TauCeti.Topology.Homotopy.MappingPath.Lift
public import TauCeti.Topology.Homotopy.MappingPath.LiftingFunction
public import TauCeti.Topology.Homotopy.MappingPath.Loop
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.Topology.Homotopy.MappingPath.PathFibration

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
* `TauCeti.MappingPathFiber.zerothHomotopyLoopSpaceEquivFundamentalGroup_transport`: transport of
  loop spaces takes the class of `γ` to the class of `γ.trans ω`, which is left multiplication on
  `π₁` in Mathlib's convention.
* `TauCeti.MappingPathFiber.joined_transport_toPath_ofFiber`: every point is joined to the
  transport of a constant path.
* `TauCeti.MappingPathFiber.joined_transport_mk_iff`,
  `TauCeti.MappingPathFiber.joined_transport_mk_refl_iff`: the loops whose transport fixes a given
  path component, and the component of a constant path.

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

end ContinuousMap.Homotopy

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

/-- **The loops whose transport fixes a path component.** Transport along a loop `ω` at `k` keeps
`(x, γ)` in its path component exactly when the class of the loop `γ · ω · γ⁻¹` at `f x` is in the
image of `π₁(B, x)`. -/
theorem joined_transport_mk_iff {x : B} (γ : Path (f x) k) (ω : Path k k) :
    Joined (transport f ω ⟨(x, γ.toContinuousMap), γ.source, γ.target⟩)
        ⟨(x, γ.toContinuousMap), γ.source, γ.target⟩ ↔
      FundamentalGroup.fromPath (.mk ((γ.trans ω).trans γ.symm)) ∈
        (FundamentalGroup.map f x).range := by
  have key (ρ : Path x x) : (γ.trans ω).Homotopic ((ρ.map f.continuous).trans γ) ↔
      (Path.Homotopic.Quotient.mk (ρ.map f.continuous) : Path.Homotopic.Quotient _ _) =
        .mk ((γ.trans ω).trans γ.symm) := by
    rw [← Path.Homotopic.Quotient.eq, Path.Homotopic.Quotient.mk_trans (ρ.map f.continuous),
      Path.Homotopic.Quotient.mk_trans (γ.trans ω), Path.Homotopic.Quotient.mk_symm]
    constructor <;> intro h <;> simp [h, Path.Homotopic.Quotient.trans_assoc]
  rw [transport_mk, joined_mk_iff]
  simp only [key]
  constructor
  · rintro ⟨ρ, hρ⟩
    exact ⟨FundamentalGroup.fromPath (.mk ρ), by rw [FundamentalGroup.map_fromPath, hρ]⟩
  · rintro ⟨g, hg⟩
    obtain ⟨ρ, rfl⟩ : ∃ ρ : Path x x, FundamentalGroup.fromPath (.mk ρ) = g :=
      ⟨_, _root_.FundamentalGroup.fromPath_mk_out g⟩
    rw [FundamentalGroup.map_fromPath] at hg
    exact ⟨ρ, by simpa using congrArg FundamentalGroup.toPath hg⟩

/-- Transport along a loop `ω` at `f x` keeps the point `x` with the constant path in its path
component exactly when the class of `ω` is in the image of `π₁(B, x)`. -/
theorem joined_transport_mk_refl_iff (x : B) (ω : Path (f x) (f x)) :
    Joined (transport f ω ⟨(x, .const I (f x)), rfl, rfl⟩) ⟨(x, .const I (f x)), rfl, rfl⟩ ↔
      FundamentalGroup.fromPath (.mk ω) ∈ (FundamentalGroup.map f x).range := by
  refine (joined_transport_mk_iff f (Path.refl (f x)) ω).trans ?_
  simp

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
