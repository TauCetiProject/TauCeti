/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import TauCeti.Topology.Homotopy.HomotopyGroup.BasepointChange
public import TauCeti.Topology.Homotopy.HomotopyGroup.LoopSpace
import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
import TauCeti.Topology.Homotopy.HomotopyGroup.Basic

/-!
# The action of the fundamental group on the higher homotopy groups

Transporting a generalized loop along a path `γ` from `x` to `y` gives an isomorphism
`π_n(X, x) ≃* π_n(X, y)` depending only on the homotopy class of `γ`
(`TauCeti.homotopyGroupMulEquivOfPath`). Taking `y = x` turns that isomorphism into extra
structure carried by a single homotopy group: the fundamental group at `x` acts on the type
`π_n(X, x)`, and in positive dimensions — where that type carries a group structure — it acts
by group automorphisms. This file builds that action and identifies its orbits.

The action is the higher-dimensional analogue of the conjugation action of `π₁(X, x)` on
itself, and in dimensions at least two, where `π_n` is abelian, it is what the phrase
"`π_n` is a `π₁`-module" abbreviates. Its orbits have a purely topological meaning, recorded
here in `TauCeti.homotopyGroup_mem_orbit_iff_exists_homotopyAlong`: two generalized loops based
at `x` lie in the same orbit exactly when they are *freely* homotopic, that is, when some
homotopy connects them through generalized loops whose base points sweep out a loop at `x`.
So the quotient of
`π_n(X, x)` by the action is, in positive dimensions, the set of free homotopy classes of maps
`Sⁿ → X` landing in the path component of `x`. In dimension zero, it instead records the
classes for which the distinguished point of `S⁰` remains in the path component of `x`. The
action is trivial precisely when the corresponding based and free homotopy classes agree.

## Conventions

Transport composes covariantly — transporting along `γ` and then along `δ` transports along
`γ.trans δ` — while multiplication in `FundamentalGroup X x` is
`FundamentalGroup.mul_def : p * q = q.trans p`. The two conventions match, so transport is a
*left* action and no `ᵐᵒᵖ` is needed; this is the same bookkeeping that makes Mathlib's
monodromy action `IsCoveringMap.fundamentalGroupMulAction` a left action.

## Main declarations

* `TauCeti.homotopyGroupTransportQuotient`: transport of homotopy classes along a homotopy
  class of paths, with `TauCeti.homotopyGroupTransportQuotient_refl` and
  `TauCeti.homotopyGroupTransportQuotient_trans`.
* `TauCeti.homotopyGroupMulAction`: **the fundamental group acts on every homotopy group at
  the same base point**, with `TauCeti.fundamentalGroup_smul_mk` computing the action of the
  class of a loop.
* `TauCeti.homotopyGroupMulDistribMulAction` and `TauCeti.fundamentalGroupMulAut`: **in
  positive dimensions the action is by group automorphisms**.
* `TauCeti.pi1MulEquivFundamentalGroup_homotopyGroupTransport`: under the canonical
  identification `π₁(X, x) ≃* FundamentalGroup X x`, transport along a path is the change of base
  point of the fundamental group.
* `TauCeti.pi1MulEquivFundamentalGroup_smul` and
  `TauCeti.congr_fundamentalGroupMulAut_piOne`: **under the canonical identification
  `π₁(X, x) ≃* FundamentalGroup X x`, the action in dimension one is the conjugation
  representation**.
* `TauCeti.map_fundamentalGroup_smul`: a based continuous map is equivariant for the actions on
  source and target, along the homomorphism it induces on fundamental groups.
* `TauCeti.homotopyGroupTransport_congrEquiv`, `HomotopyGroup.congrEquiv_smul`: transport and the
  action commute with reindexing the cube directions.
* `ContinuousMap.mapOfEq_smul_map_eq_self`: for a map out of a product, loop classes through the
  first factor act trivially on homotopy classes through the second.
* `Path.homotopyGroupEquivOfPath_smul`: change of base point along a path is equivariant for
  the isomorphism of fundamental groups induced by the path; hence triviality of the action
  passes along paths (`Joined.smul_eq_self`).
* `TauCeti.homotopyGroup_mem_orbit_iff` and
  `TauCeti.homotopyGroup_mem_orbit_iff_exists_homotopyAlong`: **the orbits of the action are
  the free homotopy classes into the path component of `x` in positive dimensions (with the
  distinguished point restricted to the component of `x` in dimension zero)**, the latter through
  `TauCeti.GenLoop.exists_homotopyAlong_iff_exists_homotopic_transport`, which reads free
  homotopy as transport up to based homotopy.
* `TauCeti.fundamentalGroup_smul_eq_self`: on a simply connected space the action is trivial.
* `TauCeti.one_mem_orbit_of_forall_mem_of_nullhomotopic`: a generalized loop staying in a set
  whose inclusion is null-homotopic is freely homotopic to the constant loop.
* `TauCeti.subsingleton_homotopyGroup_of_compact_nullhomotopic`: a space in which every map from a
  compact space is null-homotopic has trivial finite positive-dimensional homotopy groups at `x`.

## References

See Hatcher, *Algebraic Topology*, Section 4.1, where the action is introduced immediately after
base-point change and the description of its orbits is the definition of an `n`-simple space.
-/

public section
noncomputable section

namespace TauCeti

open scoped unitInterval Topology Topology.Homotopy
open Topology.Homotopy

variable {N : Type*} [Fintype N] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {x x' : X}

/-! ### Transport along a homotopy class of paths -/

/-- Transport of homotopy classes along a homotopy *class* of paths. This is
`TauCeti.homotopyGroupTransport` descended to `Path.Homotopic.Quotient`, which is legitimate
because homotopic paths transport alike. -/
def homotopyGroupTransportQuotient (γ : Path.Homotopic.Quotient x x') :
    HomotopyGroup N X x → HomotopyGroup N X x' :=
  Quotient.liftOn γ homotopyGroupTransport fun _ _ h => homotopyGroupTransport_congr h

/-- Transport along the class of a path is transport along the path. -/
@[simp]
theorem homotopyGroupTransportQuotient_mk (γ : Path x x') :
    homotopyGroupTransportQuotient (N := N) (.mk γ) = homotopyGroupTransport γ := by
  rfl

/-- Transport along the class of the constant path is the identity. -/
@[simp]
theorem homotopyGroupTransportQuotient_refl :
    homotopyGroupTransportQuotient (N := N) (.refl x) = id := by
  rw [← Path.Homotopic.Quotient.mk_refl, homotopyGroupTransportQuotient_mk,
    homotopyGroupTransport_refl]

/-- Transport along a composite of classes of paths is the composite of the two transports. -/
@[simp]
theorem homotopyGroupTransportQuotient_trans {x'' : X} (γ : Path.Homotopic.Quotient x x')
    (δ : Path.Homotopic.Quotient x' x'') :
    homotopyGroupTransportQuotient (N := N) (γ.trans δ) =
      homotopyGroupTransportQuotient δ ∘ homotopyGroupTransportQuotient γ := by
  induction γ with | mk p =>
  induction δ with | mk q =>
  rw [← Path.Homotopic.Quotient.mk_trans, homotopyGroupTransportQuotient_mk,
    homotopyGroupTransportQuotient_mk, homotopyGroupTransportQuotient_mk,
    homotopyGroupTransport_trans]

/-! ### The action of the fundamental group -/

/-- The fundamental group at `x` acts on a homotopy group based at `x` by transport around
loops; `TauCeti.homotopyGroupMulAction` shows that this is a group action. -/
instance homotopyGroupSMul : SMul (FundamentalGroup X x) (HomotopyGroup N X x) where
  smul γ a := homotopyGroupTransportQuotient γ.toPath a

/-- The action of the fundamental group is transport along the class of loops. -/
theorem fundamentalGroup_smul_def (γ : FundamentalGroup X x) (a : HomotopyGroup N X x) :
    γ • a = homotopyGroupTransportQuotient γ.toPath a := by
  rfl

/-- **The fundamental group at `x` acts on every homotopy group based at `x`**, an element of
`π₁(X, x)` acting by transport around the loop it represents.

The action is a left action: transport composes covariantly and `FundamentalGroup.mul_def`
reverses the order of concatenation, so the two reversals cancel. -/
instance homotopyGroupMulAction : MulAction (FundamentalGroup X x) (HomotopyGroup N X x) where
  one_smul a := by
    rw [fundamentalGroup_smul_def, FundamentalGroup.one_def, homotopyGroupTransportQuotient_refl,
      id_eq]
  mul_smul γ δ a := by
    rw [fundamentalGroup_smul_def, fundamentalGroup_smul_def, fundamentalGroup_smul_def,
      FundamentalGroup.mul_def, homotopyGroupTransportQuotient_trans, Function.comp_apply]

/-- An element of `π₁(X, x)` represented by a loop `p` acts by transport along `p`. -/
theorem fundamentalGroup_smul_eq_transport {γ : FundamentalGroup X x} {p : Path x x}
    (h : γ.toPath = .mk p) (a : HomotopyGroup N X x) :
    γ • a = homotopyGroupTransport p a := by
  rw [fundamentalGroup_smul_def, h]
  exact congrFun (homotopyGroupTransportQuotient_mk p) a

/-- The class of a loop `p` acts by transport along `p`. -/
@[simp]
theorem fundamentalGroup_smul_mk (p : Path x x) (a : HomotopyGroup N X x) :
    (FundamentalGroup.fromPath (.mk p) : FundamentalGroup X x) • a =
      homotopyGroupTransport p a :=
  fundamentalGroup_smul_eq_transport rfl a

/-- Acting by an element of `π₁(X, x)` is base-point change along a representing loop. -/
theorem fundamentalGroup_smul_eq_homotopyGroupMulEquivOfPath [Nonempty N] [DecidableEq N]
    (p : Path x x) (a : HomotopyGroup N X x) :
    (FundamentalGroup.fromPath (.mk p) : FundamentalGroup X x) • a =
      homotopyGroupMulEquivOfPath p a := by
  rw [fundamentalGroup_smul_mk, homotopyGroupMulEquivOfPath_apply]

/-- **In positive dimensions the fundamental group acts by group automorphisms.** -/
instance homotopyGroupMulDistribMulAction [Nonempty N] [DecidableEq N] :
    MulDistribMulAction (FundamentalGroup X x) (HomotopyGroup N X x) where
  __ := (inferInstance : MulAction (FundamentalGroup X x) (HomotopyGroup N X x))
  smul_mul γ a b := by
    obtain ⟨γ⟩ := γ
    obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
    rw [fundamentalGroup_smul_eq_homotopyGroupMulEquivOfPath,
      fundamentalGroup_smul_eq_homotopyGroupMulEquivOfPath,
      fundamentalGroup_smul_eq_homotopyGroupMulEquivOfPath, map_mul]
  smul_one γ := by
    obtain ⟨γ⟩ := γ
    obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
    rw [fundamentalGroup_smul_eq_homotopyGroupMulEquivOfPath, map_one]

variable (N) in
/-- **The action of the fundamental group on a positive-dimensional homotopy group, as a
homomorphism into the automorphism group.** In dimensions at least two, where `π_n` is abelian,
this is the `π₁`-module structure on `π_n`; in dimension one it is an action of `π₁(X, x)` on
itself by group automorphisms. -/
def fundamentalGroupMulAut [Nonempty N] [DecidableEq N] (x : X) :
    FundamentalGroup X x →* MulAut (HomotopyGroup N X x) :=
  MulDistribMulAction.toMulAut _ _

/-- The automorphism attached to an element of the fundamental group acts by that element. -/
@[simp]
theorem fundamentalGroupMulAut_apply [Nonempty N] [DecidableEq N] (γ : FundamentalGroup X x)
    (a : HomotopyGroup N X x) : fundamentalGroupMulAut N x γ a = γ • a := by
  rfl

/-! ### The action in dimension one -/

/-- In dimension one, transporting a loop `f` along a path `p` gives a loop `r` with
`f * p` homotopic to `p * r`, rel endpoints. -/
private theorem genLoopEquivOfUnique_trans_homotopic_transport (p : Path x x')
    (f : Ω^ (Fin 1) X x) :
    ((_root_.genLoopEquivOfUnique (Fin 1) f).trans p).Homotopic
      (p.trans (_root_.genLoopEquivOfUnique (Fin 1) (GenLoop.transport p f))) := by
  let q : Path x x := _root_.genLoopEquivOfUnique (Fin 1) f
  let r : Path x' x' :=
    _root_.genLoopEquivOfUnique (Fin 1) (GenLoop.transport p f)
  let H := GenLoop.collarHomotopyAlong p f
  let K : q.toContinuousMap.Homotopy r.toContinuousMap :=
    { toFun := fun ts => H.toHomotopy (ts.1, fun _ => ts.2)
      continuous_toFun := H.toHomotopy.continuous.comp (by fun_prop)
      map_zero_left := fun s => by
        simp [q, genLoopEquivOfUnique]
      map_one_left := fun s => by
        simp [r, genLoopEquivOfUnique] }
  have hK := Path.Homotopic.map_trans_evalAt K Path.id
  let p₀ : Path x x' := (K.evalAt 0).cast q.source.symm r.source.symm
  let p₁ : Path x x' := (K.evalAt 1).cast q.target.symm r.target.symm
  have hp₀ : p₀ = p := by
    ext t
    exact H.map_boundary t (fun _ => 0) ⟨0, Or.inl rfl⟩
  have hp₁ : p₁ = p := by
    ext t
    exact H.map_boundary t (fun _ => 1) ⟨0, Or.inr rfl⟩
  have hKcast := hK.pathCast q.source.symm r.target.symm
  have hq : (Path.id.map q.continuous).cast q.source.symm q.target.symm = q := by
    ext t
    rfl
  have hr : (Path.id.map r.continuous).cast r.source.symm r.target.symm = r := by
    ext t
    rfl
  rw [Path.cast_trans (Path.id.map q.continuous) (K.evalAt 1)
    q.source.symm q.target.symm r.target.symm] at hKcast
  rw [Path.cast_trans (K.evalAt 0) (Path.id.map r.continuous)
    q.source.symm r.source.symm r.target.symm] at hKcast
  rw [hq, hr] at hKcast
  simpa only [p₀, p₁, hp₀, hp₁] using hKcast

/-- **Under the canonical identification of the first homotopy group with the fundamental group,
transport along a path `p` is the change of base point along `p`**, which sends a loop `g` to the
loop that runs back along `p`, around `g` and forward along `p`. -/
@[simp]
theorem pi1MulEquivFundamentalGroup_homotopyGroupTransport (p : Path x x') (a : π_ 1 X x) :
    HomotopyGroup.pi1MulEquivFundamentalGroup (homotopyGroupTransport p a) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath p
        (HomotopyGroup.pi1MulEquivFundamentalGroup a) := by
  induction a using Quotient.inductionOn with
  | h f =>
    rw [homotopyGroupTransport_mk, HomotopyGroup.pi1MulEquivFundamentalGroup_mk,
      HomotopyGroup.pi1MulEquivFundamentalGroup_mk,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_apply,
      ← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq.2
        (genLoopEquivOfUnique_trans_homotopic_transport p f), Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]

/-- **Under the canonical identification of the first homotopy group with the fundamental
group, the fundamental-group action is conjugation.**

The order in `MulAut.conj γ g = γ * g * γ⁻¹` agrees with transport: multiplication in
`FundamentalGroup` reverses path concatenation, so this product is represented by first following
`γ⁻¹`, then a representative of `g`, and finally `γ`. -/
@[simp]
theorem pi1MulEquivFundamentalGroup_smul {γ : FundamentalGroup X x} {a : π_ 1 X x} :
    HomotopyGroup.pi1MulEquivFundamentalGroup (γ • a) =
      MulAut.conj γ (HomotopyGroup.pi1MulEquivFundamentalGroup a) := by
  obtain ⟨γ⟩ := γ
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
  rw [fundamentalGroup_smul_def, homotopyGroupTransportQuotient_mk,
    pi1MulEquivFundamentalGroup_homotopyGroupTransport,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_eq_conj]

/-- Conjugating the positive-dimensional action along
`HomotopyGroup.pi1MulEquivFundamentalGroup` gives the usual conjugation representation of the
fundamental group on itself. -/
theorem congr_fundamentalGroupMulAut_piOne (x : X) :
    (MulAut.congr HomotopyGroup.pi1MulEquivFundamentalGroup).toMonoidHom.comp
        (fundamentalGroupMulAut (Fin 1) x) = MulAut.conj := by
  ext γ g
  obtain ⟨a, rfl⟩ := HomotopyGroup.pi1MulEquivFundamentalGroup.surjective g
  simp

/-! ### Naturality -/

/-- Postcomposition with a continuous map commutes with transport of homotopy classes, along
the image class of paths. -/
@[simp]
theorem map_homotopyGroupTransportQuotient (F : C(X, Y)) (γ : Path.Homotopic.Quotient x x')
    (a : HomotopyGroup N X x) :
    _root_.HomotopyGroup.map F rfl (homotopyGroupTransportQuotient γ a) =
      homotopyGroupTransportQuotient (γ.map F) (_root_.HomotopyGroup.map F rfl a) := by
  induction γ with | mk p =>
  induction a using Quotient.inductionOn with | _ f =>
  rw [← Path.Homotopic.Quotient.mk_map, homotopyGroupTransportQuotient_mk,
    homotopyGroupTransportQuotient_mk]
  simp only [homotopyGroupTransport_mk, _root_.HomotopyGroup.map_mk]
  rw [GenLoop.map_transport]

/-- **A based continuous map is equivariant** for the actions of the fundamental groups on
source and target, along the homomorphism it induces on fundamental groups. -/
@[simp]
theorem map_fundamentalGroup_smul (F : C(X, Y)) (γ : FundamentalGroup X x)
    (a : HomotopyGroup N X x) :
    _root_.HomotopyGroup.map F rfl (γ • a) =
      FundamentalGroup.map F x γ • _root_.HomotopyGroup.map F rfl a := by
  rw [fundamentalGroup_smul_def, fundamentalGroup_smul_def,
    map_homotopyGroupTransportQuotient]
  rfl

/-- Transport of homotopy classes along a path commutes with reindexing the cube directions. -/
@[simp]
theorem homotopyGroupTransport_congrEquiv {M : Type*} [Fintype M] (e : M ≃ N) (γ : Path x x')
    (a : HomotopyGroup M X x) :
    homotopyGroupTransport γ (HomotopyGroup.congrEquiv e a) =
      HomotopyGroup.congrEquiv e (homotopyGroupTransport γ a) := by
  induction a using Quotient.inductionOn with | _ f =>
  rw [HomotopyGroup.congrEquiv_mk, homotopyGroupTransport_mk, homotopyGroupTransport_mk,
    HomotopyGroup.congrEquiv_mk]
  -- Reindexing the collar homotopy of `f` gives a homotopy along `γ` from the reindexed loop.
  let H := GenLoop.collarHomotopyAlong γ f
  refine (Quotient.sound (GenLoop.HomotopyAlong.homotopic_transport
    { toFun q := H.toHomotopy (q.1, fun i ↦ q.2 (e i))
      continuous_toFun := by fun_prop
      map_zero_left z := H.map_zero_left _
      map_one_left z := H.map_one_left _
      map_boundary t z hz := H.map_boundary t _ ?_ })).symm
  obtain ⟨i, hi⟩ := hz
  exact ⟨e.symm i, by simpa using hi⟩

/-- The action of the fundamental group commutes with reindexing the cube directions. -/
@[simp]
theorem _root_.HomotopyGroup.congrEquiv_smul {M : Type*} [Fintype M] (e : M ≃ N)
    (γ : FundamentalGroup X x) (a : HomotopyGroup M X x) :
    HomotopyGroup.congrEquiv e (γ • a) = γ • HomotopyGroup.congrEquiv e a := by
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective γ.toPath
  rw [fundamentalGroup_smul_eq_transport hp.symm, fundamentalGroup_smul_eq_transport hp.symm,
    homotopyGroupTransport_congrEquiv]

/-- **Loops through one factor act trivially on spheres through the other.** Let
`F : X × Y → Z` be continuous, with restrictions `f = F(·, y)` and `g = F(x, ·)`, and let
`f x = z`, so that also `g y = F (x, y) = z`. Then the image under `f` of a loop class at `x` acts
trivially on the image under `g` of any homotopy class at `y`: for a loop `γ` and a generalized
loop `l`, the map `(t, s) ↦ F (γ t, l s)` is a homotopy of `g ∘ l` to itself along the loop
`f ∘ γ`. -/
theorem _root_.ContinuousMap.mapOfEq_smul_map_eq_self {Z : Type*} [TopologicalSpace Z]
    (F : C(X × Y, Z)) {f : C(X, Z)} {g : C(Y, Z)} {x : X} {y : Y} {z : Z}
    (hf : ∀ x', F (x', y) = f x') (hg : ∀ y', F (x, y') = g y') (hfx : f x = z)
    (γ : FundamentalGroup X x) (a : HomotopyGroup N Y y) :
    FundamentalGroup.mapOfEq f hfx γ •
        _root_.HomotopyGroup.map g ((hg y).symm.trans ((hf x).trans hfx)) a =
      _root_.HomotopyGroup.map g ((hg y).symm.trans ((hf x).trans hfx)) a := by
  subst hfx
  obtain ⟨γ⟩ := γ
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
  induction a using Quotient.inductionOn with | _ l =>
  rw [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
    Path.Homotopic.Quotient.cast_rfl_rfl, fundamentalGroup_smul_mk, _root_.HomotopyGroup.map_mk,
    homotopyGroupTransport_mk]
  exact (Quotient.sound (GenLoop.HomotopyAlong.homotopic_transport
    { toFun q := F (p q.1, l q.2)
      continuous_toFun := by fun_prop
      map_zero_left s := by simp [hg]
      map_one_left s := by simp [hg]
      map_boundary t s hs :=
        (congrArg (fun w ↦ F (p t, w)) (_root_.GenLoop.boundary l s hs)).trans (hf (p t)) })).symm

/-- **Change of base point is equivariant.** Transport of homotopy classes along a path `p` from
`x` to `x'` carries the action of a loop class `γ` at `x` to the action at `x'` of its image under
the isomorphism of fundamental groups induced by `p`, the class of the loop that runs back along
`p`, around `γ` and forward along `p`. -/
theorem _root_.Path.homotopyGroupEquivOfPath_smul (p : Path x x') (γ : FundamentalGroup X x)
    (a : HomotopyGroup N X x) :
    homotopyGroupEquivOfPath p (γ • a) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath p γ • homotopyGroupEquivOfPath p a := by
  have ha : homotopyGroupTransport p.symm (homotopyGroupTransport p a) = a := by
    simpa using (homotopyGroupEquivOfPath (N := N) p).symm_apply_apply a
  simp only [homotopyGroupEquivOfPath_apply, fundamentalGroup_smul_def,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_apply, FundamentalGroup.toPath,
    FundamentalGroup.toArrow, ← Path.Homotopic.Quotient.mk_symm,
    homotopyGroupTransportQuotient_trans, homotopyGroupTransportQuotient_mk, Function.comp_apply,
    ha]

/-- **Triviality of the action passes along paths.** If the fundamental group at `x` acts
trivially on the homotopy group indexed by `N` at `x`, then the fundamental group at any point
`x'` joined to `x` acts trivially on the homotopy group indexed by `N` at `x'`. -/
theorem _root_.Joined.smul_eq_self (h : Joined x x')
    (H : ∀ (γ : FundamentalGroup X x) (a : HomotopyGroup N X x), γ • a = a)
    (δ : FundamentalGroup X x') (b : HomotopyGroup N X x') : δ • b = b := by
  obtain ⟨p⟩ := h
  rw [← (FundamentalGroup.fundamentalGroupMulEquivOfPath p).apply_symm_apply δ,
    ← (homotopyGroupEquivOfPath p).apply_symm_apply b, ← Path.homotopyGroupEquivOfPath_smul, H]

/-! ### The orbits of the action -/

/-- Membership in an orbit of the action is transport: a class `b` lies in the orbit of `a`
exactly when some loop at `x` transports `a` to `b`. -/
theorem homotopyGroup_mem_orbit_iff (a b : HomotopyGroup N X x) :
    b ∈ MulAction.orbit (FundamentalGroup X x) a ↔
      ∃ p : Path x x, homotopyGroupTransport p a = b := by
  constructor
  · rintro ⟨γ, hγ⟩
    obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective γ.toPath
    exact ⟨p, (fundamentalGroup_smul_eq_transport hp.symm a).symm.trans hγ⟩
  · rintro ⟨p, rfl⟩
    exact ⟨FundamentalGroup.fromPath (.mk p), fundamentalGroup_smul_mk p a⟩

namespace GenLoop

/-- **Free homotopy is transport up to based homotopy.** A homotopy connecting two generalized
loops based at `x` through generalized loops, its base point sweeping out a loop, exists
exactly when one of them is homotopic, relative to the cube boundary, to the transport of the
other along a loop. -/
theorem exists_homotopyAlong_iff_exists_homotopic_transport (f g : Ω^ N X x) :
    (∃ γ : Path x x, Nonempty (HomotopyAlong γ f g)) ↔
      ∃ p : Path x x, _root_.GenLoop.Homotopic (transport p f) g := by
  constructor
  · rintro ⟨γ, ⟨h⟩⟩
    exact ⟨γ, h.homotopic_transport.symm⟩
  · rintro ⟨p, hp⟩
    obtain ⟨K⟩ := Nonempty.map HomotopyAlong.ofHomotopyRel hp
    exact ⟨p.trans (Path.refl x), ⟨(collarHomotopyAlong p f).trans K⟩⟩

end GenLoop

/-- **In positive dimensions, the orbits of the action of `π₁(X, x)` on `π_n(X, x)` are the
free homotopy classes.** Classes of two generalized loops based at `x` lie in the same orbit
exactly when some homotopy connects the two loops through generalized loops, the base point
sweeping out a loop at `x`. Thus in positive dimensions the quotient of `π_n(X, x)` by the
action is the set of free homotopy classes of maps `Sⁿ → X` landing in the path component of
`x`. In dimension zero, it instead classifies the free homotopy classes of maps `S⁰ → X` whose
distinguished point lies in the path component of `x`. -/
theorem homotopyGroup_mem_orbit_iff_exists_homotopyAlong {a b : HomotopyGroup N X x}
    {f g : Ω^ N X x}
    (ha : a = ⟦f⟧) (hb : b = ⟦g⟧) :
    b ∈ MulAction.orbit (FundamentalGroup X x) a ↔
      ∃ γ : Path x x, Nonempty (GenLoop.HomotopyAlong γ f g) := by
  rw [homotopyGroup_mem_orbit_iff,
    GenLoop.exists_homotopyAlong_iff_exists_homotopic_transport]
  refine exists_congr fun p => ?_
  rw [ha, hb, homotopyGroupTransport_mk]
  exact Quotient.eq

/-- On a space with trivial fundamental group at `x` — a simply connected space, for instance —
the action is trivial. Thus in positive dimensions based and free homotopy classes of maps
`Sⁿ → X` landing in the path component of `x` agree; in dimension zero this uses the
interpretation with the distinguished point restricted to the path component of `x`. -/
@[simp]
theorem fundamentalGroup_smul_eq_self [Subsingleton (FundamentalGroup X x)]
    (γ : FundamentalGroup X x) (a : HomotopyGroup N X x) : γ • a = a := by
  rw [Subsingleton.elim γ 1, one_smul]

/-- A generalized loop staying in a set whose inclusion is null-homotopic is freely homotopic to
the constant loop: the identity class lies in the orbit of its class. Composing the loop with a
null-homotopy of the inclusion moves the whole cube boundary along the single path traced by
the base point. -/
theorem one_mem_orbit_of_forall_mem_of_nullhomotopic [Nonempty N] [DecidableEq N] {s : Set X}
    (hs : (ContinuousMap.mk (Subtype.val : s → X) continuous_subtypeVal).Nullhomotopic)
    (p : Ω^ N X x) (hp : ∀ z, p z ∈ s) :
    (1 : HomotopyGroup N X x) ∈
      MulAction.orbit (α := HomotopyGroup N X x) (FundamentalGroup X x) ⟦p⟧ := by
  obtain ⟨c, ⟨G⟩⟩ := hs
  have hx : x ∈ s := _root_.GenLoop.boundary p 0 zero_mem_cubeBoundary ▸ hp 0
  let γ : Path x c := (G.evalAt ⟨x, hx⟩).cast rfl rfl
  let Hforward : GenLoop.HomotopyAlong γ p (_root_.GenLoop.const : Ω^ N X c) := {
    toFun := fun tz => G (tz.1, ⟨p tz.2, hp tz.2⟩)
    continuous_toFun := by fun_prop
    map_zero_left := fun z => G.apply_zero ⟨p z, hp z⟩
    map_one_left := fun z => G.apply_one ⟨p z, hp z⟩
    map_boundary := fun t z hz =>
      congrArg (fun w => G (t, w)) (Subtype.ext (_root_.GenLoop.boundary p z hz)) }
  let Hback : GenLoop.HomotopyAlong γ.symm (_root_.GenLoop.const : Ω^ N X c)
      (_root_.GenLoop.const : Ω^ N X x) := {
    toFun := fun tz => γ.symm tz.1
    continuous_toFun := by fun_prop
    map_zero_left := fun _ => γ.symm.source
    map_one_left := fun _ => γ.symm.target
    map_boundary := fun _ _ _ => rfl }
  rw [_root_.HomotopyGroup.one_def]
  exact (homotopyGroup_mem_orbit_iff_exists_homotopyAlong rfl rfl).2
    ⟨γ.trans γ.symm, ⟨Hforward.trans Hback⟩⟩

/-- On a space in which every continuous map from a compact space is null-homotopic, every finite
positive-dimensional homotopy group at `x` is trivial. -/
theorem subsingleton_homotopyGroup_of_compact_nullhomotopic.{u} {X : Type u} [TopologicalSpace X]
    (N : Type*) [Finite N] [Nonempty N] (x : X)
    (hnull : ∀ {K : Type u} [TopologicalSpace K] [CompactSpace K] (f : C(K, X)), f.Nullhomotopic) :
    Subsingleton (HomotopyGroup N X x) := by
  classical
  let _ : Fintype N := Fintype.ofFinite N
  have h_one : ∀ a : HomotopyGroup N X x, a = 1 := Quotient.ind fun p ↦ by
    have : CompactSpace (Set.range p) :=
      isCompact_iff_compactSpace.mp (isCompact_range p.val.continuous)
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp <| one_mem_orbit_of_forall_mem_of_nullhomotopic
      (hnull (ContinuousMap.subtypeVal (Set.range p))) p Set.mem_range_self
    exact (inv_smul_smul (α := HomotopyGroup N X x) g ⟦p⟧).symm.trans (by rw [hg, smul_one])
  exact ⟨fun a b ↦ (h_one a).trans (h_one b).symm⟩

end TauCeti
