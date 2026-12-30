/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
public import TauCeti.Topology.Homotopy.HomotopyGroup.BasepointChange
public import TauCeti.Topology.Homotopy.HomotopyGroup.Homeomorph
public import TauCeti.Topology.Homotopy.SerreFibration.Connected
public import TauCeti.Topology.Homotopy.SerreFibration.Exact
public import TauCeti.Topology.Homotopy.SerreFibration.FiberBundle
import TauCeti.AlgebraicTopology.FundamentalGroup.Homeomorph.Basic
import TauCeti.Topology.Homotopy.SerreFibration.FundamentalGroup

/-!
# Connectivity of the total space of a Serre fibration, and of a locally trivial map

Let `p : E → B` be a Serre fibration (`TauCeti.TopCat.serreFibrations`) and `F = p⁻¹(b)` a fibre.
The exact homotopy sequence `π_k(F) → π_k(E) → π_k(B)` bounds the homotopy of the total space by
that of the base and of the fibre: if `π_k(B, b)` and `π_k(F, e)` are trivial, then so is
`π_k(E, e)` (`TauCeti.TopCat.subsingleton_homotopyGroup_of_mem_serreFibrations`), for homotopy
groups indexed by any finite type. In degree zero this says that `E` is path-connected when `B` and
`F` are (`TauCeti.TopCat.pathConnectedSpace_of_mem_serreFibrations`, in
`TauCeti.Topology.Homotopy.SerreFibration.Basic`).

So the total space of a fibration whose base and one fibre are `n`-connected is `n`-connected, at
every base point of `E` (`TauCeti.TopCat.forall_subsingleton_homotopyGroup_of_mem_serreFibrations`),
and simply connected when the base and one fibre are
(`TauCeti.TopCat.simplyConnectedSpace_of_mem_serreFibrations`). The hypotheses are on a single
fibre: over a path-connected base every point of `E` is joined to it.

A locally trivial map `p : E → B` with fibre `F` is a Serre fibration
(`TauCeti.hasHomotopyLiftingProperty_cube_of_exists_trivialization`) whose fibres are homeomorphic
to `F`. Lifting `E` and `B` to a common universe, the same bounds hold for `p` with hypotheses on
the base and on `F`, with `E`, `B` and `F` in arbitrary universes
(`TauCeti.subsingleton_homotopyGroup_of_exists_trivialization` and its consequences). In particular
the total space of a fibre bundle is path-connected, `n`-connected or simply connected when its base
and its model fibre are. For instance a sphere bundle with fibre `Sⁿ`, `n ≥ 2`, over a simply
connected base has a simply connected total space, since `Sⁿ` is simply connected
(`TauCeti.simplyConnectedSpace_sphere_euclideanSpace`); this is how Barraud, Damian, Humilière and
Oancea see that the sphere bundles of their Proposition 6.23 are simply connected, so that
orientation local systems over them are trivial.

The same lift computes the connectivity of the map `p` itself, with no hypothesis on the base: if
`F` is nonempty and its homotopy groups vanish below degree `n`, then `p` is `n`-connected
(`TauCeti.isNConnected_of_exists_trivialization`), and if `F` is nonempty and weakly contractible,
then `p` is a weak homotopy equivalence
(`TauCeti.isWeakHomotopyEquivalence_of_exists_trivialization`). In particular the projection of a
fibre bundle with nonempty weakly contractible model fibre, such as a vector bundle, is a weak
homotopy equivalence (`FiberBundle.isWeakHomotopyEquivalence_proj`).

## Main results

* `TauCeti.TopCat.subsingleton_homotopyGroup_of_mem_serreFibrations`: `π_N(E, e)` is trivial when
  `π_N(B, b)` and `π_N(p⁻¹(b), e)` are.
* `TauCeti.TopCat.forall_subsingleton_homotopyGroup_of_mem_serreFibrations`: the total space is
  `n`-connected when the base and one fibre are.
* `TauCeti.TopCat.simplyConnectedSpace_of_mem_serreFibrations`: the total space is simply
  connected when the base and one fibre are.
* `TauCeti.surjective_fundamentalGroupMap_of_exists_trivialization`: the projection of a locally
  trivial map with path-connected model fibre induces a surjection on fundamental groups.
* `TauCeti.simplyConnectedSpace_base_of_exists_trivialization`: simple connectedness descends
  along a locally trivial map with path-connected model fibre. The corresponding Serre fibration
  base-descent result is in `TauCeti.Topology.Homotopy.SerreFibration.FundamentalGroup`.
* `TauCeti.subsingleton_homotopyGroup_of_exists_trivialization`,
  `TauCeti.pathConnectedSpace_of_exists_trivialization`,
  `TauCeti.forall_subsingleton_homotopyGroup_of_exists_trivialization`,
  `TauCeti.simplyConnectedSpace_of_exists_trivialization`: the same for a locally trivial map, with
  hypotheses on the base and the model fibre.
* `FiberBundle.subsingleton_homotopyGroup_totalSpace`, `FiberBundle.pathConnectedSpace_totalSpace`,
  `FiberBundle.forall_subsingleton_homotopyGroup_totalSpace`,
  `FiberBundle.simplyConnectedSpace_totalSpace`: the same for the total space of a fibre bundle.
* `TauCeti.isNConnected_of_exists_trivialization`,
  `TauCeti.isWeakHomotopyEquivalence_of_exists_trivialization`,
  `FiberBundle.isWeakHomotopyEquivalence_proj`: a locally trivial map is as connected as its fibre.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Theorem 4.41 and Proposition 4.48.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Proposition 6.23.
-/

public section

open CategoryTheory Bundle
open scoped Topology Topology.Homotopy

universe u v

namespace TauCeti.TopCat

variable {E B : TopCat.{u}} {p : E ⟶ B}

/-- **The homotopy of the total space is bounded by that of the base and of a fibre.** Let
`p : E → B` be a Serre fibration and `e` a point of the fibre over `b`. If `π_N(B, b)` and
`π_N(p⁻¹(b), e)` are trivial, for a finite index type `N`, then so is `π_N(E, e)`. For empty `N`
this is path-connectedness; otherwise it is exactness of `π_N(p⁻¹(b)) → π_N(E) → π_N(B)` at
`π_N(E)`. -/
theorem subsingleton_homotopyGroup_of_mem_serreFibrations (hp : serreFibrations p) {b : B}
    (e : p.fiber b) {N : Type*} [Finite N] (hB : Subsingleton (HomotopyGroup N B b))
    (hF : Subsingleton (HomotopyGroup N (p.fiber b) e)) : Subsingleton (HomotopyGroup N E e.val)
        := by
  cases isEmpty_or_nonempty N with
  | inl _ =>
    -- With no cube directions, `π_N` is trivial exactly for path-connected spaces.
    have : PathConnectedSpace B := (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero b).2 hB
    have : PathConnectedSpace (p.fiber b) :=
      (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero e).2 hF
    exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero e.val).1
      (pathConnectedSpace_of_mem_serreFibrations hp b)
  | inr _ =>
    -- Since `π_N(F, e)` is trivial, `p` is injective on `π_N(E, e)`.
    exact (injective_homotopyGroupMap_of_subsingleton (N := N) hp (e := e)).subsingleton

/-- **The total space of a fibration with `n`-connected base and fibre is `n`-connected.** Let
`p : E → B` be a Serre fibration and `e` a point of the fibre over `b`. If `π_k(B, b)` and
`π_k(p⁻¹(b), e)` are trivial for every `k ≤ n`, then `π_k(E, x)` is trivial for every `k ≤ n` and
every point `x` of `E`, not only for the points of the fibre over `b`: `E` is path-connected, and
homotopy groups at points joined by a path are in bijection. -/
theorem forall_subsingleton_homotopyGroup_of_mem_serreFibrations (hp : serreFibrations p)
    {b : B} (e : p.fiber b) {n : ℕ} (hB : ∀ k ≤ n, Subsingleton (π_ k B b))
    (hF : ∀ k ≤ n, Subsingleton (π_ k (p.fiber b) e)) :
    ∀ k ≤ n, ∀ x : E, Subsingleton (π_ k E x) := by
  intro k hk x
  have : PathConnectedSpace E := (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero e.val).2
    (subsingleton_homotopyGroup_of_mem_serreFibrations hp e (hB 0 n.zero_le) (hF 0 n.zero_le))
  exact subsingleton_homotopyGroup_of_pathConnectedSpace
    (subsingleton_homotopyGroup_of_mem_serreFibrations hp e (hB k hk) (hF k hk))

/-- **The total space is simply connected when the base and one fibre are.** For a Serre fibration
`p : E → B` over a simply connected base whose fibre over `b` is simply connected, the total space
`E` is simply connected. -/
theorem simplyConnectedSpace_of_mem_serreFibrations (hp : serreFibrations p) (b : B)
    [SimplyConnectedSpace B] [SimplyConnectedSpace (p.fiber b)] : SimplyConnectedSpace E := by
  have := pathConnectedSpace_of_mem_serreFibrations hp b
  obtain ⟨e⟩ := (inferInstance : Nonempty (p.fiber b))
  -- The fundamental group of `E` at `e` is `π₁(E, e)`, which is trivial by exactness.
  have h₁ : Subsingleton (π_ 1 E e.val) := subsingleton_homotopyGroup_of_mem_serreFibrations hp e
    (HomotopyGroup.pi1EquivFundamentalGroup.subsingleton)
    (HomotopyGroup.pi1EquivFundamentalGroup.subsingleton)
  have : Subsingleton (_root_.FundamentalGroup E e.val) :=
    HomotopyGroup.pi1EquivFundamentalGroup.symm.subsingleton
  exact simplyConnectedSpace_of_subsingleton_fundamentalGroup e.val

end TauCeti.TopCat

namespace TauCeti

variable {E : Type u} {B : Type v} {F : Type*} [TopologicalSpace E] [TopologicalSpace B]
  [TopologicalSpace F] {p : E → B}

/-- A locally trivial map `p : E → B`, as a morphism of `TopCat` between the lifts of `E` and `B`
to a common universe. -/
private noncomputable def uliftHom (h : ∀ b, ∃ e : Trivialization F p, b ∈ e.baseSet) :
    _root_.TopCat.of (ULift.{v} E) ⟶ _root_.TopCat.of (ULift.{u} B) :=
  _root_.TopCat.ofHom ⟨ULift.up ∘ p ∘ ULift.down, continuous_uliftUp.comp
    ((continuous_of_forall_exists_trivialization h).comp continuous_uliftDown)⟩

/-- The lift of a locally trivial map to a common universe is a Serre fibration. -/
private theorem mem_serreFibrations_uliftHom (h : ∀ b, ∃ e : Trivialization F p, b ∈ e.baseSet) :
    TopCat.serreFibrations (uliftHom h) :=
  TopCat.mem_serreFibrations_iff_cube.2 fun n ↦
    ((Homeomorph.ulift.symm.hasHomotopyLiftingProperty _).comp
      (hasHomotopyLiftingProperty_cube_of_exists_trivialization h (Fin n))
      (continuous_of_forall_exists_trivialization h)).comp
      (Homeomorph.ulift.hasHomotopyLiftingProperty _) Homeomorph.ulift.continuous

/-- The fibre of the lift `uliftHom h` over a point `b` of the base set of a trivialization is
homeomorphic to the model fibre `F`. -/
private noncomputable def uliftHomFiberHomeomorph
    (h : ∀ b, ∃ e : Trivialization F p, b ∈ e.baseSet) {b : B} {e : Trivialization F p}
    (hb : b ∈ e.baseSet) : (uliftHom h).fiber (ULift.up b) ≃ₜ F :=
  (Homeomorph.ulift.subtype fun _ ↦ ULift.up_inj).trans (e.preimageSingletonHomeomorph hb)

private theorem fundamentalGroupMap_eq_comp_uliftHom
    (h : ∀ y, ∃ e : Trivialization F p, y ∈ e.baseSet) (x : E) :
    (⇑(FundamentalGroup.map ⟨p, continuous_of_forall_exists_trivialization h⟩ x)) =
      (FundamentalGroup.homeomorphMulEquivOfEq (Homeomorph.ulift.{u} (X := B))
        (rfl : (Homeomorph.ulift.{u} (X := B)) (ULift.up (p x)) = p x)) ∘
        (FundamentalGroup.mapOfEq (uliftHom h).hom
          (rfl : (uliftHom h).hom (ULift.up x) = ULift.up (p x))) ∘
        (FundamentalGroup.homeomorphMulEquivOfEq (Homeomorph.ulift.{v} (X := E)).symm
          (rfl : (Homeomorph.ulift.{v} (X := E)).symm x = ULift.up x)) := by
  let e : E ≃ₜ ULift.{v} E := Homeomorph.ulift.symm
  let b : ULift.{u} B ≃ₜ B := Homeomorph.ulift
  let q : C(ULift.{v} E, ULift.{u} B) := (uliftHom h).hom
  have he : e x = ULift.up x := rfl
  have hq : q (ULift.up x) = ULift.up (p x) := rfl
  have hb : b (ULift.up (p x)) = p x := rfl
  funext a
  -- Read the composite as applications at the three explicit lifted basepoints.
  -- This only unfolds function composition and the local names `e`, `b` and `q`.
  change _ = FundamentalGroup.homeomorphMulEquivOfEq b hb
    (FundamentalGroup.mapOfEq q hq (FundamentalGroup.homeomorphMulEquivOfEq e he a))
  rw [FundamentalGroup.homeomorphMulEquivOfEq_apply,
    FundamentalGroup.homeomorphMulEquivOfEq_apply]
  have h₁ := FundamentalGroup.mapOfEq_comp q e.toContinuousMap he hq a
  have h₂ := FundamentalGroup.mapOfEq_comp b.toContinuousMap (q.comp e.toContinuousMap)
    (rfl : (q.comp e.toContinuousMap) x = ULift.up (p x)) hb a
  calc
    FundamentalGroup.map ⟨p, continuous_of_forall_exists_trivialization h⟩ x a =
        FundamentalGroup.mapOfEq (⟨p, continuous_of_forall_exists_trivialization h⟩ : C(E, B))
          (rfl : p x = p x) a :=
      (DFunLike.congr_fun (FundamentalGroup.mapOfEq_rfl
        (⟨p, continuous_of_forall_exists_trivialization h⟩ : C(E, B))) a).symm
    _ = FundamentalGroup.mapOfEq b.toContinuousMap hb
        (FundamentalGroup.mapOfEq (q.comp e.toContinuousMap)
          (rfl : (q.comp e.toContinuousMap) x = ULift.up (p x)) a) := h₂.symm
    _ = _ := congrArg (FundamentalGroup.mapOfEq b.toContinuousMap hb) h₁.symm

/-- A locally trivial map with path-connected model fibre induces a surjection on fundamental
groups. -/
theorem surjective_fundamentalGroupMap_of_exists_trivialization [PathConnectedSpace F]
    (h : ∀ y, ∃ e : Trivialization F p, y ∈ e.baseSet) (x : E) :
    Function.Surjective
      (FundamentalGroup.map ⟨p, continuous_of_forall_exists_trivialization h⟩ x) := by
  obtain ⟨e, he⟩ := h (p x)
  have : PathConnectedSpace ((uliftHom h).fiber ((uliftHom h) (ULift.up x))) :=
    (uliftHomFiberHomeomorph h he).symm.pathConnectedSpace
  rw [fundamentalGroupMap_eq_comp_uliftHom h]
  refine (MulEquiv.surjective _).comp (?_ : _)
  refine Function.Surjective.comp ?_ (MulEquiv.surjective _)
  have hs := TopCat.surjective_fundamentalGroupMap_of_mem_serreFibrations
    (ULift.up x) (mem_serreFibrations_uliftHom h)
  rw [← FundamentalGroup.mapOfEq_rfl] at hs
  exact hs

/-- The base of a locally trivial map with simply connected total space and path-connected
model fibre is simply connected. -/
theorem simplyConnectedSpace_base_of_exists_trivialization [PathConnectedSpace F]
    [SimplyConnectedSpace E] (h : ∀ y, ∃ e : Trivialization F p, y ∈ e.baseSet) :
    SimplyConnectedSpace B := by
  have hs : Function.Surjective p := by
    intro b
    obtain ⟨e, he⟩ := h b
    exact e.proj_surjOn_baseSet.subset_range he
  obtain ⟨x⟩ := (inferInstance : Nonempty E)
  exact ContinuousMap.simplyConnectedSpace_of_surjective_fundamentalGroupMap
    ⟨p, continuous_of_forall_exists_trivialization h⟩ hs x
    (surjective_fundamentalGroupMap_of_exists_trivialization h x)

/-- **The homotopy of the total space of a locally trivial map is bounded by that of the base and
of the fibre.** Let `p : E → B` be a map for which every point of the base lies in the base set of
a trivialization with fibre `F`, and let `x` be a point of `E`. If `π_N(B, p x)` is trivial and
`π_N(F, y)` is trivial at every point `y`, for a finite index type `N`, then `π_N(E, x)` is
trivial. -/
theorem subsingleton_homotopyGroup_of_exists_trivialization
    (h : ∀ b, ∃ e : Trivialization F p, b ∈ e.baseSet) (x : E) {N : Type*} [Finite N]
    (hB : Subsingleton (HomotopyGroup N B (p x)))
    (hF : ∀ y : F, Subsingleton (HomotopyGroup N F y)) :
    Subsingleton (HomotopyGroup N E x) := by
  obtain ⟨e, he⟩ := h (p x)
  -- Read `p` as a Serre fibration between the lifts of `E` and `B` to a common universe.
  let φ := uliftHomFiberHomeomorph h he
  let x' : (uliftHom h).fiber (ULift.up (p x)) := ⟨ULift.up x, rfl⟩
  have := hF (φ x')
  have := (HomotopyGroup.homeomorphEquiv (N := N) φ x').subsingleton
  have := @Equiv.subsingleton _ _
    (HomotopyGroup.homeomorphEquiv (N := N) (Homeomorph.ulift.{u} (X := B)) (ULift.up (p x))) hB
  have := TopCat.subsingleton_homotopyGroup_of_mem_serreFibrations
    (mem_serreFibrations_uliftHom h) x' ‹_› ‹_›
  exact (HomotopyGroup.homeomorphEquiv (N := N) (Homeomorph.ulift.{v} (X := E))
    (ULift.up x)).symm.subsingleton

/-- **The total space of a locally trivial map is path-connected when the base and the fibre
are.** -/
theorem pathConnectedSpace_of_exists_trivialization
    (h : ∀ b, ∃ e : Trivialization F p, b ∈ e.baseSet) [PathConnectedSpace B]
    [PathConnectedSpace F] : PathConnectedSpace E := by
  obtain ⟨b⟩ := (inferInstance : Nonempty B)
  obtain ⟨y⟩ := (inferInstance : Nonempty F)
  obtain ⟨e, hb⟩ := h b
  let x : E := ((e.preimageSingletonHomeomorph hb).symm y).val
  exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (N := Fin 0) x).2
    (subsingleton_homotopyGroup_of_exists_trivialization h x
      ((pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (p x)).1 ‹_›)
      fun y ↦ (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero y).1 ‹_›)

/-- **The total space of a locally trivial map with `n`-connected base and fibre is
`n`-connected.** Let `p : E → B` be a map for which every point of the base lies in the base set
of a trivialization with fibre `F`. If `π_k(B, b)` is trivial for every `k ≤ n`, and the homotopy
groups `π_k` of `F` are trivial at every point for every `k ≤ n`, then the homotopy groups `π_k`
of `E` are trivial at every point for every `k ≤ n`. -/
theorem forall_subsingleton_homotopyGroup_of_exists_trivialization
    (h : ∀ b, ∃ e : Trivialization F p, b ∈ e.baseSet) (b : B) {n : ℕ}
    (hB : ∀ k ≤ n, Subsingleton (π_ k B b)) (hF : ∀ k ≤ n, ∀ y : F, Subsingleton (π_ k F y)) :
    ∀ k ≤ n, ∀ x : E, Subsingleton (π_ k E x) := by
  intro k hk x
  have : PathConnectedSpace B :=
    (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero b).2 (hB 0 n.zero_le)
  exact subsingleton_homotopyGroup_of_exists_trivialization h x
    (subsingleton_homotopyGroup_of_pathConnectedSpace (hB k hk)) (hF k hk)

/-- **The total space of a locally trivial map is simply connected when the base and the fibre
are.** -/
theorem simplyConnectedSpace_of_exists_trivialization
    (h : ∀ b, ∃ e : Trivialization F p, b ∈ e.baseSet) [SimplyConnectedSpace B]
    [SimplyConnectedSpace F] : SimplyConnectedSpace E := by
  have := pathConnectedSpace_of_exists_trivialization h
  obtain ⟨x⟩ := (inferInstance : Nonempty E)
  -- The fundamental group of `E` at `x` is `π₁(E, x)`, which is trivial.
  have h₁ : Subsingleton (π_ 1 E x) := subsingleton_homotopyGroup_of_exists_trivialization h x
    (HomotopyGroup.pi1EquivFundamentalGroup.subsingleton)
    fun _ ↦ HomotopyGroup.pi1EquivFundamentalGroup.subsingleton
  have : Subsingleton (_root_.FundamentalGroup E x) :=
    HomotopyGroup.pi1EquivFundamentalGroup.symm.subsingleton
  exact simplyConnectedSpace_of_subsingleton_fundamentalGroup x

/-- **A locally trivial map is as connected as its fibre.** If every point of the base of
`p : E → B` lies in the base set of a trivialization with fibre `F`, where `F` is nonempty and
`π_k(F)` is trivial for every `k < n` at every base point, then `p` is `n`-connected. -/
theorem isNConnected_of_exists_trivialization {p : C(E, B)} [Nonempty F]
    (h : ∀ b, ∃ e : Trivialization F p, b ∈ e.baseSet) {n : ℕ}
    (hF : ∀ (x : F) k, k < n → Subsingleton (π_ k F x)) : p.IsNConnected n := by
  -- The lift of `p` to a common universe is a Serre fibration with fibres homeomorphic to `F`.
  have hp : (uliftHom h).hom.IsNConnected n := by
    refine (TopCat.isNConnected_iff_of_mem_serreFibrations (mem_serreFibrations_uliftHom h) n).2
      fun ⟨b⟩ ↦ ?_
    obtain ⟨e, hb⟩ := h b
    let φ := uliftHomFiberHomeomorph h hb
    exact ⟨‹Nonempty F›.map φ.symm, fun x k hk ↦
      have := hF (φ x) k hk
      (HomotopyGroup.homeomorphEquiv φ x).subsingleton⟩
  exact (Homeomorph.ulift.symm.isWeakHomotopyEquivalence.isNConnected_iff_of_comp_eq
    Homeomorph.ulift.symm.isWeakHomotopyEquivalence (i := p) (j := (uliftHom h).hom) rfl).1 hp

/-- **A locally trivial map with weakly contractible fibre is a weak homotopy equivalence.** If
every point of the base of `p : E → B` lies in the base set of a trivialization with fibre `F`,
where `F` is nonempty and all of its homotopy groups are trivial, then `p` is a weak homotopy
equivalence. -/
theorem isWeakHomotopyEquivalence_of_exists_trivialization {p : C(E, B)} [Nonempty F]
    (h : ∀ b, ∃ e : Trivialization F p, b ∈ e.baseSet)
    (hF : ∀ (x : F) (k : ℕ), Subsingleton (π_ k F x)) : p.IsWeakHomotopyEquivalence :=
  ContinuousMap.isWeakHomotopyEquivalence_iff_forall_isNConnected.2 fun _ ↦
    isNConnected_of_exists_trivialization h fun x k _ ↦ hF x k

end TauCeti

namespace FiberBundle

variable {B F : Type*} [TopologicalSpace B] [TopologicalSpace F] {E : B → Type*}
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]

/-- **The homotopy of the total space of a fibre bundle is bounded by that of the base and of the
fibre.** If `π_N(B, x.proj)` is trivial and `π_N(F, y)` is trivial at every point `y`, for a finite
index type `N`, then `π_N(TotalSpace F E, x)` is trivial. -/
theorem subsingleton_homotopyGroup_totalSpace (x : TotalSpace F E) {N : Type*} [Finite N]
    (hB : Subsingleton (HomotopyGroup N B x.proj))
    (hF : ∀ y : F, Subsingleton (HomotopyGroup N F y)) :
    Subsingleton (HomotopyGroup N (TotalSpace F E) x) :=
  TauCeti.subsingleton_homotopyGroup_of_exists_trivialization
    (exists_trivialization_mem_baseSet F E) x hB hF

/-- **The total space of a fibre bundle with path-connected base and fibre is path-connected.** -/
instance pathConnectedSpace_totalSpace [PathConnectedSpace B] [PathConnectedSpace F] :
    PathConnectedSpace (TotalSpace F E) :=
  TauCeti.pathConnectedSpace_of_exists_trivialization (exists_trivialization_mem_baseSet F E)

/-- **The total space of a fibre bundle with `n`-connected base and fibre is `n`-connected.** If
`π_k(B, b)` is trivial for every `k ≤ n`, and the homotopy groups `π_k` of the model fibre `F` are
trivial at every point for every `k ≤ n`, then the homotopy groups `π_k` of the total space are
trivial at every point for every `k ≤ n`. -/
theorem forall_subsingleton_homotopyGroup_totalSpace (b : B) {n : ℕ}
    (hB : ∀ k ≤ n, Subsingleton (π_ k B b)) (hF : ∀ k ≤ n, ∀ y : F, Subsingleton (π_ k F y)) :
    ∀ k ≤ n, ∀ x : TotalSpace F E, Subsingleton (π_ k (TotalSpace F E) x) :=
  TauCeti.forall_subsingleton_homotopyGroup_of_exists_trivialization
    (exists_trivialization_mem_baseSet F E) b hB hF

/-- **The total space of a fibre bundle with simply connected base and fibre is simply
connected.** For instance, for `n ≥ 2` the total space of a fibre bundle with fibre the sphere
`Sⁿ` over a simply connected base is simply connected. -/
instance simplyConnectedSpace_totalSpace [SimplyConnectedSpace B] [SimplyConnectedSpace F] :
    SimplyConnectedSpace (TotalSpace F E) :=
  TauCeti.simplyConnectedSpace_of_exists_trivialization (exists_trivialization_mem_baseSet F E)

variable (F E) in
/-- **The projection of a fibre bundle with weakly contractible fibre is a weak homotopy
equivalence.** If the model fibre `F` is nonempty and all of its homotopy groups are trivial, then
the projection `TotalSpace F E → B` is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_proj [Nonempty F]
    (hF : ∀ (x : F) (k : ℕ), Subsingleton (π_ k F x)) :
    (⟨TotalSpace.proj, continuous_proj F E⟩ : C(TotalSpace F E, B)).IsWeakHomotopyEquivalence :=
  TauCeti.isWeakHomotopyEquivalence_of_exists_trivialization
    (exists_trivialization_mem_baseSet F E) hF

end FiberBundle
