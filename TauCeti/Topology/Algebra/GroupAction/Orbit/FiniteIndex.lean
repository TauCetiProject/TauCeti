/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.LocallyClosed
import Mathlib.GroupTheory.GroupAction.Blocks
import TauCeti.GroupTheory.GroupAction.Orbit.Basic
import TauCeti.GroupTheory.GroupAction.Orbit.Quotient

/-!
# Closed orbits and subgroups of finite index

Let a group `G` act on a topological space `X` by homeomorphisms, and let `K` be a subgroup of
finite index, not necessarily normal. The orbit `G • x` is the finite union of the translates of
the orbit `K • x`. This file compares the closedness of the two orbits, for instance for
simultaneous conjugation of tuples by a group and by a subgroup of finite index.

## Main results

* `Subgroup.isClosed_orbit_of_isClosed_orbit_subgroup`: if `K • x` is closed, then `G • x` is
  closed.
* `Subgroup.isClosed_orbit_subgroup_of_isLocallyClosed_of_isClosed_orbit`: if `K • x` is locally
  closed, then closedness of `G • x` implies closedness of `K • x`.
* `Subgroup.isClosed_orbit_subgroup_iff_of_isLocallyClosed`: the equivalence of the two
  statements.

## References

* G. Böckle, M. Harris, C. Khare, J. Thorne, *Ĝ-local systems on smooth projective curves are
  potentially automorphic*, Acta Math. 223 (2019), §3.1 (closed orbits of simultaneous
  conjugation).
-/

public section

open MulAction
open scoped Pointwise

namespace Subgroup

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [ContinuousConstSMul G X]
  (K : Subgroup G)

/-- If the orbit of a subgroup of finite index is closed, then the orbit of the group is closed:
it is a finite union of translates of the closed orbit. -/
theorem isClosed_orbit_of_isClosed_orbit_subgroup [K.FiniteIndex] (x : X)
    (h : IsClosed (orbit K x)) : IsClosed (orbit G x) := by
  rw [orbit_eq_iUnion_out_smul_orbit_subgroup K x]
  exact isClosed_iUnion_of_finite fun q ↦ h.smul q.out

/-- A locally closed orbit of a group is closed if the closure of the orbit through each point of
its closure contains the starting point. -/
private theorem isClosed_orbit_of_forall_mem_closure {x : X} (hx : IsLocallyClosed (orbit G x))
    (h : ∀ y ∈ _root_.closure (orbit G x), x ∈ _root_.closure (orbit G y)) :
    IsClosed (orbit G x) := by
  have hB : IsClosed (_root_.closure (orbit G x) \ orbit G x) := by
    simpa only [coborder, isOpen_compl_iff] using hx.isOpen_coborder
  refine isClosed_of_closure_subset fun y hy ↦ by_contra fun hyx ↦ ?_
  -- The orbit of `y` lies in the closed set `closure (G • x) \ G • x`, and so does `x`.
  have hsub : orbit G y ⊆ _root_.closure (orbit G x) \ orbit G x := by
    rintro _ ⟨g, rfl⟩
    refine ⟨smul_closure_orbit_subset g x (Set.smul_mem_smul_set hy), fun hg ↦ hyx ?_⟩
    simpa only [inv_smul_smul] using mem_orbit_of_mem_orbit g⁻¹ hg
  exact (_root_.closure_minimal hsub hB (h y hy)).2 (mem_orbit_self x)

/-- For a normal subgroup `N` of finite index and two points `z`, `y` of one `G`-orbit, if `y` lies
in the closure of `N • z`, then `z` lies in the closure of `N • y`. -/
private theorem mem_closure_orbit_comm_of_normal (N : Subgroup G) [N.Normal] [N.FiniteIndex]
    {y z : X} (hyz : y ∈ orbit G z) (hy : y ∈ _root_.closure (orbit N z)) :
    z ∈ _root_.closure (orbit N y) := by
  obtain ⟨g, rfl⟩ := hyz
  have : ContinuousConstSMul N X := ⟨fun n ↦ continuous_const_smul (n : G)⟩
  -- The closure `C` of `N • z` satisfies `g • C ⊆ C`, since `g • C` is the closure of `N • g • z`.
  have hC : _root_.closure (orbit N (g • z)) = g • _root_.closure (orbit N z) := by
    rw [← smul_orbit_eq_orbit_smul, closure_smul]
  have hg : g • _root_.closure (orbit N z) ⊆ _root_.closure (orbit N z) := by
    rw [← hC]
    refine _root_.closure_minimal ?_ isClosed_closure
    rintro _ ⟨n, rfl⟩
    exact smul_closure_orbit_subset n z (Set.smul_mem_smul_set hy)
  have hpow : ∀ n : ℕ, g ^ n • _root_.closure (orbit N z) ⊆ _root_.closure (orbit N z) := by
    intro n
    induction n with
    | zero => rw [pow_zero, one_smul]
    | succ n ih =>
      rw [pow_succ', mul_smul]
      exact (Set.smul_set_mono ih).trans hg
  -- A positive power `g ^ (m + 1)` lies in `N`, so `z` lies in `g ^ (m + 1) • C ⊆ g • C`.
  obtain ⟨n, hn, -, hgn⟩ := exists_pow_mem_of_index_ne_zero (FiniteIndex.index_ne_zero (H := N)) g
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hz : (g ^ (m + 1))⁻¹ • z ∈ _root_.closure (orbit N z) :=
    _root_.subset_closure ⟨⟨g ^ (m + 1), hgn⟩⁻¹, rfl⟩
  have hz' : z = g • g ^ m • (g ^ (m + 1))⁻¹ • z := by
    rw [← mul_smul g, ← pow_succ', smul_inv_smul]
  rw [hC]
  simpa only [← hz'] using Set.smul_mem_smul_set (a := g) (hpow m (Set.smul_mem_smul_set hz))

/-- Let `K` be a subgroup of finite index, and let the orbit `K • x` be locally closed. If the
orbit `G • x` is closed, then `K • x` is closed. -/
theorem isClosed_orbit_subgroup_of_isLocallyClosed_of_isClosed_orbit [K.FiniteIndex] (x : X)
    (hK : IsLocallyClosed (orbit K x)) (hG : IsClosed (orbit G x)) : IsClosed (orbit K x) := by
  have : ContinuousConstSMul K X := ⟨fun k ↦ continuous_const_smul (k : G)⟩
  refine isClosed_orbit_of_forall_mem_closure hK fun y hy ↦ ?_
  have hyG : y ∈ orbit G x := _root_.closure_minimal (orbit_subgroup_subset K x) hG hy
  -- The orbit `K • x` is the finite union of the translates `k • (N • x) = N • (k • x)`, where `N`
  -- is the normal core of `K`.
  have hN : orbit (K.normalCore.subgroupOf K) x = orbit K.normalCore x := by
    rw [orbit_subgroupOf, inf_eq_left.2 K.normalCore_le]
  rw [orbit_eq_iUnion_out_smul_orbit_subgroup (K.normalCore.subgroupOf K) x,
    closure_iUnion_of_finite, Set.mem_iUnion] at hy
  obtain ⟨q, hq⟩ := hy
  rw [hN, Subgroup.smul_def, smul_orbit_eq_orbit_smul] at hq
  have hy' : y ∈ orbit G ((q.out : G) • x) := by rwa [orbit_smul]
  have hx := orbit_subgroup_mono K.normalCore_le y
  have hkx : (q.out : G) • x ∈ _root_.closure (orbit K y) :=
    _root_.closure_mono hx (mem_closure_orbit_comm_of_normal K.normalCore hy' hq)
  simpa only [← Subgroup.smul_def, inv_smul_smul] using
    smul_closure_orbit_subset q.out⁻¹ y (Set.smul_mem_smul_set hkx)

/-- For a subgroup `K` of finite index with locally closed orbit `K • x`, the orbit `K • x` is
closed exactly when the orbit `G • x` is closed. -/
theorem isClosed_orbit_subgroup_iff_of_isLocallyClosed [K.FiniteIndex] (x : X)
    (hK : IsLocallyClosed (orbit K x)) : IsClosed (orbit K x) ↔ IsClosed (orbit G x) :=
  ⟨K.isClosed_orbit_of_isClosed_orbit_subgroup x,
    K.isClosed_orbit_subgroup_of_isLocallyClosed_of_isClosed_orbit x hK⟩

end Subgroup
