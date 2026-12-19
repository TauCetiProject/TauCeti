/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.LocallyClosed

/-!
# Closed orbits and subgroups of finite index

Let a group `G` act on a topological space `X` by homeomorphisms, and let `K` be a subgroup of
finite index. The orbit `G • x` is the finite union of the translates of the orbit `K • x`. This
file compares the closedness of the two orbits, for instance for simultaneous conjugation of
tuples by a group and by a normal subgroup of finite index.

## Main results

* `Subgroup.isClosed_orbit_of_isClosed_orbit_of_finiteIndex`: if `K • x` is closed, then
  `G • x` is closed.
* `Subgroup.isClosed_orbit_of_isLocallyClosed_of_isClosed_orbit`: if `K` is normal and `K • x`
  is locally closed, then closedness of `G • x` implies closedness of `K • x`.
* `Subgroup.isClosed_orbit_iff_of_isLocallyClosed`: the equivalence of the two statements.

## References

* G. Böckle, M. Harris, C. Khare, J. Thorne, *Ĝ-local systems on smooth projective curves are
  potentially automorphic*, Acta Math. 223 (2019), §3.1 (closed orbits of simultaneous
  conjugation).
-/

public section

open Set MulAction
open scoped Pointwise

namespace Subgroup

variable {G X : Type*} [Group G] [MulAction G X] (K : Subgroup G)

private lemma orbit_eq_iUnion_smul (x : X) :
    orbit G x = ⋃ q : G ⧸ K, q.out • (orbit K x : Set X) := by
  ext y
  constructor
  · intro hy
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hy
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul K g
    refine Set.mem_iUnion.mpr ⟨QuotientGroup.mk g, ?_⟩
    refine Set.mem_smul_set.mpr ⟨h⁻¹ • x, MulAction.mem_orbit x h⁻¹, ?_⟩
    rw [hh]
    simp [mul_smul, Subgroup.smul_def]
  · intro hy
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hy
    obtain ⟨z, hz, rfl⟩ := Set.mem_smul_set.mp hq
    obtain ⟨k, rfl⟩ := MulAction.mem_orbit_iff.mp hz
    exact MulAction.mem_orbit_iff.mpr ⟨q.out * k, by simp [mul_smul, Subgroup.smul_def]⟩

/-- The orbit of a point under a normal subgroup through `g • x` is the preimage of the orbit
through `x` under the action of `g⁻¹`. -/
private lemma orbit_smul_eq_preimage [K.Normal] (g : G) (x : X) :
    orbit K (g • x) = (fun y : X => g⁻¹ • y) ⁻¹' orbit K x := by
  ext y
  simp only [Set.mem_preimage, MulAction.mem_orbit_iff, Subgroup.smul_def]
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨⟨g⁻¹ * k * g, ?_⟩, by simp [mul_smul]⟩
    simpa using ‹K.Normal›.conj_mem k k.property g⁻¹
  · rintro ⟨k, hk⟩
    refine ⟨⟨g * k * g⁻¹, ‹K.Normal›.conj_mem k k.property g⟩, ?_⟩
    simp [mul_smul, hk]

private lemma exists_smul_eq_of_mem_orbit {z w : X} (hw : w ∈ orbit K z) :
    ∃ k : K, (k : G) • z = w := by
  obtain ⟨k, rfl⟩ := MulAction.mem_orbit_iff.mp hw
  exact ⟨k, (Subgroup.smul_def k z).symm⟩

/-- Every `K`-orbit through a point of `G • x` is the `K`-orbit through `q.out • x` for a coset
`q`, when `K` is normal. -/
private lemma exists_orbit_eq_out_smul [K.Normal] {y x : X} (hy : y ∈ orbit G x) :
    ∃ q : G ⧸ K, orbit K y = orbit K (q.out • x) := by
  obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hy
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul K g
  refine ⟨QuotientGroup.mk g, ?_⟩
  rw [hh]
  refine MulAction.orbit_eq_iff.mpr (MulAction.mem_orbit_iff.mpr
    ⟨⟨g * (h : G)⁻¹ * g⁻¹, ‹K.Normal›.conj_mem _ (K.inv_mem h.property) g⟩, ?_⟩)
  simp [Subgroup.smul_def, mul_smul]

variable [TopologicalSpace X] [ContinuousConstSMul G X]

private lemma isLocallyClosed_orbit_smul [K.Normal] {x : X} (hx : IsLocallyClosed (orbit K x))
    (g : G) : IsLocallyClosed (orbit K (g • x)) := by
  rw [orbit_smul_eq_preimage K g x]
  exact hx.preimage (continuous_const_smul g⁻¹)

private lemma isClosed_orbit_of_isClosed_orbit_smul [K.Normal] {x : X} (g : G)
    (h : IsClosed (orbit K (g • x))) : IsClosed (orbit K x) := by
  have h' := orbit_smul_eq_preimage K g⁻¹ (g • x)
  rw [inv_smul_smul] at h'
  rw [h']
  exact h.preimage (continuous_const_smul g⁻¹⁻¹)

/-- If the orbit of a subgroup of finite index is closed, then the orbit of the group is closed:
it is a finite union of translates of the closed orbit. -/
theorem isClosed_orbit_of_isClosed_orbit_of_finiteIndex [K.FiniteIndex] (x : X)
    (h : IsClosed (orbit K x)) : IsClosed (orbit G x) := by
  rw [orbit_eq_iUnion_smul K x]
  exact isClosed_iUnion_of_finite fun q => h.smul q.out

private lemma smul_mem_closure_orbit {z w : X} (k : K) (hw : w ∈ _root_.closure (orbit K z)) :
    (k : G) • w ∈ _root_.closure (orbit K z) := by
  refine map_mem_closure (continuous_const_smul (k : G)) hw fun t ht => ?_
  have h' := MulAction.mem_orbit_of_mem_orbit k ht
  rwa [Subgroup.smul_def] at h'

/-- A locally closed orbit is closed if the closure of the orbit through each point of its closure
contains the starting point. -/
private lemma isClosed_orbit_of_forall_mem_closure {y₀ : X} (hlc : IsLocallyClosed (orbit K y₀))
    (h : ∀ y ∈ _root_.closure (orbit K y₀), y₀ ∈ _root_.closure (orbit K y)) :
    IsClosed (orbit K y₀) := by
  have hB : IsClosed (_root_.closure (orbit K y₀) \ orbit K y₀) := by
    have h' := hlc.isOpen_coborder
    rw [coborder, isOpen_compl_iff] at h'
    exact h'
  refine _root_.closure_subset_iff_isClosed.mp (Set.sdiff_eq_empty.mp ?_)
  by_contra hne
  obtain ⟨y, hy1, hy2⟩ := Set.ne_empty_iff_nonempty.mp hne
  have hsub : orbit K y ⊆ _root_.closure (orbit K y₀) \ orbit K y₀ := by
    intro w hw
    obtain ⟨k, rfl⟩ := exists_smul_eq_of_mem_orbit K hw
    refine ⟨smul_mem_closure_orbit K k hy1, fun hw' => hy2 ?_⟩
    have h' := MulAction.mem_orbit_of_mem_orbit k⁻¹ hw'
    simpa [Subgroup.smul_def] using h'
  exact (_root_.closure_minimal hsub hB (h y hy1)).2 (MulAction.mem_orbit_self y₀)

/-- Let `K` be a normal subgroup of finite index, and let the orbit `K • x` be locally closed. If
the orbit `G • x` is closed, then `K • x` is closed. -/
theorem isClosed_orbit_of_isLocallyClosed_of_isClosed_orbit [K.Normal] [K.FiniteIndex] (x : X)
    (hK : IsLocallyClosed (orbit K x)) (hG : IsClosed (orbit G x)) : IsClosed (orbit K x) := by
  obtain ⟨f, hf⟩ : ∃ f : G ⧸ K → Set X, ∀ q, f q = _root_.closure (orbit K (q.out • x)) :=
    ⟨fun q => _root_.closure (orbit K (q.out • x)), fun _ => rfl⟩
  -- the strict inclusion of closures is a well-founded relation on the finite set `G ⧸ K`
  have : IsTrans (G ⧸ K) (fun a b => f a < f b) :=
    ⟨fun _ _ _ h₁ h₂ => lt_trans h₁ h₂⟩
  have : Std.Irrefl (fun a b : G ⧸ K => f a < f b) := ⟨fun a => lt_irrefl _⟩
  obtain ⟨q₀, -, hmin⟩ := (Finite.wellFounded_of_trans_of_irrefl
    (fun a b : G ⧸ K => f a < f b)).has_min univ ⟨QuotientGroup.mk 1, Set.mem_univ _⟩
  have hfq₀ : f q₀ = _root_.closure (orbit K (q₀.out • x)) := hf q₀
  refine isClosed_orbit_of_isClosed_orbit_smul K q₀.out
    (isClosed_orbit_of_forall_mem_closure K (isLocallyClosed_orbit_smul K hK q₀.out) ?_)
  intro y hy
  have hCZ : _root_.closure (orbit K (q₀.out • x)) ⊆ orbit G x := by
    refine _root_.closure_minimal (fun z hz => ?_) hG
    obtain ⟨k, rfl⟩ := exists_smul_eq_of_mem_orbit K hz
    exact MulAction.mem_orbit_iff.mpr ⟨(k : G) * q₀.out, by rw [mul_smul]⟩
  obtain ⟨q, hq⟩ := exists_orbit_eq_out_smul K (hCZ hy)
  have hfq : f q = _root_.closure (orbit K y) := by rw [hf q, ← hq]
  have hle : f q ≤ f q₀ := by
    rw [hfq, hfq₀]
    refine _root_.closure_minimal (fun w hw => ?_) isClosed_closure
    obtain ⟨k, rfl⟩ := exists_smul_eq_of_mem_orbit K hw
    exact smul_mem_closure_orbit K k hy
  have heq : f q = f q₀ := hle.lt_or_eq.resolve_left (hmin q (Set.mem_univ q))
  rw [← hfq, heq, hfq₀]
  exact _root_.subset_closure (MulAction.mem_orbit_self _)

/-- For a normal subgroup `K` of finite index with locally closed orbit `K • x`, the orbit `K • x`
is closed exactly when the orbit `G • x` is closed. -/
theorem isClosed_orbit_iff_of_isLocallyClosed [K.Normal] [K.FiniteIndex] (x : X)
    (hK : IsLocallyClosed (orbit K x)) : IsClosed (orbit K x) ↔ IsClosed (orbit G x) :=
  ⟨isClosed_orbit_of_isClosed_orbit_of_finiteIndex K x,
    isClosed_orbit_of_isLocallyClosed_of_isClosed_orbit K x hK⟩

end Subgroup
