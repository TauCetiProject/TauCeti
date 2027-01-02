/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Connected.Clopen
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic

/-!
# Points of locally constant orbit type

Let a group `G` act on a topological space `M`. The *orbit type* of a point `x` is the conjugacy
class of its stabilizer `G_x`; the stabilizer of a translate `g • x` is the conjugate
`g G_x g⁻¹`, so the orbit type is constant along orbits. This file studies the set
`TauCeti.MulAction.principalPoints G M` of the points `x` near which the orbit type is constant:
every point `y` near `x` has a translate `g • y` with stabilizer exactly `G_x`.

These are the points on the principal orbits of the action, in the local sense. For a proper smooth
action of a Lie group they are exactly the points whose stabilizer is locally minimal, and they
form a dense open set
(`ProperSMul.mem_principalPoints_iff`, `ProperSMul.dense_principalPoints`, in
`TauCeti.Geometry.Manifold.GroupAction.Slice.OrbitType.Principal`). This file studies local orbit
type for actions on a topological space.

* **Openness.** The set of principal points is open
  (`TauCeti.MulAction.isOpen_principalPoints`): if the orbit type is constant on a neighbourhood
  of `x`, it is constant on a neighbourhood of every point of that neighbourhood.
  In particular, an open set all of whose points have stabilizers conjugate to one subgroup
  consists of principal points (`TauCeti.MulAction.subset_principalPoints_of_isOpen`).
* **Invariance.** When `G` acts by homeomorphisms, `g • x` is principal exactly when `x` is
  (`TauCeti.MulAction.smul_mem_principalPoints_iff`).
* **Constancy on connected sets.** The relation "`x` and `y` have conjugate stabilizers" is an
  equivalence relation whose classes are open in the set of principal points. So on a preconnected
  set of principal points all stabilizers are conjugate
  (`TauCeti.MulAction.exists_stabilizer_smul_eq_of_isPreconnected`): the orbit type is constant on
  each connected component of the set of principal points. For an action by homeomorphisms the
  quotient map is open, so it suffices that the *orbits* of the set form a preconnected subset of
  the orbit space (`TauCeti.MulAction.exists_stabilizer_smul_eq_of_isPreconnected_image`). The
  same holds for any invariant set on which the orbit type is locally constant, whether or not its
  points are principal
  (`TauCeti.MulAction.exists_stabilizer_smul_eq_of_eventually_nhdsWithin`).

## Main definitions

* `TauCeti.MulAction.principalPoints G M`: the points near which the orbit type is constant.

## Main results

* `Filter.Eventually.mem_principalPoints_iff_eventually_stabilizer_eq` gives the criterion by
  local constancy of the stabilizer itself when nearby stabilizers lie in a finite stabilizer.
* `TauCeti.MulAction.isOpen_principalPoints`: the principal points form an open set.
* `TauCeti.MulAction.subset_principalPoints_of_isOpen`: an open set of constant orbit type
  consists of principal points.
* `TauCeti.MulAction.smul_mem_principalPoints_iff`: it is invariant under the action.
* `TauCeti.MulAction.mk_mem_image_principalPoints_iff`: an orbit is principal exactly when its
  points are.
* `TauCeti.MulAction.isOpen_image_principalPoints` gives openness of the principal orbits.
* `TauCeti.MulAction.exists_stabilizer_smul_eq_of_isPreconnected`: on a preconnected set of
  principal points all stabilizers are conjugate.
* `TauCeti.MulAction.exists_stabilizer_smul_eq_of_eventually_nhdsWithin`: on an invariant set whose
  orbits form a preconnected subset of the orbit space, stabilizers that are locally conjugate are
  conjugate.
* `TauCeti.MulAction.exists_stabilizer_smul_eq_of_isPreconnected_image`: the same for a set of
  principal points whose orbits form a preconnected subset of the orbit space.

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972,
  Chapter IV, § 3 (principal orbits).
* J. J. Duistermaat and J. A. C. Kolk, *Lie Groups*, Universitext, Springer, 2000, § 2.8
  (principal orbits of proper actions).
-/

public section

open Filter MulAction Set Topology

namespace TauCeti.MulAction

variable (G M : Type*) [Group G] [MulAction G M] [TopologicalSpace M]

/-- The **principal points** of an action of `G` on `M`, in the local sense: the points `x` near
which the orbit type is constant, that is, every point `y` near `x` has a translate `g • y` whose
stabilizer is exactly the stabilizer `G_x` of `x`. -/
def principalPoints : Set M :=
  {x | ∀ᶠ y in 𝓝 x, ∃ g : G, stabilizer G (g • y) = stabilizer G x}

variable {G M}

theorem mem_principalPoints {x : M} :
    x ∈ principalPoints G M ↔ ∀ᶠ y in 𝓝 x, ∃ g : G, stabilizer G (g • y) = stabilizer G x :=
  Iff.rfl

/-- If nearby stabilizers lie in the finite stabilizer of `x`, local constancy of the orbit type
is equivalent to local constancy of the stabilizer itself. -/
theorem _root_.Filter.Eventually.mem_principalPoints_iff_eventually_stabilizer_eq {x : M}
    [Finite (stabilizer G x)]
    (hle : ∀ᶠ y in 𝓝 x, stabilizer G y ≤ stabilizer G x) :
    x ∈ principalPoints G M ↔ ∀ᶠ y in 𝓝 x, stabilizer G y = stabilizer G x := by
  refine ⟨fun h ↦ ?_, fun h ↦ mem_principalPoints.2 (h.mono fun y hy ↦ ⟨1, ?_⟩)⟩
  · filter_upwards [hle, mem_principalPoints.1 h] with y hy ⟨g, hg⟩
    exact Subgroup.eq_of_le_of_card_ge hy (by rw [← hg, TauCeti.card_stabilizer_smul])
  · simpa only [one_smul] using hy

/-- **The principal points form an open set.** -/
theorem isOpen_principalPoints : IsOpen (principalPoints G M) := by
  -- If every point of a neighbourhood `U` of `x` has a stabilizer conjugate to `G_x`, then every
  -- point of `U` has a stabilizer conjugate to that of any other point of `U`.
  refine isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_
  filter_upwards [(mem_principalPoints.mp hx).eventually_nhds] with y hy
  refine mem_principalPoints.mpr ?_
  filter_upwards [hy] with z ⟨g, hg⟩
  -- `G_(g • z) = G_x` and `G_(h • y) = G_x` for some `h`, so `G_((h⁻¹ * g) • z) = G_y`.
  obtain ⟨h, hh⟩ := hy.self_of_nhds
  exact ⟨h⁻¹ * g, stabilizer_mul_smul_eq (stabilizer_inv_smul_eq hh) hg⟩

/-- **Open sets of constant orbit type consist of principal points.** If every point of an open
set `U` has a translate with stabilizer `H`, then every point of `U` is principal. -/
theorem subset_principalPoints_of_isOpen {U : Set M} (hU : IsOpen U) {H : Subgroup G}
    (h : ∀ y ∈ U, ∃ g : G, stabilizer G (g • y) = H) : U ⊆ principalPoints G M := by
  intro y hy
  obtain ⟨g, hg⟩ := h y hy
  filter_upwards [hU.mem_nhds hy] with z hz
  obtain ⟨g', hg'⟩ := h z hz
  exact ⟨g⁻¹ * g', by rw [mul_smul, stabilizer_smul_eq_stabilizer_map_conj, hg', ← hg,
    ← stabilizer_smul_eq_stabilizer_map_conj, inv_smul_smul]⟩

/-- **The principal points are invariant under the action.** For an action by homeomorphisms, a
translate `g • x` is a principal point exactly when `x` is. -/
@[simp]
theorem smul_mem_principalPoints_iff [ContinuousConstSMul G M] (g : G) {x : M} :
    g • x ∈ principalPoints G M ↔ x ∈ principalPoints G M := by
  -- It suffices to show that translates of principal points are principal.
  suffices h : ∀ (g : G) (x : M), x ∈ principalPoints G M → g • x ∈ principalPoints G M from
    ⟨fun hx ↦ inv_smul_smul g x ▸ h g⁻¹ _ hx, h g x⟩
  intro g x hx
  -- Points near `g • x` are translates `g • y` of points `y` near `x`.
  have hcont : Tendsto (fun y ↦ g⁻¹ • y) (𝓝 (g • x)) (𝓝 x) := by
    simpa only [inv_smul_smul] using (continuous_const_smul g⁻¹).tendsto (g • x)
  refine mem_principalPoints.mpr ?_
  filter_upwards [hcont.eventually (mem_principalPoints.mp hx)] with y ⟨h, hh⟩
  refine ⟨g * h * g⁻¹, ?_⟩
  rw [mul_smul, mul_smul, stabilizer_smul_eq_stabilizer_map_conj g, hh,
    ← stabilizer_smul_eq_stabilizer_map_conj]

/-- **Principal orbits.** For an action by homeomorphisms, the orbit of `x` is the orbit of a
principal point exactly when `x` itself is a principal point. -/
theorem mk_mem_image_principalPoints_iff [ContinuousConstSMul G M] {x : M} :
    Quotient.mk (orbitRel G M) x ∈ Quotient.mk (orbitRel G M) '' principalPoints G M ↔
      x ∈ principalPoints G M := by
  refine ⟨?_, fun hx ↦ mem_image_of_mem _ hx⟩
  rintro ⟨y, hy, hyx⟩
  obtain ⟨g, rfl⟩ := orbitRel_apply.1 (Quotient.exact hyx)
  exact (smul_mem_principalPoints_iff g).1 hy

/-- For an action by homeomorphisms, the image of the principal points is open in the orbit
space. -/
theorem isOpen_image_principalPoints [ContinuousConstSMul G M] :
    IsOpen (Quotient.mk (orbitRel G M) '' principalPoints G M) :=
  MulAction.isOpenQuotientMap_quotientMk.isOpenMap _ isOpen_principalPoints

/-- **The orbit type is constant on connected sets of principal points.** If `s` is a preconnected
set of principal points, then any two points `x, y ∈ s` have conjugate stabilizers: some
translate `g • y` has stabilizer exactly `G_x`. -/
theorem exists_stabilizer_smul_eq_of_isPreconnected {s : Set M} (hs : IsPreconnected s)
    (hsP : s ⊆ principalPoints G M) {x y : M} (hx : x ∈ s) (hy : y ∈ s) :
    ∃ g : G, stabilizer G (g • y) = stabilizer G x := by
  refine hs.induction₂ (fun x y ↦ ∃ g : G, stabilizer G (g • y) = stabilizer G x)
    (fun z hz ↦ ?_) (fun _ _ _ _ _ _ ⟨g, hg⟩ ⟨h, hh⟩ ↦ ⟨g * h, stabilizer_mul_smul_eq hg hh⟩)
    (fun _ _ _ _ ⟨g, hg⟩ ↦ ⟨g⁻¹, stabilizer_inv_smul_eq hg⟩) hx hy
  exact nhdsWithin_le_nhds (mem_principalPoints.mp (hsP hz))

/-- **A locally constant orbit type is constant over connected sets of orbits.** For an action by
homeomorphisms, let `s` be an invariant set whose orbits form a preconnected subset of the orbit
space. If the orbit type is locally constant on `s`, that is, every point of `s` near `x ∈ s` has a
translate with stabilizer exactly `G_x`, then any two points `x, y ∈ s` have conjugate stabilizers:
some translate `g • y` has stabilizer exactly `G_x`. The points of `s` need not be principal, as
nothing is asked of the points near `x` outside `s`. -/
theorem exists_stabilizer_smul_eq_of_eventually_nhdsWithin [ContinuousConstSMul G M] {s : Set M}
    (hsG : ∀ g : G, ∀ x ∈ s, g • x ∈ s) (hs : IsPreconnected (Quotient.mk (orbitRel G M) '' s))
    (hloc : ∀ x ∈ s, ∀ᶠ y in 𝓝[s] x, ∃ g : G, stabilizer G (g • y) = stabilizer G x)
    {x y : M} (hx : x ∈ s) (hy : y ∈ s) : ∃ g : G, stabilizer G (g • y) = stabilizer G x := by
  -- Conjugacy of the stabilizers of points, read on their orbits.
  let R : orbitRel.Quotient G M → orbitRel.Quotient G M → Prop := fun p q ↦
    ∀ x' y', Quotient.mk _ x' = p → Quotient.mk _ y' = q →
      ∃ g : G, stabilizer G (g • y') = stabilizer G x'
  refine hs.induction₂ R ?_ ?_ ?_ (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) x y rfl rfl
  · -- Near the orbit of `x₀ ∈ s` every orbit in `s` has a point with stabilizer `G_x₀`.
    rintro _ ⟨x₀, hx₀, rfl⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (isOpenMap_quotient_mk'_mul.image_mem_nhds (eventually_nhdsWithin_iff.1 (hloc x₀ hx₀)))]
    rintro _ ⟨z, hz, hzy⟩ ⟨y₀, hy₀, rfl⟩ x' y' hxx hyy
    obtain ⟨c, rfl⟩ := orbitRel_apply.1 (Quotient.exact hzy)
    obtain ⟨g₀, hg₀⟩ := hy₀ (inv_smul_smul c y₀ ▸ hsG c⁻¹ _ hz)
    obtain ⟨a, rfl⟩ := orbitRel_apply.1 (Quotient.exact hxx)
    obtain ⟨b, rfl⟩ := orbitRel_apply.1 (Quotient.exact hyy)
    exact ⟨a * g₀ * b⁻¹, by rw [mul_smul, inv_smul_smul, mul_smul,
      stabilizer_smul_eq_stabilizer_map_conj, hg₀, ← stabilizer_smul_eq_stabilizer_map_conj]⟩
  · rintro _ _ _ - ⟨z, -, rfl⟩ - hpq hqr x' y' hx' hy'
    obtain ⟨g, hg⟩ := hpq x' z hx' rfl
    obtain ⟨h, hh⟩ := hqr z y' rfl hy'
    exact ⟨g * h, stabilizer_mul_smul_eq hg hh⟩
  · intro _ _ _ _ hpq x' y' hx' hy'
    obtain ⟨g, hg⟩ := hpq y' x' hy' hx'
    exact ⟨g⁻¹, stabilizer_inv_smul_eq hg⟩

/-- **The orbit type is constant over connected sets of principal orbits.** For an action by
homeomorphisms, if `s` is a set of principal points whose orbits form a preconnected subset of the
orbit space, then any two points `x, y ∈ s` have conjugate stabilizers: some translate `g • y` has
stabilizer exactly `G_x`. Unlike `TauCeti.MulAction.exists_stabilizer_smul_eq_of_isPreconnected`,
the set `s` itself need not be preconnected. -/
theorem exists_stabilizer_smul_eq_of_isPreconnected_image [ContinuousConstSMul G M] {s : Set M}
    (hs : IsPreconnected (Quotient.mk (orbitRel G M) '' s)) (hsP : s ⊆ principalPoints G M)
    {x y : M} (hx : x ∈ s) (hy : y ∈ s) : ∃ g : G, stabilizer G (g • y) = stabilizer G x := by
  -- The union of the orbits of `s` is invariant, consists of principal points and has the same
  -- image in the orbit space.
  have himage : Quotient.mk (orbitRel G M) '' (Quotient.mk (orbitRel G M) ⁻¹'
      (Quotient.mk (orbitRel G M) '' s)) = Quotient.mk (orbitRel G M) '' s :=
    image_preimage_eq _ Quotient.mk_surjective
  refine exists_stabilizer_smul_eq_of_eventually_nhdsWithin (fun g z hz ↦ ?_) (himage.symm ▸ hs)
    (fun z hz ↦ nhdsWithin_le_nhds (mem_principalPoints.1
      (mk_mem_image_principalPoints_iff.1 (image_mono hsP hz))))
    (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  rwa [mem_preimage, Quotient.sound (orbitRel_apply.2 (mem_orbit z g))]

end TauCeti.MulAction
