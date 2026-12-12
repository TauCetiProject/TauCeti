/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.GroupAction.CleanNeighbourhood
public import TauCeti.Topology.Algebra.GroupAction.Quotient

import Mathlib.Algebra.Module.PUnit
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The finite-quotient chart at a clean neighbourhood

Let a group `G` act by continuous maps on a topological space `X`, and let `W` be a `G`-clean
neighbourhood of a point `x` (`TauCeti.MulAction.IsGClean`), with stabiliser `H = H_x`. Near the
orbit of `x`, the orbit space `X / G` is the orbit space `W / H`:

* `W` is invariant under `H` (`TauCeti.MulAction.IsGClean.subMulAction`), and the map
  `W / H → X / G` sending an `H`-orbit to its `G`-orbit is an open embedding
  (`TauCeti.MulAction.IsGClean.isOpenEmbedding_orbitRelQuotientMap`);
* `W / H` is homeomorphic to the orbit space under `G` of the union `⋃ g, g • W` of the translates
  of `W`, an open `G`-invariant subset of `X`, by `[w] ↦ [w]`
  (`TauCeti.MulAction.IsGClean.orbitRelQuotientHomeomorph`);
* for every open `H`-invariant subset `V` containing `W`, the map `W / H → V / H` is an open
  embedding, by `SubMulAction.isOpenEmbedding_orbitRelQuotientMap_inclusionOfLE`.

So a chart of `V / H`, for instance the adic spectrum of the `H`-invariants of an `H`-stable
affinoid `V`, restricts to a chart of `X / G` near the orbit of `x`.

Hansen and Johansson obtain clean neighbourhoods of a point `x` together with the closure of `{x}`
by pulling back a clean neighbourhood `U` of the image of `x` under a continuous equivariant map
`f : X → Y` to a Hausdorff space, for them the maximal Hausdorff quotient of a quasicompact
invariant open. If `f x` has the same stabiliser as `x` and `V` is an open set stable under the
stabiliser and containing the closure of `{x}`, then `f ⁻¹' U ∩ V` is a clean neighbourhood of `x`
containing the closure of `{x}` (`TauCeti.MulAction.IsGClean.preimage_inter`); a `T1` target is
enough for this.

The orbit relation of `H` restricted to a subset `W`, `w ~ w'` when `h • w = w'` for some
`h ∈ H`, is Mathlib's `(MulAction.orbitRel H X).comap Subtype.val`; on an `H`-invariant subset it
is the orbit relation of `H` acting on `W` (`SubMulAction.orbitRel_of_subMul`), which is the one
used here.

## Main definitions

* `TauCeti.MulAction.IsGClean.subMulAction`: a clean neighbourhood of `x` as a subset invariant
  under the stabiliser of `x`.
* `TauCeti.MulAction.IsGClean.orbitRelQuotientHomeomorph`: the homeomorphism
  `W / H_x ≃ₜ (⋃ g, g • W) / G`.

## Main results

* `TauCeti.MulAction.IsGClean.isOpenEmbedding_orbitRelQuotientMap`: `W / H_x → X / G` is an open
  embedding.
* `TauCeti.MulAction.IsGClean.orbitRelQuotientHomeomorph_mk`,
  `TauCeti.MulAction.IsGClean.orbitRelQuotientHomeomorph_symm_mk`: the chart and its inverse on
  orbits of points.
* `TauCeti.MulAction.IsGClean.preimage_inter`: clean neighbourhoods of a point and of its closure
  from a clean neighbourhood of its image.

## References

* D. Hansen and C. Johansson, *Perfectoid Shimura varieties and the Calegari–Emerton conjectures*,
  arXiv:2011.03951v2, §5.1: Theorem 5.3 and its proof, pp. 28–29.
-/

public section

open Function Set Topology MulAction

open scoped Pointwise

namespace TauCeti.MulAction

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] {x : X} {W : Set X}

namespace IsGClean

/-- A `G`-clean neighbourhood of `x`, as a subset invariant under the stabiliser of `x`. -/
def subMulAction (hW : IsGClean G x W) : SubMulAction (stabilizer G x) X where
  carrier := W
  smul_mem' h y hy := by
    have := smul_mem_smul_set (a := (h : G)) hy
    rwa [hW.smul_eq _ h.property] at this

@[simp, norm_cast]
theorem coe_subMulAction (hW : IsGClean G x W) : (hW.subMulAction : Set X) = W :=
  (rfl)

@[simp]
theorem mem_subMulAction (hW : IsGClean G x W) {y : X} : y ∈ hW.subMulAction ↔ y ∈ W :=
  Iff.rfl

/-- An element of `G` carrying a point of a clean neighbourhood of `x` into it fixes `x`: the
clean neighbourhood is a slice for the stabiliser of `x`. -/
private theorem mem_stabilizer_of_smul_mem (hW : IsGClean G x W) (g : G) (y : X)
    (hy : y ∈ hW.subMulAction) (hgy : g • y ∈ hW.subMulAction) : g ∈ stabilizer G x :=
  (hW.smul_mem_iff hy).mp hgy

variable [ContinuousConstSMul G X]

/-- **The orbit space near a clean neighbourhood.** For a `G`-clean neighbourhood `W` of `x`, the
map `W / H_x → X / G` sending the orbit of a point under the stabiliser of `x` to its `G`-orbit is
an open embedding. -/
theorem isOpenEmbedding_orbitRelQuotientMap (hW : IsGClean G x W) :
    IsOpenEmbedding hW.subMulAction.orbitRelQuotientMap :=
  hW.subMulAction.isOpenEmbedding_orbitRelQuotientMap hW.isOpen hW.mem_stabilizer_of_smul_mem

/-- **The finite-quotient chart.** For a `G`-clean neighbourhood `W` of `x`, sending the orbit of
a point of `W` under the stabiliser `H_x` to its `G`-orbit in the union `⋃ g, g • W` of the
translates of `W` is a homeomorphism `W / H_x ≃ₜ (⋃ g, g • W) / G` (Hansen–Johansson, proof of
Theorem 5.3). -/
noncomputable def orbitRelQuotientHomeomorph (hW : IsGClean G x W) :
    orbitRel.Quotient (stabilizer G x) hW.subMulAction ≃ₜ
      orbitRel.Quotient G (SubMulAction.closure G W) :=
  -- The underlying set of `hW.subMulAction` is `W` by definition (`coe_subMulAction`).
  hW.subMulAction.orbitRelQuotientHomeomorphClosure hW.isOpen hW.mem_stabilizer_of_smul_mem

/-- The finite-quotient chart sends the orbit of `w ∈ W` under the stabiliser of `x` to the
`G`-orbit of `w`. -/
@[simp]
theorem orbitRelQuotientHomeomorph_mk (hW : IsGClean G x W) (w : hW.subMulAction) :
    hW.orbitRelQuotientHomeomorph (Quotient.mk _ w) =
      Quotient.mk _ ⟨w, SubMulAction.subset_closure (hW.mem_subMulAction.mp w.property)⟩ := by
  rw [orbitRelQuotientHomeomorph]
  exact SubMulAction.orbitRelQuotientHomeomorphClosure_mk _ _ _ w

/-- The inverse of the finite-quotient chart sends the `G`-orbit of a point `t` of `⋃ g, g • W` to
the orbit, under the stabiliser of `x`, of any translate `g • t` lying in `W`. -/
theorem orbitRelQuotientHomeomorph_symm_mk (hW : IsGClean G x W)
    (t : SubMulAction.closure G W) {g : G} (hg : g • (t : X) ∈ W) :
    hW.orbitRelQuotientHomeomorph.symm (Quotient.mk _ t) =
      Quotient.mk _ ⟨g • (t : X), hW.mem_subMulAction.mpr hg⟩ := by
  rw [orbitRelQuotientHomeomorph]
  exact SubMulAction.orbitRelQuotientHomeomorphClosure_symm_mk _ _ _ t (hW.mem_subMulAction.mpr hg)

end IsGClean

/-- **Clean neighbourhoods of a point and of its closure.** Let `f : X → Y` be a continuous
equivariant map to a `T1` space such that every element of `G` fixing `f x` fixes `x`, let `U` be a
`G`-clean neighbourhood of `f x`, and let `V` be an open set stable under the stabiliser of `x` and
containing the closure of `{x}`. Then `f ⁻¹' U ∩ V` is a `G`-clean neighbourhood of `x` containing
the closure of `{x}` (Hansen–Johansson, proof of Theorem 5.3, where `f` is the projection to a
maximal Hausdorff quotient). -/
theorem IsGClean.preimage_inter {Y : Type*} [TopologicalSpace Y] [T1Space Y] [MulAction G Y]
    {U : Set Y} {V : Set X} (f : X →[G] Y) (hf : Continuous f)
    (hstab : ∀ g : G, g • f x = f x → g • x = x) (hU : IsGClean G (f x) U) (hV : IsOpen V)
    (hVs : ∀ g : G, g • x = x → g • V = V) (hxV : closure {x} ⊆ V) :
    IsGClean G x (f ⁻¹' U ∩ V) ∧ closure {x} ⊆ f ⁻¹' U ∩ V := by
  refine ⟨(hU.preimage f hf hstab).inter_of_isOpen hV (hxV (subset_closure rfl)) hVs,
    subset_inter ?_ hxV⟩
  -- The closure of `{x}` maps into the closure of `{f x}`, which is `{f x}` in a `T1` space.
  exact (closure_minimal (singleton_subset_iff.mpr rfl) (isClosed_singleton.preimage hf)).trans
    (preimage_mono (singleton_subset_iff.mpr hU.mem))

/-! ### Examples -/

-- The orbit relation of the trivial subgroup restricted to a subset is equality.
example (W : Set X) : (orbitRel (⊥ : Subgroup G) X).comap (Subtype.val : W → X) = ⊥ := by
  ext y z
  simp [Setoid.comap_rel, orbitRel_apply, mem_orbit_iff, Subtype.ext_iff, eq_comm]

-- The orbit relation restricted to the empty set has an empty quotient.
example (H : Subgroup G) :
    IsEmpty (Quotient ((orbitRel H X).comap (Subtype.val : (∅ : Set X) → X))) :=
  ⟨fun q ↦ q.inductionOn fun y ↦ y.property⟩

-- For the transitive permutation action on two points, the restricted orbit relation of the
-- whole group identifies the two points, so its quotient is a single point.
example : Subsingleton (Quotient ((orbitRel (⊤ : Subgroup (Equiv.Perm (Fin 2))) (Fin 2)).comap
    (Subtype.val : ↥(univ : Set (Fin 2)) → Fin 2))) := by
  refine ⟨fun q q' ↦ Quotient.inductionOn₂ q q' fun y z ↦
    Quotient.sound (Setoid.comap_rel _ _ _ _ |>.mpr (orbitRel_apply.mpr (mem_orbit_iff.mpr ?_)))⟩
  exact ⟨⟨Equiv.swap (z : Fin 2) y, trivial⟩, Equiv.swap_apply_left _ _⟩

-- The stabiliser hypothesis of `IsGClean.preimage` cannot be dropped: for the swap of the two
-- points of `Fin 2` and the map to a point, the point is clean at the image of `0`, but its
-- preimage is not clean at `0`, whose stabiliser is smaller than that of its image.
example (f : Fin 2 →[Equiv.Perm (Fin 2)] PUnit) :
    IsGClean (Equiv.Perm (Fin 2)) (f 0) univ ∧
      ¬IsGClean (Equiv.Perm (Fin 2)) (0 : Fin 2) (f ⁻¹' univ) := by
  refine ⟨(isGClean_iff_of_forall_smul_eq fun _ _ ↦ rfl).mpr ⟨isOpen_univ, mem_univ _⟩,
    fun h ↦ ?_⟩
  have := (h.smul_mem_iff (mem_univ 0) (g := Equiv.swap 0 1)).mp (mem_univ _)
  simp at this

-- For `ℤ/2 = ℤˣ` acting on `ℝ` by negation, take a clean neighbourhood `W` of `1`. Then `-1` lies
-- in a translate of `W`, and the inverse chart sends its orbit to the class of `1` in `W / H_1`.
example {W : Set ℝ} (hW : IsGClean ℤˣ (1 : ℝ) W) :
    hW.orbitRelQuotientHomeomorph.symm
        (Quotient.mk _ ⟨-1, SubMulAction.mem_closure_iff_exists_smul_mem.mpr
          ⟨-1, by simpa [Units.neg_smul] using hW.mem⟩⟩) =
      Quotient.mk _ ⟨1, hW.mem⟩ := by
  rw [hW.orbitRelQuotientHomeomorph_symm_mk _ (g := -1) (by simpa [Units.neg_smul] using hW.mem)]
  congr 1
  ext
  simp [Units.neg_smul]

end TauCeti.MulAction
