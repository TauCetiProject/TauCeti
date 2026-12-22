/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Topology
public import Mathlib.Topology.Algebra.Ring.Compact
import Mathlib.RingTheory.Filtration
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Algebra.Module.Compact
import TauCeti.RingTheory.AdicCompletion.Sup
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Basic
import TauCeti.Topology.Algebra.Ring.Ideal

/-!
# The topology of a compact Hausdorff noetherian local ring is adic

Let `R` be a compact Hausdorff noetherian local ring with maximal ideal `m`, for instance the
valuation ring of a nonarchimedean local field or a complete noetherian local ring with finite
residue field and its `m`-adic topology. Mathlib shows that every power `m ^ n` is open
(`IsLocalRing.isOpen_maximalIdeal_pow`). Conversely, the powers `m ^ n` are compact, they decrease,
and they meet only in `0` by the Krull intersection theorem, so every neighbourhood of `0`
contains one of them. Hence the topology of `R` is its `m`-adic topology, with no completeness
or discreteness hypothesis. This identifies the neighbourhoods of the identity in the groups of
points over `R` of an affine group of finite type with its congruence subgroups.

More generally, whenever the maximal ideal of a local ring with continuous translations (for
instance a topological ring) is open, as it is for a compact Hausdorff noetherian local ring
(`IsLocalRing.isOpen_maximalIdeal`), the residue map is continuous for every topology on the
residue field, being constant on the open cosets of the maximal ideal.

## Main results

* `IsLocalRing.isAdic_maximalIdeal`: the topology of a compact Hausdorff noetherian local ring is
  its `m`-adic topology.
* `IsLocalRing.isAdicComplete_of_ne_top_of_compactSpace` gives completeness for every proper ideal.
* `RingHom.continuous_of_compactSpace_of_isNoetherianRing_of_isLinearTopology` and
  `RingEquiv.continuous_of_compactSpace_of_isNoetherianRing_of_isLocalRing` give automatic
  continuity from compact Hausdorff noetherian commutative rings into compact linearly
  topologized rings, in particular for isomorphisms of compact Hausdorff noetherian local rings.
* `IsLocalRing.continuous_residue`: the residue map of a local ring with continuous translations
  and open maximal ideal is continuous for every topology on its residue field.
* `RingHom.finite_codomain_of_surjective_of_isClosed_ker`: a field that is the quotient of a
  compact ring by a closed ideal is finite.
-/

public section

open Topology

namespace IsLocalRing

variable (R : Type*) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R]
  [T2Space R] [IsLocalRing R] [IsNoetherianRing R]

/-- **The topology of a compact Hausdorff noetherian local ring is its `m`-adic topology**: the
powers of the maximal ideal are open, and every neighbourhood of `0` contains one of them. -/
theorem isAdic_maximalIdeal : IsAdic (maximalIdeal R) := by
  refine isAdic_iff.mpr ⟨isOpen_maximalIdeal_pow R, fun s hs ↦ ?_⟩
  -- The powers `m ^ n` are compact, decreasing, and meet in `{0}` by Krull's intersection theorem.
  have hinter : (⋂ n : ℕ, ((maximalIdeal R ^ n : Ideal R) : Set R)) = {0} := by
    rw [← Submodule.coe_iInf,
      Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal R).ne_top, Submodule.bot_coe]
  refine exists_subset_nhds_of_isCompact (fun i j ↦ ⟨max i j, ?_, ?_⟩)
    (fun n ↦ Ideal.isCompact_of_fg (IsNoetherian.noetherian _)) (by rwa [hinter, nhdsSet_singleton])
  · exact Ideal.pow_le_pow_right (le_max_left i j)
  · exact Ideal.pow_le_pow_right (le_max_right i j)

/-- A compact Hausdorff noetherian local ring is complete for its maximal ideal. -/
theorem isAdicComplete_maximalIdeal_of_compactSpace : IsAdicComplete (maximalIdeal R) R := by
  let _ := IsTopologicalAddGroup.rightUniformSpace R
  let _ := isUniformAddGroup_of_addCommGroup (G := R)
  exact (isAdic_maximalIdeal R).isAdicComplete_iff.mpr ⟨inferInstance, inferInstance⟩

/-- A compact Hausdorff noetherian local ring is complete for every proper ideal. -/
theorem isAdicComplete_of_ne_top_of_compactSpace {J : Ideal R} (hJ : J ≠ ⊤) :
    IsAdicComplete J R := by
  have := isAdicComplete_maximalIdeal_of_compactSpace R
  exact IsAdicComplete.of_fg_le J.fg_of_isNoetherianRing (le_maximalIdeal hJ)

variable {R}

omit [IsLocalRing R] in
/-- Ring maps from compact Hausdorff noetherian commutative topological rings to compact
linearly topologized rings with continuous addition are continuous. -/
theorem _root_.RingHom.continuous_of_compactSpace_of_isNoetherianRing_of_isLinearTopology
    {S : Type*} [Ring S] [TopologicalSpace S] [ContinuousAdd S] [CompactSpace S]
    [IsLinearTopology S S] (f : R →+* S) : Continuous f := by
  refine continuous_of_tendsto_nhds_zero f ?_
  refine IsLinearTopology.hasBasis_open_ideal.tendsto_right_iff.mpr fun J hJ ↦ ?_
  have := J.toAddSubgroup.quotient_finite_of_isOpen hJ
  have := J.toAddSubgroup.finiteIndex_of_finite_quotient
  have ho : IsOpen (Ideal.comap f J : Set R) :=
    (J.toAddSubgroup.comap f.toAddMonoidHom).isOpen_of_isClosed_of_finiteIndex
      (IsNoetherianRing.isClosed_ideal (Ideal.comap f J))
  rw [Ideal.coe_comap] at ho
  exact ho.mem_nhds (by rw [Set.mem_preimage, map_zero]; exact J.zero_mem)

/-- Between compact Hausdorff rings, isomorphisms from noetherian local rings are continuous. -/
theorem _root_.RingEquiv.continuous_of_compactSpace_of_isNoetherianRing_of_isLocalRing
    {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [CompactSpace S] [T2Space S]
    (σ : R ≃+* S) : Continuous σ := by
  have := σ.isLocalRing
  have := isNoetherianRing_of_ringEquiv R σ
  have := (isAdic_maximalIdeal S).isLinearTopology
  simpa only [RingEquiv.coe_toRingHom] using
    σ.toRingHom.continuous_of_compactSpace_of_isNoetherianRing_of_isLinearTopology

/-- **The residue map is continuous when translations are continuous and the maximal ideal is
open**, for every topology on the residue field. -/
theorem continuous_residue {S : Type*} [CommRing S] [IsLocalRing S] [TopologicalSpace S]
    [ContinuousConstVAdd S S] [TopologicalSpace (ResidueField S)]
    (h : IsOpen (maximalIdeal S : Set S)) : Continuous (residue S) :=
  (residue S).toAddMonoidHom.continuous_of_isOpen_ker <| by
    convert h using 1
    ext x
    simp

end IsLocalRing

/-- **A field quotient of a compact ring by a closed ideal is finite.** If `φ : R →+* k` is a
surjection from a compact topological ring onto a field and its kernel is closed, then `k` is
finite: it is the compact Hausdorff field `R ⧸ ker φ`. For instance the residue field of a compact
local ring with closed maximal ideal is finite. -/
theorem RingHom.finite_codomain_of_surjective_of_isClosed_ker {R k : Type*} [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [Field k] (φ : R →+* k)
    (hφ : Function.Surjective φ) (hφc : IsClosed (RingHom.ker φ : Set R)) : _root_.Finite k := by
  have := RingHom.ker_isMaximal_of_surjective φ hφ
  let := Ideal.Quotient.field (RingHom.ker φ)
  have : T1Space (R ⧸ RingHom.ker φ) := (Ideal.Quotient.t1Space_iff _).mpr hφc
  have : _root_.Finite (R ⧸ RingHom.ker φ) := DivisionRing.finite_of_compactSpace_of_t2Space
  exact _root_.Finite.of_equiv _ (RingHom.quotientKerEquivOfSurjective hφ).toEquiv
