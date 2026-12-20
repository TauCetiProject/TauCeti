/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import Mathlib.Topology.Algebra.Ring.Compact
import Mathlib.RingTheory.Filtration
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Module.Compact
import Mathlib.Topology.Algebra.Ring.Ideal
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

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
* `IsLocalRing.continuous_residue`: the residue map of a local ring with continuous translations
  and open maximal ideal is continuous for every topology on its residue field.
* `RingHom.finite_of_surjective_of_isClosed_ker`: a field that is the quotient of a compact ring
  by a closed ideal is finite.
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
theorem RingHom.finite_of_surjective_of_isClosed_ker {R k : Type*} [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [Field k] (φ : R →+* k)
    (hφ : Function.Surjective φ) (hφc : IsClosed (RingHom.ker φ : Set R)) : _root_.Finite k := by
  have := RingHom.ker_isMaximal_of_surjective φ hφ
  let := Ideal.Quotient.field (RingHom.ker φ)
  -- The fibres of `R → R ⧸ ker φ` are translates of the closed kernel.
  have : T1Space (R ⧸ RingHom.ker φ) := ⟨fun q ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [← (QuotientRing.isOpenQuotientMap_mk (RingHom.ker φ)).isQuotientMap.isClosed_preimage]
    convert hφc.preimage (continuous_sub_right a) using 1
    ext x
    simp [Ideal.Quotient.eq]⟩
  have : _root_.Finite (R ⧸ RingHom.ker φ) := DivisionRing.finite_of_compactSpace_of_t2Space
  exact _root_.Finite.of_equiv _ (RingHom.quotientKerEquivOfSurjective hφ).toEquiv
