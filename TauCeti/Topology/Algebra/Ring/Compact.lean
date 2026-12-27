/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import Mathlib.Topology.Algebra.Ring.Compact
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Index
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Algebra.Module.Compact
import Mathlib.Topology.Separation.Connected
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Module.Compact
import TauCeti.Topology.Algebra.Ring.Ideal

/-!
# The topology of a compact Hausdorff noetherian ring is adic

Let `R` be a compact Hausdorff noetherian local ring with maximal ideal `m`, for instance the
valuation ring of a nonarchimedean local field or a complete noetherian local ring with finite
residue field and its `m`-adic topology. Mathlib shows that every power `m ^ n` is open
(`IsLocalRing.isOpen_maximalIdeal_pow`). Conversely, the powers `m ^ n` are compact, they decrease,
and they meet only in `0` by the Krull intersection theorem, so every neighbourhood of `0`
contains one of them. Hence the topology of `R` is its `m`-adic topology, with no completeness
or discreteness hypothesis. This identifies the neighbourhoods of the identity in the groups of
points over `R` of an affine group of finite type with its congruence subgroups.

The same holds without the assumption that `R` is local, for the Jacobson radical in place of `m`.
The ring has only finitely many maximal ideals, because by compactness it surjects onto the product
of its residue fields, and an infinite product of fields is not noetherian.

The step from compactness holds for every finitely generated ideal `I` of a compact Hausdorff
ring that is `I`-adically Hausdorff, such as `(p)` in `ℤ_[p]`: every neighbourhood of `0` contains
a power of `I`, so multiples of high powers of `p` are small, uniformly.

More generally, whenever the maximal ideal of a local ring with continuous translations (for
instance a topological ring) is open, as it is for a compact Hausdorff noetherian local ring
(`IsLocalRing.isOpen_maximalIdeal`), the residue map is continuous for every topology on the
residue field, being constant on the open cosets of the maximal ideal. Without noetherianity, the
open ideals of a compact totally disconnected ring form a basis of neighbourhoods of `0`, so a
maximal ideal inside the Jacobson radical, which is then the only maximal ideal, is open.

## Main results

* `Ideal.exists_pow_subset_of_mem_nhds_zero`: in a compact Hausdorff ring that is `I`-adically
  Hausdorff for a finitely generated ideal `I`, every neighbourhood of `0` contains a power of `I`.
* `IsNoetherianRing.finite_maximalSpectrum_of_compactSpace`, `IsNoetherianRing.isAdic_jacobson`: a
  compact Hausdorff noetherian ring has finitely many maximal ideals, and its topology is adic for
  the Jacobson radical.
* `IsLocalRing.isAdic_maximalIdeal`: the topology of a compact Hausdorff noetherian local ring is
  its `m`-adic topology.
* `IsLocalRing.continuous_residue`: the residue map of a local ring with continuous translations
  and open maximal ideal is continuous for every topology on its residue field.
* `RingHom.finite_codomain_of_surjective_of_isClosed_ker`: a field that is the quotient of a
  compact ring by a closed ideal is finite.
* `Ideal.isOpen_of_isMaximal_of_le_jacobson`,
  `RingHom.isClosed_ker_of_surjective_of_le_jacobson`: in a compact totally disconnected ring, a
  maximal ideal inside the Jacobson radical is open, so the kernel of a surjection onto a division
  ring that lies in the radical is closed.
-/

public section

open Topology

/-- **Powers of an ideal are eventually small.** In a compact Hausdorff topological ring that is
`I`-adically Hausdorff for a finitely generated ideal `I`, every neighbourhood of `0` contains some
power of `I`: the powers are compact, decreasing, and meet only in `0`. -/
theorem Ideal.exists_pow_subset_of_mem_nhds_zero {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [CompactSpace R] [T2Space R] (I : Ideal R) (hI : I.FG)
    [IsHausdorff I R] {s : Set R} (hs : s ∈ 𝓝 0) : ∃ n, ((I ^ n : Ideal R) : Set R) ⊆ s := by
  have hinter : (⋂ n : ℕ, ((I ^ n : Ideal R) : Set R)) = {0} := by
    have h := IsHausdorff.iInf_pow_smul ‹IsHausdorff I R›
    simp only [smul_eq_mul, Ideal.mul_top] at h
    rw [← Submodule.coe_iInf, h, Submodule.bot_coe]
  refine exists_subset_nhds_of_isCompact (fun i j ↦ ⟨max i j, ?_, ?_⟩)
    (fun n ↦ Ideal.isCompact_of_fg (hI.pow (n := n))) (by rwa [hinter, nhdsSet_singleton])
  · exact Ideal.pow_le_pow_right (le_max_left i j)
  · exact Ideal.pow_le_pow_right (le_max_right i j)

namespace IsNoetherianRing

variable (R : Type*) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R]
  [T2Space R] [IsNoetherianRing R]

/-- **A compact Hausdorff noetherian ring has finitely many maximal ideals.** -/
theorem finite_maximalSpectrum_of_compactSpace : Finite (MaximalSpectrum R) := by
  by_contra hinf
  rw [not_finite_iff_infinite] at hinf
  let m := Infinite.natEmbedding (MaximalSpectrum R)
  -- The intersections of the ideals `m i` for `i ≥ n` increase with `n`, so they stabilize.
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.2 ‹IsNoetherianRing R›
    ⟨fun n ↦ ⨅ i : Set.Ici n, (m i).asIdeal,
      fun a b hab ↦ le_iInf fun i ↦ iInf_le_of_le ⟨i, hab.trans i.property⟩ le_rfl⟩
  have hle : ⨅ i : Set.Ici (n + 1), (m i).asIdeal ≤ (m n).asIdeal :=
    (hn (n + 1) n.le_succ).ge.trans (iInf_le_of_le ⟨n, Set.self_mem_Ici⟩ le_rfl)
  have hcl (I : MaximalSpectrum R) : IsClosed (I.asIdeal : Set R) :=
    (Ideal.isCompact_of_fg (IsNoetherian.noetherian _)).isClosed
  -- By compactness and the Chinese remainder theorem, some `x` is `1` modulo `m n` and lies in all
  -- `m i` with `i > n`.
  obtain ⟨x, hx1, hx⟩ : (((1 - ·) ⁻¹' (m n).asIdeal : Set R) ∩
      ⋂ i : Set.Ici (n + 1), ((m i).asIdeal : Set R)).Nonempty := by
    refine ((hcl _).preimage (by fun_prop)).isCompact.inter_iInter_nonempty _ (fun i ↦ hcl _)
      fun s ↦ ?_
    have hs : IsCoprime (m n).asIdeal (⨅ i ∈ s, (m i).asIdeal) :=
      Ideal.isCoprime_biInf fun i _ ↦ MaximalSpectrum.isCoprime_of_ne <|
        m.injective.ne (Nat.lt_of_succ_le i.property).ne
    obtain ⟨a, ha, b, hb, hab⟩ := hs.exists
    exact ⟨b, by simpa [← hab] using ha, by simpa [Submodule.mem_iInf] using hb⟩
  have hxn : x ∈ (m n).asIdeal := hle (by simpa [Submodule.mem_iInf] using hx)
  exact (m n).isMaximal.ne_top ((Ideal.eq_top_iff_one _).2
    (by simpa using add_mem (Set.mem_preimage.1 hx1) hxn))

/-- **The topology of a compact Hausdorff noetherian ring is adic for its Jacobson radical**: the
powers of the Jacobson radical are open, and every neighbourhood of `0` contains one of them. -/
theorem isAdic_jacobson : IsAdic (Ring.jacobson R) := by
  have := finite_maximalSpectrum_of_compactSpace R
  have hJ : Ring.jacobson R = ⨅ m : MaximalSpectrum R, m.asIdeal := by
    rw [Ring.jacobson_eq_sInf_isMaximal, sInf_eq_iInf']
    exact ((MaximalSpectrum.equivSubtype R).iInf_congr fun _ ↦ rfl).symm
  have hopen : IsOpen (Ring.jacobson R : Set R) := by
    rw [hJ, Submodule.coe_iInf]
    exact isOpen_iInter_of_finite fun m ↦ m.asIdeal.isOpen_of_isMaximal
  have : Finite (R ⧸ Ring.jacobson R) :=
    AddSubgroup.quotient_finite_of_isOpen (Ring.jacobson R).toAddSubgroup hopen
  -- The ring is Hausdorff for the Jacobson radical by Krull's intersection theorem.
  have : IsHausdorff (Ring.jacobson R) R := .of_le_jacobson _ _ le_rfl
  refine isAdic_iff.mpr ⟨fun n ↦ ?_, fun _ hs ↦
    Ideal.exists_pow_subset_of_mem_nhds_zero _ (IsNoetherian.noetherian _) hs⟩
  have : Finite (R ⧸ (Ring.jacobson R ^ n).toAddSubgroup) :=
    Ideal.finite_quotient_pow (IsNoetherian.noetherian _) _
  have : (Ring.jacobson R ^ n).toAddSubgroup.FiniteIndex :=
    AddSubgroup.finiteIndex_of_finite_quotient
  exact AddSubgroup.isOpen_of_isClosed_of_finiteIndex (Ring.jacobson R ^ n).toAddSubgroup
    (Ideal.isCompact_of_fg (IsNoetherian.noetherian _)).isClosed

end IsNoetherianRing

namespace IsLocalRing

variable (R : Type*) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R]
  [T2Space R] [IsLocalRing R] [IsNoetherianRing R]

/-- **The topology of a compact Hausdorff noetherian local ring is its `m`-adic topology**: the
powers of the maximal ideal are open, and every neighbourhood of `0` contains one of them. -/
theorem isAdic_maximalIdeal : IsAdic (maximalIdeal R) :=
  ringJacobson_eq_maximalIdeal R ▸ IsNoetherianRing.isAdic_jacobson R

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

/-- **A maximal ideal inside the Jacobson radical of a profinite ring is open.** In a compact
totally disconnected ring the open left ideals form a basis of neighbourhoods of `0`, and a proper
one lies in a maximal left ideal, which contains the Jacobson radical. A maximal left ideal `I`
inside the radical is the only maximal left ideal, so it contains that open ideal. -/
theorem Ideal.isOpen_of_isMaximal_of_le_jacobson {R : Type*} [Ring R] [TopologicalSpace R]
    [IsTopologicalRing R] [CompactSpace R] [TotallyDisconnectedSpace R]
    (I : Ideal R) [I.IsMaximal] (hI : I ≤ Ring.jacobson R) : IsOpen (I : Set R) := by
  have : Nontrivial R := nontrivial_of_ne 0 1 fun h ↦
    ‹I.IsMaximal›.ne_top ((I.eq_top_iff_one).mpr (h ▸ I.zero_mem))
  have := (TauCeti.IsCompactModule.self (R := R)).isLinearTopology (R := R)
  obtain ⟨N, hN, h1⟩ := (IsLinearTopology.hasBasis_open_ideal (R := R)).mem_iff.mp
    (isOpen_compl_singleton.mem_nhds (zero_ne_one (α := R)))
  obtain ⟨M, hM, hNM⟩ := N.exists_le_maximal fun h ↦ h1 (h ▸ Submodule.mem_top) rfl
  have hIM : I = M := ‹I.IsMaximal›.eq_of_le hM.ne_top (hI.trans (Ring.jacobson_le_of_isMaximal M))
  exact AddSubgroup.isOpen_mono (H₁ := N.toAddSubgroup) (H₂ := I.toAddSubgroup)
    (hNM.trans hIM.ge) hN

/-- **The kernel of a residue map of a profinite ring is closed.** If `φ : R →+* k` is a surjection
from a compact totally disconnected ring onto a division ring and its kernel lies in the Jacobson
radical, then the kernel is open, hence closed. -/
theorem RingHom.isClosed_ker_of_surjective_of_le_jacobson {R k : Type*} [Ring R]
    [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [TotallyDisconnectedSpace R]
    [DivisionRing k] (φ : R →+* k) (hφ : Function.Surjective φ)
    (hφJ : RingHom.ker φ ≤ Ring.jacobson R) : IsClosed (RingHom.ker φ : Set R) :=
  have := RingHom.ker_isMaximal_of_surjective φ hφ
  (RingHom.ker φ).toAddSubgroup.isClosed_of_isOpen
    ((RingHom.ker φ).isOpen_of_isMaximal_of_le_jacobson hφJ)
