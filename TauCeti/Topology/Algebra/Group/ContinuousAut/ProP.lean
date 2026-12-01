/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.ContinuousAut.Congruence
public import Mathlib.GroupTheory.Frattini
public import TauCeti.GroupTheory.QuotientGroup.MulAut
public import TauCeti.Topology.Algebra.Group.Generation
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.FiniteGeneration
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Frattini.Basic
import TauCeti.GroupTheory.Frattini
import TauCeti.Topology.Algebra.Group.ContinuousAut.Profinite
import TauCeti.Topology.Algebra.Group.Profinite.ProP.MaximalSubgroup

/-!
# Continuous automorphisms of pro-`p` groups

Let `G` be a compact group satisfying `IsProP p G` and write `Φ(G) = proPFrattini p G` for its
Frattini subgroup.
The continuous automorphisms of `G` acting trivially on the Frattini quotient `G ⧸ Φ(G)` form the
kernel of `ContinuousAut.mapQuotient : ContinuousAut G →* MulAut (G ⧸ Φ(G))`. In the congruence
topology, every quotient of this kernel by an open normal subgroup is a `p`-group. When `G` is
topologically finitely generated, the kernel is open and of finite index. If `G` is also totally
disconnected, the coordinate map embeds the kernel into the product of the automorphism groups of
the finite quotients. The range theorem identifies its image with the compatible families whose
coordinates act trivially on the corresponding Frattini quotients. The kernel is then compact,
and its coordinates give a closed embedding into the product of the finite Frattini kernels.

The open-quotient property follows from the finite theorem
`IsPGroup.isPGroup_ker_mapQuotient_frattini`. A neighbourhood of the identity in the congruence
topology contains the automorphisms acting trivially on some finite quotient `P = G ⧸ N` by a
topologically characteristic open normal subgroup. An automorphism acting trivially on `G ⧸ Φ(G)`
induces on the finite `p`-group `P` an
automorphism acting trivially on `P ⧸ frattini P`, because the image of `Φ(G)` in `P` lies in the
Frattini subgroup of `P`. Such automorphisms of `P` form a `p`-group, so some `p`-power of the
original automorphism acts trivially on `P`, and lies in the given neighbourhood.

Openness holds because `Φ(G)` is an open, topologically characteristic subgroup of a topologically
finitely generated compact group, so the kernel is that of a coordinate of the congruence topology;
the finite index holds because `G ⧸ Φ(G)` is then finite.

For a compact, totally disconnected, topologically finitely generated group satisfying
`IsProP p G`, the kernel consists of the compatible families in the product of the finite kernels.
The coordinates range over the topologically characteristic open normal subgroups `N ≤ Φ(G)`.
Finite generation gives, inside each open subgroup, such an `N` by
`IsTopologicallyFinitelyGenerated.exists_isTopCharacteristic_le_proPFrattini`.
For such `N` the Frattini subgroup of `G ⧸ N` is the image of `Φ(G)`, so an automorphism acts
trivially on `G ⧸ Φ(G)` exactly when its coordinate on `G ⧸ N` acts trivially on the Frattini
quotient of `G ⧸ N`. A compatible family of such coordinates is induced by a continuous
automorphism, by the limit description along a cofinal family
(`ContinuousAut.exists_mapQuotient_eq_of_forall_exists_le`).

## Main results

* `TauCeti.IsProP.isProP_ker_mapQuotient_proPFrattini`: for a compact group satisfying `IsProP`,
  all quotients of the Frattini kernel by open normal subgroups are `p`-groups.
* `TauCeti.ContinuousAut.isOpen_ker_mapQuotient_proPFrattini`: for a topologically finitely
  generated compact group, this kernel is open in the congruence topology.
* `TauCeti.ContinuousAut.finiteIndex_ker_mapQuotient_proPFrattini`: for a topologically finitely
  generated compact group, this kernel has finite index.
* `TauCeti.IsProP.isClosedEmbedding_pi_mapQuotient_to_ker_mapQuotient_frattini`:
  for a topologically finitely generated profinite pro-`p` group, the coordinates give a closed
  embedding into the product of finite Frattini kernels.
* `TauCeti.IsProP.mapQuotient_mem_ker_mapQuotient_frattini_iff`: for a topologically
  characteristic open normal subgroup `N ≤ Φ(G)`, the kernel is detected on the Frattini
  quotient of the finite `p`-group `G ⧸ N`.
* `TauCeti.IsProP.range_pi_mapQuotient_ker_proPFrattini`,
  `TauCeti.ContinuousAut.isEmbedding_pi_mapQuotient_ker_proPFrattini`: for a compact, totally
  disconnected, topologically finitely generated group satisfying `IsProP p G`, the kernel
  embeds onto the compatible families of elements of the finite kernels.

## References

* The compact-kernel and closed-coordinate arguments adapt the supplementary formalization
  `FrattiniCompact.compact_kernel` and `FrattiniCompact.closed_coordinate_embedding` in
  [Tau Ceti PR #50204](https://github.com/TauCetiProject/TauCeti/pull/50204).

* L. Ribes, P. Zalesskii, *Profinite Groups*, 2nd ed., §4.4 and §4.5.
* J. D. Dixon, M. P. F. du Sautoy, A. Mann, D. Segal, *Analytic pro-p groups*, 2nd ed., Chapter 5.
-/

public section

open Topology

namespace TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

namespace ContinuousAut

/-- For a topologically finitely generated compact group, the continuous automorphisms acting
trivially on the pro-`p` Frattini quotient form an open subgroup for the congruence topology: the
pro-`p` Frattini subgroup is open and topologically characteristic. -/
theorem isOpen_ker_mapQuotient_proPFrattini (hG : IsTopologicallyFinitelyGenerated G) (p : ℕ) :
    IsOpen ((mapQuotient (isTopCharacteristic_proPFrattini (G := G) p)).ker :
      Set (ContinuousAut G)) :=
  isOpen_ker_mapQuotient ⟨⟨proPFrattini p G, hG.isOpen_proPFrattini p⟩, inferInstance⟩
    (isTopCharacteristic_proPFrattini p)

/-- For a topologically finitely generated compact group, the continuous automorphisms acting
trivially on the pro-`p` Frattini quotient form a subgroup of finite index: the Frattini quotient
is finite, and so is its automorphism group. -/
theorem finiteIndex_ker_mapQuotient_proPFrattini (hG : IsTopologicallyFinitelyGenerated G)
    (p : ℕ) : (mapQuotient (isTopCharacteristic_proPFrattini (G := G) p)).ker.FiniteIndex :=
  have := hG.finite_quotient_proPFrattini p
  inferInstance

end ContinuousAut

open ContinuousAut in
/-- For a compact pro-`p` group `G`, a continuous automorphism acting trivially on the Frattini
quotient `G ⧸ proPFrattini p G` induces, on each finite quotient `G ⧸ N` by a topologically
characteristic open normal subgroup, an automorphism acting trivially on the Frattini quotient of
the finite `p`-group `G ⧸ N`: the image of `proPFrattini p G` lies in its Frattini subgroup. -/
theorem IsProP.mapQuotient_mem_ker_mapQuotient_frattini {p : ℕ} [Fact p.Prime] (hG : IsProP p G)
    {N : OpenNormalSubgroup G} (hN : IsTopCharacteristic G N) {φ : ContinuousAut G}
    (hφ : φ ∈ (mapQuotient (isTopCharacteristic_proPFrattini (G := G) p)).ker) :
    mapQuotient hN φ ∈ (MulAut.mapQuotient (frattini (G ⧸ (N : Subgroup G)))).ker := by
  have : Finite (G ⧸ (N : Subgroup G)) := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  have := QuotientGroup.discreteTopology N.isOpen
  have hP : IsPGroup p (G ⧸ (N : Subgroup G)) := isProP_iff.mp hG N
  refine (MulAut.mem_ker_mapQuotient_iff _).mpr fun x ↦ ?_
  induction x using QuotientGroup.induction_on with
  | H x =>
  have hx : (φ x)⁻¹ * x ∈ proPFrattini p G := by
    refine QuotientGroup.eq.mp ?_
    simpa using (mapQuotient_eq_iff _).mp ((MonoidHom.mem_ker.mp hφ).trans (map_one _).symm) x
  rw [mapQuotient_mk, QuotientGroup.eq, ← hP.proPFrattini_eq_frattini]
  exact MonoidHom.map_proPFrattini_le (QuotientGroup.mk' _) QuotientGroup.continuous_mk
    (QuotientGroup.mk'_surjective _) ⟨_, hx, by simp⟩

open ContinuousAut in
/-- For a compact group `G` satisfying `IsProP p G`, every quotient of the kernel of
`ContinuousAut G →* MulAut (G ⧸ proPFrattini p G)` by an open normal subgroup in the congruence
topology is a `p`-group. -/
theorem IsProP.isProP_ker_mapQuotient_proPFrattini {p : ℕ} [Fact p.Prime] (hG : IsProP p G) :
    IsProP p (mapQuotient (isTopCharacteristic_proPFrattini (G := G) p)).ker := by
  refine isProP_iff.mpr fun V ↦ ?_
  -- `V` contains the automorphisms in the kernel that act trivially on some characteristic open
  -- quotient `G ⧸ N`.
  obtain ⟨u, hu, huV⟩ := (mem_nhds_subtype _ _ _).mp (V.isOpen.mem_nhds V.one_mem)
  obtain ⟨N, hN, hNu⟩ := (hasBasis_nhds (1 : ContinuousAut G)).mem_iff.mp hu
  have : Finite (G ⧸ (N : Subgroup G)) := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  have hP : IsPGroup p (G ⧸ (N : Subgroup G)) := isProP_iff.mp hG N
  intro q
  induction q using QuotientGroup.induction_on with
  | H φ =>
  -- The automorphism induced by `φ` on the finite `p`-group `G ⧸ N` is trivial modulo the
  -- Frattini subgroup, so some `p`-power of `φ` acts trivially on `G ⧸ N`, and lies in `V`.
  obtain ⟨k, hk⟩ := hP.isPGroup_ker_mapQuotient_frattini
    ⟨_, hG.mapQuotient_mem_ker_mapQuotient_frattini hN φ.property⟩
  refine ⟨k, ?_⟩
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  refine huV (hNu fun x ↦ ?_)
  have h1 : mapQuotient hN (φ ^ p ^ k).val = mapQuotient hN 1 := by
    simpa using congrArg Subtype.val hk
  exact (mapQuotient_eq_iff hN).mp h1 x

section Limit

open ContinuousAut in
/-- For a compact pro-`p` group `G` and a topologically characteristic open normal subgroup
`N ≤ proPFrattini p G`, a continuous automorphism acts trivially on the Frattini quotient of `G`
exactly when it induces on the finite `p`-group `G ⧸ N` an automorphism acting trivially on the
Frattini quotient of `G ⧸ N`: the Frattini subgroup of `G ⧸ N` is the image of
`proPFrattini p G`. -/
theorem IsProP.mapQuotient_mem_ker_mapQuotient_frattini_iff {p : ℕ} [Fact p.Prime]
    (hG : IsProP p G) {N : OpenNormalSubgroup G} (hN : IsTopCharacteristic G N)
    (hle : (N : Subgroup G) ≤ proPFrattini p G) {φ : ContinuousAut G} :
    mapQuotient hN φ ∈ (MulAut.mapQuotient (frattini (G ⧸ (N : Subgroup G)))).ker ↔
      φ ∈ (mapQuotient (isTopCharacteristic_proPFrattini (G := G) p)).ker := by
  refine ⟨fun h ↦ ?_, hG.mapQuotient_mem_ker_mapQuotient_frattini hN⟩
  have : Finite (G ⧸ (N : Subgroup G)) := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  have := QuotientGroup.discreteTopology N.isOpen
  have hP : IsPGroup p (G ⧸ (N : Subgroup G)) := isProP_iff.mp hG N
  refine MonoidHom.mem_ker.mpr (((mapQuotient_eq_iff _).mpr fun x ↦ ?_).trans (map_one _))
  have hx := (MulAut.mem_ker_mapQuotient_iff _).mp h (x : G ⧸ (N : Subgroup G))
  rw [mapQuotient_mk, QuotientGroup.eq, ← hP.proPFrattini_eq_frattini] at hx
  -- The preimage of the Frattini subgroup of `G ⧸ N` is `proPFrattini p G ⊔ N = proPFrattini p G`.
  have hx' : (φ x)⁻¹ * x ∈
      (proPFrattini p (G ⧸ (N : Subgroup G))).comap (QuotientGroup.mk' (N : Subgroup G)) := by
    simpa using hx
  rw [comap_proPFrattini_eq_of_surjective Fact.out _ QuotientGroup.continuous_mk
    (QuotientGroup.mk'_surjective _), QuotientGroup.ker_mk', sup_eq_left.mpr hle] at hx'
  exact QuotientGroup.eq.mpr (by simpa using hx')

open ContinuousAut in
/-- Quotient-action homomorphism from the Frattini kernel into the product of the
finite Frattini kernels for a family of characteristic open normal subgroups. -/
def IsProP.pi_mapQuotient_to_ker_mapQuotient_frattini {p : ℕ} [Fact p.Prime] (hG : IsProP p G)
    {ι : Type*} {N : ι → OpenNormalSubgroup G} (hN : ∀ i, IsTopCharacteristic G (N i)) :
    (mapQuotient (isTopCharacteristic_proPFrattini (G := G) p)).ker →*
      ∀ i, (MulAut.mapQuotient (frattini (G ⧸ (N i : Subgroup G)))).ker :=
  MonoidHom.pi fun i ↦ ((mapQuotient (hN i)).domRestrict _).codRestrict _
    fun φ ↦ hG.mapQuotient_mem_ker_mapQuotient_frattini (hN i) φ.property

open ContinuousAut in
@[simp] theorem IsProP.pi_mapQuotient_to_ker_mapQuotient_frattini_apply {p : ℕ} [Fact p.Prime]
    (hG : IsProP p G) {ι : Type*} {N : ι → OpenNormalSubgroup G}
    (hN : ∀ i, IsTopCharacteristic G (N i)) (φ) (i : ι) :
    (hG.pi_mapQuotient_to_ker_mapQuotient_frattini hN φ i).val = mapQuotient (hN i) φ.val := by
  rfl

variable [TotallyDisconnectedSpace G]

/-- The kernel of the quotient action for a closed topologically characteristic normal
subgroup is compact in the congruence topology. -/
theorem ContinuousAut.compactSpace_ker_mapQuotient_of_isClosed
    (hG : IsTopologicallyFinitelyGenerated G) {H : Subgroup G} [H.Normal]
    (hH : IsTopCharacteristic G H) (hclosed : IsClosed (H : Set G)) :
    CompactSpace (mapQuotient hH).ker := by
  have := compactSpace hG
  apply isCompact_iff_compactSpace.mp
  have hset : ((mapQuotient hH).ker : Set (ContinuousAut G)) =
      ⋂ x : G, {φ : ContinuousAut G | (φ x)⁻¹ * x ∈ H} := by
    ext φ
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe, MonoidHom.mem_ker]
    rw [← map_one (mapQuotient hH), mapQuotient_eq_iff]
    exact forall_congr' fun _ ↦ QuotientGroup.eq
  rw [hset]
  exact (isClosed_iInter fun x ↦ hclosed.preimage
    ((continuous_eval_const hG x).inv.mul continuous_const)).isCompact

/-- The kernel of the action on the pro-`p` Frattini quotient is compact for every natural `p`. -/
theorem ContinuousAut.compactSpace_ker_mapQuotient_proPFrattini
    (hG : IsTopologicallyFinitelyGenerated G) (p : ℕ) :
    CompactSpace (mapQuotient (isTopCharacteristic_proPFrattini (G := G) p)).ker :=
  compactSpace_ker_mapQuotient_of_isClosed hG _ isClosed_proPFrattini

/-- For a compact, totally disconnected, topologically finitely generated group `G`, the quotient
coordinates embed the kernel of `ContinuousAut G →* MulAut (G ⧸ proPFrattini p G)` into the
product of the discrete automorphism groups of `G ⧸ N`, indexed by the topologically characteristic
open normal subgroups `N ≤ proPFrattini p G`. -/
theorem ContinuousAut.isEmbedding_pi_mapQuotient_ker_proPFrattini
    (hG : IsTopologicallyFinitelyGenerated G) (p : ℕ) :
    letI : ∀ N : {N : OpenNormalSubgroup G //
        IsTopCharacteristic G N ∧ (N : Subgroup G) ≤ proPFrattini p G},
      TopologicalSpace (MulAut (G ⧸ (N.val : Subgroup G))) := fun _ ↦ ⊥
    IsEmbedding fun (φ : (mapQuotient (isTopCharacteristic_proPFrattini (G := G) p)).ker)
      (N : {N : OpenNormalSubgroup G //
        IsTopCharacteristic G N ∧ (N : Subgroup G) ≤ proPFrattini p G}) ↦
      mapQuotient N.property.1 φ.val := by
  let _ : ∀ N : {N : OpenNormalSubgroup G //
      IsTopCharacteristic G N ∧ (N : Subgroup G) ≤ proPFrattini p G},
    TopologicalSpace (MulAut (G ⧸ (N.val : Subgroup G))) := fun _ ↦ ⊥
  exact (isEmbedding_pi_mapQuotient_of_forall_exists_le hG
    (N := fun N : {N : OpenNormalSubgroup G //
      IsTopCharacteristic G N ∧ (N : Subgroup G) ≤ proPFrattini p G} ↦ N.val)
    (fun N ↦ N.property.1) fun M _ ↦
      let ⟨N, hN, hΦ, hle⟩ := hG.exists_isTopCharacteristic_le_proPFrattini p M.toOpenSubgroup
      ⟨⟨N, hN, hΦ⟩, fun _ hx ↦ hle hx⟩).comp IsEmbedding.subtypeVal

open ContinuousAut in
/-- Any characteristic quotient family cofinal among the characteristic open normal subgroups
gives a closed embedding of the Frattini kernel into its product of finite kernels. -/
theorem IsProP.isClosedEmbedding_pi_mapQuotient_to_ker_mapQuotient_frattini_of_forall_exists_le
    {p : ℕ} [Fact p.Prime] (hG : IsProP p G) (hfg : IsTopologicallyFinitelyGenerated G)
    {ι : Type*} {N : ι → OpenNormalSubgroup G} (hN : ∀ i, IsTopCharacteristic G (N i))
    (hcof : ∀ M : OpenNormalSubgroup G, IsTopCharacteristic G M → ∃ i, N i ≤ M) :
    letI : ∀ i, TopologicalSpace (MulAut (G ⧸ (N i : Subgroup G))) := fun _ ↦ ⊥
    IsClosedEmbedding (hG.pi_mapQuotient_to_ker_mapQuotient_frattini hN) := by
  let : ∀ i, TopologicalSpace (MulAut (G ⧸ (N i : Subgroup G))) := fun _ ↦ ⊥
  have : ∀ i, DiscreteTopology (MulAut (G ⧸ (N i : Subgroup G))) := fun _ ↦ discreteTopology_bot _
  have := compactSpace_ker_mapQuotient_proPFrattini hfg p
  have emb := (isEmbedding_pi_mapQuotient_of_forall_exists_le hfg hN hcof).comp
    (IsEmbedding.subtypeVal (p := fun φ ↦ φ ∈ (mapQuotient
      (isTopCharacteristic_proPFrattini (G := G) p)).ker))
  exact IsClosedEmbedding.of_comp (IsEmbedding.piMap fun _ ↦ IsEmbedding.subtypeVal)
    (emb.continuous.isClosedEmbedding emb.injective)

open ContinuousAut in
/-- The Frattini kernel is a closed subgroup of the product of the finite Frattini kernels.
In the full product of automorphism groups its image consists of compatible families whose
coordinates act trivially on the respective Frattini quotients. -/
theorem IsProP.isClosedEmbedding_pi_mapQuotient_to_ker_mapQuotient_frattini {p : ℕ} [Fact p.Prime]
    (hG : IsProP p G) (hfg : IsTopologicallyFinitelyGenerated G) :
    let J := {N : OpenNormalSubgroup G // IsTopCharacteristic G N ∧
      (N : Subgroup G) ≤ proPFrattini p G}
    letI : ∀ N : J, TopologicalSpace (MulAut (G ⧸ (N.val : Subgroup G))) := fun _ ↦ ⊥
    IsClosedEmbedding (hG.pi_mapQuotient_to_ker_mapQuotient_frattini
      (N := fun N : J ↦ N.val) fun N ↦ N.property.1) := by
  intro J
  exact hG.isClosedEmbedding_pi_mapQuotient_to_ker_mapQuotient_frattini_of_forall_exists_le hfg
    (N := fun N : J ↦ N.val) (fun N ↦ N.property.1) fun M _ ↦
      let ⟨N, hN, hΦ, hle⟩ := hfg.exists_isTopCharacteristic_le_proPFrattini p M.toOpenSubgroup
      ⟨⟨N, hN, hΦ⟩, fun _ hx ↦ hle hx⟩

open ContinuousAut in
/-- **The kernel on the Frattini quotient consists of compatible families in the finite kernels.**
For a compact, totally disconnected, topologically finitely generated group `G` satisfying
`IsProP p G`, the coordinates on the quotients by the topologically characteristic open normal
subgroups `N ≤ proPFrattini p G` identify the kernel of
`ContinuousAut G →* MulAut (G ⧸ proPFrattini p G)` with the families of automorphisms `σ N` of
the finite `p`-groups `G ⧸ N` that act trivially on the Frattini quotients of `G ⧸ N` and are
compatible with the quotient maps `G ⧸ N → G ⧸ M` for `N ≤ M`. The coordinate map is injective
and a topological embedding by `ContinuousAut.isEmbedding_pi_mapQuotient_ker_proPFrattini`. -/
theorem IsProP.range_pi_mapQuotient_ker_proPFrattini {p : ℕ} [Fact p.Prime] (hG : IsProP p G)
    (hfg : IsTopologicallyFinitelyGenerated G) :
    Set.range (fun (φ : (mapQuotient (isTopCharacteristic_proPFrattini (G := G) p)).ker)
        (N : {N : OpenNormalSubgroup G //
          IsTopCharacteristic G N ∧ (N : Subgroup G) ≤ proPFrattini p G}) ↦
        mapQuotient N.property.1 φ.val) =
      {σ : ∀ N : {N : OpenNormalSubgroup G //
          IsTopCharacteristic G N ∧ (N : Subgroup G) ≤ proPFrattini p G},
          MulAut (G ⧸ (N.val : Subgroup G)) |
        (∀ N, σ N ∈ (MulAut.mapQuotient (frattini (G ⧸ (N.val : Subgroup G)))).ker) ∧
        ∀ ⦃N M : {N : OpenNormalSubgroup G //
          IsTopCharacteristic G N ∧ (N : Subgroup G) ≤ proPFrattini p G}⦄ (hle : N.val ≤ M.val)
          (q : G ⧸ (N.val : Subgroup G)),
          QuotientGroup.mapOfLE hle (σ N q) = σ M (QuotientGroup.mapOfLE hle q)} := by
  ext σ
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨fun N ↦ hG.mapQuotient_mem_ker_mapQuotient_frattini N.property.1 φ.property,
      fun N M hle q ↦ mapOfLE_mapQuotient N.property.1 M.property.1 hle φ.val q⟩
  · rintro ⟨hker, hσ⟩
    -- The family is cofinal among the open normal subgroups, so it is induced by some `φ`.
    obtain ⟨φ, hφ⟩ := exists_mapQuotient_eq_of_forall_exists_le
      (N := fun N : {N : OpenNormalSubgroup G //
        IsTopCharacteristic G N ∧ (N : Subgroup G) ≤ proPFrattini p G} ↦ N.val)
      (fun N ↦ N.property.1)
      (fun U ↦
        let ⟨N, hN, hΦ, hle⟩ := hfg.exists_isTopCharacteristic_le_proPFrattini p U.toOpenSubgroup
        ⟨⟨N, hN, hΦ⟩, fun _ hx ↦ hle hx⟩)
      σ hσ
    -- Any single member of the family detects the kernel on the Frattini quotient.
    obtain ⟨N, hN, hΦ, -⟩ := hfg.exists_isTopCharacteristic_le_proPFrattini p ⊤
    refine ⟨⟨φ, (hG.mapQuotient_mem_ker_mapQuotient_frattini_iff hN hΦ).mp ?_⟩, funext hφ⟩
    exact hφ ⟨N, hN, hΦ⟩ ▸ hker ⟨N, hN, hΦ⟩

open ContinuousAut in
/-- Inside the product of finite Frattini kernels, compatibility alone characterizes membership
in the subgroup range of the quotient-coordinate homomorphism. -/
theorem IsProP.mem_range_pi_mapQuotient_to_ker_mapQuotient_frattini_iff {p : ℕ} [Fact p.Prime]
    (hG : IsProP p G) (hfg : IsTopologicallyFinitelyGenerated G) :
    let J := {N : OpenNormalSubgroup G // IsTopCharacteristic G N ∧
      (N : Subgroup G) ≤ proPFrattini p G}
    ∀ σ : ∀ N : J, (MulAut.mapQuotient (frattini (G ⧸ (N.val : Subgroup G)))).ker,
      σ ∈ (hG.pi_mapQuotient_to_ker_mapQuotient_frattini
        (N := fun N : J ↦ N.val) fun N ↦ N.property.1).range ↔
      ∀ ⦃N M : J⦄ (hle : N.val ≤ M.val) (q : G ⧸ (N.val : Subgroup G)),
        QuotientGroup.mapOfLE hle ((σ N).val q) = (σ M).val (QuotientGroup.mapOfLE hle q) := by
  intro J σ
  constructor
  · rintro ⟨φ, rfl⟩ N M hle q
    exact mapOfLE_mapQuotient N.property.1 M.property.1 hle φ.val q
  · intro h
    have hm : (fun N : J ↦ (σ N).val) ∈ Set.range (fun
        (φ : (mapQuotient (isTopCharacteristic_proPFrattini (G := G) p)).ker) (N : J) ↦
        mapQuotient N.property.1 φ.val) := by
      rw [hG.range_pi_mapQuotient_ker_proPFrattini hfg]
      exact ⟨fun N ↦ (σ N).property, h⟩
    obtain ⟨φ,hφ⟩ := hm
    exact ⟨φ, funext fun N ↦ Subtype.ext (congrFun hφ N)⟩

end Limit

end TauCeti
