/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.OpenMapping
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.GroupTheory.GroupAction.Transitive
public import TauCeti.Topology.Algebra.GroupAction.Quotient
import Mathlib.Topology.Algebra.ProperAction.Basic
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.Topology.Algebra.Group.Metrizable
import TauCeti.Topology.Maps.IsOpenMap

/-!
# Topological orbit-stabilizer for transitive actions

For a transitive action on a Hausdorff space `X`, if the orbit map at `b` is continuous and the
quotient by the stabilizer is compact, then the orbit-stabilizer equivalence is a homeomorphism

`G ⧸ MulAction.stabilizer G b ≃ₜ X`.

Continuity descends from the orbit map `g ↦ g • b` through the quotient topology. The quotient
is compact, so its continuous bijection with the Hausdorff space `X` has continuous inverse.

The same equivalence is a homeomorphism without compactness when a σ-compact topological group acts
continuously on a Hausdorff Baire space, for instance a locally compact one: by the open mapping
theorem for group actions (`isOpenMap_smul_of_sigmaCompact`) the orbit map is open, and so is the
map it induces on the quotient. Then the orbit map `g ↦ g • b` is an open quotient map.

A set `X` with an action of a topological group `G` and no given topology carries the *orbit
topology* `TauCeti.orbitTopology G X`, the finest topology for which all orbit maps `g ↦ g • x` are
continuous. The orbit maps are then also open and the action is continuous. When the action is
transitive this is the quotient topology of `G ⧸ stabilizer G x`, for every `x`, and it is the only
topology on `X` for which some orbit map is a quotient map.

## Main results

* `TauCeti.continuous_quotientStabilizerEquiv` proves continuity of the algebraic
  orbit-stabilizer equivalence.
* `TauCeti.quotientStabilizerHomeomorph` is its canonical topological upgrade for compact quotient
  and Hausdorff `X`.
* `TauCeti.quotientStabilizerHomeomorph_toEquiv` identifies its underlying equivalence with the
  algebraic orbit-stabilizer equivalence.
* `TauCeti.quotientStabilizerHomeomorph_mk` and
  `TauCeti.quotientStabilizerHomeomorph_smul` record its representative and equivariance laws.
* `TauCeti.quotientStabilizerHomeomorphOfSigmaCompact` is the topological upgrade for a σ-compact
  group acting continuously on a Hausdorff Baire space, with the same laws.
* `TauCeti.isOpenQuotientMap_smul_of_sigmaCompact`: the orbit map of such an action is an open
  quotient map.
* `TauCeti.secondCountableTopology_of_injOn_smul` applies to a σ-compact topological group
  acting continuously and transitively on a first-countable Hausdorff Baire space.
  If an orbit map is injective near the identity, the group has a countable base.
* `TauCeti.orbitTopology`: the finest topology for which the orbit maps are continuous.
* `IsOpenMap.isOpen_orbit`: if some orbit map is open and surjective, the orbits of an open subgroup
  are open.
* `IsOpenMap.isLocallyConstant_orbitRel_mk`: then the projection to the orbit space of an open
  subgroup is locally constant. In particular this holds on a coset space `G ⧸ H`
  (`QuotientGroup.isLocallyConstant_orbitRel_mk`).
* `TauCeti.isOpenQuotientMap_smul_orbitTopology`: for a transitive action the orbit maps are open
  quotient maps onto `X` with the orbit topology.
* `Topology.IsQuotientMap.eq_orbitTopology`: a topology for which some orbit map is a quotient map
  is the orbit topology.
* `TauCeti.continuousSMul_orbitTopology`: a topological group acts continuously for the orbit
  topology.
* `Topology.IsQuotientMap.continuousSMul`: a topological group acts continuously if some orbit map
  is a quotient map.
* `TauCeti.t2Space_orbitTopology`: for a transitive action the orbit topology is Hausdorff when
  the stabilizer of a point is closed.

## References

* Sigurdur Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, Academic Press,
  1978, Chapter II, §3 (the homogeneous-space form of the open mapping theorem).
-/

public section

open MulAction

namespace TauCeti

variable (G : Type*) {X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X]

variable [IsPretransitive G X]

/-- The canonical orbit-stabilizer equivalence is continuous when its orbit map is continuous. -/
@[fun_prop]
theorem continuous_quotientStabilizerEquiv (b : X) (hb : Continuous fun g : G => g • b) :
    Continuous (quotientStabilizerEquiv G b) := by
  refine (continuous_ofQuotientStabilizer G b hb).congr fun q => ?_
  induction q using QuotientGroup.induction_on with
  | _ g => rw [ofQuotientStabilizer_mk, quotientStabilizerEquiv_mk]

/-- For a transitive action on a Hausdorff space, if the orbit map at a point is continuous and its
stabilizer quotient is compact, then that quotient is canonically homeomorphic to the space. -/
noncomputable def quotientStabilizerHomeomorph (b : X)
    (hb : Continuous fun g : G => g • b)
    [CompactSpace (G ⧸ (stabilizer G b))] [T2Space X] :
    G ⧸ (stabilizer G b) ≃ₜ X :=
  (continuous_quotientStabilizerEquiv G b hb).homeoOfEquivCompactToT2

/-- The underlying equivalence of the quotient-stabilizer homeomorphism is the algebraic
orbit-stabilizer equivalence. -/
@[simp]
theorem quotientStabilizerHomeomorph_toEquiv (b : X)
    (hb : Continuous fun g : G => g • b)
    [CompactSpace (G ⧸ (stabilizer G b))] [T2Space X] :
    (quotientStabilizerHomeomorph G b hb).toEquiv = quotientStabilizerEquiv G b :=
  Continuous.toEquiv_homeoOfEquivCompactToT2 (continuous_quotientStabilizerEquiv G b hb)

/-- The quotient-stabilizer homeomorphism sends the coset of `g` to `g • b`. -/
@[simp]
theorem quotientStabilizerHomeomorph_mk (b : X)
    (hb : Continuous fun g : G => g • b)
    [CompactSpace (G ⧸ (stabilizer G b))] [T2Space X] (g : G) :
    quotientStabilizerHomeomorph G b hb (QuotientGroup.mk g) = g • b := by
  simpa only [← Homeomorph.coe_toEquiv, quotientStabilizerHomeomorph_toEquiv] using
    quotientStabilizerEquiv_mk G b g

/-- The quotient-stabilizer homeomorphism is equivariant for the canonical left actions. -/
@[simp]
theorem quotientStabilizerHomeomorph_smul (b : X)
    (hb : Continuous fun g : G => g • b)
    [CompactSpace (G ⧸ (stabilizer G b))] [T2Space X]
    (g : G) (q : G ⧸ (stabilizer G b)) :
    quotientStabilizerHomeomorph G b hb (g • q) =
      g • quotientStabilizerHomeomorph G b hb q := by
  simpa only [← Homeomorph.coe_toEquiv, quotientStabilizerHomeomorph_toEquiv] using
    quotientStabilizerEquiv_smul G b g q

/-- For a transitive action, a continuous open orbit map identifies the quotient by the
stabilizer with the whole space. -/
noncomputable def quotientStabilizerHomeomorphOfOpenMap (b : X)
    (hc : Continuous fun g : G => g • b) (ho : IsOpenMap fun g : G => g • b) :
    G ⧸ stabilizer G b ≃ₜ X :=
  (quotientStabilizerEquiv G b).toHomeomorphOfContinuousOpen
    (continuous_quotientStabilizerEquiv G b hc)
    (IsOpenMap.of_comp (QuotientGroup.isQuotientMap_mk _).continuous
      (QuotientGroup.isQuotientMap_mk _).surjective <| by
        simpa only [Function.comp_def, quotientStabilizerEquiv_mk] using ho)

/-- The underlying equivalence of the open orbit homeomorphism is the algebraic
orbit-stabilizer equivalence. -/
@[simp]
theorem quotientStabilizerHomeomorphOfOpenMap_toEquiv (b : X)
    (hc : Continuous fun g : G => g • b) (ho : IsOpenMap fun g : G => g • b) :
    (quotientStabilizerHomeomorphOfOpenMap G b hc ho).toEquiv = quotientStabilizerEquiv G b :=
  (rfl)

/-- The open orbit homeomorphism evaluates a coset by acting on the base point. -/
@[simp]
theorem quotientStabilizerHomeomorphOfOpenMap_mk (b : X)
    (hc : Continuous fun g : G => g • b) (ho : IsOpenMap fun g : G => g • b) (g : G) :
    quotientStabilizerHomeomorphOfOpenMap G b hc ho (QuotientGroup.mk g) = g • b :=
  quotientStabilizerEquiv_mk G b g

/-- The open orbit homeomorphism intertwines the left actions. -/
@[simp]
theorem quotientStabilizerHomeomorphOfOpenMap_smul (b : X)
    (hc : Continuous fun g : G => g • b) (ho : IsOpenMap fun g : G => g • b)
    (g : G) (q : G ⧸ stabilizer G b) :
    quotientStabilizerHomeomorphOfOpenMap G b hc ho (g • q) =
      g • quotientStabilizerHomeomorphOfOpenMap G b hc ho q :=
  quotientStabilizerEquiv_smul G b g q

section SigmaCompact

variable [IsTopologicalGroup G] [SigmaCompactSpace G] [BaireSpace X] [T2Space X]
  [ContinuousSMul G X]

/-- **Open mapping theorem for homogeneous spaces.** For a σ-compact topological group acting
continuously and transitively on a Hausdorff Baire space `X`, for instance a locally compact one,
the quotient by the stabilizer of a point is canonically homeomorphic to `X`. -/
noncomputable def quotientStabilizerHomeomorphOfSigmaCompact (b : X) :
    G ⧸ stabilizer G b ≃ₜ X :=
  quotientStabilizerHomeomorphOfOpenMap G b (continuous_id.smul continuous_const)
    (isOpenMap_smul_of_sigmaCompact (G := G) b)

/-- The underlying equivalence of `TauCeti.quotientStabilizerHomeomorphOfSigmaCompact` is the
algebraic orbit-stabilizer equivalence. -/
@[simp]
theorem quotientStabilizerHomeomorphOfSigmaCompact_toEquiv (b : X) :
    (quotientStabilizerHomeomorphOfSigmaCompact G b).toEquiv = quotientStabilizerEquiv G b :=
  (rfl)

/-- The homeomorphism `TauCeti.quotientStabilizerHomeomorphOfSigmaCompact` sends the coset of `g`
to `g • b`. -/
@[simp]
theorem quotientStabilizerHomeomorphOfSigmaCompact_mk (b : X) (g : G) :
    quotientStabilizerHomeomorphOfSigmaCompact G b (QuotientGroup.mk g) = g • b :=
  quotientStabilizerEquiv_mk G b g

/-- The homeomorphism `TauCeti.quotientStabilizerHomeomorphOfSigmaCompact` is equivariant for the
canonical left actions. -/
@[simp]
theorem quotientStabilizerHomeomorphOfSigmaCompact_smul (b : X) (g : G)
    (q : G ⧸ stabilizer G b) :
    quotientStabilizerHomeomorphOfSigmaCompact G b (g • q) =
      g • quotientStabilizerHomeomorphOfSigmaCompact G b q :=
  quotientStabilizerEquiv_smul G b g q

/-- For a σ-compact topological group acting continuously and transitively on a Hausdorff Baire
space, the orbit map `g ↦ g • b` is an open quotient map. -/
theorem isOpenQuotientMap_smul_of_sigmaCompact (b : X) :
    IsOpenQuotientMap fun g : G => g • b :=
  ⟨fun x => exists_smul_eq G b x, continuous_id.smul continuous_const,
    isOpenMap_smul_of_sigmaCompact b⟩

open scoped Topology in
/-- Suppose a σ-compact topological group acts continuously and transitively on a
first-countable Hausdorff Baire space. If an orbit map is injective on an open
identity neighborhood, the group is second countable. -/
theorem secondCountableTopology_of_injOn_smul [FirstCountableTopology X] {V : Set G}
    (x : X) (hV : IsOpen V) (h1 : 1 ∈ V) (hi : Set.InjOn (fun g : G ↦ g • x) V) :
    SecondCountableTopology G := by
  have he := (isOpenMap_smul_of_sigmaCompact (G := G) x).isOpenEmbedding_domRestrict
    (continuous_id.smul continuous_const).continuousOn hV hi
  have : FirstCountableTopology V := he.isEmbedding.firstCountableTopology
  have : (𝓝 (1 : G)).IsCountablyGenerated := by
    rw [← map_nhds_subtypeVal_eq_nhds h1 (hV.mem_nhds h1)]
    infer_instance
  exact IsTopologicalGroup.secondCountableTopology G

end SigmaCompact

/-! ### The orbit topology -/

section OrbitTopology

open Topology

variable (G X : Type*) [Group G] [TopologicalSpace G] [MulAction G X]

/-- The **orbit topology** on a set `X` with an action of a topological group `G`: the finest
topology for which the orbit maps `g ↦ g • x` are continuous. For a transitive action it is the
quotient topology along any one orbit map (`TauCeti.isOpenQuotientMap_smul_orbitTopology`). -/
@[instance_reducible]
def orbitTopology : TopologicalSpace X :=
  ⨆ x : X, .coinduced (fun g : G ↦ g • x) inferInstance

variable {G X}

/-- A set is open for the orbit topology exactly when its preimage under each orbit map is open. -/
theorem isOpen_orbitTopology_iff {s : Set X} :
    IsOpen[orbitTopology G X] s ↔ ∀ x : X, IsOpen ((fun g : G ↦ g • x) ⁻¹' s) := by
  rw [orbitTopology, isOpen_iSup_iff]
  exact forall_congr' fun x ↦ isOpen_coinduced

/-- A map out of `X` with the orbit topology is continuous exactly when its composite with each
orbit map is. -/
theorem continuous_orbitTopology_iff {Y : Type*} [TopologicalSpace Y] {f : X → Y} :
    Continuous[orbitTopology G X, _] f ↔ ∀ x : X, Continuous fun g : G ↦ f (g • x) := by
  rw [orbitTopology, continuous_iSup_dom]
  exact forall_congr' fun x ↦ continuous_coinduced_dom

/-- The orbit maps are continuous for the orbit topology. -/
theorem continuous_smul_orbitTopology (x : X) :
    Continuous[_, orbitTopology G X] fun g : G ↦ g • x :=
  continuous_iff_coinduced_le.2 (le_iSup (fun x : X ↦
    TopologicalSpace.coinduced (fun g : G ↦ g • x) inferInstance) x)

/-- The orbit maps are open for the orbit topology. -/
theorem isOpenMap_smul_orbitTopology [SeparatelyContinuousMul G] (x : X) :
    @IsOpenMap G X _ (orbitTopology G X) fun g : G ↦ g • x := by
  intro U hU
  refine isOpen_orbitTopology_iff.2 fun y ↦ ?_
  -- The preimage of `U • x` under the orbit map of `y` is a union of right translates of `U`.
  have h : (fun g : G ↦ g • y) ⁻¹' ((fun g : G ↦ g • x) '' U) =
      ⋃ k : {k : G // k • x = y}, (· * (k : G)) ⁻¹' U := by
    ext g
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, Subtype.exists, exists_prop]
    constructor
    · rintro ⟨u, hu, hux⟩
      exact ⟨g⁻¹ * u, by rw [mul_smul, hux, inv_smul_smul], by rwa [mul_inv_cancel_left]⟩
    · rintro ⟨k, rfl, hk⟩
      exact ⟨g * k, hk, mul_smul g k x⟩
  rw [h]
  exact isOpen_iUnion fun k ↦ hU.preimage (continuous_mul_const (k : G))

/-- If the orbit map `g ↦ g • x` is open and surjective, every orbit of an open subgroup of `G` is
open. -/
theorem _root_.IsOpenMap.isOpen_orbit [SeparatelyContinuousMul G] [TopologicalSpace X] {x : X}
    (hx : IsOpenMap fun g : G ↦ g • x) (hs : Function.Surjective fun g : G ↦ g • x)
    {H : Subgroup G} (hH : IsOpen (H : Set G)) (y : X) : IsOpen (orbit H y) := by
  -- By definition the orbit is the range of `h ↦ h • y` on `H`. It is open for the orbit topology,
  -- and `X` has at least as many open sets.
  have himage : (fun g : G ↦ g • y) '' H = orbit H y :=
    Set.image_eq_range (fun g : G ↦ g • y) (H : Set G)
  have h := isOpen_orbitTopology_iff.1 (himage ▸ isOpenMap_smul_orbitTopology y _ hH) x
  exact Set.image_preimage_eq (orbit H y) hs ▸ hx _ h

/-- If the orbit map `g ↦ g • x` is open and surjective, the projection of `X` to the orbit space of
an open subgroup of `G` is locally constant. -/
theorem _root_.IsOpenMap.isLocallyConstant_orbitRel_mk [SeparatelyContinuousMul G]
    [TopologicalSpace X] {x : X} (hx : IsOpenMap fun g : G ↦ g • x)
    (hs : Function.Surjective fun g : G ↦ g • x) {H : Subgroup G} (hH : IsOpen (H : Set G)) :
    IsLocallyConstant (Quotient.mk'' : X → orbitRel.Quotient H X) :=
  (IsLocallyConstant.iff_exists_open _).2 fun y ↦
    ⟨orbit H y, hx.isOpen_orbit hs hH y, mem_orbit_self y, fun _ hz ↦ Quotient.sound' hz⟩

/-- The projection of a coset space `G ⧸ H` to the orbit space of an open subgroup of `G` is locally
constant. -/
theorem _root_.QuotientGroup.isLocallyConstant_orbitRel_mk [SeparatelyContinuousMul G]
    (H : Subgroup G) (K : OpenSubgroup G) :
    IsLocallyConstant (Quotient.mk'' : G ⧸ H → orbitRel.Quotient (K : Subgroup G) (G ⧸ H)) := by
  refine IsOpenMap.isLocallyConstant_orbitRel_mk (x := ((1 : G) : G ⧸ H)) ?_ ?_ K.isOpen <;>
    rw [QuotientGroup.smul_mk_one_eq_mk]
  exacts [QuotientGroup.isOpenMap_coe, QuotientGroup.mk_surjective]

/-- For a transitive action the orbit maps are open quotient maps for the orbit topology. -/
theorem isOpenQuotientMap_smul_orbitTopology [SeparatelyContinuousMul G] [IsPretransitive G X]
    (x : X) : @IsOpenQuotientMap G X _ (orbitTopology G X) fun g : G ↦ g • x :=
  let _ := orbitTopology G X
  ⟨exists_smul_eq G x, continuous_smul_orbitTopology x, isOpenMap_smul_orbitTopology x⟩

/-- A topology for which one orbit map is a quotient map is the orbit topology. -/
theorem _root_.Topology.IsQuotientMap.eq_orbitTopology [SeparatelyContinuousMul G]
    [t : TopologicalSpace X] {x : X} (hx : IsQuotientMap fun g : G ↦ g • x) :
    t = orbitTopology G X := by
  have : IsPretransitive G X := (isPretransitive_iff_base x).2 hx.surjective
  rw [hx.eq_coinduced]
  let _ := orbitTopology G X
  exact (isOpenQuotientMap_smul_orbitTopology x).isQuotientMap.eq_coinduced.symm

/-- A topological group acts continuously for the orbit topology. -/
theorem continuousSMul_orbitTopology [ContinuousMul G] :
    @ContinuousSMul G X _ _ (orbitTopology G X) := by
  let _ := orbitTopology G X
  refine ⟨continuous_iff_continuousAt.2 fun ⟨g, x⟩ ↦ ?_⟩
  -- Near `(g, x)` the action is the image of the multiplication under the open map `id × (· • x)`.
  have h : 𝓝 (g, x) ≤ Filter.map (Prod.map id fun k : G ↦ k • x) (𝓝 (g, 1)) := by
    simpa using (IsOpenMap.id.prodMap (isOpenMap_smul_orbitTopology x)).nhds_le (g, (1 : G))
  refine Filter.Tendsto.mono_left (Filter.tendsto_map'_iff.2 ?_) h
  have hc : Continuous fun p : G × G ↦ (p.1 * p.2) • x :=
    (continuous_smul_orbitTopology x).comp continuous_mul
  simpa [Function.comp_def, mul_smul] using hc.tendsto (g, 1)

/-- If some orbit map `g ↦ g • x` of an action of a topological group is a quotient map, the action
is continuous. -/
theorem _root_.Topology.IsQuotientMap.continuousSMul [ContinuousMul G] [t : TopologicalSpace X]
    {x : X} (hx : IsQuotientMap fun g : G ↦ g • x) : ContinuousSMul G X := by
  have h := hx.eq_orbitTopology
  subst h
  exact continuousSMul_orbitTopology

/-- For a transitive action the orbit topology is Hausdorff when the stabilizer of some point is
closed. -/
theorem t2Space_orbitTopology [IsTopologicalGroup G] [IsPretransitive G X] (x : X)
    (hx : IsClosed (stabilizer G x : Set G)) : @T2Space X (orbitTopology G X) := by
  let _ := orbitTopology G X
  exact ((isOpenQuotientMap_smul_orbitTopology x).isQuotientMap.quotientGroupHomeomorph
    (H := stabilizer G x) fun a b ↦ by
      rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]).t2Space

end OrbitTopology

end TauCeti
