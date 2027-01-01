/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import Mathlib.Topology.NhdsSet
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.InductiveDimension.Classes
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.GroupTheory.GroupAction.Free

/-!
# Orbit maps of proper actions

Let a topological group `G` act properly on a topological space `X`, in the sense of Mathlib's
`ProperSMul`: the map `(g, y) ↦ (g • y, y)` is proper. Restricting this map to `G × {x}` shows that
the **orbit map** `g ↦ g • x` is itself proper (`ProperSMul.isProperMap_smul_const`). Consequently:

* the stabilizer `G_x`, the fibre of the orbit map over `x`, is compact
  (`ProperSMul.isCompact_stabilizer`);
* every orbit, the range of the orbit map, is closed (`ProperSMul.isClosed_orbit`);
* where the stabilizer is trivial, the orbit map is injective, hence a closed embedding of `G`
  onto the orbit (`ProperSMul.isClosedEmbedding_smul_const`);
* if the action is free, the map `(g, y) ↦ (g • y, y)` itself is a closed embedding
  (`ProperSMul.isClosedEmbedding_smul_pair`);
* a group with a topology that acts properly is a topological group if some point has trivial
  stabilizer (`ProperSMul.isTopologicalGroup`);
* more generally, the orbit map descends to a closed embedding `[g] ↦ g • x` of the coset space
  `G ⧸ G_x` onto the orbit (`ProperSMul.isClosedEmbedding_ofQuotientStabilizer`);
* the elements moving a small neighbourhood `W` of `x` to meet itself shrink into any
  neighbourhood of the stabilizer, and every such set is a neighbourhood of the stabilizer
  (`ProperSMul.mem_nhdsSet_stabilizer_iff`). This uses that `(g, y) ↦ (g • y, y)` is closed. In
  particular, they lie in `G_x * U` for any neighbourhood `U` of `1`
  (`ProperSMul.exists_mem_nhds_subset_stabilizer_mul`);
* on a zero-dimensional space, the small neighbourhood can be chosen clopen
  (`ProperSMul.exists_isClopen_subset_of_mem_nhdsSet_stabilizer`);
* for an open subgroup `H` containing the stabilizer `G_x`, the elements of `G` which carry one
  given coset in `G ⧸ H` to another form an open set
  (`ProperSMul.isOpen_setOfPred_smul_eq_of_stabilizer_le`). So the normal core of `H` is open if `H`
  has finite index (`ProperSMul.isOpen_normalCore_of_stabilizer_le`), and `H` has finite index if
  `G` is compact (`ProperSMul.finiteIndex_of_isOpen_of_stabilizer_le`). For general open subgroups
  these facts need separately continuous multiplication, which is not assumed here;
* on a weakly locally compact space, if the support of `β` meets the preimage of every compact
  set of orbits in a compact set, then near each point `x₀` the functions `a ↦ β (a • x)` all
  vanish outside one compact set of `G`
  (`ProperSMul.exists_isCompact_eventually_forall_notMem_eq_zero`). This is what makes averages
  `x ↦ ∫ β (a • x) • φ (a • x) da` along the orbits of a proper action depend smoothly on `x`.

No separation axiom on `G` or `X` is needed. These are the topological ingredients of the facts
that orbits of proper smooth actions are closed embedded submanifolds and that the stabilizers of
proper actions are compact, used in the proof of the quotient manifold theorem.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer, 2013, Proposition 21.7
  (orbits of proper actions) and Theorem 21.10 (the quotient manifold theorem).
* E. Meinrenken, *Group actions on manifolds*, lecture notes, University of Toronto, 2003,
  Section 1.6 (proper actions).
-/

public section

open Set Filter Topology
open scoped Pointwise

namespace ProperSMul

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace G] [TopologicalSpace X]
  [ProperSMul G X]

/-- **Orbit maps of proper actions are proper.** For a proper action of `G` on `X`, the orbit map
`g ↦ g • x` of any point is a proper map. It is the restriction of the proper map
`(g, y) ↦ (g • y, y)` to `G × {x}`, followed by the proper projection `X × {x} → X`. -/
@[to_additive /-- **Orbit maps of proper actions are proper.** For a proper additive action of `G`
on `X`, the orbit map `g ↦ g +ᵥ x` of any point is a proper map. -/]
theorem isProperMap_smul_const (x : X) : IsProperMap fun g : G ↦ g • x := by
  exact (isProperMap_fst_of_compactSpace.comp ProperSMul.isProperMap_smul_pair_set).comp
    (Homeomorph.prodUnique G ({x} : Set X)).symm.isProperMap

/-- **Stabilizers of proper actions are compact.** The stabilizer of `x` is the fibre over `x` of
the proper orbit map `g ↦ g • x`. -/
@[to_additive /-- **Stabilizers of proper actions are compact.** The stabilizer of `x` is the fibre
over `x` of the proper orbit map `g ↦ g +ᵥ x`. -/]
theorem isCompact_stabilizer (x : X) : IsCompact (MulAction.stabilizer G x : Set G) :=
  (isProperMap_smul_const x).isCompact_preimage isCompact_singleton

/-- **Orbits of proper actions are closed**, as ranges of the proper orbit maps. -/
@[to_additive /-- **Orbits of proper actions are closed**, as ranges of the proper orbit maps. -/]
theorem isClosed_orbit (x : X) : IsClosed (MulAction.orbit G x) :=
  (isProperMap_smul_const x).isClosed_range

/-- **Free orbits of proper actions are closed embeddings.** Where the stabilizer of `x` is
trivial, the orbit map `g ↦ g • x` of a proper action is a closed embedding of `G` onto the orbit
of `x`. -/
@[to_additive /-- **Free orbits of proper actions are closed embeddings.** Where the stabilizer of
`x` is trivial, the orbit map `g ↦ g +ᵥ x` of a proper additive action is a closed embedding of `G`
onto the orbit of `x`. -/]
theorem isClosedEmbedding_smul_const {x : X} (hx : MulAction.stabilizer G x = ⊥) :
    IsClosedEmbedding fun g : G ↦ g • x :=
  .of_continuous_injective_isClosedMap (isProperMap_smul_const x).continuous
    (MulAction.smul_left_injective_of_stabilizer_eq_bot hx) (isProperMap_smul_const x).isClosedMap

variable (G X) in
/-- **Free proper actions embed `G × X` into `X × X`.** For a free proper action, the map
`(g, y) ↦ (g • y, y)` is a closed embedding. -/
@[to_additive /-- **Free proper actions embed `G × X` into `X × X`.** For a free proper additive
action, the map `(g, y) ↦ (g +ᵥ y, y)` is a closed embedding. -/]
theorem isClosedEmbedding_smul_pair [IsCancelSMul G X] :
    IsClosedEmbedding fun p : G × X ↦ (p.1 • p.2, p.2) :=
  .of_continuous_injective_isClosedMap isProperMap_smul_pair.continuous
    (fun p q h ↦ by
      obtain ⟨h₁, h₂⟩ := Prod.mk_inj.mp h
      exact Prod.ext (IsCancelSMul.right_cancel _ _ q.2 (h₂ ▸ h₁)) h₂)
    isProperMap_smul_pair.isClosedMap

/-- If a group with a topology acts properly on a space and some point has trivial stabilizer, then
the group is a topological group. -/
@[to_additive /-- If an additive group with a topology acts properly on a space and some point has
trivial stabilizer, then the group is a topological additive group. -/]
theorem isTopologicalGroup {x : X} (hx : MulAction.stabilizer G x = ⊥) : IsTopologicalGroup G where
  continuous_mul :=
    (isClosedEmbedding_smul_const hx).isInducing.continuous_iff.mpr <|
      (continuous_fst.smul (continuous_snd.smul continuous_const)).congr fun p ↦
        (mul_smul p.1 p.2 x).symm
  continuous_inv := by
    have hinj := MulAction.smul_left_injective_of_stabilizer_eq_bot hx
    have hp : IsProperMap fun p : G × G ↦ (p.1 • p.2 • x, p.2 • x) :=
      isProperMap_smul_pair.comp (isProperMap_id.prodMap (isProperMap_smul_const x))
    have he : IsClosedEmbedding fun p : G × G ↦ (p.1 • p.2 • x, p.2 • x) :=
      .of_continuous_injective_isClosedMap hp.continuous (fun p q h ↦ by
        obtain ⟨h₁, h₂⟩ := Prod.mk_inj.mp h
        have h₃ : p.2 = q.2 := hinj h₂
        have h₄ : p.1 * p.2 = q.1 * q.2 := hinj (by simpa only [mul_smul] using h₁)
        exact Prod.ext (mul_right_cancel (h₃ ▸ h₄)) h₃) hp.isClosedMap
    -- the closed embedding `(g, h) ↦ (g • h • x, h • x)` sends `(g⁻¹, g)` to `(x, g • x)`
    have h : Continuous fun g : G ↦ (g⁻¹, g) :=
      he.isInducing.continuous_iff.mpr
        ((continuous_const.prodMk (continuous_id.smul continuous_const)).congr fun g ↦
          Prod.ext (inv_smul_smul g x).symm rfl)
    exact h.fst

/-- **Orbit maps of proper actions are proper on `G ⧸ G_x`.** For a proper action, the map
`[g] ↦ g • x` (`MulAction.ofQuotientStabilizer G x`) out of the coset space `G ⧸ G_x` is proper: its
composite with the projection `G → G ⧸ G_x` is the proper orbit map `g ↦ g • x`. -/
@[to_additive /-- **Orbit maps of proper actions are proper on `G ⧸ G_x`.** For a proper additive
action, the map `[g] ↦ g +ᵥ x` out of the coset space `G ⧸ G_x` is proper. -/]
theorem isProperMap_ofQuotientStabilizer (x : X) :
    IsProperMap (MulAction.ofQuotientStabilizer G x) :=
  isProperMap_of_comp_of_surj QuotientGroup.continuous_mk
    (continuous_quot_lift _ (isProperMap_smul_const x).continuous) (isProperMap_smul_const x)
    QuotientGroup.mk_surjective

/-- **Orbits of proper actions are homeomorphic to `G ⧸ G_x`.** For a proper action, the map
`[g] ↦ g • x` is a closed embedding of the coset space `G ⧸ G_x` onto the orbit of `x`. -/
@[to_additive /-- **Orbits of proper actions are homeomorphic to `G ⧸ G_x`.** For a proper
additive action, the map `[g] ↦ g +ᵥ x` is a closed embedding of the coset space `G ⧸ G_x` onto the
orbit of `x`. -/]
theorem isClosedEmbedding_ofQuotientStabilizer (x : X) :
    IsClosedEmbedding (MulAction.ofQuotientStabilizer G x) :=
  .of_continuous_injective_isClosedMap (isProperMap_ofQuotientStabilizer x).continuous
    (MulAction.injective_ofQuotientStabilizer G x) (isProperMap_ofQuotientStabilizer x).isClosedMap

/-- **Elements moving a small neighbourhood to meet itself lie near the stabilizer.** For a
proper action, a set `V ⊆ G` is a neighbourhood of the stabilizer of `x` iff it contains every
element moving some neighbourhood `W` of `x` to meet itself. -/
@[to_additive /-- **Elements moving a small neighbourhood to meet itself lie near the
stabilizer.** For a proper additive action, a set `V ⊆ G` is a neighbourhood of the stabilizer of
`x` iff it contains every element moving some neighbourhood `W` of `x` to meet itself. -/]
theorem mem_nhdsSet_stabilizer_iff {x : X} {V : Set G} :
    V ∈ 𝓝ˢ (MulAction.stabilizer G x : Set G) ↔
      ∃ W ∈ 𝓝 x, {g : G | (g • W ∩ W).Nonempty} ⊆ V := by
  constructor
  · intro hV
    -- `(g, y) ↦ (g • y, y)` is closed and its fibre over `(x, x)` is `stabilizer G x × {x}`, on
    -- a neighbourhood of which the first coordinate lies in `V`; so the same holds on nearby
    -- fibres.
    have hfib := (ProperSMul.isProperMap_smul_pair (G := G) (X := X)).isClosedMap
      |>.eventually_nhds_fiber (p := fun q : G × X ↦ q.1 ∈ V) (x, x) fun ⟨g, y⟩ hq ↦ by
        obtain ⟨hgx, rfl⟩ := Prod.ext_iff.mp hq
        exact continuous_fst.continuousAt.preimage_mem_nhds
          (mem_nhdsSet_iff_forall.mp hV g (MulAction.mem_stabilizer_iff.mpr hgx))
    obtain ⟨W₁, hW₁, W₂, hW₂, hW⟩ := mem_nhds_prod_iff.mp hfib
    exact ⟨W₁ ∩ W₂, inter_mem hW₁ hW₂, fun g ⟨_, ⟨y, hy, rfl⟩, hgy⟩ ↦
      hW ⟨hgy.1, hy.2⟩ (g, y) rfl⟩
  · rintro ⟨W, hW, hWV⟩
    -- The elements carrying `x` into the interior of `W` form an open set containing the
    -- stabilizer, and each of them moves `W` to meet itself at `x`.
    refine mem_nhdsSet_iff_exists.mpr ⟨(· • x) ⁻¹' interior W,
      isOpen_interior.preimage (continuous_id.smul continuous_const), fun g hg ↦ ?_,
      fun g hg ↦ hWV ⟨g • x, smul_mem_smul_set (mem_of_mem_nhds hW), interior_subset hg⟩⟩
    rw [mem_preimage, MulAction.mem_stabilizer_iff.mp hg]
    exact mem_interior_iff_mem_nhds.mpr hW

/-- **Small clopen neighbourhoods for proper actions.** Let `G` act properly on a
zero-dimensional space, for example a profinite one, and let `V` be a neighbourhood of the
stabilizer of `x`, for example an open subgroup that contains it. Then `x` has a clopen
neighbourhood that only elements of `V` move to meet itself. -/
@[to_additive /-- **Small clopen neighbourhoods for proper actions.** Let `G` act properly on a
zero-dimensional space, for example a profinite one, and let `V` be a neighbourhood of the
stabilizer of `x`, for example an open additive subgroup that contains it. Then `x` has a clopen
neighbourhood that only elements of `V` move to meet itself. -/]
theorem exists_isClopen_subset_of_mem_nhdsSet_stabilizer [ZeroDimensionalSpace X] {x : X}
    {V : Set G} (hV : V ∈ 𝓝ˢ (MulAction.stabilizer G x : Set G)) :
    ∃ U : Set X, IsClopen U ∧ x ∈ U ∧ {g : G | (g • U ∩ U).Nonempty} ⊆ V := by
  obtain ⟨W, hW, hWV⟩ := mem_nhdsSet_stabilizer_iff.mp hV
  obtain ⟨U, ⟨hU, hxU⟩, hUW⟩ := (nhds_basis_isClopen x).mem_iff.mp hW
  exact ⟨U, hU, hxU, fun g hg ↦ hWV (hg.mono (inter_subset_inter (smul_set_mono hUW) hUW))⟩

/-- **Elements moving a small neighbourhood to meet itself lie near the stabilizer.** For a
proper action and a neighbourhood `U` of `1`, every element moving some neighbourhood `W` of `x` to
meet itself lies in `G_x * U`, as `G_x * U` is a neighbourhood of the stabilizer `G_x`. -/
@[to_additive /-- **Elements moving a small neighbourhood to meet itself lie near the
stabilizer.** For a proper additive action and a neighbourhood `U` of `0`, every element moving
some neighbourhood `W` of `x` to meet itself lies in `G_x + U`. -/]
theorem exists_mem_nhds_subset_stabilizer_mul [ContinuousConstSMul G G] {x : X} {U : Set G}
    (hU : U ∈ 𝓝 1) :
    ∃ W ∈ 𝓝 x, {g : G | (g • W ∩ W).Nonempty} ⊆ (MulAction.stabilizer G x : Set G) * U :=
  mem_nhdsSet_stabilizer_iff.mp <| mem_nhdsSet_iff_forall.mpr fun _ hg ↦
    mem_of_superset (smul_mem_nhds_self.mpr hU) (smul_set_subset_mul hg)

/-- **Open subgroups containing a stabilizer.** For a proper action and an open subgroup `H`
containing the stabilizer of a point `x`, the elements of `G` which carry a given coset of `H` to
another one form an open set. The multiplication of `G` need not be continuous: the cosets of `H`
correspond to the translates of the relatively open subset `H • x` of the orbit of `x`. -/
@[to_additive /-- **Open subgroups containing a stabilizer.** For a proper additive action and an
open additive subgroup `H` containing the stabilizer of a point `x`, the elements of `G` which carry
a given coset of `H` to another one form an open set. The addition of `G` need not be
continuous. -/]
theorem isOpen_setOfPred_smul_eq_of_stabilizer_le {H : Subgroup G} (hH : IsOpen (H : Set G)) {x : X}
    (hx : MulAction.stabilizer G x ≤ H) (p q : G ⧸ H) : IsOpen {g : G | g • p = q} := by
  induction p using QuotientGroup.induction_on with | H k => ?_
  induction q using QuotientGroup.induction_on with | H l => ?_
  -- The complement consists of the `g` such that `l⁻¹ * g * k` carries `x` into the closed set
  -- `Hᶜ • x`.
  have hclosed : IsClosed ((fun g : G ↦ l⁻¹ • g • k • x) ⁻¹' ((H : Set G)ᶜ • ({x} : Set X))) :=
    (hH.isClosed_compl.smul_right_of_isCompact isCompact_singleton).preimage (by fun_prop)
  convert hclosed.isOpen_compl using 1
  ext g
  rw [mem_ofPred_eq, MulAction.Quotient.smul_coe, eq_comm, QuotientGroup.eq, mem_compl_iff,
    mem_preimage, smul_singleton, iff_not_comm]
  refine ⟨?_, fun h ↦ ⟨_, h, by simp [mul_smul]⟩⟩
  rintro ⟨m, hm, hmx⟩ hg
  refine hm ((H.mul_mem_cancel_left (H.inv_mem hg)).1 (hx ?_))
  simp_all [MulAction.mem_stabilizer_iff, mul_smul]

/-- **The normal core of an open subgroup containing a stabilizer is open**, for a proper action and
a subgroup of finite index. If the multiplication of `G` is separately continuous, no action is
needed. -/
@[to_additive /-- **The normal core of an open additive subgroup containing a stabilizer is open**,
for a proper additive action and an additive subgroup of finite index. If the addition of `G` is
separately continuous, no action is needed. -/]
theorem isOpen_normalCore_of_stabilizer_le {H : Subgroup G} [H.FiniteIndex]
    (hH : IsOpen (H : Set G)) {x : X} (hx : MulAction.stabilizer G x ≤ H) :
    IsOpen (H.normalCore : Set G) := by
  -- The normal core is the set of the elements which fix all cosets.
  convert isOpen_iInter_of_finite fun q : G ⧸ H ↦
    isOpen_setOfPred_smul_eq_of_stabilizer_le hH hx q q
  ext g
  rw [SetLike.mem_coe, mem_iInter, QuotientGroup.mk_surjective.forall, Subgroup.mem_normalCore_iff,
    inv_surjective.forall]
  refine forall_congr' fun k ↦ ?_
  rw [mem_ofPred_eq, MulAction.Quotient.smul_coe, eq_comm, QuotientGroup.eq, inv_inv, smul_eq_mul,
    mul_assoc]

/-- **An open subgroup of a compact group containing a stabilizer has finite index**, for a proper
action. If the multiplication of `G` is separately continuous, no action is needed. -/
@[to_additive /-- **An open additive subgroup of a compact additive group containing a stabilizer
has finite index**, for a proper additive action. If the addition of `G` is separately continuous,
no action is needed. -/]
theorem finiteIndex_of_isOpen_of_stabilizer_le [CompactSpace G] {H : Subgroup G}
    (hH : IsOpen (H : Set G)) {x : X} (hx : MulAction.stabilizer G x ≤ H) : H.FiniteIndex := by
  -- The coset space is compact and discrete.
  have : DiscreteTopology (G ⧸ H) := discreteTopology_iff_isOpen_singleton.2 fun q ↦
    (QuotientGroup.isQuotientMap_mk H).isOpen_preimage.1 <| by
      convert isOpen_setOfPred_smul_eq_of_stabilizer_le hH hx (1 : G) q with g
      simp
  have := finite_of_compact_of_discrete (X := G ⧸ H)
  exact Subgroup.finiteIndex_of_finite_quotient

/-- **Orbitwise compactly supported functions vanish off one compact set near each point.** On a
weakly locally compact space with a proper action, if the support of `β` meets the preimage of
every compact set of orbits in a compact set, then near each point `x₀` the functions
`a ↦ β (a • x)` all vanish outside one compact set of `G`. -/
@[to_additive /-- **Orbitwise compactly supported functions vanish off one compact set near each
point.** On a weakly locally compact space with a proper additive action, if the support of `β`
meets the preimage of every compact set of orbits in a compact set, then near each point `x₀` the
functions `a ↦ β (a +ᵥ x)` all vanish outside one compact set of `G`. -/]
theorem exists_isCompact_eventually_forall_notMem_eq_zero [WeaklyLocallyCompactSpace X]
    {R : Type*} [Zero R] {β : X → R}
    (hβ : ∀ ⦃L : Set (MulAction.orbitRel.Quotient G X)⦄, IsCompact L →
      IsCompact (tsupport β ∩ Quotient.mk (MulAction.orbitRel G X) ⁻¹' L)) (x₀ : X) :
    ∃ K : Set G, IsCompact K ∧ ∀ᶠ x in 𝓝 x₀, ∀ a ∉ K, β (a • x) = 0 := by
  let π := Quotient.mk (MulAction.orbitRel G X)
  obtain ⟨U, hUc, hU⟩ := exists_compact_mem_nhds x₀
  -- A translate `a • x` with `x ∈ U` and `β (a • x) ≠ 0` lies in `a • U` and in the compact part
  -- of the support of `β` over `π '' U`, so `a` lies in a compact set by properness.
  refine ⟨{a : G | (a • U ∩ (tsupport β ∩ π ⁻¹' (π '' U))).Nonempty},
    ProperSMul.isCompact_setOfPred_inter_nonempty hUc
      (hβ (hUc.image continuous_quotient_mk')), ?_⟩
  filter_upwards [hU] with x hx a ha
  by_contra hne
  exact ha ⟨a • x, smul_mem_smul_set hx, subset_tsupport _ hne, x, hx,
    (Quotient.sound ⟨a, rfl⟩ : π (a • x) = π x).symm⟩

end ProperSMul
