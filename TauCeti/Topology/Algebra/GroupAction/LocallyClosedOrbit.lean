/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.OpenMapping
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.GroupTheory.GroupAction.Quotient.Basic
public import TauCeti.Topology.LocallyClosed
import TauCeti.Topology.Algebra.MulAction.Basic
import TauCeti.Topology.Algebra.MulAction.Orbit.Basic
import TauCeti.Topology.Compactness.LocallyCompact

/-!
# Locally closed orbits are embedded

Let a topological group `G` act continuously on a Hausdorff space `X`, and let `f : G ⧸ H → X` be
an injective `G`-equivariant map out of a coset space, for instance the orbit map
`[g] ↦ g • x` of `G ⧸ G_x` (`MulAction.ofQuotientStabilizer`). Its range is the orbit of
`f [1]` (`TauCeti.range_eq_orbit`). This file shows that, for a σ-compact locally compact group
acting on a locally compact space, `f` is a topological embedding exactly when that orbit is
locally closed.

* **Embedded orbits are locally closed.** If `G` is locally compact, so is `G ⧸ H`, and the image
  of an embedding of a locally compact space into a Hausdorff space is locally closed
  (`Topology.IsEmbedding.isLocallyClosed_range`).
* **Locally closed orbits are embedded.** A locally closed subset of a locally compact Hausdorff
  space is locally compact, hence a Baire space, and `G` acts on the orbit transitively. By the
  open mapping theorem for σ-compact groups (`isOpenMap_smul_of_sigmaCompact`) the orbit map
  `G → G • x` is open, so the continuous bijection `G ⧸ H → G • x` it induces is a homeomorphism
  (`TauCeti.isEmbedding_of_isLocallyClosed_range`).

For the orbit map of a point this gives `TauCeti.isEmbedding_ofQuotientStabilizer_iff`. The
σ-compactness is needed: the real line with the discrete topology acting on `ℝ` by translation has
the closed orbit `ℝ`, but its orbit map is the identity of `ℝ` from the discrete topology, which is
not an embedding. Orbits need not be locally closed: the irrational line `t ↦ (t, √2 t)` in the
torus `ℝ² ⧸ ℤ²` is an injective orbit map of `ℝ` whose image is dense but not open, hence not
locally closed, so it is not an embedding.

Since the orbit map onto a locally closed orbit is open, a compact subset of the orbit is covered by
the image of a compact subset of the group
(`TauCeti.exists_isCompact_subset_image_smul_of_isLocallyClosed`).

## Main results

* `TauCeti.isOpenMap_smul_orbit_of_isLocallyClosed`: the orbit map onto a locally closed orbit is
  open.
* `TauCeti.isLocallyClosed_orbit_of_countable`: if a σ-compact group acts on a locally compact
  Hausdorff space with at most countably many orbits, then all orbits are locally closed.
* `TauCeti.exists_isCompact_subset_image_smul_of_isLocallyClosed`: compact subsets of a locally
  closed orbit lift to compact subsets of the group.
* `TauCeti.isEmbedding_of_isLocallyClosed_range`: an equivariant injection `G ⧸ H → X` with
  locally closed range is an embedding, for `G` σ-compact and `X` locally compact Hausdorff.
* `TauCeti.isEmbedding_iff_isLocallyClosed_range`: for `G` also locally compact, it is an
  embedding exactly when its range is locally closed.
* `TauCeti.isEmbedding_ofQuotientStabilizer_iff`: the orbit map `G ⧸ G_x → X` is an embedding
  exactly when the orbit of `x` is locally closed.

## References

* J. Glimm, *Locally compact transformation groups*, Transactions of the American Mathematical
  Society 101 (1961), 124–138, Theorem 1.
* Sigurdur Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, Academic Press,
  1978, Chapter II, §3 (the open mapping theorem for homogeneous spaces).
-/

public section

open Set Function Topology MulAction

namespace TauCeti

variable {G X : Type*} [Group G] [MulAction G X] {H : Subgroup G} {f : G ⧸ H → X}
variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [ContinuousSMul G X]

/-- **The orbit map onto a locally closed orbit is open.** For a σ-compact topological group `G`
acting continuously on a locally compact Hausdorff space, the map `g ↦ g • x` onto the orbit of `x`
is open as soon as this orbit is locally closed. This is the open mapping theorem for σ-compact
groups (`isOpenMap_smul_of_sigmaCompact`), since the orbit is then a Baire space. -/
theorem isOpenMap_smul_orbit_of_isLocallyClosed [SigmaCompactSpace G] [LocallyCompactSpace X]
    [T2Space X] {x : X} (h : IsLocallyClosed (orbit G x)) :
    IsOpenMap fun g : G ↦ g • (⟨x, mem_orbit_self x⟩ : orbit G x) :=
  have : LocallyCompactSpace (orbit G x) := h.locallyCompactSpace
  isOpenMap_smul_of_sigmaCompact _

omit [IsTopologicalGroup G] in
/-- **Countably many orbits are locally closed.** If a σ-compact topological group `G` acts
continuously on a locally compact Hausdorff space with at most countably many orbits, then every
orbit is locally closed. -/
theorem isLocallyClosed_orbit_of_countable [SigmaCompactSpace G] [LocallyCompactSpace X]
    [T2Space X] [Countable (orbitRel.Quotient G X)] (x : X) : IsLocallyClosed (orbit G x) := by
  -- By Baire's theorem an orbit in `Y` has interior points in `Y`. It meets the dense orbit of `x`.
  set Y := closure (orbit G x)
  have : LocallyCompactSpace Y := isClosed_closure.locallyCompactSpace
  have : Nonempty Y := ⟨⟨x, subset_closure (mem_orbit_self x)⟩⟩
  -- `Y` is the union of the compact sets `K n • y`, for `y` in a set of representatives.
  let f (p : ℕ × orbitRel.Quotient G X) : Set Y :=
    Subtype.val ⁻¹' ((fun g : G ↦ g • p.2.out) '' compactCovering G p.1)
  obtain ⟨⟨n, D⟩, ⟨z, hzY⟩, hz⟩ := nonempty_interior_of_iUnion_of_closed (f := f)
    (fun p ↦ (((isCompact_compactCovering G p.1).image (by fun_prop)).isClosed).preimage
      continuous_subtypeVal) <| eq_univ_of_forall fun y ↦ by
      obtain ⟨g, hg⟩ := (orbitRel_apply.1 (Quotient.mk_out (y : X)) : _ ∈ orbit G (y : X))
      obtain ⟨n, hn⟩ := exists_mem_compactCovering g⁻¹
      exact mem_iUnion.2 ⟨(n, ⟦(y : X)⟧), g⁻¹, hn, inv_smul_eq_iff.2 hg.symm⟩
  obtain ⟨V, hV, hVf⟩ := mem_nhds_subtype _ _ _ |>.1 (mem_interior_iff_mem_nhds.1 hz)
  -- The open set `V` meets `Y` in points of one orbit, which is that of `x`.
  have hVD {y : X} (hy : y ∈ interior V) (hyY : y ∈ Y) : y ∈ orbit G D.out := by
    obtain ⟨g, -, hg⟩ := hVf (show (⟨y, hyY⟩ : Y) ∈ _ from interior_subset (s := V) hy)
    exact ⟨g, hg⟩
  obtain ⟨y, hyV, hyx⟩ := mem_closure_iff.1 hzY _ isOpen_interior (mem_interior_iff_mem_nhds.2 hV)
  have hD : orbit G D.out = orbit G x :=
    (orbit_eq_iff.2 (hVD hyV (subset_closure hyx))).symm.trans (orbit_eq_iff.2 hyx)
  exact isLocallyClosed_orbit_of_isLocallyClosedAt x hyx <|
    isLocallyClosedAt_iff_exists_inter_closure_subset.2
      ⟨interior V, isOpen_interior.mem_nhds hyV, fun u hu ↦ hD ▸ hVD hu.1 hu.2⟩

/-- **Compact subsets of a locally closed orbit come from compact subsets of the group.** For a
σ-compact locally compact group `G` acting continuously on a locally compact Hausdorff space, every
compact subset of a locally closed orbit `G • x` lies in `D • x` for a compact subset `D` of `G`. -/
theorem exists_isCompact_subset_image_smul_of_isLocallyClosed [WeaklyLocallyCompactSpace G]
    [SigmaCompactSpace G] [LocallyCompactSpace X] [T2Space X] {x : X}
    (h : IsLocallyClosed (orbit G x)) {K : Set X} (hK : IsCompact K) (hKx : K ⊆ orbit G x) :
    ∃ D : Set G, IsCompact D ∧ K ⊆ (· • x) '' D := by
  have hK' : IsCompact ((↑) ⁻¹' K : Set (orbit G x)) :=
    IsInducing.subtypeVal.isCompact_preimage' hK (by simpa using hKx)
  obtain ⟨D, hD, hKD⟩ :=
    (isOpenMap_smul_orbit_of_isLocallyClosed h).exists_isCompact_subset_image hK'
      fun y _ ↦ exists_smul_eq G _ y
  refine ⟨D, hD, fun y hy ↦ ?_⟩
  obtain ⟨g, hg, hgy⟩ := hKD (show (⟨y, hKx hy⟩ : orbit G x) ∈ _ from hy)
  exact ⟨g, hg, congrArg Subtype.val hgy⟩

/-- **Locally closed orbits are embedded.** Let a σ-compact topological group `G` act continuously
on a locally compact Hausdorff space `X`. An injective `G`-equivariant map `f : G ⧸ H → X` whose
range, the orbit of `f [1]`, is locally closed is a topological embedding. The orbit is then
locally compact, hence a Baire space, so by the open mapping theorem
(`isOpenMap_smul_of_sigmaCompact`) the orbit map onto it is open, and `f` is a homeomorphism onto
its range. -/
theorem isEmbedding_of_isLocallyClosed_range [SigmaCompactSpace G] [LocallyCompactSpace X]
    [T2Space X] (hf : Injective f) (hsmul : ∀ (g : G) (q : G ⧸ H), f (g • q) = g • f q)
    (h : IsLocallyClosed (range f)) : IsEmbedding f := by
  set x := f (1 : G)
  -- `f` sends the coset of `g` to `g • x`, so it is continuous; its range is the orbit of `x`.
  have hcont : Continuous f := (QuotientGroup.isQuotientMap_mk H).continuous_iff.2 <| by
    rw [show f ∘ QuotientGroup.mk = fun g : G ↦ g • x from funext (apply_mk_eq_smul hsmul)]
    exact continuous_id.smul continuous_const
  have hrange : range f = orbit G x := range_eq_orbit hsmul
  rw [hrange] at h
  -- The corestriction `φ` of `f` to the orbit: its composite with `G → G ⧸ H` is the orbit map of
  -- the transitive action on the orbit, which is open.
  have hmem (q : G ⧸ H) : f q ∈ orbit G x := hrange ▸ mem_range_self q
  let φ : G ⧸ H → orbit G x := fun q ↦ ⟨f q, hmem q⟩
  have hφ (g : G) : φ g = g • (⟨x, mem_orbit_self x⟩ : orbit G x) :=
    Subtype.ext (apply_mk_eq_smul hsmul g)
  have hopen : IsOpenMap φ := QuotientGroup.isOpenQuotientMap_mk.isOpenMap_iff.2 <| by
    simpa only [comp_def, hφ] using isOpenMap_smul_orbit_of_isLocallyClosed h
  have hφemb : IsOpenEmbedding φ := .of_continuous_injective_isOpenMap (hcont.subtype_mk hmem)
    (fun q q' hqq' ↦ hf (congrArg Subtype.val hqq')) hopen
  exact IsEmbedding.subtypeVal.comp hφemb.isEmbedding

/-- **An equivariant injection of a coset space is an embedding exactly when its range is locally
closed.** For a σ-compact locally compact group `G` acting continuously on a locally compact
Hausdorff space `X`, an injective `G`-equivariant map `G ⧸ H → X` is a topological embedding if
and only if its range, an orbit of `G`, is locally closed. -/
theorem isEmbedding_iff_isLocallyClosed_range [LocallyCompactSpace G] [SigmaCompactSpace G]
    [LocallyCompactSpace X] [T2Space X] (hf : Injective f)
    (hsmul : ∀ (g : G) (q : G ⧸ H), f (g • q) = g • f q) :
    IsEmbedding f ↔ IsLocallyClosed (range f) :=
  ⟨IsEmbedding.isLocallyClosed_range, isEmbedding_of_isLocallyClosed_range hf hsmul⟩

/-- **An orbit is embedded exactly when it is locally closed.** For a σ-compact locally compact
group `G` acting continuously on a locally compact Hausdorff space `X`, the orbit map
`[g] ↦ g • x` of `G ⧸ G_x` is a topological embedding if and only if the orbit of `x` is locally
closed. -/
theorem isEmbedding_ofQuotientStabilizer_iff [LocallyCompactSpace G] [SigmaCompactSpace G]
    [LocallyCompactSpace X] [T2Space X] (x : X) :
    IsEmbedding (ofQuotientStabilizer G x) ↔ IsLocallyClosed (orbit G x) := by
  rw [isEmbedding_iff_isLocallyClosed_range (injective_ofQuotientStabilizer G x)
    (ofQuotientStabilizer_smul G x), range_ofQuotientStabilizer]

end TauCeti
