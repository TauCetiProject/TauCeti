/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.OpenMapping
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.Topology.LocallyClosed

/-!
# Locally closed orbits are embedded

Let a topological group `G` act continuously on a Hausdorff space `X`, and let `f : G ⧸ H → X` be
an injective `G`-equivariant map out of a coset space, for instance the orbit map
`[g] ↦ g • x` of `G ⧸ G_x` (`MulAction.ofQuotientStabilizer`). Its range is the orbit of
`f [1]`. This file shows that, for a σ-compact locally compact group acting on a locally compact
space, `f` is a topological embedding exactly when that orbit is locally closed.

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

## Main results

* `TauCeti.range_eq_orbit`: the range of an equivariant map `G ⧸ H → X` is the orbit of `f [1]`.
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

/-- A `G`-equivariant map `f : G ⧸ H → X` sends the coset of `g` to `g • f [1]`. -/
theorem apply_mk_eq_smul (hsmul : ∀ (g : G) (q : G ⧸ H), f (g • q) = g • f q) (g : G) :
    f g = g • f (1 : G) := by
  rw [← hsmul, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]

/-- The range of a `G`-equivariant map `f : G ⧸ H → X` is the orbit of `f [1]`, since `f` sends
the coset of `g` to `g • f [1]` (`TauCeti.apply_mk_eq_smul`). -/
theorem range_eq_orbit (hsmul : ∀ (g : G) (q : G ⧸ H), f (g • q) = g • f q) :
    range f = orbit G (f (1 : G)) := by
  ext y
  refine ⟨?_, fun ⟨g, hg⟩ ↦ ⟨g, (apply_mk_eq_smul hsmul g).trans hg⟩⟩
  rintro ⟨q, rfl⟩
  induction q using QuotientGroup.induction_on with
  | H g => exact ⟨g, (apply_mk_eq_smul hsmul g).symm⟩

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [ContinuousSMul G X]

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
  have : LocallyCompactSpace (orbit G x) := h.locallyCompactSpace
  have : ContinuousSMul G (orbit G x) :=
    ⟨(continuous_fst.smul (continuous_subtypeVal.comp continuous_snd)).subtype_mk _⟩
  -- The corestriction `φ` of `f` to the orbit: its composite with `G → G ⧸ H` is the orbit map of
  -- the transitive action on the orbit, which is open.
  have hmem (q : G ⧸ H) : f q ∈ orbit G x := hrange ▸ mem_range_self q
  let φ : G ⧸ H → orbit G x := fun q ↦ ⟨f q, hmem q⟩
  have hφ (g : G) : φ g = g • (⟨x, mem_orbit_self x⟩ : orbit G x) :=
    Subtype.ext (apply_mk_eq_smul hsmul g)
  have hopen : IsOpenMap φ := QuotientGroup.isOpenQuotientMap_mk.isOpenMap_iff.2 <| by
    simpa only [comp_def, hφ] using
      isOpenMap_smul_of_sigmaCompact (G := G) (⟨x, mem_orbit_self x⟩ : orbit G x)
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
    (ofQuotientStabilizer_smul G x), range_eq_orbit (ofQuotientStabilizer_smul G x),
    ofQuotientStabilizer_mk, one_smul]

end TauCeti
