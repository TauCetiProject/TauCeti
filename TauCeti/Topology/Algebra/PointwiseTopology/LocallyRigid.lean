/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Baire.LocallyCompactRegular
public import TauCeti.Topology.Algebra.PointwiseTopology.Basic
import TauCeti.Topology.Algebra.GroupAction.LocallyClosedOrbit

/-!
# Locally rigid homomorphisms

Let `G` be a topological group and `Γ` a monoid. The topological group `G` acts on the space
`Γ →* G` of homomorphisms, with the topology of pointwise convergence, by conjugation:
`(g • ρ)(γ) = g ρ(γ) g⁻¹`. A homomorphism `ρ` is **locally rigid** if every homomorphism close to
`ρ` is conjugate to `ρ` by an element close to `1`: for every neighbourhood `U` of `1` in `G`, the
conjugates `g • ρ` with `g ∈ U` form a neighbourhood of `ρ`. This is the conclusion of Weil's
local rigidity theorem, which deduces it, for a finitely generated group `Γ` and a Lie group `G`,
from the vanishing of the first cohomology of `Γ` with coefficients in the Lie algebra of `G`
twisted by `Ad ∘ ρ`.

A locally rigid homomorphism has an open conjugation orbit, and its conjugates are locally rigid.
Raghunathan takes the openness of the orbit as the definition of rigidity, and Lubotzky and Magid
call such a homomorphism rigid. The two notions agree when `G` is σ-compact and `Γ →* G` is a
Hausdorff Baire space, for instance when `Γ` is finitely generated and `G` is a Lie group with
countably many connected components, since `Γ →* G` is then locally compact
(`TauCeti.PointwiseTopology.instLocallyCompactSpace`). Then an open orbit is a Baire space, and the
open mapping theorem for σ-compact groups
(`TauCeti.smul_singleton_mem_nhds_of_isOpen_orbit`) makes the conjugates by a neighbourhood of `1`
a neighbourhood of `ρ`. The σ-compactness cannot be dropped: in the group `ℝ ⋊ ℝ_δ`, with `ℝ_δ`
the real line with the discrete topology acting on `ℝ` by `s ↦ eᵗ s`, the homomorphism
`ρ : ℤ → ℝ ⋊ ℝ_δ` with `ρ(1) = (1, 0)` has open orbit `{(x, 0) : x > 0}` but its conjugates by
the neighbourhood `(-1, 1) × {0}` of `1` are `ρ` alone.

An isolated homomorphism is locally rigid, so for a finitely generated monoid `Γ` and a discrete
group every homomorphism is locally rigid. Into a commutative group conjugation is trivial, and a
homomorphism is locally rigid exactly when it is isolated.

## Main definitions

* `MonoidHom.IsLocallyRigid`: a homomorphism is locally rigid.

## Main results

* `MonoidHom.IsLocallyRigid.isOpen_orbit`: a locally rigid homomorphism has an open conjugation
  orbit.
* `MonoidHom.isLocallyRigid_smul_iff`: local rigidity is invariant under conjugation.
* `MonoidHom.isLocallyRigid_iff_isOpen_orbit`: for a σ-compact topological group `G` such that
  `Γ →* G` is a Hausdorff Baire space, a homomorphism is locally rigid exactly when its
  conjugation orbit is open.
* `MonoidHom.isLocallyRigid_of_isOpen_singleton` and `MonoidHom.isLocallyRigid_of_discreteTopology`:
  isolated homomorphisms, in particular all homomorphisms of a finitely generated monoid into a
  discrete group, are locally rigid.
* `MonoidHom.isLocallyRigid_iff_isOpen_singleton`: into a commutative group, a homomorphism is
  locally rigid exactly when it is isolated.

## References

* A. Weil, *Remarks on the cohomology of groups*, Ann. of Math. 80 (1964), 149–157, §3.
* M. S. Raghunathan, *Discrete subgroups of Lie groups*, Springer, 1972, Chapter VI, 6.1–6.5.
* A. Lubotzky, A. R. Magid, *Varieties of representations of finitely generated groups*,
  Mem. Amer. Math. Soc. 58 (1985), no. 336, Definition 2.8.
-/

public section

open Set Topology MulAction
open scoped Pointwise TauCeti.PointwiseTopology

namespace MonoidHom

variable {Γ G : Type*} [Monoid Γ]

section Group

variable [Group G] [TopologicalSpace G]

/-- A homomorphism `ρ : Γ →* G` into a topological group is **locally rigid** if, for every
neighbourhood `U` of `1` in `G`, the conjugates `g • ρ = g ρ g⁻¹` with `g ∈ U` form a neighbourhood
of `ρ` in `Γ →* G`, for the topology of pointwise convergence. -/
def IsLocallyRigid (ρ : Γ →* G) : Prop :=
  ∀ U ∈ 𝓝 (1 : G), (fun g : G ↦ ConjAct.toConjAct g • ρ) '' U ∈ 𝓝 ρ

/-- A homomorphism is locally rigid exactly when, for every neighbourhood `U` of `1`, every
homomorphism close enough to `ρ` is the conjugate of `ρ` by an element of `U`. -/
theorem isLocallyRigid_iff {ρ : Γ →* G} :
    IsLocallyRigid ρ ↔ ∀ U ∈ 𝓝 (1 : G), ∀ᶠ σ in 𝓝 ρ, ∃ g ∈ U, ConjAct.toConjAct g • ρ = σ :=
  -- `∀ᶠ σ in 𝓝 ρ, p σ` is by definition `{σ | p σ} ∈ 𝓝 ρ`, and `{σ | ∃ g ∈ U, f g = σ}` is by
  -- definition the image `f '' U`.
  forall₂_congr fun _ _ ↦ Iff.rfl

/-- An isolated homomorphism is locally rigid. -/
theorem isLocallyRigid_of_isOpen_singleton {ρ : Γ →* G} (h : IsOpen {ρ}) : IsLocallyRigid ρ :=
  fun U hU ↦ Filter.mem_of_superset (h.mem_nhds rfl) <| singleton_subset_iff.2
    ⟨1, mem_of_mem_nhds hU, by simp⟩

/-- The conjugation orbit of a locally rigid homomorphism is a neighbourhood of it. -/
theorem IsLocallyRigid.orbit_mem_nhds {ρ : Γ →* G} (h : IsLocallyRigid ρ) :
    orbit (ConjAct G) ρ ∈ 𝓝 ρ :=
  Filter.mem_of_superset (h univ Filter.univ_mem) <| by
    rintro _ ⟨g, -, rfl⟩
    exact mem_orbit ρ _

/-- **A locally rigid homomorphism has an open conjugation orbit.** -/
theorem IsLocallyRigid.isOpen_orbit [ContinuousMul G] {ρ : Γ →* G} (h : IsLocallyRigid ρ) :
    IsOpen (orbit (ConjAct G) ρ) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨c, rfl⟩
  have := (smul_mem_nhds_smul_iff c).2 h.orbit_mem_nhds
  rwa [smul_orbit] at this

/-- The conjugates of a locally rigid homomorphism are locally rigid. -/
theorem IsLocallyRigid.smul [ContinuousMul G] {ρ : Γ →* G} (h : IsLocallyRigid ρ)
    (c : ConjAct G) : IsLocallyRigid (c • ρ) := by
  intro U hU
  obtain ⟨g, rfl⟩ := ConjAct.toConjAct.surjective c
  -- Conjugating `ρ` by `v` and then by `g` is conjugating `g • ρ` by `g v g⁻¹`.
  have hV : (fun v : G ↦ g * v * g⁻¹) ⁻¹' U ∈ 𝓝 (1 : G) :=
    (by fun_prop : Continuous fun v : G ↦ g * v * g⁻¹).continuousAt.preimage_mem_nhds
      (by simpa using hU)
  refine Filter.mem_of_superset ((smul_mem_nhds_smul_iff (ConjAct.toConjAct g)).2 (h _ hV)) ?_
  intro σ hσ
  obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := mem_smul_set.1 hσ
  refine ⟨g * v * g⁻¹, hv, ?_⟩
  simp only [smul_smul, ← ConjAct.toConjAct_mul, inv_mul_cancel_right]

/-- Local rigidity is invariant under conjugation. -/
@[simp]
theorem isLocallyRigid_smul_iff [ContinuousMul G] {ρ : Γ →* G} (c : ConjAct G) :
    IsLocallyRigid (c • ρ) ↔ IsLocallyRigid ρ :=
  ⟨fun h ↦ by simpa using h.smul c⁻¹, fun h ↦ h.smul c⟩

/-- **An open conjugation orbit makes a homomorphism locally rigid**, for a σ-compact topological
group `G` such that `Γ →* G` is a Hausdorff Baire space: for instance for a finitely generated `Γ`
and a locally compact Hausdorff group `G`, or for any `Γ` and a compact Hausdorff group `G`. The
open orbit is then a Baire space on which `G` acts transitively, so the open mapping theorem for
σ-compact groups applies. -/
theorem isLocallyRigid_of_isOpen_orbit [IsTopologicalGroup G] [SigmaCompactSpace G]
    [BaireSpace (Γ →* G)] [T2Space (Γ →* G)] {ρ : Γ →* G}
    (h : IsOpen (orbit (ConjAct G) ρ)) : IsLocallyRigid ρ := by
  intro U hU
  have hU' : ConjAct.ofConjAct ⁻¹' U ∈ 𝓝 (1 : ConjAct G) :=
    TauCeti.continuous_ofConjAct.continuousAt.preimage_mem_nhds (by rwa [ConjAct.ofConjAct_one])
  have := TauCeti.smul_singleton_mem_nhds_of_isOpen_orbit h hU'
  rw [smul_singleton] at this
  convert this using 1
  ext σ
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨ConjAct.toConjAct g, by simpa using hg, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨ConjAct.ofConjAct c, hc, by simp⟩

/-- **Local rigidity is the openness of the conjugation orbit**, for a σ-compact topological group
`G` such that `Γ →* G` is a Hausdorff Baire space. This applies to a finitely generated `Γ` and a
Lie group `G` with countably many connected components. -/
theorem isLocallyRigid_iff_isOpen_orbit [IsTopologicalGroup G] [SigmaCompactSpace G]
    [BaireSpace (Γ →* G)] [T2Space (Γ →* G)] {ρ : Γ →* G} :
    IsLocallyRigid ρ ↔ IsOpen (orbit (ConjAct G) ρ) :=
  ⟨IsLocallyRigid.isOpen_orbit, isLocallyRigid_of_isOpen_orbit⟩

/-- **Every homomorphism of a finitely generated monoid into a discrete group is locally rigid**,
since the space `Γ →* G` is then discrete. -/
theorem isLocallyRigid_of_discreteTopology [Monoid.FG Γ] [DiscreteTopology G] (ρ : Γ →* G) :
    IsLocallyRigid ρ :=
  isLocallyRigid_of_isOpen_singleton (isOpen_discrete _)

end Group

/-- **Into a commutative group, a homomorphism is locally rigid exactly when it is isolated.**
Conjugation is then trivial, so the conjugates of `ρ` by a neighbourhood of `1` are `ρ` alone. -/
theorem isLocallyRigid_iff_isOpen_singleton [CommGroup G] [TopologicalSpace G] {ρ : Γ →* G} :
    IsLocallyRigid ρ ↔ IsOpen {ρ} := by
  refine ⟨fun h ↦ ?_, isLocallyRigid_of_isOpen_singleton⟩
  have hconj (g : G) : ConjAct.toConjAct g • ρ = ρ := by
    ext γ
    simp [conjAct_smul_def]
  have := h univ Filter.univ_mem
  rw [show (fun g : G ↦ ConjAct.toConjAct g • ρ) = fun _ ↦ ρ from funext hconj,
    univ_nonempty.image_const] at this
  simpa only [isOpen_iff_mem_nhds, mem_singleton_iff, forall_eq] using this

end MonoidHom
