/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.Invariants
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
public import TauCeti.RepresentationTheory.Smooth.Averaging
import TauCeti.RepresentationTheory.Continuous.Unitary.OrbitConvexHull

/-!
# Smooth vectors of unitary representations

Let `π` be a unitary continuous representation of a topological group `G` on a Hilbert space `H`
over `𝕜` (`ℝ` or `ℂ`). For any subgroup `K ≤ G`, the fixed-vector subspace
`(π.restrict K.subtype).invariants` is closed (`ContRepresentation.isClosed_invariants`), hence
admits an orthogonal projection `e_K := (π.restrict K.subtype).invariants.starProjection`.

Suppose that `G` is nonarchimedean (in particular, any locally profinite group is, by van Dantzig's
theorem `TauCeti.IsTopologicalGroup.nonarchimedeanGroup_of_weaklyLocallyCompactSpace`). If the orbit
map `g ↦ π g v` is continuous at `1`, then the projections `e_U v` converge to `v` as the open
subgroup `U` shrinks: `e_U v` lies in the closed convex hull of the `U`-orbit of `v`, which is close
to `v` for small `U`. Since `e_U v` is a smooth vector, the subspace
`π.toRepresentation.smoothVectors` is dense in `H` when `π` is strongly continuous.

For a compact group `K`, the projection `e_K` is defined on all of `H`, while the averaging
projector `Representation.smoothAverage` is defined algebraically on smooth representations; the two
agree on the smooth vectors of `H`.

## Main results

* `ContRepresentation.IsUnitary.tendsto_starProjection_invariants`: for a nonarchimedean group and
  a vector `v` whose orbit map is continuous at `1`, `e_U v → v` as the open subgroup `U` shrinks.
* `ContRepresentation.IsUnitary.dense_smoothVectors`: for a strongly continuous unitary
  representation of a nonarchimedean group on a Hilbert space, the smooth vectors are dense.
* `ContRepresentation.IsUnitary.starProjection_invariants_apply_coe_smoothVectors`: on the smooth
  vectors of a compact group, the invariant orthogonal projection agrees with
  `Representation.smoothAverage`.

## References

* W. T. Gan and G. Savin, *The local Langlands conjecture for G_2*, Forum of Mathematics, Pi 11
  (2023), e28, §11.1, Lemma 11.4 and the projector preceding it.
* W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
  groups*, draft of 1 May 1995, §2.1, the definition of `P_K`, p. 20.
* The density argument through closed convex hulls of orbits is adapted from S. Pease, `GSpinGGP`
  (<https://github.com/SamPease/GSpinGGP>), `GSpinGGP/Foundations/DenseSmoothVectors.lean`.
-/

public section

open Filter Topology
open scoped InnerProductSpace

namespace ContRepresentation.IsUnitary

section Nonarchimedean

variable {𝕜 G H : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  {π : ContRepresentation 𝕜 G H}

/-- For a unitary representation `π` of a nonarchimedean group (in particular, any locally
profinite group) on a Hilbert space, if the orbit of `v` is continuous at `1`, then the orthogonal
projections `e_U v` onto the `U`-invariants converge to `v` as the open subgroup `U` shrinks. -/
theorem tendsto_starProjection_invariants (hπ : π.IsUnitary) {v : H}
    (hcont : ContinuousAt (fun g ↦ π g v) 1) :
    Tendsto
      (fun U : OpenSubgroup G ↦ (π.restrict U.toSubgroup.subtype).invariants.starProjection v)
      atBot (𝓝 v) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hmem : (fun g ↦ π g v) ⁻¹' Metric.ball v (ε / 2) ∈ 𝓝 (1 : G) := by
    refine hcont.preimage_mem_nhds ?_
    simpa using Metric.ball_mem_nhds v (half_pos hε)
  obtain ⟨U₀, hU₀⟩ := NonarchimedeanGroup.is_nonarchimedean _ hmem
  refine Filter.eventually_atBot.2 ⟨U₀, fun U hU ↦ ?_⟩
  have hbound :
      ‖(π.restrict U.toSubgroup.subtype).invariants.starProjection v - v‖ ≤ ε / 2 := by
    refine (hπ.restrict U.toSubgroup.subtype).norm_starProjection_invariants_sub_le v fun u ↦ ?_
    have hu : π u.val v ∈ Metric.ball v (ε / 2) := hU₀ (hU u.property)
    rw [Metric.mem_ball, dist_eq_norm] at hu
    exact hu.le
  rw [dist_eq_norm]
  linarith

/-- **Smooth vectors are dense.** For a strongly continuous unitary representation of a
nonarchimedean group (in particular, any locally profinite group) on a Hilbert space, the subspace
`π.toRepresentation.smoothVectors` of smooth vectors is dense. -/
theorem dense_smoothVectors (hπ : π.IsUnitary) (hcont : ∀ v, Continuous fun g ↦ π g v) :
    Dense (π.toRepresentation.smoothVectors : Set H) := by
  intro v
  refine mem_closure_of_tendsto (hπ.tendsto_starProjection_invariants (hcont v).continuousAt) ?_
  refine Filter.Eventually.of_forall fun U ↦ ?_
  have hmem : (π.restrict U.toSubgroup.subtype).invariants.starProjection v ∈
      Representation.invariants (π.toRepresentation.comp U.toSubgroup.subtype) :=
    (Representation.mem_invariants _ _).2 fun u ↦
      Submodule.starProjection_apply_mem (π.restrict U.toSubgroup.subtype).invariants v u
  exact Representation.invariants_le_toSubmodule_smoothVectors U.isOpen hmem

end Nonarchimedean

section SmoothAverage

variable {𝕜 K V : Type*} [RCLike 𝕜] [Group K] [TopologicalSpace K] [SeparatelyContinuousMul K]
  [CompactSpace K] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  {π : ContRepresentation 𝕜 K V}

/-- On the smooth vectors of a unitary representation of a compact group `K`, the orthogonal
projection onto the `K`-invariants agrees with the algebraic averaging projector
`Representation.smoothAverage`. -/
theorem starProjection_invariants_apply_coe_smoothVectors (hπ : π.IsUnitary)
    [π.invariants.HasOrthogonalProjection] (v : π.toRepresentation.smoothVectors) :
    π.invariants.starProjection (v : V) =
      (π.toRepresentation.smoothVectors.toRepresentation.smoothAverage
        (TauCeti.hasUnitProOrder_of_algebra 𝕜) v : V) := by
  set σ := π.toRepresentation.smoothVectors.toRepresentation
  have hK : TauCeti.HasUnitProOrder 𝕜 K := TauCeti.hasUnitProOrder_of_algebra 𝕜
  refine Submodule.eq_starProjection_of_mem_orthogonal
    (fun k ↦ congrArg Subtype.val (σ.smoothAverage_apply_mem_invariants hK v k)) ?_
  refine (Submodule.mem_orthogonal _ _).2 fun w hw ↦ ?_
  have havg : ⟪w, (σ.smoothAverage hK v : V)⟫_𝕜 = ⟪w, (v : V)⟫_𝕜 :=
    σ.map_smoothAverage_of_forall_apply_eq hK
      ((innerSL 𝕜 w).toLinearMap ∘ₗ π.toRepresentation.smoothVectors.toSubmodule.subtype)
      fun k ↦ hπ.inner_apply_of_mem_invariants hw k v
  rw [inner_sub_right, havg, sub_self]

end SmoothAverage

end ContRepresentation.IsUnitary
