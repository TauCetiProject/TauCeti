/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import TauCeti.RepresentationTheory.Continuous.Invariants
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
public import TauCeti.RepresentationTheory.RelativeNorm
public import TauCeti.RepresentationTheory.Smooth.Averaging
public import TauCeti.RepresentationTheory.Smooth.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.RepresentationTheory.Continuous.Average
import TauCeti.RepresentationTheory.Continuous.Unitary.OrbitConvexHull

/-!
# Smooth vectors and invariant projectors of unitary representations

Let `π` be a unitary continuous representation of a topological group `G` on a Hilbert space `H`
over `𝕜` (`ℝ` or `ℂ`). For any subgroup `K ≤ G`, the fixed-vector subspace
`(π.restrict K.subtype).invariants` is closed (`ContRepresentation.isClosed_invariants`), hence
admits an orthogonal projection `e_K := (π.restrict K.subtype).invariants.starProjection`.

For any unitary representation of a monoid `G` on a Hilbert space, the orthogonal projection
`ρ.invariants.starProjection v` is the unique invariant vector lying in the closed convex hull of
the orbit `{ρ g v}`
(`ContRepresentation.IsUnitary.starProjection_invariants_mem_closedConvexHull`).
Consequently, if every `ρ g` moves `v` by at most `ε`, then `e_G v` lies within `ε` of `v`
(`ContRepresentation.IsUnitary.norm_starProjection_invariants_sub_le`).

When `G` is a nonarchimedean group (in particular, any locally profinite group via van Dantzig's
theorem `TauCeti.IsTopologicalGroup.nonarchimedeanGroup_of_weaklyLocallyCompactSpace`) and `π` is
strongly continuous, the projections `e_U v` converge to `v` along `Filter.atBot` on
`OpenSubgroup G` (`ContRepresentation.IsUnitary.tendsto_starProjection_invariants`), and the
subspace `π.toRepresentation.smoothVectors` of smooth vectors is dense in `H`
(`ContRepresentation.IsUnitary.dense_smoothVectors`).

We also identify the invariant projector `e_G` with three averaging formulas:
* over cosets of any finite-index subgroup `H ≤ G`,
  `e_G v = [G : H]⁻¹ • relNorm π H (e_H v)`
  (`ContRepresentation.IsUnitary.starProjection_invariants_eq_relNorm_starProjection`), which
  applied to an open subgroup `K' ≤ K` of a compact open subgroup `K` gives
  `e_K = [K : K']⁻¹ ∑_{k ∈ K/K'} π(k) e_{K'}`;
* on the smooth vectors of a compact group `K`, `e_K` agrees with the algebraic averaging
  projector `Representation.smoothAverage`
  (`ContRepresentation.IsUnitary.starProjection_invariants_apply_coe_smoothVectors`);
* for a left-invariant probability measure `μ` on a measurable group `K`,
  `e_K v = ∫ k, π k v ∂μ` for every vector with `AEStronglyMeasurable` orbit
  (`ContRepresentation.IsUnitary.starProjection_invariants_eq_integral`).

## Main results

* `ContRepresentation.IsUnitary.starProjection_invariants_mem_closedConvexHull`: the orthogonal
  projection onto `ρ.invariants` lies in the closed convex hull of the orbit.
* `ContRepresentation.IsUnitary.norm_starProjection_invariants_sub_le`: if every `ρ g` moves `v`
  by at most `ε`, then `‖ρ.invariants.starProjection v - v‖ ≤ ε`.
* `ContRepresentation.IsUnitary.tendsto_starProjection_invariants`: for a nonarchimedean group,
  `e_U v → v` as the open subgroup `U` shrinks.
* `ContRepresentation.IsUnitary.dense_smoothVectors`: for a strongly continuous unitary
  representation of a nonarchimedean group on a Hilbert space, the smooth vectors are dense.
* `ContRepresentation.IsUnitary.starProjection_invariants_eq_relNorm_starProjection`: the
  invariant projector factors through any finite-index subgroup via the normalized relative norm.
* `ContRepresentation.IsUnitary.starProjection_invariants_apply_coe_smoothVectors`: on the smooth
  vectors of a compact group, the invariant orthogonal projection agrees with
  `Representation.smoothAverage`.
* `ContRepresentation.IsUnitary.starProjection_invariants_eq_integral`: for a left-invariant
  probability measure, the invariant orthogonal projection equals the Bochner orbit average.

## References

* W. T. Gan and G. Savin, *The local Langlands conjecture for G_2*, Forum of Mathematics, Pi 11
  (2023), e28, §11.1, Lemma 11.4 and the projector preceding it.
* W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
  groups*, draft of 1 May 1995, §2.1, the definition of `P_K`, p. 20.
-/

public section

open Filter MeasureTheory Topology
open scoped InnerProductSpace

namespace ContRepresentation.IsUnitary

private theorem inner_apply_of_mem_invariants {𝕜 G V : Type*} [RCLike 𝕜] [Monoid G]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] {ρ : ContRepresentation 𝕜 G V}
    (hρ : ρ.IsUnitary) {w : V} (hw : w ∈ ρ.invariants) (g : G) (v : V) :
    ⟪w, ρ g v⟫_𝕜 = ⟪w, v⟫_𝕜 := by
  conv_lhs => rw [← hw g]
  exact hρ.inner_map_map g w v

section ConvexHull

variable {𝕜 G H : Type*} [RCLike 𝕜] [Monoid G] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H] {ρ : ContRepresentation 𝕜 G H}

/-- **Mean ergodic characterization of the invariant projector.** For a unitary representation `ρ`
of a monoid on a Hilbert space, the orthogonal projection of `v` onto `ρ.invariants` lies in the
closed convex hull of the orbit `{ρ g v}`. -/
theorem starProjection_invariants_mem_closedConvexHull [Module ℝ H] [IsScalarTower ℝ 𝕜 H]
    (hρ : ρ.IsUnitary) (v : H) :
    ρ.invariants.starProjection v ∈ closedConvexHull ℝ (Set.range fun g ↦ ρ g v) := by
  let : NormedSpace ℝ H :=
    { norm_smul_le r x := by
        rw [← algebraMap_smul 𝕜 r x, norm_smul, RCLike.algebraMap_eq_ofReal,
          RCLike.norm_ofReal, Real.norm_eq_abs] }
  obtain ⟨η, hηC, hη⟩ := hρ.exists_mem_closedConvexHull_mem_invariants v
  have horth : v - η ∈ ρ.invariantsᗮ := by
    refine (Submodule.mem_orthogonal _ _).2 fun w hw ↦ ?_
    let f : H →L[𝕜] 𝕜 := innerSL 𝕜 w
    have hsub : closedConvexHull ℝ (Set.range fun g ↦ ρ g v) ⊆ f ⁻¹' {f v} := by
      refine closedConvexHull_min ?_
        ((convex_singleton _).linear_preimage (f.toLinearMap.restrictScalars ℝ))
        (isClosed_singleton.preimage f.continuous)
      rintro _ ⟨g, rfl⟩
      exact hρ.inner_apply_of_mem_invariants hw g v
    have hηf : ⟪w, η⟫_𝕜 = ⟪w, v⟫_𝕜 := hsub hηC
    rw [inner_sub_right, hηf, sub_self]
  rwa [Submodule.eq_starProjection_of_mem_orthogonal hη horth]

/-- If every operator `ρ g` of a unitary monoid representation moves `v` by at most `ε`, then the
orthogonal projection of `v` onto `ρ.invariants` lies within `ε` of `v`. -/
theorem norm_starProjection_invariants_sub_le (hρ : ρ.IsUnitary) (v : H) {ε : ℝ}
    (hε : ∀ g, ‖ρ g v - v‖ ≤ ε) :
    ‖ρ.invariants.starProjection v - v‖ ≤ ε := by
  let : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ 𝕜 H
  have : IsScalarTower ℝ 𝕜 H := IsScalarTower.restrictScalars ℝ 𝕜 H
  have hball : closedConvexHull ℝ (Set.range fun g ↦ ρ g v) ⊆ Metric.closedBall v ε := by
    refine closedConvexHull_min ?_ (convex_closedBall v ε) Metric.isClosed_closedBall
    rintro _ ⟨g, rfl⟩
    simpa [Metric.mem_closedBall, dist_eq_norm] using hε g
  simpa [Metric.mem_closedBall, dist_eq_norm] using
    hball (hρ.starProjection_invariants_mem_closedConvexHull v)

end ConvexHull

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

section RelativeNorm

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup V]
  [InnerProductSpace 𝕜 V] {π : ContRepresentation 𝕜 G V}

/-- For a unitary group representation and a finite-index subgroup `H ≤ G`, the orthogonal
projection onto `G`-invariants factors through the orthogonal projection onto `H`-invariants via
the normalized relative norm: `e_G v = [G : H]⁻¹ • ∑_{q ∈ G ⧸ H} π q.out (e_H v)`. -/
theorem starProjection_invariants_eq_relNorm_starProjection (hπ : π.IsUnitary)
    (H : Subgroup G) [Fintype (G ⧸ H)]
    [π.invariants.HasOrthogonalProjection]
    [(π.restrict H.subtype).invariants.HasOrthogonalProjection] (v : V) :
    π.invariants.starProjection v =
      (H.index : 𝕜)⁻¹ •
        Representation.relNorm π.toRepresentation H
          ((π.restrict H.subtype).invariants.starProjection v) := by
  set eH := (π.restrict H.subtype).invariants.starProjection v
  have heH : eH ∈ (π.restrict H.subtype).invariants := Submodule.starProjection_apply_mem _ v
  have hcard : (H.index : 𝕜) ≠ 0 := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
    exact Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hinv : (H.index : 𝕜)⁻¹ • Representation.relNorm π.toRepresentation H eH ∈
      π.invariants := by
    intro g
    rw [map_smul]
    congr 1
    exact Representation.relNorm_apply_eq_self π.toRepresentation (fun h ↦ heH h) g
  refine Submodule.eq_starProjection_of_mem_orthogonal hinv ?_
  refine (Submodule.mem_orthogonal _ _).2 fun w hw ↦ ?_
  rw [inner_sub_right, inner_smul_right, Representation.relNorm_apply, inner_sum]
  have hterm (q : G ⧸ H) : ⟪w, π q.out eH⟫_𝕜 = ⟪w, v⟫_𝕜 := by
    have hwH : w ∈ (π.restrict H.subtype).invariants := fun h ↦ hw h.val
    have h2 : ⟪w, v - eH⟫_𝕜 = 0 :=
      (Submodule.mem_orthogonal _ _).1 (Submodule.sub_starProjection_mem_orthogonal v) w hwH
    rw [inner_sub_right, sub_eq_zero] at h2
    exact (hπ.inner_apply_of_mem_invariants hw q.out eH).trans h2.symm
  simp only [ContRepresentation.toRepresentation_apply, hterm, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]
  rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul, sub_self]

end RelativeNorm

section SmoothAverage

variable {𝕜 K V : Type*} [RCLike 𝕜] [Group K] [TopologicalSpace K] [SeparatelyContinuousMul K]
  [CompactSpace K] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  {π : ContRepresentation 𝕜 K V}

/-- On the smooth vectors of a unitary representation of a compact group `K`, the orthogonal
projection onto the `K`-invariants agrees with the algebraic averaging projector
`Representation.smoothAverage`. -/
theorem starProjection_invariants_apply_coe_smoothVectors (hπ : π.IsUnitary)
    [π.invariants.HasOrthogonalProjection] (hK : TauCeti.HasUnitProOrder 𝕜 K)
    (v : π.toRepresentation.smoothVectors) :
    π.invariants.starProjection (v : V) =
      (π.toRepresentation.smoothVectors.toRepresentation.smoothAverage hK v : V) := by
  set u : V := (π.toRepresentation.smoothVectors.toRepresentation.smoothAverage hK v : V)
  have hu : u ∈ π.invariants := fun k ↦
    congrArg Subtype.val
      (π.toRepresentation.smoothVectors.toRepresentation.smoothAverage_apply_mem_invariants hK v k)
  refine Submodule.eq_starProjection_of_mem_orthogonal hu ?_
  refine (Submodule.mem_orthogonal _ _).2 fun w hw ↦ ?_
  let H : Subgroup K := π.toRepresentation.smoothVectors.toRepresentation.stabilizer v
  have hHo : IsOpen (H : Set K) :=
    Representation.IsSmooth.isOpen_stabilizer
      (ρ := π.toRepresentation.smoothVectors.toRepresentation) v
  have : Finite (K ⧸ H) := H.quotient_finite_of_isOpen hHo
  let : Fintype (K ⧸ H) := Fintype.ofFinite (K ⧸ H)
  have hcard : (H.index : 𝕜) ≠ 0 := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
    exact Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hu_eq : u = (H.index : 𝕜)⁻¹ • ∑ q : K ⧸ H, π q.out (v : V) := by
    have havg := congrArg Subtype.val
      (π.toRepresentation.smoothVectors.toRepresentation.smoothAverage_apply_eq_relNorm
        hK hHo le_rfl)
    simpa [u, Representation.relNorm_apply, Ring.inverse_eq_inv'] using havg
  rw [inner_sub_right, hu_eq, inner_smul_right, inner_sum]
  simp only [hπ.inner_apply_of_mem_invariants hw, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]
  rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul, sub_self]

end SmoothAverage

section Integral

variable {𝕜 K V : Type*} [RCLike 𝕜] [Group K] [MeasurableSpace K] [MeasurableMul K]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
  [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V]
  {π : ContRepresentation 𝕜 K V}

/-- For a unitary representation of a group `K` with a left-invariant probability measure `μ`,
the orthogonal projection of a vector `v` with `AEStronglyMeasurable` orbit onto `π.invariants`
is the Bochner orbit average `∫ k, π k v ∂μ`. -/
theorem starProjection_invariants_eq_integral (hπ : π.IsUnitary) (μ : Measure K)
    [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
    {v : V} (hmeas : AEStronglyMeasurable (fun k ↦ π k v) μ) :
    π.invariants.starProjection v = ∫ k, π k v ∂μ := by
  have hint : Integrable (fun k ↦ π k v) μ :=
    Integrable.of_bound hmeas ‖v‖ (Filter.Eventually.of_forall fun k ↦ by simp [hπ.norm_map])
  refine Submodule.eq_starProjection_of_mem_orthogonal
    (ContRepresentation.integral_apply_mem_invariants μ π v) ?_
  refine (Submodule.mem_orthogonal _ _).2 fun w hw ↦ ?_
  rw [inner_sub_right]
  have hcomm : ⟪w, ∫ k, π k v ∂μ⟫_𝕜 = ∫ k, ⟪w, π k v⟫_𝕜 ∂μ :=
    (((innerSL 𝕜 w).restrictScalars ℝ).integral_comp_comm hint).symm
  have hconst : (fun k ↦ ⟪w, π k v⟫_𝕜) = fun _ ↦ ⟪w, v⟫_𝕜 :=
    funext fun k ↦ hπ.inner_apply_of_mem_invariants hw k v
  rw [hcomm, hconst, integral_const, probReal_univ, one_smul, sub_self]

end Integral

end ContRepresentation.IsUnitary
