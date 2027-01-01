/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.Hyperbolic.Boundary.Isometry
public import TauCeti.Topology.MetricSpace.Hyperbolic.Boundary.Real

/-!
# Limit sets of isometric actions on hyperbolic spaces

Let `X` be a Gromov hyperbolic space with Gromov bordification `X ⊔ ∂X` and let a group `G`
act on `X` by isometries. The *limit set* `Λ(G)` of the action is the intersection with `∂X` of
the closure in `X ⊔ ∂X` of an orbit `G · x`. It does not depend on the base point `x`
(`limitSetAt_eq`), and is a closed, `G`-invariant subset of `∂X` (`isClosed_limitSetAt`,
`smul_mem_limitSet_iff`). A boundary point lies in `Λ(G)` exactly when it is the limit of a
sequence `γₙ · x` (`mem_limitSetAt_iff`), it grows with the acting group
(`limitSetAt_subgroup_subset`), it conjugates with the action (`limitSet_conj`), it is empty when
an orbit is bounded (`limitSet_eq_empty_of_bounded_orbit`), and it is all of `∂X` when the action
is cobounded (`limitSet_eq_univ_of_isCoboundedAction`).

The key input is bounded perturbation: if `xₙ → ξ ∈ ∂X` in `X ⊔ ∂X` and `d(xₙ, yₙ)` is bounded, then
`yₙ → ξ` (`tendsto_ofSpace_of_bounded_dist`). It follows from the extended Gromov product
inequality `min ((ξ | xₙ), (xₙ | yₙ)) ≤ (ξ | yₙ) + δ` and `(ξ | xₙ) ≤ (ξ | yₙ) + d(xₙ, yₙ)`.

The results are stated for isometric actions on any Gromov hyperbolic pseudometric space; a proper
geodesic space is the case of the roadmap. The definition of `GromovBordification` and its
topology are in `TauCeti.Topology.MetricSpace.Hyperbolic.Boundary.{Basic,Bordification,Topology,
Isometry}`. The convergence-group limit set `TauCeti.limitSet` is a different notion and is not
used here.

## Main definitions

* `Metric.limitSetAt`: the limit set of the orbit of a base point `x`.
* `Metric.limitSet`: the limit set of the action, base-point independent.
* `Metric.IsBoundedOrbit`: an orbit of the action is bounded.
* `Metric.IsCoboundedAction`: some orbit is coarsely dense in `X`.

## Main results

* `Metric.tendsto_ofSpace_of_bounded_dist`: bounded perturbation of convergence to `∂X`.
* `Metric.mem_limitSetAt_iff`: membership via sequences `γₙ · x → ξ`.
* `Metric.limitSetAt_eq`: independence of the base point.
* `Metric.isClosed_limitSetAt`, `Metric.isClosed_limitSet`: closedness.
* `Metric.smul_mem_limitSetAt_iff`, `Metric.smul_mem_limitSet_iff`: invariance under the action.
* `Metric.limitSetAt_subgroup_subset`, `Metric.limitSet_subgroup_subset`: monotonicity.
* `Metric.limitSetAt_conj`, `Metric.limitSet_conj`: conjugation by an isometry.
* `Metric.limitSetAt_eq_empty_of_isBoundedOrbit`,
  `Metric.limitSet_eq_empty_of_exists_bounded_orbit`: bounded orbits give empty limit sets.
* `Metric.limitSetAt_eq_univ_of_isCoboundedAction`,
  `Metric.limitSet_eq_univ_of_isCoboundedAction`: cobounded actions have full boundary as limit
  set.

## References

* T. Kha, *Convex cocompact actions on hyperbolic spaces*, preprint (Kha26), §2.1, p. 7.
* C. Drutu and M. Kapovich, *Geometric Group Theory*, §11.12 and Definition 11.97.
-/

public section

open Filter Set Topology
open scoped ENNReal Pointwise
open Metric.GromovBordification

namespace Metric

variable {X G : Type*} [PseudoMetricSpace X]

/-! ### Bounded perturbation -/

/-- Elementary lower bound for a Gromov product: `d(p, x) - d(x, y) ≤ (x | y)_p`. -/
private theorem gromovProduct_ge_dist_sub_dist (p x y : X) :
    dist p x - dist x y ≤ gromovProduct p x y := by
  rw [gromovProduct_eq]
  have h : dist p x ≤ dist p y + dist x y := by
    simpa only [dist_comm] using dist_triangle p y x
  linarith

/-- **Bounded perturbation of a sequence converging to the boundary.** If `xₙ → ξ ∈ ∂X` and
`d(xₙ, yₙ)` is bounded, then `yₙ → ξ`. -/
theorem tendsto_ofSpace_of_bounded_dist {x y : ℕ → X} {ξ : GromovBoundary X}
    (h : IsGromovHyperbolic X)
    (hx : Tendsto (fun n ↦ ofSpace (x n)) atTop (𝓝 (ofBoundary ξ)))
    (hy : ∃ R : ℝ, ∀ n, dist (x n) (y n) ≤ R) :
    Tendsto (fun n ↦ ofSpace (y n)) atTop (𝓝 (ofBoundary ξ)) := by
  obtain ⟨δ, hδ⟩ := isGromovHyperbolic_iff.1 h
  let δ' : ℝ := max δ 0
  have hδ'0 : 0 ≤ δ' := le_max_right _ _
  have hδ' : IsHyperbolicWith X δ' := hδ.mono (le_max_left _ _)
  obtain ⟨R, hR⟩ := hy
  let R' : ℝ := max R 0
  have hR'0 : 0 ≤ R' := le_max_right _ _
  have hR' : ∀ n, dist (x n) (y n) ≤ R' := fun n ↦ (hR n).trans (le_max_left _ _)
  let p : X := x 0
  rw [tendsto_nhds_ofBoundary_iff h p] at hx ⊢
  let A : ℕ → ℝ≥0∞ := fun n ↦ extGromovProduct p (ofBoundary ξ) (ofSpace (x n))
  let B : ℕ → ℝ≥0∞ := fun n ↦ extGromovProduct p (ofSpace (x n)) (ofSpace (y n))
  let C : ℕ → ℝ≥0∞ := fun n ↦ extGromovProduct p (ofBoundary ξ) (ofSpace (y n))
  let c : ℝ≥0∞ := ENNReal.ofReal (R' + δ')
  have hA : Tendsto A atTop (𝓝 ∞) := hx
  have hAC : ∀ n, A n ≤ C n + ENNReal.ofReal R' := by
    intro n
    have h1 := extGromovProduct_ofSpace_le_add_edist p (ofBoundary ξ) (x n) (y n)
    have h2 : edist (x n) (y n) ≤ ENNReal.ofReal R' := by
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (hR' n)
    exact h1.trans (add_le_add le_rfl h2)
  have hmin : ∀ n, min (A n) (B n) ≤ C n + ENNReal.ofReal δ' := fun n ↦
    hδ'.min_extGromovProduct_le p (ofBoundary ξ) (ofSpace (x n)) (ofSpace (y n))
  have hbound : ∀ n, A n - c ≤ C n := by
    intro n
    refine (tsub_le_iff_right).2 ?_
    rcases le_total (A n) (B n) with hAB | _
    · have hminn := hmin n
      rw [min_eq_left hAB] at hminn
      calc A n ≤ C n + ENNReal.ofReal δ' := hminn
        _ ≤ C n + ENNReal.ofReal (R' + δ') :=
          add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by linarith))
        _ = C n + c := rfl
    · calc A n ≤ C n + ENNReal.ofReal R' := hAC n
        _ ≤ C n + ENNReal.ofReal (R' + δ') :=
          add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by linarith))
        _ = C n + c := rfl
  have hc_ne : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hAsub : Tendsto (fun n ↦ A n - c) atTop (𝓝 ∞) := by
    have := ENNReal.Tendsto.sub hA tendsto_const_nhds (Or.inr hc_ne)
    simpa [c, ENNReal.top_sub hc_ne] using this
  refine ENNReal.tendsto_nhds_top fun k ↦ ?_
  filter_upwards [(ENNReal.tendsto_nhds_top_iff_nat.1 hAsub) k] with n hn
  exact hn.trans_le (hbound n)

/-! ### The limit set of an orbit -/

/-- The orbit of `x` under the action of `G` is bounded: some bound dominates `d(g · x, x)`. -/
def IsBoundedOrbit (G X : Type*) [Group G] [MulAction G X] [PseudoMetricSpace X] (x : X) : Prop :=
  ∃ R : ℝ, ∀ g : G, dist (g • x) x ≤ R

/-- The action of `G` on `X` is cobounded: some orbit is coarsely dense in `X`. -/
def IsCoboundedAction (G X : Type*) [Group G] [MulAction G X] [PseudoMetricSpace X] : Prop :=
  ∃ x : X, ∃ R : ℝ, ∀ y : X, ∃ g : G, dist y (g • x) ≤ R

/-- The limit set of the orbit `G · x`, inside the Gromov boundary of `X`: the boundary points
lying in the closure of the orbit in `GromovBordification X`. -/
noncomputable def limitSetAt (G X : Type*) [Group G] [MulAction G X] [PseudoMetricSpace X]
    (x : X) : Set (GromovBoundary X) :=
  {ξ | ofBoundary ξ ∈ closure (Set.range fun g : G ↦ ofSpace (g • x))}

/-- The limit set of the action of `G` on `X`: the boundary points in the closure of every orbit.
By `limitSetAt_eq` this is the same for every base point. -/
noncomputable def limitSet (G X : Type*) [Group G] [MulAction G X] [PseudoMetricSpace X] :
    Set (GromovBoundary X) :=
  {ξ | ∀ x : X, ξ ∈ limitSetAt G X x}

variable [Group G] [MulAction G X]

/-- A boundary point belongs to `limitSetAt G X x` exactly when it is in the closure of the
orbit of `x` in the bordification. -/
theorem mem_limitSetAt_iff_closure {x : X} {ξ : GromovBoundary X} :
    ξ ∈ limitSetAt G X x ↔
      ofBoundary ξ ∈ closure (Set.range fun g : G ↦ ofSpace (g • x)) :=
  Iff.rfl

/-- Sequence characterization of the limit set: `ξ ∈ Λ(G)` at the base point `x` exactly when
some sequence `γₙ · x` converges to `ξ` in the bordification. -/
theorem mem_limitSetAt_iff (h : IsGromovHyperbolic X) {x : X} {ξ : GromovBoundary X} :
    ξ ∈ limitSetAt G X x ↔
      ∃ γ : ℕ → G, Tendsto (fun n ↦ ofSpace (γ n • x)) atTop (𝓝 (ofBoundary ξ)) := by
  constructor
  · intro hξ
    have hchoice : ∀ n : ℕ,
        ∃ g : G, (n : ℝ≥0∞) < extGromovProduct x (ofBoundary ξ) (ofSpace (g • x)) := by
      intro n
      obtain ⟨y, hy, hny⟩ :=
        (mem_closure_iff_nhds_basis (hasBasis_nhds_ofBoundary h x ξ)).1 hξ
          (n : ℝ≥0∞) (by simp)
      obtain ⟨g, rfl⟩ := hy
      exact ⟨g, hny⟩
    choose γ hγ using hchoice
    refine ⟨γ, ?_⟩
    rw [tendsto_nhds_ofBoundary_iff h x]
    refine ENNReal.tendsto_nhds_top fun k ↦ ?_
    filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    have hkn : (k : ℝ≥0∞) < (n : ℝ≥0∞) := by
      exact_mod_cast Nat.lt_of_succ_le hn
    exact hkn.trans (hγ n)
  · rintro ⟨γ, hγ⟩
    refine (mem_closure_iff_nhds_basis (hasBasis_nhds_ofBoundary h x ξ)).2 fun R hR ↦ ?_
    rw [tendsto_nhds_ofBoundary_iff h x] at hγ
    obtain ⟨n, hnR⟩ := ENNReal.exists_nat_gt (ne_of_lt hR)
    have hev : ∀ᶠ m in atTop,
        (n : ℝ≥0∞) < extGromovProduct x (ofBoundary ξ) (ofSpace (γ m • x)) :=
      (ENNReal.tendsto_nhds_top_iff_nat.1 hγ) n
    obtain ⟨m, hm⟩ := hev.exists
    exact ⟨ofSpace (γ m • x), ⟨γ m, rfl⟩, hnR.trans hm⟩

/-- The limit set is independent of the base point. -/
theorem limitSetAt_eq (h : IsGromovHyperbolic X) [IsIsometricSMul G X]
    (x y : X) : limitSetAt G X x = limitSetAt G X y := by
  ext ξ
  rw [mem_limitSetAt_iff h, mem_limitSetAt_iff h]
  constructor
  · rintro ⟨γ, hγ⟩
    refine ⟨γ, tendsto_ofSpace_of_bounded_dist h hγ ⟨dist x y, fun n ↦ ?_⟩⟩
    exact le_of_eq ((isometry_smul X (γ n)).dist_eq x y)
  · rintro ⟨γ, hγ⟩
    refine ⟨γ, tendsto_ofSpace_of_bounded_dist h hγ ⟨dist y x, fun n ↦ ?_⟩⟩
    exact le_of_eq ((isometry_smul X (γ n)).dist_eq y x)

/-- For a nonempty hyperbolic space, membership in `limitSet` is membership at any base point. -/
theorem mem_limitSet_iff (h : IsGromovHyperbolic X) [IsIsometricSMul G X]
    [Nonempty X] {x : X} {ξ : GromovBoundary X} :
    ξ ∈ limitSet G X ↔ ξ ∈ limitSetAt G X x := by
  constructor
  · exact fun hξ ↦ hξ x
  · intro hx y
    rw [limitSetAt_eq h x y] at hx
    exact hx

/-! ### Closedness and invariance -/

/-- The limit set at a base point is closed in the Gromov boundary. -/
theorem isClosed_limitSetAt (x : X) : IsClosed (limitSetAt G X x) := by
  have hpre : IsClosed (ofBoundary ⁻¹' closure (Set.range fun g : G ↦ ofSpace (g • x))) :=
    isClosed_closure.preimage continuous_ofBoundary
  simpa [limitSetAt, Set.preimage] using hpre

/-- The limit set of the action is closed in the Gromov boundary. -/
theorem isClosed_limitSet : IsClosed (limitSet G X) := by
  have hset : limitSet G X = ⋂ x : X, limitSetAt G X x := by
    ext ξ
    simp [limitSet]
  rw [hset]
  exact isClosed_iInter fun x ↦ isClosed_limitSetAt x

private theorem image_smul_orbit [IsIsometricSMul G X] (g : G) (x : X) :
    (fun a : GromovBordification X ↦ g • a) ''
        (Set.range fun k : G ↦ ofSpace (k • x)) =
      Set.range fun k : G ↦ ofSpace (k • x) := by
  ext a
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    refine ⟨g * k, ?_⟩
    change ofSpace ((g * k) • x) = g • ofSpace (k • x)
    rw [GromovBordification.smul_ofSpace, mul_smul]
  · rintro ⟨k, rfl⟩
    refine ⟨ofSpace ((g⁻¹ * k) • x), ⟨g⁻¹ * k, rfl⟩, ?_⟩
    change g • ofSpace ((g⁻¹ * k) • x) = ofSpace (k • x)
    rw [GromovBordification.smul_ofSpace]
    congr 1
    rw [← mul_smul]
    simp

private theorem smul_mem_closure_orbit_iff [IsIsometricSMul G X] (g : G)
    (a : GromovBordification X) :
    g • a ∈ closure (Set.range fun k : G ↦ ofSpace (k • x)) ↔
      a ∈ closure (Set.range fun k : G ↦ ofSpace (k • x)) := by
  constructor
  · intro ha
    have hsub : (fun b : GromovBordification X ↦ g⁻¹ • b) ''
        closure (Set.range fun k : G ↦ ofSpace (k • x)) ⊆
        closure (Set.range fun k : G ↦ ofSpace (k • x)) := by
      refine (image_closure_subset_closure_image (continuous_const_smul g⁻¹)).trans ?_
      rw [image_smul_orbit (g := g⁻¹) (x := x)]
    have ha' : g⁻¹ • (g • a) = a := by simp
    rw [← ha']
    exact hsub ⟨g • a, ha, rfl⟩
  · intro ha
    have hsub : (fun b : GromovBordification X ↦ g • b) ''
        closure (Set.range fun k : G ↦ ofSpace (k • x)) ⊆
        closure (Set.range fun k : G ↦ ofSpace (k • x)) := by
      refine (image_closure_subset_closure_image (continuous_const_smul g)).trans ?_
      rw [image_smul_orbit (g := g) (x := x)]
    exact hsub ⟨a, ha, rfl⟩

/-- The limit set at a base point is invariant under the action. -/
theorem smul_mem_limitSetAt_iff [IsIsometricSMul G X] (g : G) {x : X}
    {ξ : GromovBoundary X} :
    g • ξ ∈ limitSetAt G X x ↔ ξ ∈ limitSetAt G X x := by
  have := smul_mem_closure_orbit_iff (G := G) (x := x) g (ofBoundary ξ)
  simpa [limitSetAt, GromovBordification.smul_ofBoundary] using this

/-- The limit set of the action is invariant under the action. -/
theorem smul_mem_limitSet_iff [IsIsometricSMul G X] (g : G)
    {ξ : GromovBoundary X} :
    g • ξ ∈ limitSet G X ↔ ξ ∈ limitSet G X := by
  constructor
  · intro h y
    exact (smul_mem_limitSetAt_iff (G := G) (x := y) g).1 (h y)
  · intro h y
    exact (smul_mem_limitSetAt_iff (G := G) (x := y) g).2 (h y)

/-- The limit set at a base point is invariant under the action, as a set. -/
theorem smul_limitSetAt [IsIsometricSMul G X] (g : G) (x : X) :
    g • limitSetAt G X x = limitSetAt G X x := by
  ext ξ
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  exact smul_mem_limitSetAt_iff (G := G) (x := x) g⁻¹

/-- The limit set of the action is invariant under the action, as a set. -/
theorem smul_limitSet [IsIsometricSMul G X] (g : G) :
    g • limitSet G X = limitSet G X := by
  ext ξ
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  exact smul_mem_limitSet_iff (G := G) g⁻¹

/-! ### Monotonicity in the acting group -/

/-- The limit set at a base point grows when the acting subgroup grows. -/
theorem limitSetAt_subgroup_subset {H K : Subgroup G} (hHK : H ≤ K) (x : X) :
    limitSetAt H X x ⊆ limitSetAt K X x := by
  intro ξ hξ
  refine closure_mono ?_ hξ
  rintro _ ⟨h, rfl⟩
  exact ⟨⟨h, hHK h.property⟩, rfl⟩

/-- The limit set grows when the acting subgroup grows. -/
theorem limitSet_subgroup_subset {H K : Subgroup G} (hHK : H ≤ K) :
    limitSet H X ⊆ limitSet K X := by
  intro ξ hξ x
  exact limitSetAt_subgroup_subset hHK x (hξ x)

/-- The limit set of a subgroup is contained in the limit set of the ambient group. -/
theorem limitSetAt_subgroup_subset_G (H : Subgroup G) (x : X) :
    limitSetAt H X x ⊆ limitSetAt G X x := by
  intro ξ hξ
  refine closure_mono ?_ hξ
  rintro _ ⟨h, rfl⟩
  exact ⟨(h : G), rfl⟩

/-- The limit set of a subgroup is contained in the limit set of the ambient group. -/
theorem limitSet_subgroup_subset_G (H : Subgroup G) :
    limitSet H X ⊆ limitSet G X := by
  intro ξ hξ x
  exact limitSetAt_subgroup_subset_G H x (hξ x)

/-! ### Bounded orbits and cobounded actions -/

/-- If an orbit is bounded, then the limit set at its base point is empty. -/
theorem limitSetAt_eq_empty_of_isBoundedOrbit (h : IsGromovHyperbolic X)
    (hb : IsBoundedOrbit G X x) : limitSetAt G X x = ∅ := by
  obtain ⟨R, hR⟩ := hb
  let R' : ℝ := max R 0
  have hR' : ∀ g : G, dist (g • x) x ≤ R' := fun g ↦ (hR g).trans (le_max_left _ _)
  let R0 : ℝ≥0∞ := ENNReal.ofReal R' + 1
  have hR0_top : R0 < ∞ := by simp [R0]
  have hR0_lt : ENNReal.ofReal R' < R0 := by
    change ENNReal.ofReal R' < ENNReal.ofReal R' + 1
    exact ENNReal.lt_add_right ENNReal.ofReal_ne_top one_ne_zero
  rw [Set.eq_empty_iff_forall_notMem]
  intro ξ hξ
  obtain ⟨y, hy, hny⟩ :=
    (mem_closure_iff_nhds_basis (hasBasis_nhds_ofBoundary h x ξ)).1 hξ R0 hR0_top
  obtain ⟨g, rfl⟩ := hy
  have hle : extGromovProduct x (ofBoundary ξ) (ofSpace (g • x)) ≤ edist x (g • x) :=
    extGromovProduct_ofSpace_le_edist x (ofBoundary ξ) (g • x)
  have hle' : edist x (g • x) ≤ ENNReal.ofReal R' := by
    rw [edist_dist, dist_comm]
    exact ENNReal.ofReal_le_ofReal (hR' g)
  have hcontra : R0 < ENNReal.ofReal R' := hny.trans_le (hle.trans hle')
  exact (not_lt_of_ge hR0_lt.le) hcontra

/-- If some orbit is bounded, then the limit set of the action is empty. -/
theorem limitSet_eq_empty_of_exists_bounded_orbit (h : IsGromovHyperbolic X)
    (hb : ∃ x : X, IsBoundedOrbit G X x) : limitSet G X = ∅ := by
  obtain ⟨x, hx⟩ := hb
  rw [Set.eq_empty_iff_forall_notMem]
  intro ξ hξ
  have hξx : ξ ∈ limitSetAt G X x := hξ x
  rw [limitSetAt_eq_empty_of_isBoundedOrbit h hx] at hξx
  exact hξx

/-- A finite group of isometries of a nonempty hyperbolic space has empty limit set. -/
theorem limitSet_eq_empty_of_finite [Finite G] [Nonempty X] (h : IsGromovHyperbolic X) :
    limitSet G X = ∅ := by
  obtain ⟨x⟩ := ‹Nonempty X›
  refine limitSet_eq_empty_of_exists_bounded_orbit h ⟨x, ?_⟩
  obtain ⟨R, hR⟩ := (Set.finite_range fun g : G ↦ dist (g • x) x).bddAbove
  exact ⟨R, fun g ↦ hR (Set.mem_range_self g)⟩

/-- A finite group of isometries has empty limit set at every base point. -/
theorem limitSetAt_eq_empty_of_finite [Finite G] (h : IsGromovHyperbolic X) (x : X) :
    limitSetAt G X x = ∅ := by
  obtain ⟨R, hR⟩ := (Set.finite_range fun g : G ↦ dist (g • x) x).bddAbove
  exact limitSetAt_eq_empty_of_isBoundedOrbit h ⟨R, fun g ↦ hR (Set.mem_range_self g)⟩

/-- At a base point of a cobounded action, the limit set is the whole boundary. -/
theorem limitSetAt_eq_univ_of_isCoboundedAction [IsIsometricSMul G X] (h : IsGromovHyperbolic X)
    (hc : IsCoboundedAction G X) (x : X) : limitSetAt G X x = Set.univ := by
  obtain ⟨x0, R, hR⟩ := hc
  rw [Set.eq_univ_iff_forall]
  intro ξ
  have hξ0 : ξ ∈ limitSetAt G X x0 := by
    cases ξ with | mk y hy =>
      have hyseq : Tendsto (fun n ↦ ofSpace (y n)) atTop
          (𝓝 (ofBoundary (GromovBoundary.mk y hy))) :=
        (GromovBordification.tendsto_ofSpace_nhds_iff h).2
          (GromovBordification.isRepresentedBy_mk hy)
      choose g hg using fun n : ℕ ↦ hR (y n)
      have hg' : Tendsto (fun n ↦ ofSpace (g n • x0)) atTop
          (𝓝 (ofBoundary (GromovBoundary.mk y hy))) :=
        tendsto_ofSpace_of_bounded_dist h hyseq ⟨R, hg⟩
      exact (mem_limitSetAt_iff h).2 ⟨g, hg'⟩
  rw [← limitSetAt_eq h x0 x]
  exact hξ0

/-- For a cobounded action, the limit set is the whole Gromov boundary. -/
theorem limitSet_eq_univ_of_isCoboundedAction [IsIsometricSMul G X] (h : IsGromovHyperbolic X)
    (hc : IsCoboundedAction G X) : limitSet G X = Set.univ := by
  have huniv : ∀ y : X, limitSetAt G X y = Set.univ := fun y ↦
    limitSetAt_eq_univ_of_isCoboundedAction h hc y
  rw [Set.eq_univ_iff_forall]
  intro ξ x
  obtain ⟨x0, -, -⟩ := hc
  rw [← limitSetAt_eq h x0 x]
  rw [huniv x0]
  exact Set.mem_univ ξ

/-! ### Conjugation -/

/-- Conjugation of a subgroup of `G` by `g`: the image of `H` under `h ↦ g * h * g⁻¹`. -/
def conjSubgroup (g : G) (H : Subgroup G) : Subgroup G :=
  H.map (MulAut.conj g).toMonoidHom

/-- Membership in a conjugated subgroup. -/
@[simp]
theorem mem_conjSubgroup_iff {g : G} {H : Subgroup G} {k : G} :
    k ∈ conjSubgroup g H ↔ ∃ h ∈ H, g * h * g⁻¹ = k := by
  simp [conjSubgroup, Subgroup.mem_map, MulAut.conj_apply]

private theorem smul_mem_limitSetAt_conj_mp (h : IsGromovHyperbolic X) [IsIsometricSMul G X]
    (g : G) (H : Subgroup G) (x : X) {ξ : GromovBoundary X}
    (hξ : g • ξ ∈ limitSetAt (conjSubgroup g H) X x) :
    ξ ∈ limitSetAt H X (g⁻¹ • x) := by
  rw [mem_limitSetAt_iff h] at hξ ⊢
  obtain ⟨k, hk⟩ := hξ
  have hk_mem : ∀ n : ℕ, ∃ h : H, g * (h : G) * g⁻¹ = (k n : G) := by
    intro n
    obtain ⟨h, hh, hkh⟩ := Subgroup.mem_map.1 (k n).property
    refine ⟨⟨h, hh⟩, ?_⟩
    simpa [MulAut.conj_apply] using hkh
  choose u hu using hk_mem
  have heq : ∀ n : ℕ,
      g⁻¹ • ofSpace ((k n : G) • x) = ofSpace ((u n : G) • (g⁻¹ • x)) := by
    intro n
    rw [GromovBordification.smul_ofSpace]
    congr 1
    rw [← hu n, mul_smul, mul_smul]
    rw [← mul_smul, inv_mul_cancel, one_smul]
  have hcomp := ((continuous_const_smul g⁻¹).tendsto (ofBoundary (g • ξ))).comp hk
  have hcomp' : Tendsto ((fun x : GromovBordification X ↦ g⁻¹ • x) ∘
      fun n : ℕ ↦ ofSpace ((k n : G) • x)) atTop (𝓝 (ofBoundary ξ)) := by
    simpa [GromovBordification.smul_ofBoundary, Subgroup.smul_def] using hcomp
  have hseq : Tendsto (fun n : ℕ ↦ ofSpace ((u n : G) • (g⁻¹ • x))) atTop
      (𝓝 (ofBoundary ξ)) :=
    hcomp'.congr fun n ↦ heq n
  exact ⟨fun n ↦ u n, by simpa [Subgroup.smul_def] using hseq⟩

private theorem smul_mem_limitSetAt_conj_mpr (h : IsGromovHyperbolic X) [IsIsometricSMul G X]
    (g : G) (H : Subgroup G) (x : X) {ξ : GromovBoundary X}
    (hξ : ξ ∈ limitSetAt H X (g⁻¹ • x)) :
    g • ξ ∈ limitSetAt (conjSubgroup g H) X x := by
  rw [mem_limitSetAt_iff h] at hξ ⊢
  obtain ⟨u, hu⟩ := hξ
  let k : ℕ → conjSubgroup g H := fun n ↦
    ⟨g * (u n : G) * g⁻¹, by
      refine Subgroup.mem_map.2 ⟨(u n : G), (u n).property, ?_⟩
      change MulAut.conj g (u n : G) = g * (u n : G) * g⁻¹
      rw [MulAut.conj_apply]⟩
  refine ⟨k, ?_⟩
  have hcomp := ((continuous_const_smul g).tendsto (ofBoundary ξ)).comp hu
  have hcomp' : Tendsto ((fun x : GromovBordification X ↦ g • x) ∘
      fun n : ℕ ↦ ofSpace ((u n : G) • (g⁻¹ • x))) atTop
      (𝓝 (ofBoundary (g • ξ))) := by
    simpa [GromovBordification.smul_ofBoundary, Subgroup.smul_def] using hcomp
  have hseq : Tendsto (fun n : ℕ ↦ g • ofSpace ((u n : G) • (g⁻¹ • x))) atTop
      (𝓝 (ofBoundary (g • ξ))) :=
    hcomp'.congr fun _ ↦ rfl
  have heq : ∀ n : ℕ,
      ofSpace (k n • x) = g • ofSpace ((u n : G) • (g⁻¹ • x)) := by
    intro n
    change ofSpace ((g * (u n : G) * g⁻¹) • x) =
      g • ofSpace ((u n : G) • (g⁻¹ • x))
    rw [GromovBordification.smul_ofSpace, mul_smul, mul_smul]
  exact hseq.congr fun n ↦ (heq n).symm

/-- The limit set of a conjugated subgroup is the translate of the limit set of the subgroup. -/
theorem smul_mem_limitSetAt_conj_iff (h : IsGromovHyperbolic X) [IsIsometricSMul G X] (g : G)
    (H : Subgroup G) (x : X) (ξ : GromovBoundary X) :
    g • ξ ∈ limitSetAt (conjSubgroup g H) X x ↔ ξ ∈ limitSetAt H X (g⁻¹ • x) :=
  ⟨smul_mem_limitSetAt_conj_mp h g H x, smul_mem_limitSetAt_conj_mpr h g H x⟩

/-- The limit set of a conjugated subgroup is the translate of the limit set of the subgroup. -/
theorem limitSetAt_conj (h : IsGromovHyperbolic X) [IsIsometricSMul G X] (g : G)
    (H : Subgroup G) (x : X) :
    limitSetAt (conjSubgroup g H) X x = g • limitSetAt H X (g⁻¹ • x) := by
  ext ξ
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  have hiff := smul_mem_limitSetAt_conj_iff h (G := G) (g := g) (H := H) (x := x) (g⁻¹ • ξ)
  simpa using hiff

/-- Conjugation of the acting subgroup translates the limit set. -/
theorem limitSet_conj (h : IsGromovHyperbolic X) [IsIsometricSMul G X] (g : G)
    (H : Subgroup G) :
    limitSet (conjSubgroup g H) X = g • limitSet H X := by
  ext ξ
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  constructor
  · intro hξ y
    have hx : ξ ∈ limitSetAt (conjSubgroup g H) X (g • y) := hξ (g • y)
    have hiff := smul_mem_limitSetAt_conj_iff h (G := G) (g := g) (H := H) (x := g • y)
      (g⁻¹ • ξ)
    have hleft : g • (g⁻¹ • ξ) ∈ limitSetAt (conjSubgroup g H) X (g • y) := by
      simpa using hx
    have hright := hiff.mp hleft
    simpa using hright
  · intro hξ x
    have hx : g⁻¹ • ξ ∈ limitSetAt H X (g⁻¹ • x) := hξ (g⁻¹ • x)
    have hiff := smul_mem_limitSetAt_conj_iff h (G := G) (g := g) (H := H) (x := x)
      (g⁻¹ • ξ)
    simpa using hiff.mpr hx

end Metric
