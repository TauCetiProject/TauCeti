/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.UniformSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.Completion
import TauCeti.Topology.ContinuousMap.Ascoli
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Compact operators into spaces of bounded continuous functions

Let `F` be a pseudometric space and `α` a compact space. An operator `T : E → α →ᵇ F` is
compact as soon as it maps a neighborhood of `0` to an equicontinuous family whose values at
each point lie in a compact set (`TauCeti.isCompactOperator_of_equicontinuous`). This is the
Arzelà–Ascoli theorem in operator form.

In the form used for restriction maps, an operator `E → β →ᵇ F` that reads the functions
`Φ f : α → F` along a continuous map `j : β → α` with values in a compact set `K` is compact as
soon as a neighborhood of `0` gives a family that is equicontinuous on `K` with pointwise
relatively compact values there (`IsCompact.isCompactOperator_of_equicontinuousOn`). For spaces
of bounded holomorphic functions, Cauchy estimates give the equicontinuity, and the result is
Montel's theorem.

In sequential form, a sequence of functions on a compact set `S` with a common modulus of
continuity, whose values on `S` are uniformly close to compact sets, has a subsequence that is
uniformly Cauchy on `S` (`IsCompact.exists_subseq_uniformCauchySeqOn_of_continuity_modulus`).

On a domain that is only totally bounded, such as a bounded open set of a finite-dimensional space,
a uniformly equicontinuous set of bounded continuous functions with values in a totally bounded set
is totally bounded for the supremum distance (`TauCeti.totallyBounded_of_uniformEquicontinuous`).

On a domain that is not compact, a set of bounded continuous functions vanishing outside a fixed
compact set `K`, with values on `K` in a compact set and equicontinuous on `K`, is totally bounded
(`IsCompact.totallyBounded_of_equicontinuousOn`). This gives the relative compactness of bounded
sets of smooth functions supported in a fixed compact set.
-/

public section

open BoundedContinuousFunction Set Filter
open scoped Topology

variable {E α β F : Type*} [TopologicalSpace E] [Zero E] [TopologicalSpace α]
  [TopologicalSpace β] [PseudoMetricSpace F]

namespace TauCeti

/-- **Arzelà–Ascoli for operators.** Let `α` be compact. If an operator `T : E → α →ᵇ F` maps
a neighborhood `V` of `0` to an equicontinuous family whose values at each point lie in a
compact set, then `T` is a compact operator. -/
theorem isCompactOperator_of_equicontinuous [CompactSpace α] {T : E → α →ᵇ F} {V : Set E}
    (hV : V ∈ 𝓝 0) (hTV : ∀ x, ∃ Q : Set F, IsCompact Q ∧ ∀ f ∈ V, T f x ∈ Q)
    (hT : Equicontinuous fun f : V => (T f : α → F)) :
    IsCompactOperator T := by
  let e := ContinuousMap.isometryEquivBoundedOfCompact α F
  have h := ArzelaAscoli.isCompact_closure_range_of_equicontinuous (f := fun f : V => e.symm (T f))
    hT fun x => let ⟨Q, hQ, hTQ⟩ := hTV x; ⟨Q, hQ, fun f => hTQ f f.property⟩
  refine ⟨_, h.image e.continuous, Filter.mem_of_superset hV fun f hf => ?_⟩
  exact ⟨_, subset_closure ⟨⟨f, hf⟩, rfl⟩, e.apply_symm_apply _⟩

end TauCeti

/-- **Arzelà–Ascoli for sequences.** Let `S` be a compact set in a pseudometric space and let the
functions `v n` have the common modulus of continuity `b` on `S`, with `b d → 0` as `d → 0`. If for
every `δ > 0` the values of all `v n` on `S` lie within `δ` of some compact set, then a subsequence
of `v n` is uniformly Cauchy on `S`. The target `G` need not be complete. -/
theorem IsCompact.exists_subseq_uniformCauchySeqOn_of_continuity_modulus {T G : Type*}
    [PseudoMetricSpace T] [PseudoMetricSpace G] {S : Set T} (hS : IsCompact S)
    {b : ℝ → ℝ} (hb : Tendsto b (𝓝 0) (𝓝 0)) {v : ℕ → T → G}
    (hmod : ∀ n, ∀ s ∈ S, ∀ t ∈ S, dist (v n s) (v n t) ≤ b (dist s t))
    (happrox : ∀ δ > 0, ∃ Q, IsCompact Q ∧ ∀ n, ∀ t ∈ S, ∃ q ∈ Q, dist (v n t) q ≤ δ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ UniformCauchySeqOn (fun n ↦ v (φ n)) atTop S := by
  -- Work in the completion of `G`, where the closure of a totally bounded set is compact.
  let w : ℕ → T → UniformSpace.Completion G := fun n t ↦ v n t
  have hw : ∀ n s t, dist (w n s) (w n t) = dist (v n s) (v n t) :=
    fun _ _ _ ↦ UniformSpace.Completion.dist_eq _ _
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  have hcont : Equicontinuous fun n (t : S) ↦ w n t :=
    Metric.equicontinuous_of_continuity_modulus b hb _ fun s t n ↦
      (hw n s t).trans_le (hmod n s s.property t t.property)
  let F : ℕ → S →ᵇ UniformSpace.Completion G := fun n ↦
    mkOfCompact ⟨fun t ↦ w n t, hcont.continuous n⟩
  -- The set of all values of all the `F n` is totally bounded, so its closure is compact.
  have hV : TotallyBounded (⋃ n, range (F n)) := by
    refine Metric.totallyBounded_iff.2 fun ε hε ↦ ?_
    obtain ⟨Q, hQ, hQv⟩ := happrox (ε / 2) (half_pos hε)
    obtain ⟨R, -, hR, hQR⟩ := finite_cover_balls_of_compact
      (hQ.image (UniformSpace.Completion.continuous_coe G)) (half_pos hε)
    refine ⟨R, hR, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, ⟨t, rfl⟩⟩
    obtain ⟨q, hq, hqv⟩ := hQv n t t.property
    obtain ⟨y, hy, hqy⟩ := mem_iUnion₂.1 (hQR (mem_image_of_mem _ hq))
    refine mem_iUnion₂.2 ⟨y, hy, Metric.mem_ball.2 ?_⟩
    calc dist (F n t) y ≤ dist (F n t) (q : UniformSpace.Completion G) +
          dist (q : UniformSpace.Completion G) y := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt
          ((UniformSpace.Completion.dist_eq _ _).trans_le hqv) (Metric.mem_ball.1 hqy)
      _ = ε := add_halves ε
  have heq : Equicontinuous ((↑) : range F → S → UniformSpace.Completion G) :=
    Metric.equicontinuous_of_continuity_modulus b hb _ fun s t ⟨_, n, hn⟩ ↦ by
      subst hn; exact (hw n s t).trans_le (hmod n s s.property t t.property)
  obtain ⟨H, -, φ, hφ, hlim⟩ := (BoundedContinuousFunction.arzela_ascoli _
    (hV.closure.isCompact_of_isClosed isClosed_closure) (range F)
    (by rintro _ t ⟨n, rfl⟩; exact subset_closure (mem_iUnion.2 ⟨n, t, rfl⟩)) heq).tendsto_subseq
    (fun n ↦ subset_closure ⟨n, rfl⟩)
  refine ⟨φ, hφ, Metric.uniformCauchySeqOn_iff.2 fun δ hδ ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq δ hδ
  refine ⟨N, fun m hm n hn t ht ↦ ?_⟩
  rw [← UniformSpace.Completion.dist_eq]
  exact (BoundedContinuousFunction.dist_coe_le_dist ⟨t, ht⟩).trans_lt (hN m hm n hn)

/-- **Arzelà–Ascoli for restriction operators.** Let `T` send `f : E` to the function
`Φ f ∘ j` in `β →ᵇ F`, where `j` takes values in a compact set `K`. If `Φ` maps a neighborhood
`V` of `0` to a family that is equicontinuous on `K` and whose values at each point of `K` lie in
a compact set, then `T` is a compact operator. -/
theorem IsCompact.isCompactOperator_of_equicontinuousOn {K : Set α} (hK : IsCompact K)
    (j : C(β, α)) (hjK : ∀ z, j z ∈ K) {Φ : E → α → F} {T : E → β →ᵇ F}
    (hT : ∀ f z, T f z = Φ f (j z)) {V : Set E} (hV : V ∈ 𝓝 0)
    (hΦV : ∀ x ∈ K, ∃ Q : Set F, IsCompact Q ∧ ∀ f ∈ V, Φ f x ∈ Q)
    (hs : EquicontinuousOn (fun f : V => Φ f) K) :
    IsCompactOperator T := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let σ : C(β, K) := ⟨fun z => ⟨j z, hjK z⟩, j.continuous.subtype_mk _⟩
  -- Only the functions indexed by `V` matter; `p` projects every `f` to one of them, and
  -- equicontinuity makes each `Φ (p f)` continuous on `K`.
  classical
  let p : E → V := fun f => if h : f ∈ V then ⟨f, h⟩ else ⟨0, mem_of_mem_nhds hV⟩
  obtain ⟨Q, hQ, hRQ⟩ := TauCeti.isCompactOperator_of_equicontinuous
    (T := fun f => mkOfCompact ⟨K.domRestrict (Φ (p f)), (hs.continuousOn (p f)).domRestrict⟩)
    hV (fun x => let ⟨Q, hQ, hΦQ⟩ := hΦV x x.property; ⟨Q, hQ, fun f _ => hΦQ _ (p f).property⟩)
    (((equicontinuous_restrict_iff _).mpr hs).comp fun f : V => p f)
  refine ⟨_, hQ.image (continuous_compContinuous σ),
    Filter.mem_of_superset (Filter.inter_mem hV hRQ) fun f hf => ⟨_, hf.right, ext fun z => ?_⟩⟩
  simp [p, hf.left, hT, σ]

namespace TauCeti

/-- **Arzelà–Ascoli on a totally bounded space.** Let `X` be a totally bounded pseudometric space.
A set of bounded continuous functions `X → Y` that is uniformly equicontinuous and takes its values
in a totally bounded set is totally bounded for the supremum distance. Compactness of `X` is not
needed once equicontinuity is uniform: the values on a finite `δ`-dense set, rounded to a finite
net of the values, determine a function of the set up to a small error. -/
theorem totallyBounded_of_uniformEquicontinuous {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (hX : TotallyBounded (univ : Set X)) {s : Set Y} (hs : TotallyBounded s)
    {A : Set (X →ᵇ Y)} (hAs : ∀ f ∈ A, ∀ x, f x ∈ s)
    (hA : UniformEquicontinuous fun f : A ↦ ((f : X →ᵇ Y) : X → Y)) : TotallyBounded A := by
  classical
  refine Metric.totallyBounded_of_finite_discretization fun ε hε ↦ ?_
  have hε' : 0 < ε / 8 := by positivity
  obtain ⟨δ, hδ, hA⟩ := Metric.uniformEquicontinuous_iff.1 hA _ hε'
  obtain ⟨tX, -, htXfin, htX⟩ := Metric.finite_approx_of_totallyBounded hX δ hδ
  obtain ⟨tY, -, htYfin, htY⟩ := Metric.finite_approx_of_totallyBounded hs _ hε'
  have := htXfin.fintype
  have := htYfin.fintype
  -- Round each value in `s` to a point of the finite net `tY`.
  choose r hrt hr using fun y : s ↦ mem_iUnion₂.1 (htY y.property)
  -- A function of `A` is recorded by the rounded values at the points of the finite net `tX`.
  set R : A → X → Y := fun f a ↦ r ⟨f.val a, hAs f.val f.property a⟩
  have hR : ∀ f : A, ∀ a, dist (f.val a) (R f a) < ε / 8 := fun f a ↦ Metric.mem_ball.1 (hr _)
  refine ⟨tX → tY, inferInstance, fun f a ↦ ⟨R f a, hrt _⟩, fun f g hfg ↦ ?_⟩
  refine ((BoundedContinuousFunction.dist_le (by positivity : 0 ≤ ε / 2)).2 fun x ↦ ?_).trans_lt
    (by linarith)
  obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (htX (mem_univ x))
  have hf : dist (f.val x) (f.val a) < ε / 8 := hA x a (Metric.mem_ball.1 hxa) f
  have hg : dist (g.val x) (g.val a) < ε / 8 := hA x a (Metric.mem_ball.1 hxa) g
  have hfg : R f a = R g a := congrArg Subtype.val (congrFun hfg ⟨a, ha⟩)
  have hfr := hR f a
  have hgr := hR g a
  rw [hfg] at hfr
  have h₁ := dist_triangle4 (f.val x) (f.val a) (R g a) (g.val x)
  have h₂ := dist_triangle_left (R g a) (g.val x) (g.val a)
  linarith [dist_comm (g.val a) (g.val x)]

end TauCeti

/-- **Arzelà–Ascoli for functions vanishing outside a compact set.** A set of bounded continuous
functions which vanish outside a fixed compact set `K`, take their values on `K` in a fixed compact
set and are equicontinuous on `K` is totally bounded for the supremum distance: restriction to `K`
preserves the distance between such functions. -/
theorem IsCompact.totallyBounded_of_equicontinuousOn [T2Space F] [Zero F] {K : Set α}
    (hK : IsCompact K) {A : Set (α →ᵇ F)} (hA0 : ∀ f ∈ A, ∀ x ∉ K, f x = 0) {Q : Set F}
    (hQ : IsCompact Q) (hAQ : ∀ f ∈ A, ∀ x ∈ K, f x ∈ Q)
    (hA : EquicontinuousOn ((↑) : A → α → F) K) : TotallyBounded A := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let ρ : A → (K →ᵇ F) := fun f ↦ (f : α →ᵇ F).domRestrict K
  -- Restriction to `K` preserves distances, since the functions vanish outside `K`.
  have hρ : Isometry ρ := by
    refine Isometry.of_dist_eq fun f g ↦ le_antisymm ?_ ?_
    · refine (dist_le dist_nonneg).2 fun x ↦ ?_
      simpa only [ρ, BoundedContinuousFunction.domRestrict_apply, Subtype.dist_eq] using
        dist_coe_le_dist (x : α)
    · refine (dist_le dist_nonneg).2 fun x ↦ ?_
      by_cases hx : x ∈ K
      · simpa only [ρ, BoundedContinuousFunction.domRestrict_apply] using
          dist_coe_le_dist (f := ρ f) (g := ρ g) ⟨x, hx⟩
      · rw [hA0 f f.property x hx, hA0 g g.property x hx, dist_self]
        exact dist_nonneg
  -- The restrictions to `K` have compact closure by the Arzelà–Ascoli theorem.
  have hequi : Equicontinuous ((↑) : range ρ → K → F) := by
    have h := ((equicontinuous_restrict_iff _).2 hA).comp (rangeSplitting ρ)
    convert h using 2 with g
    ext x
    rw [← apply_rangeSplitting ρ g]
    simp only [ρ, BoundedContinuousFunction.domRestrict_apply, Function.comp_apply,
      Set.domRestrict_apply]
  have hc : IsCompact (closure (range ρ)) :=
    arzela_ascoli Q hQ (range ρ) (by rintro _ x ⟨f, rfl⟩; exact hAQ f f.property x x.property) hequi
  have huniv : TotallyBounded (univ : Set A) := by
    simpa using totallyBounded_preimage hρ.isUniformInducing
      (hc.totallyBounded.subset subset_closure)
  simpa using huniv.image uniformContinuous_subtypeVal
