/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Topology.ContinuousMap.Ascoli
import TauCeti.Topology.ContinuousMap.StoneWeierstrass.Fibers

/-!
# Namioka's theorem on separate and joint continuity

Let `X` be a locally compact `R₁` space (for example a locally compact Hausdorff space) and `Y` a
compact space, and let `f : X × Y → Z` be continuous in each variable separately, with values in a
pseudometrizable space. Then `f` need not be continuous, but Namioka's theorem says that it is
continuous at every point of `A × Y` for some dense `G_δ` subset `A` of `X`. Equivalently, a map
from `X` to the continuous functions on `Y` which is continuous for pointwise convergence is
continuous for uniform convergence at the points of a dense `G_δ` set.

For metrizable `Y` this is a direct application of the Baire category theorem. For general `Y` we
argue as follows. If a map `f : X → C(Y, ℝ)`, continuous for pointwise convergence, had oscillation
larger than `2 * ε` on every nonempty open subset of some open set, one could choose a sequence
`s n` in shrinking open sets with a cluster point `x` such that `f x` has distance at least `ε` from
every rational polynomial in the functions `f (s n)`. But any two points of `Y` which these
functions do not separate are not separated by `f x` either, so by the Stone–Weierstrass theorem
`f x` is a uniform limit of such polynomials. The case of a general target follows by composing
with `1`-Lipschitz functions.

## Main results

* `ContinuousMap.dense_setOfPred_continuousAt_of_forall_continuous_apply`: a map from a locally
  compact `R₁` space to `C(Y, Z)`, with `Y` compact and `Z` pseudometrizable, which is
  continuous for pointwise convergence is continuous for uniform convergence at a dense set of
  points.
* `TauCeti.exists_isGδ_dense_forall_continuousAt`: a separately continuous function on `X × Y`, with
  `X` locally compact `R₁`, `Y` compact and pseudometrizable target, is jointly continuous at every
  point of `A × Y` for some dense `G_δ` set `A`.

## References

* I. Namioka, *Separate continuity and joint continuity*, Pacific J. Math. 51 (1974) 515–531.
-/

public section

open Filter Set Topology

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]

/-- If `x` is a cluster point of a sequence `s`, then along a family of continuous functions that
depends continuously on `x` for the topology of pointwise convergence, the function at `x` is a
uniform limit of rational polynomials in the functions along `s`. -/
private theorem exists_mvPolynomial_dist_lt {f : X → C(Y, ℝ)} (hf : ∀ y, Continuous fun x ↦ f x y)
    {s : ℕ → X} {x : X} (hx : x ∈ closure (range s)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : MvPolynomial ℕ ℚ, dist (f x) (MvPolynomial.aeval (f ∘ s) p) < ε := by
  have h : f x ∈ (MvPolynomial.aeval (R := ℚ) (f ∘ s)).range.topologicalClosure := by
    refine Subalgebra.mem_topologicalClosure_iff_forall_apply_eq_of_rat.2 fun y y' h ↦ ?_
    refine closure_minimal (t := {z | f z y = f z y'}) ?_ (isClosed_eq (hf y) (hf y')) hx
    rintro _ ⟨n, rfl⟩
    exact h _ ⟨.X n, by simp⟩
  rw [← SetLike.mem_coe, Subalgebra.topologicalClosure_coe] at h
  obtain ⟨_, ⟨p, rfl⟩, hp⟩ := Metric.mem_closure_iff.1 h ε hε
  exact ⟨p, hp⟩

/-- One step of the construction in Namioka's theorem: if `f` has oscillation larger than `2 * ε`
on `V`, then `V` contains the closure of a nonempty open set on which `f` stays away from `g`. -/
private theorem exists_isOpen_closure_subset_forall_lt_dist [RegularSpace X] {f : X → C(Y, ℝ)}
    (hf : ∀ y, Continuous fun x ↦ f x y) {V : Set X} (hV : IsOpen V) {ε : ℝ} (hε : 0 ≤ ε)
    (hosc : ∃ x ∈ V, ∃ x' ∈ V, 2 * ε < dist (f x) (f x')) (g : C(Y, ℝ)) :
    ∃ W, IsOpen W ∧ W.Nonempty ∧ closure W ⊆ V ∧ ∀ x ∈ closure W, ε < dist (f x) g := by
  obtain ⟨x, hx, hxg⟩ : ∃ x ∈ V, ε < dist (f x) g := by
    by_contra! h
    obtain ⟨x, hx, x', hx', hlt⟩ := hosc
    linarith [dist_triangle_right (f x) (f x') g, h x hx, h x' hx']
  obtain ⟨y, hy⟩ : ∃ y, ε < dist (f x y) (g y) := by
    by_contra! h
    exact hxg.not_ge ((ContinuousMap.dist_le hε).2 h)
  have hO : IsOpen (V ∩ {z | ε < dist (f z y) (g y)}) :=
    hV.inter (isOpen_lt continuous_const ((hf y).dist continuous_const))
  obtain ⟨W, hW, hxW, hWV⟩ := isCompact_singleton.exists_isOpen_closure_subset
    (hO.mem_nhdsSet.2 (singleton_subset_iff.2 ⟨hx, hy⟩))
  exact ⟨W, hW, ⟨x, hxW rfl⟩, hWV.trans inter_subset_left, fun z hz ↦
    (hWV hz).2.trans_le (ContinuousMap.dist_apply_le_dist y)⟩

/-- The construction in Namioka's theorem. Suppose that `f` has oscillation larger than `2 * ε` on
every nonempty open subset of `V₀`. Given polynomials `d n`, there are points `s n` in shrinking
sets `V (n + 1)` such that `f` stays away, on `V (n + 1)`, from the value of `d n` at the functions
`f (s i)` for `i < n` (and at irrelevant functions for `i ≥ n`). -/
private theorem exists_seq_forall_lt_dist [RegularSpace X] {f : X → C(Y, ℝ)}
    (hf : ∀ y, Continuous fun x ↦ f x y) {V₀ : Set X} (hV₀ : IsOpen V₀) (hne : V₀.Nonempty)
    {ε : ℝ} (hε : 0 ≤ ε) (hosc : ∀ V ⊆ V₀, IsOpen V → V.Nonempty →
      ∃ x ∈ V, ∃ x' ∈ V, 2 * ε < dist (f x) (f x')) (d : ℕ → MvPolynomial ℕ ℚ) :
    ∃ (s : ℕ → X) (V : ℕ → Set X), Antitone V ∧ V 0 = V₀ ∧ (∀ n, s n ∈ V (n + 1)) ∧
      ∀ n, ∃ t : ℕ → X, (∀ i < n, t i = s i) ∧
        ∀ x ∈ closure (V (n + 1)), ε < dist (f x) (MvPolynomial.aeval (f ∘ t) (d n)) := by
  obtain ⟨x₀, hx₀⟩ := hne
  -- A state consists of a sequence, of which finitely many terms have been chosen, and an open set.
  let S := {p : (ℕ → X) × Set X // IsOpen p.2 ∧ p.2.Nonempty ∧ p.2 ⊆ V₀}
  have step (n : ℕ) (p : S) : ∃ p' : S, closure p'.val.2 ⊆ p.val.2 ∧
      (∃ x ∈ p'.val.2, p'.val.1 = Function.update p.val.1 n x) ∧
      ∀ x ∈ closure p'.val.2, ε < dist (f x) (MvPolynomial.aeval (f ∘ p.val.1) (d n)) := by
    obtain ⟨⟨s, V⟩, hV, hVne, hVV₀⟩ := p
    obtain ⟨W, hW, ⟨x, hx⟩, hWV, hWd⟩ := exists_isOpen_closure_subset_forall_lt_dist hf hV hε
      (hosc V hVV₀ hV hVne) (MvPolynomial.aeval (f ∘ s) (d n))
    exact ⟨⟨(Function.update s n x, W), hW, ⟨x, hx⟩, (subset_closure.trans hWV).trans hVV₀⟩,
      hWV, ⟨x, hx, rfl⟩, hWd⟩
  choose next hsub hupd hfar using step
  let σ : ℕ → S := fun n ↦ Nat.rec ⟨(fun _ ↦ x₀, V₀), hV₀, ⟨x₀, hx₀⟩, subset_rfl⟩ next n
  have hσ (n : ℕ) : σ (n + 1) = next n (σ n) := rfl
  refine ⟨fun n ↦ (σ (n + 1)).val.1 n, fun n ↦ (σ n).val.2,
    antitone_nat_of_succ_le fun n ↦ subset_closure.trans (hsub n (σ n)), rfl, fun n ↦ ?_,
    fun n ↦ ⟨(σ n).val.1, fun i hi ↦ ?_, hfar n (σ n)⟩⟩
  · obtain ⟨x, hx, h⟩ := hupd n (σ n)
    simpa only [hσ, h, Function.update_self] using hx
  · -- Terms chosen earlier are never changed again.
    induction n, hi using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      obtain ⟨x, -, h⟩ := hupd m (σ m)
      rw [hσ, h, Function.update_of_ne (by omega), ih]

/-- A family of continuous real functions on a compact space, depending continuously on a point of
a locally compact `R₁` space for the topology of pointwise convergence, is uniformly almost constant
on some nonempty open subset of any given one. -/
private theorem exists_isOpen_forall_dist_le [R1Space X] [LocallyCompactSpace X]
    {f : X → C(Y, ℝ)} (hf : ∀ y, Continuous fun x ↦ f x y) {U : Set X} (hU : IsOpen U)
    (hne : U.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ V ⊆ U, IsOpen V ∧ V.Nonempty ∧ ∀ x ∈ V, ∀ x' ∈ V, dist (f x) (f x') ≤ 2 * ε := by
  by_contra! hosc
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨K, hK, hxK, hKU⟩ := exists_compact_subset hU hx₀
  have : Countable (MvPolynomial ℕ ℚ) :=
    Cardinal.mk_le_aleph0_iff.1 (MvPolynomial.cardinalMk_le_max.trans (by simp))
  -- Read an enumeration of the rational polynomials through `Nat.unpair`, so that each of them
  -- occurs infinitely often.
  obtain ⟨d, hd⟩ := exists_surjective_nat (MvPolynomial ℕ ℚ)
  obtain ⟨s, V, hV, hV₀, hs, hfar⟩ := exists_seq_forall_lt_dist hf isOpen_interior ⟨x₀, hxK⟩ hε.le
    (fun V hVK ↦ hosc V (hVK.trans (interior_subset.trans hKU))) fun n ↦ d n.unpair.1
  -- The sequence has a cluster point `x`, which lies in the closure of every `V n`.
  obtain ⟨x, -, hx⟩ := hK.exists_mapClusterPt (f := atTop) (u := s) <| tendsto_principal.2 <|
    .of_forall fun n ↦ interior_subset (hV₀ ▸ hV (Nat.zero_le (n + 1)) (hs n))
  have hxV (n : ℕ) : x ∈ closure (V n) :=
    mem_closure_iff_clusterPt.2 <| hx.clusterPt.mono <| tendsto_principal.2 <|
      (eventually_ge_atTop n).mono fun m hm ↦ hV (hm.trans m.le_succ) (hs m)
  have hxs : x ∈ closure (range s) :=
    mem_closure_iff_clusterPt.2 <| hx.clusterPt.mono <| tendsto_principal.2 <|
      .of_forall mem_range_self
  -- So `f x` is close to a polynomial in the functions `f (s n)`, which was avoided at some stage.
  obtain ⟨p, hp⟩ := exists_mvPolynomial_dist_lt hf hxs hε
  obtain ⟨j, rfl⟩ := hd p
  obtain ⟨N, hN⟩ := (d j).vars.exists_nat_subset_range
  obtain ⟨t, hts, ht⟩ := hfar (Nat.pair j N)
  have heq : MvPolynomial.aeval (f ∘ t) (d j) = MvPolynomial.aeval (f ∘ s) (d j) :=
    MvPolynomial.eval₂Hom_congr' rfl (fun i hi _ ↦ congrArg f <|
      hts i ((Finset.mem_range.1 (hN hi)).trans_le (Nat.right_le_pair j N))) rfl
  have hlt := ht x (hxV _)
  rw [Nat.unpair_pair, heq] at hlt
  exact hlt.not_gt hp

/-- **Namioka's theorem** for real functions. -/
private theorem dense_setOfPred_continuousAt_real [R1Space X] [LocallyCompactSpace X]
    {f : X → C(Y, ℝ)} (hf : ∀ y, Continuous fun x ↦ f x y) : Dense {x | ContinuousAt f x} := by
  let O (n : ℕ) : Set X := ⋃₀ {V | IsOpen V ∧
    ∀ x ∈ V, ∀ x' ∈ V, dist (f x) (f x') ≤ 2 * (1 / ((n : ℝ) + 1))}
  have hO (n : ℕ) : IsOpen (O n) := isOpen_sUnion fun V hV ↦ hV.1
  have hd (n : ℕ) : Dense (O n) := dense_iff_inter_open.2 fun U hU hne ↦ by
    obtain ⟨V, hVU, hV, ⟨x, hx⟩, h⟩ := exists_isOpen_forall_dist_le hf hU hne
      (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
    exact ⟨x, hVU hx, V, ⟨hV, h⟩, hx⟩
  refine (dense_iInter_of_isOpen_nat hO hd).mono fun x hx ↦ Metric.continuousAt_iff'.2 fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨V, ⟨hV, h⟩, hxV⟩ := mem_iInter.1 hx n
  filter_upwards [hV.mem_nhds hxV] with z hz
  linarith [h z hz x hxV]

namespace ContinuousMap

/-- **Namioka's theorem** for maps into a function space. Let `X` be a locally compact `R₁` space,
`Y` a compact space and `Z` a pseudometrizable space. If `f : X → C(Y, Z)` is continuous for the
topology of pointwise convergence, then it is continuous for the topology of uniform convergence at
a dense set of points. This set is a `G_δ` by `IsGδ.setOfPred_continuousAt`. -/
theorem dense_setOfPred_continuousAt_of_forall_continuous_apply [R1Space X] [LocallyCompactSpace X]
    [TopologicalSpace Z] [TopologicalSpace.PseudoMetrizableSpace Z] {f : X → C(Y, Z)}
    (hf : ∀ y, Continuous fun x ↦ f x y) : Dense {x | ContinuousAt f x} := by
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric Z
  rcases isEmpty_or_nonempty Z with hZ | ⟨⟨z₀⟩⟩
  · have : Subsingleton C(Y, Z) := ⟨fun g _ ↦ ext fun y ↦ (hZ.false (g y)).elim⟩
    have hc : Continuous f := continuous_of_const fun _ _ ↦ Subsingleton.elim _ _
    exact dense_univ.mono fun x _ ↦ hc.continuousAt
  -- Test `Z` against the compact space `L` of `1`-Lipschitz functions vanishing at `z₀`.
  let L := {l : C(Z, ℝ) | LipschitzWith 1 l ∧ l z₀ ∈ ({0} : Set ℝ)}
  have : CompactSpace L :=
    isCompact_iff_compactSpace.1
      (TauCeti.isCompact_setOf_lipschitzWith_apply_mem 1 z₀ isCompact_singleton)
  have hL : Continuous fun p : L × Z ↦ p.1.val p.2 :=
    continuous_prod_of_continuous_lipschitzWith' _ 1 (fun l ↦ l.property.1)
      fun z ↦ (continuous_eval_const z).comp continuous_subtypeVal
  let F (x : X) : C(Y × L, ℝ) := ⟨fun p ↦ p.2.val (f x p.1),
    hL.comp (continuous_snd.prodMk ((f x).continuous.comp continuous_fst))⟩
  have hF : ∀ p, Continuous fun x ↦ F x p := fun p ↦ p.2.property.1.continuous.comp (hf p.1)
  refine (dense_setOfPred_continuousAt_real hF).mono fun x hx ↦ ?_
  refine tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg) (fun x' ↦ ?_)
    (tendsto_iff_dist_tendsto_zero.1 hx)
  refine (dist_le dist_nonneg).2 fun y ↦ ?_
  let l : L := ⟨⟨fun z ↦ dist z (f x y) - dist z₀ (f x y), by fun_prop⟩, .of_le_add fun z z' ↦ by
    simp only [coe_mk]
    linarith [dist_triangle z z' (f x y)], by simp⟩
  simpa [F, l, Real.dist_eq] using dist_apply_le_dist (f := F x') (g := F x) (y, l)

end ContinuousMap

namespace TauCeti

/-- **Namioka's theorem.** Let `X` be a locally compact `R₁` space, `Y` a compact space and `Z` a
pseudometrizable space. If `f : X × Y → Z` is continuous in each variable separately, then there is
a dense `G_δ` subset `A` of `X` such that `f` is jointly continuous at every point of `A × Y`. -/
theorem exists_isGδ_dense_forall_continuousAt [R1Space X] [LocallyCompactSpace X]
    [TopologicalSpace Z] [TopologicalSpace.PseudoMetrizableSpace Z] {f : X × Y → Z}
    (hX : ∀ y, Continuous fun x ↦ f (x, y)) (hY : ∀ x, Continuous fun y ↦ f (x, y)) :
    ∃ A : Set X, IsGδ A ∧ Dense A ∧ ∀ x ∈ A, ∀ y, ContinuousAt f (x, y) := by
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric Z
  let F (x : X) : C(Y, Z) := ⟨fun y ↦ f (x, y), hY x⟩
  refine ⟨{x | ContinuousAt F x}, .setOfPred_continuousAt F,
    ContinuousMap.dense_setOfPred_continuousAt_of_forall_continuous_apply hX, fun x hx y ↦ ?_⟩
  have h := ContinuousMap.tendsto_iff_tendstoUniformly.1
    (Tendsto.comp hx (continuousAt_fst (p := (x, y))))
  exact h.tendsto_comp (F x).continuous.continuousAt continuousAt_snd

end TauCeti

/-! The function `(x, y) ↦ 2 * x * y / (x ^ 2 + y ^ 2)` is separately continuous and jointly
continuous at every point with `x ≠ 0`, but not at the origin. -/

example (y : ℝ) : Continuous fun x : ℝ ↦ 2 * x * y / (x ^ 2 + y ^ 2) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simpa using continuous_const
  · exact Continuous.div (by fun_prop) (by fun_prop) fun x ↦ by positivity

example (x y : ℝ) (hx : x ≠ 0) :
    ContinuousAt (fun p : ℝ × ℝ ↦ 2 * p.1 * p.2 / (p.1 ^ 2 + p.2 ^ 2)) (x, y) :=
  ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)

example : ¬ ContinuousAt (fun p : ℝ × ℝ ↦ 2 * p.1 * p.2 / (p.1 ^ 2 + p.2 ^ 2)) (0, 0) := by
  intro h
  -- Along the diagonal the function is `1` away from the origin.
  have hdiag : Tendsto (fun t : ℝ ↦ 2 * t * t / (t ^ 2 + t ^ 2)) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Tendsto (fun t : ℝ ↦ (t, t)) (𝓝[≠] 0) (𝓝 (0, 0)) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    simpa [Function.comp_def] using h.tendsto.comp hc
  refine zero_ne_one (tendsto_nhds_unique hdiag (tendsto_const_nhds.congr' ?_))
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : t ≠ 0 := ht
  field_simp
  norm_num
