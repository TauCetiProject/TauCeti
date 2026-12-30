/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Fin.Basic
public import TauCeti.Topology.MetricSpace.DirectedMetric
import Mathlib.Data.EReal.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Fin.Tuple
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Algebra.Order.BigOperators.Fin
import TauCeti.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Order.Interval.Set.Subdivision

/-!
# Geodesics of negative directed metrics

Length is the infimum of the sums of the metric along strictly increasing time partitions.
For the Dirichlet metric, equality in Bergström's inequality characterizes the paths of
maximal length as affine paths.

In the references a path is a continuous function on its time interval. Here a path is an arbitrary
function `ℝ → X`, for an arbitrary type `X` without a topology, and `TauCeti.IsDirectedGeodesic`
does not ask for continuity. This is weaker even for a continuous metric. For
`e((x, s), (y, t)) = -||x| - |y||` on `ℝ`, the path which is `-1` at time `0` and `1` at all other
times is a directed geodesic from `(-1, 0)` to `(1, 1)`, and no continuous path is one. For the
geodesics of the references, add the hypothesis `ContinuousOn γ (Set.Icc s t)`.

## References

* S. Das, D. Dauvergne and B. Virág, *Upper tail large deviations of the directed landscape*,
  equations (1.1) and (1.3).
* D. Dauvergne, *The 27 geodesic networks in the directed landscape*, equation (2).
-/

public section

open Set

namespace TauCeti

/-- The length of a space-time path is the infimum over strictly increasing partitions of
its time interval. If no such partition exists, the infimum is `⊤`. -/
noncomputable def directedPathLength {X : Type*} (e : X × ℝ → X × ℝ → EReal)
    (γ : ℝ → X) (s t : ℝ) : EReal :=
  ⨅ (n : ℕ) (τ : Fin (n + 2) → ℝ) (_ : StrictMono τ) (_ : τ 0 = s)
      (_ : τ (Fin.last (n + 1)) = t),
    ∑ i : Fin (n + 1), e (γ (τ i.castSucc), τ i.castSucc) (γ (τ i.succ), τ i.succ)

/-- A directed geodesic has length equal to the metric between its endpoints. The function `γ` is
arbitrary: unlike in the literature, continuity on `[s, t]` is not part of the predicate. -/
def IsDirectedGeodesic {X : Type*} (e : X × ℝ → X × ℝ → EReal)
    (γ : ℝ → X) (s t : ℝ) : Prop :=
  directedPathLength e γ s t = e (γ s, s) (γ t, t)

/-- The path length is the infimum of its admissible partition sums. -/
theorem directedPathLength_def {X : Type*} (e : X × ℝ → X × ℝ → EReal)
    (γ : ℝ → X) (s t : ℝ) : directedPathLength e γ s t =
      ⨅ (n : ℕ) (τ : Fin (n + 2) → ℝ) (_ : StrictMono τ) (_ : τ 0 = s)
          (_ : τ (Fin.last (n + 1)) = t),
        ∑ i : Fin (n + 1), e (γ (τ i.castSucc), τ i.castSucc) (γ (τ i.succ), τ i.succ) := by
  rfl

/-- A path is a directed geodesic exactly when its length equals its endpoint metric. -/
theorem isDirectedGeodesic_iff {X : Type*} (e : X × ℝ → X × ℝ → EReal)
    (γ : ℝ → X) (s t : ℝ) : IsDirectedGeodesic e γ s t ↔
      directedPathLength e γ s t = e (γ s, s) (γ t, t) := Iff.rfl

/-- Directed length depends only on the path on the closed time interval. -/
theorem _root_.Set.EqOn.directedPathLength_eq {X : Type*} {e : X × ℝ → X × ℝ → EReal}
    {γ δ : ℝ → X} {s t : ℝ} (h : EqOn γ δ (Icc s t)) :
    directedPathLength e γ s t = directedPathLength e δ s t := by
  simp only [directedPathLength_def]
  refine iInf_congr fun n ↦ iInf_congr fun τ ↦ iInf_congr fun hm ↦
    iInf_congr fun hs ↦ iInf_congr fun ht ↦ ?_
  have he (i : Fin (n + 2)) : γ (τ i) = δ (τ i) :=
    h (hm.monotone.mem_Icc_of_map_zero_of_map_last hs ht i)
  exact Finset.sum_congr rfl fun i _ ↦ by rw [he, he]

/-- Agreement on an ordered closed interval preserves geodesicity there. -/
theorem _root_.Set.EqOn.isDirectedGeodesic_iff {X : Type*} {e : X × ℝ → X × ℝ → EReal}
    {γ δ : ℝ → X} {s t : ℝ} (h : EqOn γ δ (Icc s t)) (hst : s ≤ t) :
    IsDirectedGeodesic e γ s t ↔ IsDirectedGeodesic e δ s t := by
  rw [TauCeti.isDirectedGeodesic_iff, TauCeti.isDirectedGeodesic_iff, h.directedPathLength_eq,
    h (left_mem_Icc.mpr hst), h (right_mem_Icc.mpr hst)]

/-- A lower bound for directed path length is exactly a lower bound for every admissible
partition sum. -/
theorem le_directedPathLength_iff {X : Type*} {e : X × ℝ → X × ℝ → EReal}
    {γ : ℝ → X} {s t : ℝ} {a : EReal} : a ≤ directedPathLength e γ s t ↔
      ∀ (n : ℕ) (τ : Fin (n + 2) → ℝ), StrictMono τ → τ 0 = s →
        τ (Fin.last (n + 1)) = t → a ≤
          ∑ i : Fin (n + 1), e (γ (τ i.castSucc), τ i.castSucc) (γ (τ i.succ), τ i.succ) := by
  simp only [directedPathLength_def, le_iInf_iff]

/-- Any admissible partition gives an upper bound on the directed path length. -/
theorem directedPathLength_le_sum {X : Type*} {e : X × ℝ → X × ℝ → EReal}
    {γ : ℝ → X} {s t : ℝ} {n : ℕ} {τ : Fin (n + 2) → ℝ}
    (hτ : StrictMono τ) (hs : τ 0 = s) (ht : τ (Fin.last (n + 1)) = t) :
    directedPathLength e γ s t ≤
      ∑ i : Fin (n + 1), e (γ (τ i.castSucc), τ i.castSucc) (γ (τ i.succ), τ i.succ) := by
  rw [directedPathLength_def]
  exact iInf_le_of_le n (iInf_le_of_le τ (iInf_le_of_le hτ (iInf_le_of_le hs (iInf_le _ ht))))

/-- For `s < t`, using the partition with just the two endpoints bounds length by the endpoint
value. -/
theorem directedPathLength_le {X : Type*} (e : X × ℝ → X × ℝ → EReal)
    (γ : ℝ → X) {s t : ℝ} (hst : s < t) :
    directedPathLength e γ s t ≤ e (γ s, s) (γ t, t) := by
  have hm : StrictMono (![s, t] : Fin 2 → ℝ) := strictMono_vecEmpty.vecCons hst
  simpa using (directedPathLength_le_sum (e := e) (γ := γ) (n := 0) (τ := ![s, t]) hm rfl rfl)

/-- Under the reverse triangle inequality and for `s < t`, a path is a geodesic precisely when every
partition realizes the endpoint value. No continuity or finiteness is required. -/
theorem isDirectedGeodesic_iff_forall_sum_eq {X : Type*} {e : X × ℝ → X × ℝ → EReal}
    (h : ∀ x y z, e x y + e y z ≤ e x z) {γ : ℝ → X} {s t : ℝ} (hst : s < t) :
    IsDirectedGeodesic e γ s t ↔
      ∀ (n : ℕ) (τ : Fin (n + 2) → ℝ), StrictMono τ → τ 0 = s →
        τ (Fin.last (n + 1)) = t →
          ∑ i : Fin (n + 1), e (γ (τ i.castSucc), τ i.castSucc) (γ (τ i.succ), τ i.succ) =
            e (γ s, s) (γ t, t) := by
  rw [isDirectedGeodesic_iff]
  constructor
  · intro hg n τ hτ hs ht
    refine le_antisymm ?_ (hg ▸ directedPathLength_le_sum hτ hs ht)
    simpa only [hs, ht] using
      Fin.sum_le_of_reverse_triangle h (fun i ↦ (γ (τ i), τ i))
  · intro hp
    exact le_antisymm (directedPathLength_le _ _ hst)
      (le_directedPathLength_iff.mpr fun n τ hτ hs ht ↦ (hp n τ hτ hs ht).ge)

/-- For `s < t`, every path is geodesic for differences of a real potential on space-time.
The increments telescope along any partition. Taking the time coordinate as the
potential gives the elapsed time between the endpoints. -/
theorem isDirectedGeodesic_sub {X : Type*} (u : X × ℝ → ℝ) (γ : ℝ → X)
    {s t : ℝ} (hst : s < t) :
    IsDirectedGeodesic (fun p q ↦ ↑(u q - u p)) γ s t := by
  refine le_antisymm (directedPathLength_le _ _ hst) (le_directedPathLength_iff.mpr ?_)
  intro n τ _ hs ht
  rw [← EReal.coe_finsetSum]
  have h := Fin.sum_univ_succ_sub_castSucc (fun i ↦ u (γ (τ i), τ i))
  rw [hs, ht] at h
  exact le_of_eq (congrArg (fun r : ℝ ↦ (r : EReal)) h.symm)

/-- For an increasing time partition, the Dirichlet sum equals the endpoint value exactly
when all spatial increments are proportional to their time increments. -/
theorem sum_dirichletMetric_eq_iff {n : ℕ} {τ : Fin (n + 2) → ℝ} (hτ : StrictMono τ)
    (γ : ℝ → ℝ) :
    (∑ i : Fin (n + 1), dirichletMetric (γ (τ i.castSucc), τ i.castSucc)
      (γ (τ i.succ), τ i.succ)) =
      dirichletMetric (γ (τ 0), τ 0) (γ (τ (Fin.last (n + 1))), τ (Fin.last (n + 1))) ↔
      ∃ c : ℝ, ∀ i : Fin (n + 1),
        γ (τ i.succ) - γ (τ i.castSucc) = c * (τ i.succ - τ i.castSucc) := by
  have hstep (i : Fin (n + 1)) : τ i.castSucc < τ i.succ := hτ Fin.castSucc_lt_succ
  have hend : τ 0 < τ (Fin.last (n + 1)) := hτ Fin.last_pos'
  have hcost (i : Fin (n + 1)) :
      dirichletMetric (γ (τ i.castSucc), τ i.castSucc) (γ (τ i.succ), τ i.succ) =
        ((-((γ (τ i.succ) - γ (τ i.castSucc)) ^ 2 / (τ i.succ - τ i.castSucc)) : ℝ) : EReal) :=
    dirichletMetric_of_lt (hstep i)
  simp only [hcost, dirichletMetric_of_lt (p := (γ (τ 0), τ 0))
    (q := (γ (τ (Fin.last (n + 1))), τ (Fin.last (n + 1)))) hend]
  rw [← EReal.coe_finsetSum, EReal.coe_eq_coe_iff, Finset.sum_neg_distrib, neg_inj]
  rw [eq_comm]
  have hsum : (∑ i : Fin (n + 1), (γ (τ i.succ) - γ (τ i.castSucc))) =
      γ (τ (Fin.last (n + 1))) - γ (τ 0) :=
    Fin.sum_univ_succ_sub_castSucc (γ ∘ τ)
  simpa only [hsum, Fin.sum_univ_succ_sub_castSucc, Finset.mem_univ, true_implies] using
    (sq_sum_div_eq_sum_sq_div_iff (s := Finset.univ)
      (a := fun i : Fin (n + 1) ↦ γ (τ i.succ) - γ (τ i.castSucc))
      (b := fun i : Fin (n + 1) ↦ τ i.succ - τ i.castSucc)
      (fun i _ ↦ sub_pos.mpr (hstep i)))

/-- For `s < t`, the geodesics of the Dirichlet metric are precisely the paths affine on the time
interval. -/
theorem isDirectedGeodesic_dirichletMetric_iff {γ : ℝ → ℝ} {s t : ℝ} (hst : s < t) :
    IsDirectedGeodesic dirichletMetric γ s t ↔
      ∀ r ∈ Icc s t, γ r = γ s + (r - s) / (t - s) * (γ t - γ s) := by
  rw [isDirectedGeodesic_iff_forall_sum_eq isNegativeDirectedMetric_dirichletMetric.triangle hst]
  constructor
  · intro hg r hr
    rcases eq_or_lt_of_le hr.1 with rfl | hsr
    · simp
    rcases eq_or_lt_of_le hr.2 with rfl | hrt
    · field_simp [sub_ne_zero.mpr hst.ne']
      ring
    have hm : StrictMono (![s, r, t] : Fin 3 → ℝ) :=
      (strictMono_vecEmpty.vecCons hrt).vecCons hsr
    obtain ⟨c, hc⟩ := (sum_dirichletMetric_eq_iff hm γ).mp (hg 1 ![s, r, t] hm rfl rfl)
    have h₀ : γ r - γ s = c * (r - s) := hc 0
    have h₁ : γ t - γ r = c * (t - r) := hc 1
    have h₂ : γ t - γ s = c * (t - s) := by linear_combination h₀ + h₁
    rw [h₂]
    field_simp [sub_ne_zero.mpr hst.ne']
    linear_combination h₀
  · intro hγ n τ hτ hs ht
    have hmem := hτ.monotone.mem_Icc_of_map_zero_of_map_last hs ht
    have heq := (sum_dirichletMetric_eq_iff hτ γ).mpr
      ⟨(γ t - γ s) / (t - s), fun i ↦ by
        rw [hγ _ (hmem i.succ), hγ _ (hmem i.castSucc)]
        ring⟩
    rw [hs, ht] at heq
    exact heq

end TauCeti
