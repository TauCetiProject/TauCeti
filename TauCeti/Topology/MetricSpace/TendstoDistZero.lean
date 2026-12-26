/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Compactness.Compact

import TauCeti.Topology.Compactness.Compact

/-!
# Families whose distances tend to zero

`TauCeti.TendstoDistZero` relates families of points in varying pseudometric spaces when their
distances tend to zero along a filter. This equivalence relation is used to identify families
in metric limit constructions. Along an ultrafilter, unrelated families are eventually separated
by a positive distance. A family in the images of one compact parameter set under uniformly
Lipschitz maps is asymptotic to the images of a single parameter.
-/

public section

open Filter Metric Set
open scoped Topology

namespace TauCeti

section TendstoDistZero

variable {ι : Type*} {M : ι → Type*} [∀ i, PseudoMetricSpace (M i)] {l : Filter ι}
  {x y z : ∀ i, M i}

/-- Two families of points in a family of metric spaces are asymptotic along a filter if their
distances tend to zero. -/
def TendstoDistZero (l : Filter ι) (x z : ∀ i, M i) : Prop :=
  Tendsto (fun i ↦ dist (x i) (z i)) l (𝓝 0)

theorem tendstoDistZero_def :
    TendstoDistZero l x z ↔ Tendsto (fun i ↦ dist (x i) (z i)) l (𝓝 0) := (Iff.rfl)

theorem tendstoDistZero_iff : TendstoDistZero l x z ↔ ∀ ε > 0, ∀ᶠ i in l, dist (x i) (z i) < ε := by
  rw [TendstoDistZero, Metric.tendsto_nhds]
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]

@[refl]
theorem TendstoDistZero.refl (l : Filter ι) (x : ∀ i, M i) : TendstoDistZero l x x := by
  simp only [TendstoDistZero, dist_self, tendsto_const_nhds]

@[symm]
theorem TendstoDistZero.symm (h : TendstoDistZero l x z) : TendstoDistZero l z x := by
  simpa only [TendstoDistZero, dist_comm] using h

@[trans]
theorem TendstoDistZero.trans (h₁ : TendstoDistZero l x y) (h₂ : TendstoDistZero l y z) :
    TendstoDistZero l x z :=
  squeeze_zero (fun _ ↦ dist_nonneg) (fun i ↦ dist_triangle (x i) (y i) (z i))
    (by simpa only [add_zero] using h₁.add h₂)

/-- Having distances tending to zero along a filter is an equivalence relation on families of
points. -/
theorem TendstoDistZero.equivalence (l : Filter ι) :
    Equivalence (TendstoDistZero (M := M) l) :=
  ⟨.refl l, .symm, .trans⟩

/-- Families which eventually coincide are asymptotic. -/
theorem TendstoDistZero.of_eventually_eq (h : ∀ᶠ i in l, x i = z i) : TendstoDistZero l x z :=
  tendsto_const_nhds.congr' (h.mono fun i hi ↦ by simp only [hi, dist_self])

/-- Two families which are not asymptotic along an ultrafilter are eventually separated. -/
theorem exists_eventually_le_dist_of_not_tendstoDistZero {𝒰 : Ultrafilter ι}
    (h : ¬TendstoDistZero 𝒰 x z) : ∃ ε > 0, ∀ᶠ i in 𝒰, ε ≤ dist (x i) (z i) := by
  rw [tendstoDistZero_iff] at h
  push Not at h
  exact h

end TendstoDistZero

/-- If a family of points lies eventually in images of one compact parameter set under
uniformly Lipschitz maps, it is asymptotic to the family obtained from a single parameter. -/
theorem _root_.IsCompact.exists_tendstoDistZero_of_eventually_mem_image
    {ι X : Type*} [PseudoMetricSpace X] {𝒰 : Ultrafilter ι}
    {M : ι → Type*} [∀ i, PseudoMetricSpace (M i)] {s : Set X} (hs : IsCompact s)
    {P : (i : ι) → X → M i} {C : ℝ}
    (hP : ∀ᶠ i in 𝒰, ∀ x ∈ s, ∀ y ∈ s, dist (P i x) (P i y) ≤ C * dist x y)
    {z : (i : ι) → M i} (hz : ∀ᶠ i in 𝒰, z i ∈ P i '' s) :
    ∃ x ∈ s, TendstoDistZero 𝒰 z (fun i ↦ P i x) := by
  obtain ⟨w, hw⟩ := Filter.Eventually.choice (r := fun i x ↦ x ∈ s ∧ P i x = z i) hz
  obtain ⟨x, hx, hlim⟩ := hs.exists_tendsto_of_eventually_mem (hw.mono fun _ hi ↦ hi.1)
  have hdist : Tendsto (fun i ↦ C * dist (w i) x) 𝒰 (𝓝 0) := by
    simpa only [dist_self, mul_zero] using (hlim.dist (tendsto_const_nhds (x := x))).const_mul C
  refine ⟨x, hx, tendstoDistZero_def.2 (squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
    ?_ hdist)⟩
  filter_upwards [hP, hw] with i hi hwi
  rw [← hwi.2]
  exact hi _ hwi.1 _ hx

end TauCeti
