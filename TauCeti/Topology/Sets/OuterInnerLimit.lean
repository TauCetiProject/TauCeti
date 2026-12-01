/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Topology.ClusterPt
public import TauCeti.Topology.Sets.KuratowskiLimit

/-!
# Outer and inner limits of sequences of sets

For a sequence of sets `C : ℕ → Set X` in a topological space, the *outer limit* is the set of
points every neighbourhood of which meets `C n` for infinitely many `n`, and the *inner limit* is
the set of points every neighbourhood of which meets `C n` for all large `n`. The sequence
converges to `D` in the Painlevé–Kuratowski sense, `TauCeti.IsKuratowskiLimit atTop C D`, exactly
when the outer limit lies in `D` and `D` in the inner limit (`TauCeti.isKuratowskiLimit_atTop_iff`);
since the inner limit always lies in the outer limit, both limits are then `D`.

This is the convergence of sets under which variational analysis takes its limits: epigraphs
of functions (epi-convergence), graphs of set-valued maps such as subdifferentials (graphical
convergence), and regular normals (limiting normal cones) are all compared through outer and inner
limits. The limits are defined through neighbourhoods, so that they make sense in every
topological space; in a space where the neighbourhoods of the point are countably generated they
are described by sequences, which is the form in which Rockafellar and Wets define them in `ℝⁿ`.

Mathlib's ω-limit `omegaLimit atTop ϕ s` of a sequence of maps is the outer limit of the images
`ϕ n '' s` (compare `mem_omegaLimit_iff_frequently₂`); here the sets `C n` are arbitrary, possibly
empty, and need not be images of one set.

## Main definitions

* `TauCeti.outerLimit C` and `TauCeti.innerLimit C`: the outer and inner limits of `C`.

## Main results

* `TauCeti.outerLimit_eq_iInter_closure_iUnion`: the outer limit is
  `⋂ N, closure (⋃ n ≥ N, C n)`.
* `TauCeti.isClosed_outerLimit`, `TauCeti.isClosed_innerLimit`: both limits are closed.
* `TauCeti.innerLimit_subset_outerLimit`: the inner limit lies in the outer limit.
* `TauCeti.outerLimit_closure`, `TauCeti.innerLimit_closure`: neither limit changes when every
  `C n` is replaced by its closure.
* `TauCeti.mem_outerLimit_iff_exists_seq`, `TauCeti.mem_innerLimit_iff_exists_seq`: when the
  neighbourhood filter of `x` is countably generated, `x` is in the outer limit exactly when it is
  the limit of points `u k ∈ C (φ k)` along a strictly increasing `φ`, and in the inner limit
  exactly when it is the limit of points `u n ∈ C n` for all large `n`.
* `TauCeti.isKuratowskiLimit_atTop_iff`, `TauCeti.IsKuratowskiLimit.outerLimit_eq`,
  `TauCeti.IsKuratowskiLimit.innerLimit_eq`: a sequence converges to `D` in the sense of
  Kuratowski exactly when its outer limit lies in `D` and `D` in its inner limit, and then both
  limits equal `D`.
* `Monotone.isKuratowskiLimit_closure_iUnion`, `Antitone.isKuratowskiLimit_iInter_closure`: an
  increasing sequence of sets converges to the closure of its union, and a decreasing one to the
  intersection of the closures.

Closedness and uniqueness of the limit, its stability under subsequences, and the compactness
of the convergence in second-countable spaces are proved for `TauCeti.IsKuratowskiLimit` in
`TauCeti.Topology.Sets.KuratowskiLimit`.

## References

* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren 317, Springer, 1998,
  Chapter 4: Definition 4.1 (p. 109), Exercise 4.3 (p. 111) and Proposition 4.4 (p. 111).
-/

public section

open Filter Set Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] {C C' : ℕ → Set X} {D : Set X} {x : X}

/-- The *outer limit* of a sequence of sets: the points every neighbourhood of which meets `C n`
for infinitely many `n`. -/
def outerLimit (C : ℕ → Set X) : Set X :=
  {x | ∀ U ∈ 𝓝 x, ∃ᶠ n in atTop, (C n ∩ U).Nonempty}

/-- The *inner limit* of a sequence of sets: the points every neighbourhood of which meets `C n`
for all large `n`. -/
def innerLimit (C : ℕ → Set X) : Set X :=
  {x | ∀ U ∈ 𝓝 x, ∀ᶠ n in atTop, (C n ∩ U).Nonempty}

theorem mem_outerLimit_iff : x ∈ outerLimit C ↔ ∀ U ∈ 𝓝 x, ∃ᶠ n in atTop, (C n ∩ U).Nonempty :=
  Iff.rfl

theorem mem_innerLimit_iff : x ∈ innerLimit C ↔ ∀ U ∈ 𝓝 x, ∀ᶠ n in atTop, (C n ∩ U).Nonempty :=
  Iff.rfl

/-- Membership in the outer limit may be tested on any basis of the neighbourhood filter. -/
theorem _root_.Filter.HasBasis.mem_outerLimit_iff {ι : Sort*} {p : ι → Prop} {s : ι → Set X}
    (h : (𝓝 x).HasBasis p s) :
    x ∈ outerLimit C ↔ ∀ i, p i → ∃ᶠ n in atTop, (C n ∩ s i).Nonempty := by
  refine ⟨fun hx i hi => hx _ (h.mem_of_mem hi), fun hx U hU => ?_⟩
  obtain ⟨i, hi, hiU⟩ := h.mem_iff.1 hU
  exact (hx i hi).mono fun _ hn => hn.mono (inter_subset_inter_right _ hiU)

/-- Membership in the inner limit may be tested on any basis of the neighbourhood filter. -/
theorem _root_.Filter.HasBasis.mem_innerLimit_iff {ι : Sort*} {p : ι → Prop} {s : ι → Set X}
    (h : (𝓝 x).HasBasis p s) :
    x ∈ innerLimit C ↔ ∀ i, p i → ∀ᶠ n in atTop, (C n ∩ s i).Nonempty := by
  refine ⟨fun hx i hi => hx _ (h.mem_of_mem hi), fun hx U hU => ?_⟩
  obtain ⟨i, hi, hiU⟩ := h.mem_iff.1 hU
  exact (hx i hi).mono fun _ hn => hn.mono (inter_subset_inter_right _ hiU)

/-- The outer limit of `C` is the intersection over `N` of the closures of the tails
`⋃ n ≥ N, C n`. -/
theorem outerLimit_eq_iInter_closure_iUnion (C : ℕ → Set X) :
    outerLimit C = ⋂ N, closure (⋃ n ≥ N, C n) := by
  ext x
  simp only [mem_outerLimit_iff, frequently_atTop, mem_iInter, mem_closure_iff_nhds,
    inter_iUnion₂, nonempty_iUnion, inter_comm _ (C _), exists_prop]
  exact ⟨fun h N U hU => h U hU N, fun h U hU N => h N U hU⟩

theorem isClosed_outerLimit (C : ℕ → Set X) : IsClosed (outerLimit C) := by
  rw [outerLimit_eq_iInter_closure_iUnion]
  exact isClosed_iInter fun _ => isClosed_closure

theorem isClosed_innerLimit (C : ℕ → Set X) : IsClosed (innerLimit C) := by
  refine isClosed_of_closure_subset fun x hx U hU => ?_
  obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.1 hU
  obtain ⟨y, hyV, hy⟩ := mem_closure_iff.1 hx V hVo hxV
  exact (hy V (hVo.mem_nhds hyV)).mono fun _ hn => hn.mono (inter_subset_inter_right _ hVU)

theorem innerLimit_subset_outerLimit (C : ℕ → Set X) : innerLimit C ⊆ outerLimit C :=
  fun _ hx U hU => (hx U hU).frequently

theorem outerLimit_mono (h : ∀ n, C n ⊆ C' n) : outerLimit C ⊆ outerLimit C' :=
  fun _ hx U hU => (hx U hU).mono fun n hn => hn.mono (inter_subset_inter_left _ (h n))

theorem innerLimit_mono (h : ∀ n, C n ⊆ C' n) : innerLimit C ⊆ innerLimit C' :=
  fun _ hx U hU => (hx U hU).mono fun n hn => hn.mono (inter_subset_inter_left _ (h n))

/-- The outer limit does not change when every set is replaced by its closure. -/
@[simp]
theorem outerLimit_closure (C : ℕ → Set X) :
    outerLimit (fun n => closure (C n)) = outerLimit C := by
  ext x
  simp only [(nhds_basis_opens x).mem_outerLimit_iff, and_imp]
  exact forall₂_congr fun U _ => forall_congr' fun hU => by
    simp only [closure_inter_open_nonempty_iff hU]

/-- The inner limit does not change when every set is replaced by its closure. -/
@[simp]
theorem innerLimit_closure (C : ℕ → Set X) :
    innerLimit (fun n => closure (C n)) = innerLimit C := by
  ext x
  simp only [(nhds_basis_opens x).mem_innerLimit_iff, and_imp]
  exact forall₂_congr fun U _ => forall_congr' fun hU => by
    simp only [closure_inter_open_nonempty_iff hU]

/-- The outer limit of a constant sequence is the closure of its value. -/
@[simp]
theorem outerLimit_const (s : Set X) : outerLimit (fun _ => s) = closure s := by
  ext x
  simp only [mem_outerLimit_iff, frequently_const, mem_closure_iff_nhds, inter_comm s]

/-- The inner limit of a constant sequence is the closure of its value. -/
@[simp]
theorem innerLimit_const (s : Set X) : innerLimit (fun _ => s) = closure s := by
  ext x
  simp only [mem_innerLimit_iff, eventually_const, mem_closure_iff_nhds, inter_comm s]

/-- Passing to a subsequence can only shrink the outer limit. -/
theorem outerLimit_comp_subset (C : ℕ → Set X) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    outerLimit (C ∘ φ) ⊆ outerLimit C :=
  fun _ hx U hU => hφ.frequently (hx U hU)

/-- Passing to a subsequence can only enlarge the inner limit. -/
theorem innerLimit_subset_innerLimit_comp (C : ℕ → Set X) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) : innerLimit C ⊆ innerLimit (C ∘ φ) :=
  fun _ hx U hU => hφ.eventually (hx U hU)

/-! ### Sequential description -/

/-- The limit of points `u n ∈ C n`, for all large `n`, is in the inner limit of `C`. -/
theorem mem_innerLimit_of_tendsto {u : ℕ → X} (hu : ∀ᶠ n in atTop, u n ∈ C n)
    (hux : Tendsto u atTop (𝓝 x)) : x ∈ innerLimit C :=
  fun _ hU => (hu.and (hux hU)).mono fun n hn => ⟨u n, hn⟩

/-- The limit of points `u k ∈ C (φ k)`, for all large `k`, along a sequence of indices
`φ k → ∞` is in the outer limit of `C`. -/
theorem mem_outerLimit_of_tendsto {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {u : ℕ → X}
    (hu : ∀ᶠ k in atTop, u k ∈ C (φ k)) (hux : Tendsto u atTop (𝓝 x)) : x ∈ outerLimit C :=
  outerLimit_comp_subset C hφ <|
    innerLimit_subset_outerLimit _ (mem_innerLimit_of_tendsto (C := C ∘ φ) hu hux)

/-- **Sequential description of the outer limit.** When the neighbourhood filter of `x` is
countably generated, `x` is in the outer limit of `C` exactly when it is the limit of points
`u k ∈ C (φ k)` along a strictly increasing `φ`. -/
theorem mem_outerLimit_iff_exists_seq [(𝓝 x).IsCountablyGenerated] :
    x ∈ outerLimit C ↔ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ u : ℕ → X, (∀ k, u k ∈ C (φ k)) ∧ Tendsto u atTop (𝓝 x) := by
  refine ⟨fun hx => ?_, fun ⟨φ, hφ, u, hu, hux⟩ =>
    mem_outerLimit_of_tendsto hφ.tendsto_atTop (.of_forall hu) hux⟩
  obtain ⟨U, hU⟩ := (𝓝 x).exists_antitone_basis
  obtain ⟨φ, hφ, hφU⟩ := extraction_forall_of_frequently fun k => hx (U k) (hU.mem k)
  choose u hu using hφU
  exact ⟨φ, hφ, u, fun k => (hu k).1, hU.tendsto fun k => (hu k).2⟩

/-- **Sequential description of the inner limit.** When the neighbourhood filter of `x` is
countably generated, `x` is in the inner limit of `C` exactly when it is the limit of points
`u n ∈ C n` for all large `n`. -/
theorem mem_innerLimit_iff_exists_seq [(𝓝 x).IsCountablyGenerated] :
    x ∈ innerLimit C ↔ ∃ u : ℕ → X, (∀ᶠ n in atTop, u n ∈ C n) ∧ Tendsto u atTop (𝓝 x) := by
  refine ⟨fun hx => ?_, fun ⟨u, hu, hux⟩ => mem_innerLimit_of_tendsto hu hux⟩
  classical
  obtain ⟨U, hU⟩ := (𝓝 x).exists_antitone_basis
  have hev (k : ℕ) : ∀ᶠ n in atTop, (C n ∩ U k).Nonempty := hx _ (hU.mem k)
  -- As in `LowerHemicontinuousAt.exists_seq_tendsto`: `m n` is the largest `k ≤ n` for which
  -- `C n` meets `U k`, and `u n` is a point of `C n ∩ U (m n)`; then `m n → ∞`, so `u n → x`.
  let m : ℕ → ℕ := fun n => Nat.findGreatest (fun k => (C n ∩ U k).Nonempty) n
  have hm {n k : ℕ} (hkn : k ≤ n) (hk : (C n ∩ U k).Nonempty) : (C n ∩ U (m n)).Nonempty :=
    Nat.findGreatest_spec (P := fun k => (C n ∩ U k).Nonempty) hkn hk
  let u : ℕ → X := fun n => if h : (C n ∩ U (m n)).Nonempty then h.some else x
  have hu {n : ℕ} (h : (C n ∩ U (m n)).Nonempty) : u n ∈ C n ∩ U (m n) := by
    simpa only [u, dite_eq_left h] using h.some_mem
  refine ⟨u, (hev 0).mono fun n hn => (hu (hm n.zero_le hn)).1,
    hU.toHasBasis.tendsto_right_iff.2 fun k _ => ?_⟩
  filter_upwards [hev k, eventually_ge_atTop k] with n hk hkn
  exact hU.antitone (Nat.le_findGreatest hkn hk) (hu (hm hkn hk)).2

/-! ### Kuratowski convergence through outer and inner limits -/

/-- A Kuratowski limit of a sequence of sets is its outer limit. -/
theorem IsKuratowskiLimit.outerLimit_eq (h : IsKuratowskiLimit atTop C D) : outerLimit C = D :=
  (Set.ext fun _ => h.mem_iff_frequently).symm

/-- A Kuratowski limit of a sequence of sets is its inner limit. -/
theorem IsKuratowskiLimit.innerLimit_eq (h : IsKuratowskiLimit atTop C D) : innerLimit C = D :=
  (Set.ext fun _ => h.mem_iff_eventually).symm

/-- A sequence of sets converges to `D` in the sense of Kuratowski exactly when its outer limit is
contained in `D` and `D` in its inner limit. -/
theorem isKuratowskiLimit_atTop_iff :
    IsKuratowskiLimit atTop C D ↔ outerLimit C ⊆ D ∧ D ⊆ innerLimit C := by
  refine ⟨fun h => ⟨h.outerLimit_eq.subset, h.innerLimit_eq.symm.subset⟩,
    fun ⟨hout, hin⟩ => ⟨fun x hx => hin hx, fun x hx => ?_⟩⟩
  obtain ⟨U, hU, hCU⟩ : ∃ U ∈ 𝓝 x, ∀ᶠ n in atTop, ¬(C n ∩ U).Nonempty := by
    simpa only [mem_outerLimit_iff, not_forall, not_frequently, exists_prop] using
      mt (@hout x) hx
  exact ⟨U, hU, hCU.mono fun _ hn => disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hn)⟩

/-- A sequence of sets converges to `D` exactly when its outer and inner limits are both `D`. -/
theorem isKuratowskiLimit_atTop_iff_outerLimit_eq_and_innerLimit_eq :
    IsKuratowskiLimit atTop C D ↔ outerLimit C = D ∧ innerLimit C = D :=
  ⟨fun h => ⟨h.outerLimit_eq, h.innerLimit_eq⟩,
    fun h => isKuratowskiLimit_atTop_iff.2 ⟨h.1.subset, h.2.symm.subset⟩⟩

/-- A sequence of sets converges, necessarily to its inner limit, exactly when its outer limit is
contained in its inner limit. -/
theorem isKuratowskiLimit_innerLimit_iff :
    IsKuratowskiLimit atTop C (innerLimit C) ↔ outerLimit C ⊆ innerLimit C := by
  simp only [isKuratowskiLimit_atTop_iff, subset_rfl, and_true]

/-- Kuratowski convergence of a sequence of sets does not change when every set is replaced by
its closure. -/
@[simp]
theorem isKuratowskiLimit_closure_iff :
    IsKuratowskiLimit atTop (fun n => closure (C n)) D ↔ IsKuratowskiLimit atTop C D := by
  simp only [isKuratowskiLimit_atTop_iff, outerLimit_closure, innerLimit_closure]

/-! ### Monotone sequences -/

/-- An increasing sequence of sets converges to the closure of its union. -/
theorem _root_.Monotone.isKuratowskiLimit_closure_iUnion (hC : Monotone C) :
    IsKuratowskiLimit atTop C (closure (⋃ n, C n)) := by
  refine isKuratowskiLimit_atTop_iff.2
    ⟨fun x hx => mem_closure_iff_nhds.2 fun U hU => ?_, fun x hx U hU => ?_⟩
  · obtain ⟨n, y, hy⟩ := (hx U hU).exists
    exact ⟨y, hy.2, mem_iUnion.2 ⟨n, hy.1⟩⟩
  · obtain ⟨y, hyU, hy⟩ := mem_closure_iff_nhds.1 hx U hU
    obtain ⟨m, hm⟩ := mem_iUnion.1 hy
    exact eventually_atTop.2 ⟨m, fun n hn => ⟨y, hC hn hm, hyU⟩⟩

/-- A decreasing sequence of sets converges to the intersection of the closures of its terms. -/
theorem _root_.Antitone.isKuratowskiLimit_iInter_closure (hC : Antitone C) :
    IsKuratowskiLimit atTop C (⋂ n, closure (C n)) := by
  refine isKuratowskiLimit_atTop_iff.2 ⟨fun x hx => mem_iInter.2 fun m =>
    mem_closure_iff_nhds.2 fun U hU => ?_, fun x hx U hU => .of_forall fun n => ?_⟩
  · obtain ⟨n, hmn, y, hy⟩ := frequently_atTop.1 (hx U hU) m
    exact ⟨y, hy.2, hC hmn hy.1⟩
  · obtain ⟨y, hyU, hy⟩ := mem_closure_iff_nhds.1 (mem_iInter.1 hx n) U hU
    exact ⟨y, hy, hyU⟩

end TauCeti
