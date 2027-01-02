/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Order.PartialSups
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Upper semicontinuous approximation from Gδ sublevel sets

On any topological space, a real function `f` whose sublevel sets `{x | f x ≤ c}` are all `Gδ`
is the pointwise limit of an increasing sequence of upper semicontinuous functions
(`TauCeti.exists_monotone_upperSemicontinuous_tendsto`). The proof writes each strict rational
superlevel set as a countable union of closed sets.

Applying this result to `f` and `-f` gives approximations from below and above. On a normal
space, the Katětov–Tong theorem inserts a continuous function between each pair, proving the
converse direction of the Lebesgue–Hausdorff theorem.
-/

public section

open Filter Set Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

/-- If the closed sets `K i` cover `X` and `q i < f` on `K i`, then `f` has an upper semicontinuous
minorant: at `x` its value is the minimum of `q 0, …, q n`, where `n` is the first index with
`x ∈ K n`. -/
private theorem exists_upperSemicontinuous_le {f : X → ℝ} {K : ℕ → Set X} (hK : ∀ i, IsClosed (K i))
    (hcov : ∀ x, ∃ i, x ∈ K i) {q : ℕ → ℝ} (hq : ∀ i, ∀ x ∈ K i, q i < f x) :
    ∃ φ : X → ℝ, UpperSemicontinuous φ ∧ φ ≤ f := by
  classical
  refine ⟨fun x ↦ -partialSups (-q) (Nat.find (hcov x)), fun x c hc ↦ ?_, fun x ↦ ?_⟩
  · -- near `x` the first index is at least that of `x`
    have hopen : IsOpen (⋂ i ∈ Finset.range (Nat.find (hcov x)), (K i)ᶜ) :=
      isOpen_biInter_finset fun i _ ↦ (hK i).isOpen_compl
    filter_upwards [hopen.mem_nhds (mem_iInter₂.2 fun i hi ↦
      Nat.find_min (hcov x) (Finset.mem_range.1 hi))] with y hy
    refine (neg_le_neg ((partialSups (-q)).monotone (not_lt.1 fun h ↦ ?_))).trans_lt hc
    exact mem_iInter₂.1 hy _ (Finset.mem_range.2 h) (Nat.find_spec (hcov y))
  · exact (neg_le.1 (le_partialSups (-q) (Nat.find (hcov x)))).trans
      (hq _ x (Nat.find_spec (hcov x))).le

/-- A real function `f` with `G_δ` sublevel sets `{f ≤ c}` is the pointwise limit of an increasing
sequence of upper semicontinuous functions. -/
theorem exists_monotone_upperSemicontinuous_tendsto {f : X → ℝ}
    (hf : ∀ c, IsGδ (f ⁻¹' Iic c)) : ∃ φ : ℕ → X → ℝ, Monotone φ ∧
      (∀ n, UpperSemicontinuous (φ n)) ∧ ∀ x, Tendsto (fun n ↦ φ n x) atTop (𝓝 (f x)) := by
  classical
  -- closed sets `K i` with `q i < f` on `K i`, such that the `K i` with `q i = r` cover `{r < f}`
  choose V hV hVf using fun c ↦ (hf c).eq_iInter_nat
  obtain ⟨e, he⟩ := exists_surjective_nat (ℚ × ℕ)
  let q (i : ℕ) : ℝ := (e i).1
  let K (i : ℕ) : Set X := (V (q i) (e i).2)ᶜ
  have hK (i : ℕ) : IsClosed (K i) := (hV _ _).isClosed_compl
  have hq (i : ℕ) (x : X) (hx : x ∈ K i) : q i < f x :=
    not_le.1 fun h ↦ hx (mem_iInter.1 ((hVf (q i)).subset h) _)
  have hex {x : X} {b : ℝ} (hb : b < f x) : ∃ i, x ∈ K i ∧ b < q i := by
    obtain ⟨r, hbr, hrf⟩ := exists_rat_btwn hb
    obtain ⟨k, hk⟩ := not_forall.1 (mt mem_iInter.2 fun h ↦ not_le.2 hrf ((hVf r).superset h))
    obtain ⟨i, hi⟩ := he (r, k)
    exact ⟨i, by simpa [K, q, hi] using hk, by simpa [q, hi] using hbr⟩
  obtain ⟨φ₀, hφ₀, hφ₀f⟩ := exists_upperSemicontinuous_le hK
    (fun x ↦ (hex (sub_one_lt (f x))).imp fun _ h ↦ h.1) hq
  -- the least function that is at least `φ₀` everywhere and at least `q i` on `K i`
  let T (i : ℕ) (x : X) : ℝ := if x ∈ K i then max (q i) (φ₀ x) else φ₀ x
  have hT (i : ℕ) : UpperSemicontinuous (T i) := fun x c hc ↦ by
    by_cases hx : x ∈ K i
    · simp only [T, hx, ite_true, max_lt_iff] at hc
      filter_upwards [hφ₀ x c hc.2] with y hy
      by_cases hy' : y ∈ K i <;> simp [T, hy', hy, hc.1]
    · simp only [T, hx, ite_false] at hc
      filter_upwards [hφ₀ x c hc, (hK i).isOpen_compl.mem_nhds hx] with y hy hy'
      simpa [T, notMem_of_mem_compl hy'] using hy
  have hTf (i : ℕ) (x : X) : T i x ≤ f x := by
    by_cases hx : x ∈ K i
    · simpa [T, hx] using ⟨(hq i x hx).le, hφ₀f x⟩
    · simpa [T, hx] using hφ₀f x
  refine ⟨partialSups T, (partialSups T).monotone, fun n ↦ ?_, fun x ↦ ?_⟩
  · induction n with
    | zero => simpa using hT 0
    | succ n ih =>
      rw [← Order.succ_eq_add_one, partialSups_succ]
      exact ih.sup (hT _)
  · refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ .of_forall fun n ↦
      (partialSups_le T n f (fun i _ ↦ hTf i) x).trans_lt hb⟩
    obtain ⟨i, hi, hbi⟩ := hex hb
    have hTi : q i ≤ T i x := by simp [T, hi]
    filter_upwards [eventually_ge_atTop i] with n hn
    exact (hbi.trans_le hTi).trans_le (le_partialSups_of_le T hn x)

end TauCeti
