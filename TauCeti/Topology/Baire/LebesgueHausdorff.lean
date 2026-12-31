/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Separation.GDelta
public import Mathlib.Topology.Semicontinuity.Defs
public import TauCeti.Topology.Baire.BaireOne
import Mathlib.Topology.GDelta.MetrizableSpace
import TauCeti.Topology.Semicontinuity.KatetovTong

/-!
# The Lebesgue–Hausdorff theorem

A real function on a normal space is of the first Baire class if and only if the preimage of every
closed set is a `G_δ` (`TauCeti.isBaireOne_iff_isGδ_preimage`). In particular this holds on every
metrizable space.

One direction needs nothing of the domain: for a function of the first Baire class from any
topological space to a perfectly normal space, for example a metrizable one, the preimages of closed
sets are `G_δ` sets (`TauCeti.IsBaireOne.isGδ_preimage`).

For the other direction it suffices that the preimages of closed half-lines are `G_δ` sets
(`TauCeti.isBaireOne_of_isGδ_preimage_Iic_of_Ici`). For every rational `q`, `{q < f}` is then a
countable union of closed sets, so `f` is the limit of an increasing sequence of upper
semicontinuous functions `φ n` (`TauCeti.exists_monotone_upperSemicontinuous_tendsto`), and by
symmetry of a decreasing sequence of lower semicontinuous functions `ψ n`. As `φ n ≤ f ≤ ψ n`, the
Katětov–Tong theorem gives a continuous function between `φ n` and `ψ n`, and these functions
converge to `f`. This differs from the proof of Kechris, which approximates `f` uniformly by
functions with finitely many values.

## References

* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156, Springer,
  1995, Theorem (24.10), p. 192, for separable metrizable spaces.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

/-- The preimage of a closed set under a function of the first Baire class into a perfectly normal
space is a `G_δ`. No hypothesis on the domain is needed. -/
theorem IsBaireOne.isGδ_preimage {Y : Type*} [TopologicalSpace Y] [PerfectlyNormalSpace Y]
    {f : X → Y} (hf : IsBaireOne f) {s : Set Y} (hs : IsClosed s) : IsGδ (f ⁻¹' s) := by
  obtain ⟨g, hg, hlim⟩ := isBaireOne_iff.1 hf
  obtain ⟨V, hV, rfl⟩ := hs.isGδ.eq_iInter_nat
  choose U hU hsU hUV using fun k ↦ normal_exists_closure_subset hs (hV k) (iInter_subset V k)
  -- `f x` lies in all `V k` iff for each `k`, `g m x` lies in `U k` for infinitely many `m`
  have key : f ⁻¹' ⋂ k, V k = ⋂ k, ⋂ n, ⋃ m ≥ n, g m ⁻¹' U k := by
    ext x
    simp only [mem_iInter, mem_iUnion, mem_preimage, exists_prop]
    refine ⟨fun hx k ↦ frequently_atTop.1 (((hlim x).eventually_mem
      ((hU k).mem_nhds (hsU k (mem_iInter.2 hx)))).frequently), fun hx k ↦ hUV k ?_⟩
    exact mem_closure_of_frequently_of_tendsto (frequently_atTop.2 (hx k)) (hlim x)
  rw [key]
  exact .iInter fun k ↦ .iInter fun n ↦ (isOpen_iUnion fun m ↦ isOpen_iUnion fun _ ↦
    (hU k).preimage (hg m)).isGδ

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
  -- the largest function that is `φ₀` off `K i` and at least `q i` on `K i`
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

/-- A real function on a normal space is of the first Baire class if the preimages of the closed
half-lines are `G_δ` sets. -/
theorem isBaireOne_of_isGδ_preimage_Iic_of_Ici [NormalSpace X] {f : X → ℝ}
    (hIic : ∀ c, IsGδ (f ⁻¹' Iic c)) (hIci : ∀ c, IsGδ (f ⁻¹' Ici c)) : IsBaireOne f := by
  obtain ⟨φ, hφm, hφ, hφlim⟩ := exists_monotone_upperSemicontinuous_tendsto hIic
  obtain ⟨ψ, hψm, hψ, hψlim⟩ := exists_monotone_upperSemicontinuous_tendsto (f := -f)
    fun c ↦ by simpa [preimage, Iic, Ici, neg_le] using hIci (-c)
  -- a continuous function between `φ n ≤ f` and `-ψ n ≥ f`
  have hle (n : ℕ) : φ n ≤ -ψ n := fun x ↦
    ((hφm.apply₂ x).ge_of_tendsto (hφlim x) n).trans
      (le_neg.1 ((hψm.apply₂ x).ge_of_tendsto (hψlim x) n))
  choose g hφg hgψ using fun n ↦ (hφ n).exists_continuousMap_between
    (continuous_neg.comp_upperSemicontinuous_antitone (hψ n) fun _ _ h ↦ neg_le_neg h) (hle n)
  refine isBaireOne_iff.2 ⟨fun n ↦ g n, fun n ↦ (g n).continuous, fun x ↦ ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (hφlim x) (by simpa using (hψlim x).neg)
    (fun n ↦ hφg n x) (fun n ↦ hgψ n x)

/-- **The Lebesgue–Hausdorff theorem.** A real function on a normal space, for example on a
metrizable space, is of the first Baire class if and only if the preimage of every closed set is a
`G_δ`. -/
theorem isBaireOne_iff_isGδ_preimage [NormalSpace X] {f : X → ℝ} :
    IsBaireOne f ↔ ∀ s : Set ℝ, IsClosed s → IsGδ (f ⁻¹' s) :=
  ⟨fun hf _ hs ↦ hf.isGδ_preimage hs, fun hf ↦ isBaireOne_of_isGδ_preimage_Iic_of_Ici
    (fun _ ↦ hf _ isClosed_Iic) fun _ ↦ hf _ isClosed_Ici⟩

end TauCeti
