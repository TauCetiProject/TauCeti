/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.SpecialFunctions.Trigonometric.TanHomeomorph
import TauCeti.Topology.UniformSpace.UniformConvergence.Summable

/-!
# The Katětov–Tong insertion theorem

If `φ ≤ ψ` are real functions on a normal space, `φ` upper semicontinuous and `ψ` lower
semicontinuous, then there is a continuous function `g` with `φ ≤ g ≤ ψ`
(`UpperSemicontinuous.exists_continuousMap_between`). For the indicators of a closed set and of an
open set that contains it this is Urysohn's lemma, on which the proof is based.

## The proof

Let `0 ≤ φ ≤ ψ ≤ 1`, and let `n ≥ 1`. For `1 ≤ k ≤ n` let `u k` be a Urysohn function that is `1` on
the closed set `{φ ≥ k/n}` and `0` on the closed set `{ψ ≤ (k - 1)/n}`. Then the mean `h` of
`u 1, …, u n` satisfies `φ - 1/n ≤ h ≤ ψ + 1/n`. Applied again to `max φ (h - 1/n)` and
`min ψ (h + 1/n)`, this gives a better approximation that is close to `h`. The iteration converges
uniformly to a function `g` between `φ` and `ψ`. The general case follows by composition with the
arctangent.

## References

* M. Katětov, *On real-valued functions in topological spaces*, Fund. Math. 38 (1951), 85–91.
* H. Tong, *Some characterizations of normal and perfectly normal spaces*, Duke Math. J. 19 (1952),
  289–292.
-/

public section

open Filter Set
open scoped Topology

variable {X : Type*} [TopologicalSpace X] [NormalSpace X] {φ ψ : X → ℝ}

/-- Insertion up to an error `1/n`: the mean of `n` Urysohn functions. -/
private theorem exists_continuous_sub_le_le_add (hφ : UpperSemicontinuous φ)
    (hψ : LowerSemicontinuous ψ) (h : φ ≤ ψ) (h0 : 0 ≤ φ) (h1 : ψ ≤ 1) {n : ℕ} (hn : 0 < n) :
    ∃ g : X → ℝ, Continuous g ∧ ∀ x, φ x - 1 / n ≤ g x ∧ g x ≤ ψ x + 1 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hdisj (k : ℕ) : Disjoint (ψ ⁻¹' Iic (((k : ℝ) - 1) / n)) (φ ⁻¹' Ici ((k : ℝ) / n)) := by
    refine disjoint_left.2 fun x hx hx' ↦ ?_
    have h2 : (k : ℝ) / n ≤ ((k : ℝ) - 1) / n := (mem_Ici.1 hx').trans ((h x).trans hx)
    rw [div_le_div_iff_of_pos_right hn'] at h2
    linarith
  choose u hu0 hu1 hu using fun k ↦
    exists_continuous_zero_one_of_isClosed (hψ.isClosed_preimage _) (hφ.isClosed_preimage _)
      (hdisj k)
  refine ⟨fun x ↦ (∑ k ∈ Finset.Icc 1 n, u k x) / n, by fun_prop, fun x ↦ ⟨?_, ?_⟩⟩
  · -- the functions `u k` with `k ≤ n φ(x)` have the value `1` at `x`
    have hx0 : 0 ≤ φ x * n := mul_nonneg (h0 x) hn'.le
    have hxn : ⌊φ x * n⌋₊ ≤ n := Nat.floor_le_of_le
      (mul_le_of_le_one_left hn'.le ((h x).trans (h1 x)))
    have hsum : (⌊φ x * n⌋₊ : ℝ) ≤ ∑ k ∈ Finset.Icc 1 n, u k x := by
      calc (⌊φ x * n⌋₊ : ℝ) = ∑ k ∈ Finset.Icc 1 ⌊φ x * n⌋₊, u k x := by
            rw [Finset.sum_congr rfl fun k hk ↦ hu1 k (mem_preimage.2 (mem_Ici.2
              ((div_le_iff₀ hn').2 ((Nat.le_floor_iff hx0).1 (Finset.mem_Icc.1 hk).2))))]
            simp
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hxn)
            fun k _ _ ↦ (hu k x).1
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn']
    linarith [Nat.lt_floor_add_one (φ x * n)]
  · -- the functions `u k` with `k ≥ n ψ(x) + 1` have the value `0` at `x`
    have hsum : ∑ k ∈ Finset.Icc 1 n, u k x ≤ ⌈ψ x * n⌉₊ := by
      calc ∑ k ∈ Finset.Icc 1 n, u k x
          ≤ ∑ k ∈ Finset.Icc 1 n, if k ≤ ⌈ψ x * n⌉₊ then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            split_ifs with hkx
            · exact (hu k x).2
            · refine (hu0 k (mem_preimage.2 (mem_Iic.2 ((le_div_iff₀ hn').2 ?_)))).le
              have h2 : (⌈ψ x * n⌉₊ : ℝ) + 1 ≤ k := by exact_mod_cast not_le.1 hkx
              linarith [Nat.le_ceil (ψ x * n)]
        _ ≤ ⌈ψ x * n⌉₊ := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_one, Nat.cast_le]
            refine (Finset.card_le_card fun k hk ↦ ?_).trans_eq (Nat.card_Icc 1 ⌈ψ x * n⌉₊)
            simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
            exact ⟨hk.1.1, hk.2⟩
    rw [div_le_iff₀ hn', add_mul, one_div_mul_cancel hn'.ne']
    exact hsum.trans (Nat.ceil_lt_add_one (mul_nonneg ((h0 x).trans (h x)) hn'.le)).le

/-- One step of the iteration: a continuous function between `φ` and `ψ` up to an error `ε` has a
continuous function near it that is between `φ` and `ψ` up to an error `ε / 2`. -/
private theorem exists_continuous_refine (hφ : UpperSemicontinuous φ) (hψ : LowerSemicontinuous ψ)
    (h : φ ≤ ψ) (h0 : 0 ≤ φ) (h1 : ψ ≤ 1) {ε : ℝ} (hε : 0 < ε) {g : X → ℝ} (hg : Continuous g)
    (hgε : ∀ x, φ x - ε ≤ g x ∧ g x ≤ ψ x + ε) : ∃ g' : X → ℝ, Continuous g' ∧
      (∀ x, φ x - ε / 2 ≤ g' x ∧ g' x ≤ ψ x + ε / 2) ∧ ∀ x, dist (g x) (g' x) ≤ 2 * ε := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  have hg1 : UpperSemicontinuous fun x ↦ g x - ε := (hg.sub continuous_const).upperSemicontinuous
  have hg2 : LowerSemicontinuous fun x ↦ g x + ε := (hg.add continuous_const).lowerSemicontinuous
  obtain ⟨g', hg', hb⟩ := exists_continuous_sub_le_le_add (n := n + 1) (hφ.sup hg1) (hψ.inf hg2)
    (fun x ↦ sup_le (le_inf (h x) (by linarith [(hgε x).1]))
      (le_inf (by linarith [(hgε x).2]) (by linarith)))
    (fun x ↦ (h0 x).trans le_sup_left) (fun x ↦ inf_le_left.trans (h1 x)) n.succ_pos
  push_cast at hb
  refine ⟨g', hg', fun x ↦ ⟨?_, ?_⟩, fun x ↦ ?_⟩
  · linarith [(hb x).1, le_sup_left (a := φ x) (b := g x - ε)]
  · linarith [(hb x).2, inf_le_left (a := ψ x) (b := g x + ε)]
  · rw [Real.dist_eq, abs_le]
    constructor
    · linarith [(hb x).2, inf_le_right (a := ψ x) (b := g x + ε)]
    · linarith [(hb x).1, le_sup_right (a := φ x) (b := g x - ε)]

/-- The insertion theorem for functions with values in `[0, 1]`. -/
private theorem exists_continuous_between_of_mem_Icc (hφ : UpperSemicontinuous φ)
    (hψ : LowerSemicontinuous ψ) (h : φ ≤ ψ) (h0 : 0 ≤ φ) (h1 : ψ ≤ 1) :
    ∃ g : X → ℝ, Continuous g ∧ φ ≤ g ∧ g ≤ ψ := by
  let P (n : ℕ) (g : X → ℝ) : Prop :=
    Continuous g ∧ ∀ x, φ x - 1 / 2 ^ n ≤ g x ∧ g x ≤ ψ x + 1 / 2 ^ n
  -- the sequence of approximations
  obtain ⟨G, hG, hdist⟩ : ∃ G : ℕ → X → ℝ, (∀ n, P n (G n)) ∧
      ∀ x n, dist (G n x) (G (n + 1) x) ≤ 4 / 2 / 2 ^ n := by
    have hstep (n : ℕ) (g : {g // P n g}) :
        ∃ g' : {g // P (n + 1) g}, ∀ x, dist (g.val x) (g'.val x) ≤ 4 / 2 / 2 ^ n := by
      obtain ⟨g', hg', hb, hd⟩ :=
        exists_continuous_refine hφ hψ h h0 h1 (by positivity) g.property.1 g.property.2
      exact ⟨⟨g', hg', fun x ↦ by simpa only [pow_succ, div_div] using hb x⟩, fun x ↦
        (hd x).trans_eq (by ring)⟩
    choose next hnext using hstep
    obtain ⟨g₀, hg₀, hb₀⟩ := exists_continuous_sub_le_le_add hφ hψ h h0 h1 one_pos
    let G : ∀ n, {g // P n g} := Nat.rec ⟨g₀, hg₀, by simpa using hb₀⟩ next
    exact ⟨fun n ↦ (G n).val, fun n ↦ (G n).property, fun x n ↦ hnext n (G n) x⟩
  have hg := tendstoUniformlyOn_univ.1
    ((summable_geometric_two' 4).tendstoUniformlyOn_limUnder (f := G)
      (.of_forall fun n x _ ↦ hdist x n))
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / 2 ^ n) atTop (𝓝 0) := by
    simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)
  refine ⟨_, hg.continuous (.of_forall fun n ↦ (hG n).1), fun x ↦ ?_, fun x ↦ ?_⟩
  · exact le_of_tendsto_of_tendsto' (by simpa using hinv.const_sub (φ x)) (hg.tendsto_at x)
      fun n ↦ ((hG n).2 x).1
  · exact le_of_tendsto_of_tendsto' (hg.tendsto_at x) (by simpa using hinv.const_add (ψ x))
      fun n ↦ ((hG n).2 x).2

/-- **The Katětov–Tong insertion theorem.** On a normal space, let `φ ≤ ψ` be real functions, `φ`
upper semicontinuous and `ψ` lower semicontinuous. Then there is a continuous function `g` with
`φ ≤ g ≤ ψ`. -/
theorem UpperSemicontinuous.exists_continuousMap_between (hφ : UpperSemicontinuous φ)
    (hψ : LowerSemicontinuous ψ) (h : φ ≤ ψ) : ∃ g : C(X, ℝ), φ ≤ g ∧ ⇑g ≤ ψ := by
  let e := (TauCeti.iooZeroOneOrderIsoPiHalf.trans Real.tanOrderIso).symm
  have he : Continuous (fun y ↦ (e y : ℝ)) := continuous_subtypeVal.comp e.continuous
  have hm : Monotone (fun y ↦ (e y : ℝ)) := fun _ _ h ↦ e.monotone h
  obtain ⟨g, hg, hφg, hgψ⟩ := exists_continuous_between_of_mem_Icc
    (he.comp_upperSemicontinuous hφ hm) (he.comp_lowerSemicontinuous hψ hm)
    (fun x ↦ hm (h x)) (fun x ↦ (e (φ x)).property.1.le) (fun x ↦ (e (ψ x)).property.2.le)
  have hmem (x : X) : g x ∈ Ioo (0 : ℝ) 1 :=
    ⟨(e (φ x)).property.1.trans_le (hφg x),
      (hgψ x).trans_lt (e (ψ x)).property.2⟩
  refine ⟨⟨fun x ↦ e.symm ⟨g x, hmem x⟩, e.symm.continuous.comp (hg.subtype_mk hmem)⟩,
    fun x ↦ ?_, fun x ↦ ?_⟩
  · exact e.le_symm_apply.mpr (hφg x)
  · exact e.symm_apply_le.mpr (hgψ x)
