/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.HighDimensional.SparseRecovery.Nullspace
import TauCeti.Analysis.Normed.Lp.PiLp.Basic

/-!
# Null space properties and stable recovery by basis pursuit

For a design `X : Matrix m ι ℝ` acting on `EuclideanSpace ℝ ι`, this file develops the null space
properties of compressive sensing beyond exact recovery.

* If `X` has the restricted nullspace property for every set of at most `s` coordinates and
  `2s ≤ |ι|`, then `X` has at least `2s` rows: every `2s`-sparse kernel vector vanishes, so any
  `2s` columns are linearly independent. Without the hypothesis `2s ≤ |ι|`, it has at least
  `min (2s) |ι|` rows.
* For `p ≥ 1`, a bound `‖v‖_p ≤ d ‖v‖₁` on the kernel gives the restricted nullspace property for
  every set `S` with `2 |S| ^ (1 - 1/p) d < 1`, by Hölder's inequality on `S`.
* The *stable* null space property with constant `ρ` asks `‖v_S‖₁ ≤ ρ ‖v_{Sᶜ}‖₁` for every
  kernel vector `v`. For `-1 ≤ ρ < 1` it is equivalent to the comparison inequality
  `‖z - x‖₁ ≤ (1 + ρ)/(1 - ρ) (‖z‖₁ - ‖x‖₁ + 2 ‖x_{Sᶜ}‖₁)` for all `x`, `z` with the same
  measurements, and it makes basis pursuit stable: a basis pursuit solution `x♯` for `y = X x`
  satisfies `‖x - x♯‖₁ ≤ 2 (1 + ρ)/(1 - ρ) σ_s(x)₁`.
* The restricted nullspace property for `S` gives the stable property for `S` with some
  `0 ≤ ρ < 1`, by compactness of the Euclidean unit sphere of the kernel; conversely the stable
  property with `ρ < 1` gives the restricted nullspace property.

## Main definitions

* `Matrix.HasStableNullspace X S ρ`: `‖v_S‖₁ ≤ ρ ‖v_{Sᶜ}‖₁` for every `v` with `X v = 0`.

## Main results

* `Matrix.eq_zero_of_hasRestrictedNullspace`: under the restricted nullspace property for all
  sets of at most `s` coordinates, a kernel vector supported on at most `2s` coordinates is `0`.
* `Matrix.two_mul_le_of_hasRestrictedNullspace`: then `2s ≤ |m|` when `2s ≤ |ι|`.
* `Matrix.min_two_mul_le_of_hasRestrictedNullspace`: and `min (2s) |ι| ≤ |m|` with no size
  hypothesis.
* `Matrix.hasRestrictedNullspace_of_norm_le_mul_restrictedL1Norm`: the restricted nullspace
  property from a bound `‖v‖_p ≤ d ‖v‖₁` on the kernel.
* `Matrix.hasStableNullspace_iff`: the comparison inequality.
* `Matrix.restrictedL1Norm_sub_le_of_hasStableNullspace`: stability of basis pursuit.
* `Matrix.exists_hasStableNullspace`: the restricted nullspace property gives the stable one.
* `Matrix.HasStableNullspace.hasRestrictedNullspace`: and conversely for `ρ < 1`.

## References

* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser,
  2013, Theorem 2.13 and the remark after it (p. 49), Definition 4.11, Theorems 4.12 and 4.14,
  Lemma 4.15 and Remark 4.16 (pp. 83–85).
* The comparison inequality uses `EuclideanSpace.restrictedL1Norm_compl_sub_le`, adapted from
  `restrictedL1_compl_sub_le` in `NASC/SparseRecovery/NullSpaceProperty.lean` of
  https://github.com/bjbraams/lean-NASC.
-/

public section

noncomputable section

open Finset EuclideanSpace
open scoped ENNReal

namespace Matrix

variable {m ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The minimal number of measurements -/

/-- Under the restricted nullspace property for every set of at most `s` coordinates, a kernel
vector of `X` that vanishes outside a set of at most `2s` coordinates is `0`. -/
theorem eq_zero_of_hasRestrictedNullspace {X : Matrix m ι ℝ} {s : ℕ}
    (hX : ∀ S : Finset ι, #S ≤ s → X.HasRestrictedNullspace S) {v : EuclideanSpace ℝ ι}
    (hXv : toEuclideanLin X v = 0) {T : Finset ι} (hT : #T ≤ 2 * s) (hvT : ∀ j ∉ T, v j = 0) :
    v = 0 := by
  -- split `T` into `S₁` and `S₂ = T \ S₁`, both of at most `s` elements
  obtain ⟨S₁, hS₁T, hS₁⟩ := exists_subset_card_eq (min_le_right s #T)
  have hS₁s : #S₁ ≤ s := hS₁ ▸ min_le_left s #T
  have hS₂s : #(T \ S₁) ≤ s := by rw [card_sdiff_of_subset hS₁T]; omega
  have h₁ : v.restrictedL1Norm S₁ᶜ = v.restrictedL1Norm (T \ S₁) := by
    rw [← restrictedL1Norm_inter_eq_of_forall_notMem hvT, inter_comm, ← sdiff_eq_inter_compl]
  have h₂ : v.restrictedL1Norm (T \ S₁)ᶜ = v.restrictedL1Norm S₁ := by
    rw [← restrictedL1Norm_inter_eq_of_forall_notMem hvT, inter_comm, ← sdiff_eq_inter_compl,
      Finset.sdiff_sdiff_eq_self hS₁T]
  rcases le_total (v.restrictedL1Norm (T \ S₁)) (v.restrictedL1Norm S₁) with h | h
  · exact (hasRestrictedNullspace_def X S₁).1 (hX S₁ hS₁s) v hXv (h₁ ▸ h)
  · exact (hasRestrictedNullspace_def X (T \ S₁)).1 (hX (T \ S₁) hS₂s) v hXv (h₂ ▸ h)

/-- **At least `2s` measurements.** If `X` has the restricted nullspace property for every set
of at most `s` coordinates and `2s ≤ |ι|`, then `X` has at least `2s` rows. -/
theorem two_mul_le_of_hasRestrictedNullspace [Fintype m] {X : Matrix m ι ℝ} {s : ℕ}
    (hsN : 2 * s ≤ Fintype.card ι)
    (hX : ∀ S : Finset ι, #S ≤ s → X.HasRestrictedNullspace S) : 2 * s ≤ Fintype.card m := by
  obtain ⟨T, -, hT⟩ := exists_subset_card_eq (s := (univ : Finset ι)) (by simpa using hsN)
  have hli : LinearIndependent ℝ
      fun j : T ↦ toEuclideanLin X (EuclideanSpace.single (j : ι) (1 : ℝ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    set v : EuclideanSpace ℝ ι := ∑ i : T, g i • EuclideanSpace.single (i : ι) (1 : ℝ) with hv
    have hXv : toEuclideanLin X v = 0 := by simpa [hv, map_sum, map_smul] using hg
    have hcoord (k : ι) : v k = if hk : k ∈ T then g ⟨k, hk⟩ else 0 := by
      rw [hv, WithLp.ofLp_sum, Finset.sum_apply]
      split_ifs with hk
      · rw [Finset.sum_eq_single_of_mem ⟨k, hk⟩ (mem_univ _) fun i _ hi ↦ ?_]
        · simp
        · have hki : k ≠ i := fun h ↦ hi (Subtype.ext h.symm)
          simp [hki]
      · refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hki : k ≠ i := fun h ↦ hk (h ▸ i.property)
        simp [hki]
    have h0 := eq_zero_of_hasRestrictedNullspace hX hXv hT.le fun k hk ↦ by simp [hcoord, hk]
    simpa [h0, hcoord] using (hcoord j).symm
  simpa [hT] using hli.fintype_card_le_finrank

/-- If `X` has the restricted nullspace property for every set of at most `s` coordinates, then
`X` has at least `min (2s) |ι|` rows: for `|ι| < 2s` every kernel vector vanishes, so `X` is
injective. -/
theorem min_two_mul_le_of_hasRestrictedNullspace [Fintype m] {X : Matrix m ι ℝ} {s : ℕ}
    (hX : ∀ S : Finset ι, #S ≤ s → X.HasRestrictedNullspace S) :
    min (2 * s) (Fintype.card ι) ≤ Fintype.card m := by
  rcases le_total (2 * s) (Fintype.card ι) with hsN | hNs
  · exact (min_eq_left hsN).trans_le (two_mul_le_of_hasRestrictedNullspace hsN hX)
  have hinj : Function.Injective (toEuclideanLin X) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦
      eq_zero_of_hasRestrictedNullspace hX hv (T := univ) (by simpa using hNs) (by simp)
  simpa [hNs] using LinearMap.finrank_le_finrank_of_injective hinj

/-- **The null space property from a norm comparison on the kernel.** For `p ≥ 1`, if every
kernel vector `v` of `A` satisfies `‖v‖_p ≤ d ‖v‖₁` and `2 |S| ^ (1 - 1/p) d < 1`, then `A` has
the restricted nullspace property with respect to `S`. -/
theorem hasRestrictedNullspace_of_norm_le_mul_restrictedL1Norm {A : Matrix m ι ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {d : ℝ} {S : Finset ι}
    (hd : 2 * (#S : ℝ) ^ (1 - 1 / p.toReal) * d < 1)
    (h : ∀ v : EuclideanSpace ℝ ι, toEuclideanLin A v = 0 →
      ‖WithLp.toLp p (WithLp.ofLp v)‖ ≤ d * v.restrictedL1Norm univ) :
    A.HasRestrictedNullspace S := by
  rw [hasRestrictedNullspace_def]
  intro v hv hcone
  set c : ℝ := (#S : ℝ) ^ (1 - 1 / p.toReal)
  have hc : 0 ≤ c := by positivity
  have hS : v.restrictedL1Norm S ≤ c * (d * v.restrictedL1Norm univ) := by
    have hHolder := PiLp.sum_norm_le_card_rpow_mul_norm (WithLp.toLp p (WithLp.ofLp v)) S
    simp only [Real.norm_eq_abs] at hHolder
    rw [restrictedL1Norm_def]
    exact hHolder.trans (mul_le_mul_of_nonneg_left (h v hv) hc)
  have hsplit := v.restrictedL1Norm_add_restrictedL1Norm_compl S
  have h0 : v.restrictedL1Norm univ ≤ 0 := by nlinarith [v.restrictedL1Norm_nonneg univ]
  have hzero := restrictedL1Norm_eq_zero_iff.1 (h0.antisymm (v.restrictedL1Norm_nonneg univ))
  ext j
  exact hzero j (mem_univ j)

/-! ### The stable null space property -/

/-- The **stable null space property** of `X` with respect to `S` with constant `ρ`:
`‖v_S‖₁ ≤ ρ ‖v_{Sᶜ}‖₁` for every `v` with `X v = 0`. -/
def HasStableNullspace (X : Matrix m ι ℝ) (S : Finset ι) (ρ : ℝ) : Prop :=
  ∀ v : EuclideanSpace ℝ ι, toEuclideanLin X v = 0 →
    v.restrictedL1Norm S ≤ ρ * v.restrictedL1Norm Sᶜ

/-- The stable null space property says `‖v_S‖₁ ≤ ρ ‖v_{Sᶜ}‖₁` for every kernel vector. -/
theorem hasStableNullspace_def (X : Matrix m ι ℝ) (S : Finset ι) (ρ : ℝ) :
    X.HasStableNullspace S ρ ↔ ∀ v : EuclideanSpace ℝ ι, toEuclideanLin X v = 0 →
      v.restrictedL1Norm S ≤ ρ * v.restrictedL1Norm Sᶜ :=
  Iff.rfl

/-- The stable null space property is monotone in the constant. -/
theorem HasStableNullspace.mono {X : Matrix m ι ℝ} {S : Finset ι} {ρ ρ' : ℝ}
    (h : X.HasStableNullspace S ρ) (hρ : ρ ≤ ρ') : X.HasStableNullspace S ρ' :=
  fun v hv ↦ (h v hv).trans (mul_le_mul_of_nonneg_right hρ (v.restrictedL1Norm_nonneg _))

/-- The stable null space property with a constant `ρ < 1` gives the restricted nullspace
property. -/
theorem HasStableNullspace.hasRestrictedNullspace {X : Matrix m ι ℝ} {S : Finset ι} {ρ : ℝ}
    (h : X.HasStableNullspace S ρ) (hρ : ρ < 1) : X.HasRestrictedNullspace S := by
  refine (hasRestrictedNullspace_def X S).2 fun v hv hcone ↦ ?_
  have h1 := h v hv
  have h0 : v.restrictedL1Norm Sᶜ = 0 := by
    nlinarith [v.restrictedL1Norm_nonneg S, v.restrictedL1Norm_nonneg Sᶜ]
  have hS : v.restrictedL1Norm S = 0 := le_antisymm (by nlinarith [v.restrictedL1Norm_nonneg Sᶜ])
    (v.restrictedL1Norm_nonneg S)
  have hu := v.restrictedL1Norm_add_restrictedL1Norm_compl S
  rw [h0, hS, add_zero, eq_comm, restrictedL1Norm_eq_zero_iff] at hu
  ext j
  exact hu j (mem_univ j)

/-- **The comparison inequality.** For `-1 ≤ ρ < 1`, the stable null space property for `S`
with constant `ρ` holds iff `‖z - x‖₁ ≤ (1 + ρ)/(1 - ρ) (‖z‖₁ - ‖x‖₁ + 2 ‖x_{Sᶜ}‖₁)` for all `x`,
`z` with `X z = X x`. -/
theorem hasStableNullspace_iff {X : Matrix m ι ℝ} {S : Finset ι} {ρ : ℝ} (hρ1 : -1 ≤ ρ)
    (hρ : ρ < 1) :
    X.HasStableNullspace S ρ ↔
      ∀ x z : EuclideanSpace ℝ ι, toEuclideanLin X z = toEuclideanLin X x →
        (z - x).restrictedL1Norm univ ≤
          (1 + ρ) / (1 - ρ) *
            (z.restrictedL1Norm univ - x.restrictedL1Norm univ + 2 * x.restrictedL1Norm Sᶜ) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.2 hρ
  constructor
  · intro h x z hXzx
    have hS := h (z - x) (by rw [map_sub, hXzx, sub_self])
    have hc := restrictedL1Norm_compl_sub_le x z S
    have hu := (z - x).restrictedL1Norm_add_restrictedL1Norm_compl S
    rw [div_mul_eq_mul_div, le_div_iff₀ h1ρ]
    nlinarith [(z - x).restrictedL1Norm_nonneg Sᶜ]
  · intro h v hv
    obtain ⟨x, z, hsplit, hx, hz, hxSc⟩ := v.exists_sub_eq_and_restrictedL1Norm_eq S
    have hcmp := h x z (by rw [← sub_eq_zero, ← map_sub, hsplit, hv])
    rw [hsplit, hx, hz, hxSc, mul_zero, add_zero, div_mul_eq_mul_div,
      le_div_iff₀ h1ρ] at hcmp
    rw [← v.restrictedL1Norm_add_restrictedL1Norm_compl S] at hcmp
    linarith

/-- **Stability of basis pursuit.** If `X` has the stable null space property with constant
`-1 ≤ ρ < 1` for every set of at most `s` coordinates, then every basis pursuit solution `x♯` for
the measurements `X x` satisfies `‖x - x♯‖₁ ≤ 2 (1 + ρ)/(1 - ρ) σ_s(x)₁`. -/
theorem restrictedL1Norm_sub_le_of_hasStableNullspace {X : Matrix m ι ℝ} {s : ℕ} {ρ : ℝ}
    (hρ1 : -1 ≤ ρ) (hρ : ρ < 1) (hX : ∀ S : Finset ι, #S ≤ s → X.HasStableNullspace S ρ)
    (x xs : EuclideanSpace ℝ ι) (hxs : X.IsBasisPursuitSolution (toEuclideanLin X x) xs) :
    (x - xs).restrictedL1Norm univ ≤ 2 * (1 + ρ) / (1 - ρ) * x.bestSparseL1Error s := by
  obtain ⟨T, hTs, hT⟩ := x.exists_restrictedL1Norm_compl_eq_bestSparseL1Error s
  have hcmp := (hasStableNullspace_iff hρ1 hρ).1 (hX T hTs) x xs
    ((isBasisPursuitSolution_def X _ xs).1 hxs).1
  have hle := hxs.restrictedL1Norm_le (b' := x) rfl
  have hcoef : 0 ≤ (1 + ρ) / (1 - ρ) := div_nonneg (by linarith) (by linarith)
  rw [← neg_sub, restrictedL1Norm_neg, ← hT]
  refine hcmp.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left
    (b := xs.restrictedL1Norm univ - x.restrictedL1Norm univ + 2 * x.restrictedL1Norm Tᶜ)
    (c := 2 * x.restrictedL1Norm Tᶜ) (by linarith) hcoef) (by ring))

/-- **From exact to stable recovery.** The restricted nullspace property for `S` gives the
stable null space property for `S` with some constant `0 ≤ ρ < 1`. -/
theorem exists_hasStableNullspace {X : Matrix m ι ℝ} {S : Finset ι}
    (hX : X.HasRestrictedNullspace S) : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ X.HasStableNullspace S ρ := by
  -- the ratio `‖v_S‖₁ / ‖v_{Sᶜ}‖₁` on the Euclidean unit sphere of the kernel
  set C : Set (EuclideanSpace ℝ ι) :=
    (LinearMap.ker (toEuclideanLin X) : Set (EuclideanSpace ℝ ι)) ∩ Metric.sphere 0 1
  have hpos {v : EuclideanSpace ℝ ι} (hv : toEuclideanLin X v = 0) (hv0 : v ≠ 0) :
      v.restrictedL1Norm S < v.restrictedL1Norm Sᶜ :=
    lt_of_not_ge fun h ↦ hv0 ((hasRestrictedNullspace_def X S).1 hX v hv h)
  have hCpos {v : EuclideanSpace ℝ ι} (hv : v ∈ C) : 0 < v.restrictedL1Norm Sᶜ :=
    ((v.restrictedL1Norm_nonneg S).trans_lt (hpos hv.1 (ne_zero_of_mem_unit_sphere ⟨v, hv.2⟩)))
  have hC : IsCompact C :=
    (isCompact_sphere 0 1).inter_left
      (LinearMap.ker (toEuclideanLin X)).isClosed_of_finiteDimensional
  -- every nonzero kernel vector rescales into `C`
  have hmem {v : EuclideanSpace ℝ ι} (hv : toEuclideanLin X v = 0) (hv0 : v ≠ 0) :
      ‖v‖⁻¹ • v ∈ C :=
    ⟨by rw [SetLike.mem_coe, LinearMap.mem_ker, map_smul, hv, smul_zero],
      by simp [norm_smul, norm_ne_zero_iff.2 hv0]⟩
  have hratio {v : EuclideanSpace ℝ ι} (hv0 : v ≠ 0) :
      (‖v‖⁻¹ • v).restrictedL1Norm S / (‖v‖⁻¹ • v).restrictedL1Norm Sᶜ =
        v.restrictedL1Norm S / v.restrictedL1Norm Sᶜ := by
    rw [restrictedL1Norm_smul, restrictedL1Norm_smul, mul_div_mul_left]
    simpa using hv0
  rcases C.eq_empty_or_nonempty with hC0 | hCne
  · refine ⟨0, le_rfl, one_pos, fun v hv ↦ ?_⟩
    by_cases hv0 : v = 0
    · simp [hv0]
    · exact ((hC0 ▸ hmem hv hv0 : _ ∈ (∅ : Set _))).elim
  obtain ⟨w, hwC, hmax⟩ := hC.exists_isMaxOn hCne <|
    ((continuous_restrictedL1Norm S).continuousOn.div
      (continuous_restrictedL1Norm Sᶜ).continuousOn fun v hv ↦ (hCpos hv).ne')
  refine ⟨w.restrictedL1Norm S / w.restrictedL1Norm Sᶜ,
    div_nonneg (w.restrictedL1Norm_nonneg S) (hCpos hwC).le,
    (div_lt_one (hCpos hwC)).2 (hpos hwC.1 (ne_zero_of_mem_unit_sphere ⟨w, hwC.2⟩)),
    fun v hv ↦ ?_⟩
  by_cases hv0 : v = 0
  · simp [hv0]
  have hle : v.restrictedL1Norm S / v.restrictedL1Norm Sᶜ ≤
      w.restrictedL1Norm S / w.restrictedL1Norm Sᶜ := hratio hv0 ▸ hmax (hmem hv hv0)
  rwa [div_le_iff₀ ((v.restrictedL1Norm_nonneg S).trans_lt (hpos hv hv0))] at hle

end Matrix
