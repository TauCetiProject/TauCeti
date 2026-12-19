/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.HighDimensional.SparseRecovery.Nullspace
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.MetricSeparated
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.InformationTheory.Hamming
import TauCeti.Statistics.HighDimensional.Toolkit.SparsePacking

/-!
# Measurements needed for exact `ℓ¹` recovery

If basis pursuit recovers every `2s`-sparse vector `x ∈ ℝᴺ` from its measurements `Ax`, with
`A : Matrix (Fin m) (Fin N) ℝ`, then `m ≥ s log(N/(5s))/log 9`
(`Matrix.le_of_forall_isBasisPursuitSolution`).

The proof (Foucart–Rauhut, pp. 320–321) passes to the quotient `Q` of `(ℝᴺ, ‖·‖₁)` by the
kernel of `A`, a seminormed space of dimension at most `m`. Recovery means that the quotient
norm of every `2s`-sparse vector is its `ℓ¹` norm. For a family of `s`-sets with pairwise
symmetric differences of size `> s` (`TauCeti.exists_sparse_packing`), the images in `Q` of the
normalized indicators `1_S/s` lie in the unit ball and are pairwise more than `1` apart, so
there are at most `3 ^ m` of them (`TauCeti.card_le_of_isSeparated_of_subset_closedBall`).
The packing has at least `(N/(4s)) ^ (s/2)` members, so the argument even gives the bound with
`4s` in place of `5s`.

## References

* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser,
  2013, Theorem 10.11, p. 319, proof pp. 320–321.
-/

public section

open Finset Module

namespace Matrix

variable {m N : ℕ}

/-- The `ℓ¹` norm of a multiple `t (c - d)` of the difference of two `{0, 1}`-valued vectors is
`|t|` times their Hamming distance. -/
private theorem norm_toLp_smul_sub {c d : Fin N → ℝ} (hc : ∀ i, c i = 0 ∨ c i = 1)
    (hd : ∀ i, d i = 0 ∨ d i = 1) (t : ℝ) :
    ‖WithLp.toLp 1 (t • (c - d))‖ = |t| * hammingDist c d := by
  classical
  rw [PiLp.norm_eq_of_L1, hammingDist, card_filter, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rcases hc i with h | h <;> rcases hd i with h' | h' <;> simp [h, h']

/-- If basis pursuit recovers every `2s`-sparse vector and `L` is the measurement map on
`(ℝᴺ, ‖·‖₁)`, then the quotient norm modulo the kernel of `L` of a `2s`-sparse vector is its `ℓ¹`
norm. -/
private theorem norm_mkQ_ker_eq {A : Matrix (Fin m) (Fin N) ℝ} {s : ℕ}
    (hA : ∀ x : EuclideanSpace ℝ (Fin N), hammingNorm (WithLp.ofLp x) ≤ 2 * s →
      IsBasisPursuitSolution A (Matrix.toEuclideanLin A x) x)
    {L : (PiLp 1 fun _ : Fin N => ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)}
    (hL : ∀ z, L z = Matrix.toEuclideanLin A (WithLp.toLp 2 (WithLp.ofLp z)))
    {z : PiLp 1 fun _ : Fin N => ℝ} (hz : hammingNorm (WithLp.ofLp z) ≤ 2 * s) :
    ‖(LinearMap.ker L).mkQ z‖ = ‖z‖ := by
  have hnorm (w : PiLp 1 fun _ : Fin N => ℝ) :
      EuclideanSpace.restrictedL1Norm (WithLp.toLp 2 (WithLp.ofLp w)) univ = ‖w‖ := by
    simp [PiLp.norm_eq_of_L1, EuclideanSpace.restrictedL1Norm_def]
  refine le_antisymm (Submodule.Quotient.norm_mk_le _ _) (le_of_forall_pos_lt_add fun ε hε => ?_)
  obtain ⟨w, hw, hwε⟩ := Submodule.Quotient.norm_mk_lt ((LinearMap.ker L).mkQ z) hε
  refine lt_of_le_of_lt ?_ hwε
  have hwz : L w = L z := by
    rw [← sub_eq_zero, ← map_sub]
    exact (Submodule.Quotient.eq _).1 hw
  rw [hL, hL] at hwz
  rw [← hnorm, ← hnorm]
  exact (hA _ hz).restrictedL1Norm_le hwz

/-- If basis pursuit recovers every `2s`-sparse vector, then a family of `{0, 1}`-valued vectors
with `s` ones and pairwise Hamming distance greater than `s` has at most `3 ^ m` members. -/
private theorem card_le_three_pow_of_forall_isBasisPursuitSolution
    {A : Matrix (Fin m) (Fin N) ℝ} {s : ℕ} (hs : 0 < s)
    (hA : ∀ x : EuclideanSpace ℝ (Fin N), hammingNorm (WithLp.ofLp x) ≤ 2 * s →
      IsBasisPursuitSolution A (Matrix.toEuclideanLin A x) x)
    {C : Finset (Fin N → ℝ)} (hC : ∀ c ∈ C, (∀ i, c i = 0 ∨ c i = 1) ∧ hammingNorm c = s)
    (hsep : (C : Set (Fin N → ℝ)).Pairwise fun c d => s < hammingDist c d) :
    (C.card : ℝ) ≤ 3 ^ m := by
  classical
  -- the measurement map on `(ℝᴺ, ‖·‖₁)` and the quotient `V ⧸ K` by its kernel
  let V := PiLp 1 fun _ : Fin N => ℝ
  let L : V →ₗ[ℝ] EuclideanSpace ℝ (Fin m) := Matrix.toLpLin 1 2 A
  -- `toEuclideanLin` is `toLpLin 2 2`, so both maps act by `x ↦ A *ᵥ x` on coordinates
  have hL (z : V) : L z = Matrix.toEuclideanLin A (WithLp.toLp 2 (WithLp.ofLp z)) := by
    rw [Matrix.toLpLin_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp]
  let K := LinearMap.ker L
  have hdim : finrank ℝ (V ⧸ K) ≤ m := by
    rw [L.quotKerEquivRange.finrank_eq]
    exact (Submodule.finrank_le _).trans_eq (finrank_euclideanSpace_fin)
  -- the images `q c` in `V ⧸ K` of the normalized points `1_S / s`
  let q : (Fin N → ℝ) → V ⧸ K := fun c => K.mkQ (WithLp.toLp 1 ((s : ℝ)⁻¹ • c))
  have hs' : (0 : ℝ) < s := Nat.cast_pos.2 hs
  have hq (c d : Fin N → ℝ) (hc : c ∈ C) (hd : d ∈ C) :
      ‖q c - q d‖ = (s : ℝ)⁻¹ * hammingDist c d := by
    rw [← map_sub, ← WithLp.toLp_sub, ← smul_sub, norm_mkQ_ker_eq hA hL,
      norm_toLp_smul_sub (hC c hc).1 (hC d hd).1, abs_inv, Nat.abs_cast]
    refine (hammingNorm_smul_le_hammingNorm (k := (s : ℝ)⁻¹) (x := c - d)).trans ?_
    exact (TauCeti.hammingNorm_sub_le c d).trans_eq (by rw [(hC c hc).2, (hC d hd).2, two_mul])
  have hsep' : (C : Set (Fin N → ℝ)).Pairwise fun c d => 1 < ‖q c - q d‖ := by
    intro c hc d hd hcd
    rw [hq c d hc hd, inv_mul_eq_div, one_lt_div hs']
    exact_mod_cast hsep hc hd hcd
  have hinj : Set.InjOn q C := fun c hc d hd h =>
    by_contra fun hcd => absurd (hsep' hc hd hcd) (by norm_num [h])
  have hT : (C.image q : Set (V ⧸ K)) ⊆ Metric.closedBall 0 (1 : NNReal) := by
    rintro _ hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    rw [Metric.mem_closedBall, dist_zero_right, NNReal.coe_one]
    refine (Submodule.Quotient.norm_mk_le _ _).trans_eq ?_
    have h1 := norm_toLp_smul_sub (hC c hc).1 (d := 0) (fun _ => Or.inl rfl) (s : ℝ)⁻¹
    rw [sub_zero, hammingDist_zero_right, (hC c hc).2, abs_inv, Nat.abs_cast] at h1
    rw [h1, inv_mul_cancel₀ hs'.ne']
  have hTsep : Metric.IsSeparated (1 : NNReal) (C.image q : Set (V ⧸ K)) := by
    rintro _ hx _ hy hxy
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hy
    rw [edist_dist, dist_eq_norm, ENNReal.coe_one, ENNReal.one_lt_ofReal]
    exact hsep' hc hd fun h => hxy (h ▸ rfl)
  have hcard := TauCeti.card_le_of_isSeparated_of_subset_closedBall one_ne_zero hTsep hT
  have h3 : 1 + 2 * ((1 : NNReal) : ℝ) / ((1 : NNReal) : ℝ) = 3 := by norm_num
  rw [Finset.card_image_of_injOn hinj, h3] at hcard
  exact hcard.trans (pow_le_pow_right₀ (by norm_num) hdim)

/-- **Measurements needed for exact `ℓ¹` recovery.** If every `2s`-sparse vector `x` is a basis
pursuit solution for its measurements `Ax`, then `m ≥ s log(N/(5s))/log 9`. The bound has
content only for `1 ≤ s` and `5s < N`; otherwise its right side is at most `0`. -/
theorem le_of_forall_isBasisPursuitSolution {A : Matrix (Fin m) (Fin N) ℝ} {s : ℕ}
    (hA : ∀ x : EuclideanSpace ℝ (Fin N), hammingNorm (WithLp.ofLp x) ≤ 2 * s →
      IsBasisPursuitSolution A (Matrix.toEuclideanLin A x) x) :
    (s : ℝ) / Real.log 9 * Real.log ((N : ℝ) / (5 * s)) ≤ m := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  have hs' : (0 : ℝ) < s := Nat.cast_pos.2 hs
  have hlog9 : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rcases le_or_gt s N with hsN | hNs
  · obtain ⟨C, hCne, hC, hsep, hlog⟩ :=
      TauCeti.exists_sparse_packing (ι := Fin N) (D := s) (by simpa using hsN)
    rw [Fintype.card_fin] at hlog
    have hcard := card_le_three_pow_of_forall_isBasisPursuitSolution hs hA hC hsep
    have hCpos : (0 : ℝ) < C.card := by exact_mod_cast hCne.card_pos
    -- `log |C| ≤ m log 3`
    have hlogC : Real.log C.card ≤ m * Real.log 3 := by
      rw [← Real.log_pow]
      exact Real.log_le_log hCpos hcard
    have hN : (0 : ℝ) < N := hs'.trans_le (by exact_mod_cast hsN)
    have h45 : Real.log ((N : ℝ) / (5 * s)) ≤ Real.log ((N : ℝ) / (4 * s)) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_left hN.le (by positivity)
        (by linarith))
    rw [hlog9, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  · have hle : Real.log ((N : ℝ) / (5 * s)) ≤ 0 := by
      refine Real.log_nonpos (by positivity) ?_
      rw [div_le_one (by positivity)]
      have : (N : ℝ) < s := by exact_mod_cast hNs
      linarith
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hle).trans (Nat.cast_nonneg _)

end Matrix
