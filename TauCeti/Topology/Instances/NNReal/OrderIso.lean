/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Extending order isomorphisms of the nonnegative half-line

Continuing an order isomorphism by translation beyond a cutoff keeps its displacement
constant there. By choosing the cutoff separately for each map, we can turn uniform
convergence to the identity on bounded intervals into uniform convergence on the half-line
while eventually preserving the maps on each bounded interval.

The extension follows S. N. Ethier and T. G. Kurtz,
*Markov Processes: Characterization and Convergence*, Wiley, 1986, Chapter 3,
Proposition 5.3, (5.18), pp. 119–120.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace OrderIso

variable {ι : Type*} {l : Filter ι} {r : ι → ℝ≥0 ≃o ℝ≥0}

/-- A time change can be modified beyond `T` so its distance from the identity remains
constant from `T` onwards. -/
theorem exists_eqOn_Iic_edist_eq (e : ℝ≥0 ≃o ℝ≥0) (T : ℝ≥0) :
    ∃ m : ℝ≥0 ≃o ℝ≥0, EqOn m e (Iic T) ∧ ∀ t, edist (m t) t = edist (e (min t T)) (min t T) := by
  let f (r : ℝ≥0 ≃o ℝ≥0) (c t : ℝ≥0) := r (min t c) + (t - c)
  have inv (r : ℝ≥0 ≃o ℝ≥0) (c t : ℝ≥0) : f r.symm (r c) (f r c t) = t := by
    rcases le_total t c with h | h
    · simp [f, min_eq_left h, tsub_eq_zero_of_le h, min_eq_left (r.monotone h),
        tsub_eq_zero_of_le (r.monotone h)]
    · simp only [f, min_eq_right h, min_eq_right le_self_add, symm_apply_apply,
        add_tsub_cancel_left, add_tsub_cancel_of_le h]
  have mono (r : ℝ≥0 ≃o ℝ≥0) (c : ℝ≥0) : Monotone (f r c) := fun _ _ h ↦
    add_le_add (r.monotone (min_le_min_right c h)) (tsub_le_tsub_right h c)
  let m := Equiv.toOrderIso
    { toFun := f e T
      invFun := f e.symm (e T)
      left_inv := inv e T
      right_inv := fun t ↦ by simpa using inv e.symm (e T) t }
    (mono e T) (mono e.symm (e T))
  have hm (t) : m t = e (min t T) + (t - T) := rfl
  refine ⟨m, fun t ht ↦ ?_, fun t ↦ ?_⟩
  · rw [hm, min_eq_left (mem_Iic.1 ht), tsub_eq_zero_of_le (mem_Iic.1 ht), add_zero]
  · simp only [hm, edist_dist, NNReal.dist_eq, NNReal.coe_add]
    have h := congrArg NNReal.toReal (tsub_add_min (a := t) (b := T))
    rw [NNReal.coe_add] at h
    congr 2
    linarith

/-- Time changes approaching the identity uniformly on bounded intervals can be replaced by
globally uniformly convergent ones, eventually unchanged on each such interval. -/
theorem exists_tendsto_iSup_edist_eqOn_Iic
    (hr : ∀ T : ℝ≥0, Tendsto (fun i ↦ ⨆ t ∈ Iic T, edist (r i t) t) l (𝓝 0)) :
    ∃ m : ι → ℝ≥0 ≃o ℝ≥0, Tendsto (fun i ↦ ⨆ t, edist (m i t) t) l (𝓝 0) ∧
      ∀ T : ℝ≥0, ∀ᶠ i in l, EqOn (m i) (r i) (Iic T) := by
  -- Continue by translation at the largest integer horizon satisfying its own error bound.
  -- If these horizons are unbounded, the original clock already works on the half-line.
  let S (i) := {n : ℕ | (⨆ t ∈ Iic (n : ℝ≥0), edist (r i t) t) ≤ (n : ℝ≥0∞)⁻¹}
  have adapt (i) : ∃ m : ℝ≥0 ≃o ℝ≥0, ∀ n ∈ S i,
      (⨆ t, edist (m t) t) ≤ (n : ℝ≥0∞)⁻¹ ∧ EqOn m (r i) (Iic (n : ℝ≥0)) := by
    have bound {n : ℕ} (hn : n ∈ S i) {t : ℝ≥0} (ht : t ≤ n) :
        edist (r i t) t ≤ (n : ℝ≥0∞)⁻¹ :=
      iSup₂_le_iff.1 (mem_ofPred.1 hn) t ht
    by_cases hb : BddAbove (S i)
    · have hN := Nat.sSup_mem (s := S i) ⟨0, by simp [S]⟩ hb
      obtain ⟨m, he, hd⟩ := (r i).exists_eqOn_Iic_edist_eq ↑(sSup (S i) : ℕ)
      refine ⟨m, fun n hn ↦ ⟨?_, he.mono (Iic_subset_Iic.2 (Nat.cast_le.2 (le_csSup hb hn)))⟩⟩
      refine iSup_le fun t ↦ ?_
      rw [hd]
      exact (bound hN (min_le_right _ _)).trans (ENNReal.inv_le_inv.2
        (Nat.cast_le.2 (le_csSup hb hn)))
    refine ⟨r i, fun n _ ↦ ⟨iSup_le fun t ↦ ?_, fun _ _ ↦ rfl⟩⟩
    obtain ⟨k, hk⟩ := exists_nat_ge t
    obtain ⟨N, hN, hlt⟩ := not_bddAbove_iff.1 hb (max k n)
    exact (bound hN (hk.trans (Nat.cast_le.2 ((le_max_left _ _).trans hlt.le)))).trans
      (ENNReal.inv_le_inv.2 (Nat.cast_le.2 ((le_max_right _ _).trans hlt.le)))
  choose m hm using adapt
  have hs (n : ℕ) : ∀ᶠ i in l, n ∈ S i :=
    (hr n).eventually_le_const (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  refine ⟨m, ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_, fun T ↦ ?_⟩
  · obtain ⟨n, hn⟩ := (ENNReal.tendsto_inv_nat_nhds_zero.eventually_le_const hε).exists
    exact (hs n).mono fun i hi ↦ (hm i n hi).1.trans hn
  · obtain ⟨n, hn⟩ := exists_nat_ge T
    exact (hs n).mono fun i hi ↦ (hm i n hi).2.mono (Iic_subset_Iic.2 hn)

end OrderIso
