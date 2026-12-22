/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import TauCeti.Topology.Sets.OuterInnerLimit
public import Mathlib.Algebra.Module.Submodule.Map
import TauCeti.RingTheory.Nilpotent.BinomialPow
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Recurrence of subspaces under a unipotent action

The powers of a unipotent map are polynomial in the iterate number.
At each degree remove the higher coefficients, which already lie in
all iterated subspaces. Divide by the leading binomial coefficient and
pass to the limit. This recovers each coefficient in the initial space.
-/

public section

open Set Filter Asymptotics
open scoped Topology

namespace LinearMap

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ E]
  {D : Submodule ℝ E} {F : Module.End ℝ E}

private theorem choose_ratio_tendsto {j k : ℕ} (h : j < k) :
    Tendsto (fun n : ℕ ↦ (n.choose j : ℝ) / n.choose k) atTop (𝓝 0) := by
  have ht := (isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) h).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  exact (((isTheta_choose j).isBigO.trans_isLittleO ht).trans_isBigO
    (isTheta_choose k).isBigO_symm).tendsto_div_nhds_zero

private theorem leading_choose_limit (v : ℕ → E) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range (k + 1),
      ((n.choose j : ℝ) / n.choose k) • v j) atTop (𝓝 (v k)) := by
  have ht : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range k,
      ((n.choose j : ℝ) / n.choose k) • v j) atTop (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.range k) fun j hj ↦
      (choose_ratio_tendsto (Finset.mem_range.mp hj)).smul_const (v j)
    simpa using h
  have hh := ht.add (tendsto_const_nhds (x := v k))
  rw [zero_add] at hh
  refine hh.congr' ((eventually_ge_atTop k).mono fun n hn ↦ ?_)
  dsimp only
  rw [Finset.sum_range_succ, div_self (by exact_mod_cast (Nat.choose_pos hn).ne'), one_smul]

private theorem coeff_mem_of_higher
    (h : TauCeti.innerLimit atTop (fun n : ℕ ↦ (D.map (F ^ n) : Set E)) ⊆ D)
    {x : E} (hx : x ∈ D) {d k : ℕ} (hd : (F - 1) ^ d = 0) (hk : k < d)
    (hh : ∀ j : ℕ, k < j → ∀ n : ℕ, ((F - 1) ^ j) x ∈ D.map (F ^ n)) :
    ((F - 1) ^ k) x ∈ D := by
  let v (j : ℕ) := ((F - 1) ^ j) x
  refine h (TauCeti.mem_innerLimit_of_tendsto ?_ (leading_choose_limit v k))
  refine Eventually.of_forall fun n ↦ ?_
  have he : (F ^ n) x = ∑ j ∈ Finset.range d, (n.choose j : ℝ) • v j := by
    have hu : IsNilpotent (F - 1) := ⟨d, hd⟩
    rw [← TauCeti.binomialPow_natCast (R := ℤ) hu, TauCeti.binomialPow_eq_sum hd,
      LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Ring.choose_natCast, natCast_zsmul, Nat.cast_smul_eq_nsmul]
    rfl
  have hm : (F ^ n) x ∈ D.map (F ^ n) := ⟨x, hx, rfl⟩
  have ht : (∑ j ∈ Finset.range d \ Finset.range (k + 1), (n.choose j : ℝ) • v j) ∈
      D.map (F ^ n) := by
    refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ (hh j ?_ n)
    exact le_of_not_gt (fun hj' ↦ (Finset.mem_sdiff.mp hj).2 (Finset.mem_range.mpr hj'))
  rw [Finset.sum_sdiff_eq_sub (Finset.range_mono hk), ← he] at ht
  have hl := (D.map (F ^ n)).sub_mem hm ht
  rw [sub_sub_cancel] at hl
  have ha := (D.map (F ^ n)).smul_mem (n.choose k : ℝ)⁻¹ hl
  simpa only [SetLike.mem_coe, Finset.smul_sum, smul_smul, div_eq_inv_mul] using ha

/-- A recurrent subspace of a unipotent linear map is invariant. -/
theorem mapsTo_of_innerLimit_subset_of_isNilpotent_sub_one (F : Module.End ℝ E)
    (h : TauCeti.innerLimit atTop (fun n : ℕ ↦ (D.map (F ^ n) : Set E)) ⊆ D)
    (hu : IsNilpotent (F - 1)) : MapsTo F D D := by
  intro x hx
  obtain ⟨d, hd⟩ := hu
  -- Each coefficient lies in every image. Use the next coefficient to pass from n to n + 1.
  have he (m : ℕ) : ∀ j : ℕ, d ≤ j + m → ∀ n : ℕ, ((F - 1) ^ j) x ∈ D.map (F ^ n) := by
    induction m with
    | zero =>
      intro j hj n
      rw [pow_eq_zero_of_le (by omega : d ≤ j) hd]
      exact Submodule.zero_mem _
    | succ m ih =>
      intro j hj n
      rcases lt_or_ge j d with hjd | hjd
      · have hh (l : ℕ) (hl : j < l) := ih l (by omega)
        induction n with
        | zero =>
          simpa using coeff_mem_of_higher h hx hd hjd hh
        | succ n ihn =>
          have hF : F (((F - 1) ^ j) x) ∈ D.map (F ^ (n + 1)) := by
            obtain ⟨y, hy, he⟩ := ihn
            exact ⟨y, hy, by rw [pow_succ', mul_apply_eq_comp, he]⟩
          have ht := hh (j + 1) (Nat.lt_succ_self j) (n + 1)
          rw [pow_succ' (F - 1) j, mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self] at ht
          simpa only [sub_sub_cancel] using (D.map (F ^ (n + 1))).sub_mem hF ht
      · exact ih j (by omega) n
  have hm := he d 1 (by omega) 0
  rw [pow_zero, pow_one, LinearMap.sub_apply, one_apply_eq_self] at hm
  rw [Module.End.one_eq_id, Submodule.map_id] at hm
  simpa only [SetLike.mem_coe, sub_add_cancel] using D.add_mem hm hx

end LinearMap
