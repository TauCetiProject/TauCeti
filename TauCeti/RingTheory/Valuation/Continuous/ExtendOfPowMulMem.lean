/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.Continuous.Basic
public import TauCeti.RingTheory.Valuation.ExtendOfPowMulMem
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.RingTheory.Valuation.LtAddSubgroup

/-!
# Continuity of the extension of a valuation from an open subring

Let `R` be an open subring of a topological ring `A`, and let `s ∈ R` be a central unit of `A` such
that some power of `s` carries each element of `A` into `R`. A valuation `v` of `R` with `v s ≠ 0`
has a unique extension to `A`, `Valuation.extendOfPowMulMem`. This file gives a criterion for the
continuity of the extension. It applies to a ring of integral elements `A⁺` of a Tate ring and a
pseudouniformiser `s ∈ A⁺`.

## Main results

* `Valuation.isContinuous_extendOfPowMulMem`: the extension is continuous if `v ≤ 1` and the powers
  of `v s` fall below every nonzero value of `v`.

## References

* P. Scholze, *Perfectoid spaces*, Publ. Math. IHÉS 116 (2012), §6, proof of
  Corollary 6.7.
-/

public section

namespace Valuation

variable {A : Type*} [Ring A] [TopologicalSpace A] [SeparatelyContinuousAdd A]
  [ContinuousConstSMul A A] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {R : Subring A}

/-- Let `R` be an open subring of `A` and `s ∈ R` a central unit of `A` with powers that carry each
element of `A` into `R`. If `v ≤ 1` is a valuation of `R` with `v s ≠ 0`, and the powers of `v s`
fall below every nonzero value of `v`, then the extension of `v` to `A` is continuous. -/
theorem isContinuous_extendOfPowMulMem (hR : IsOpen (R : Set A)) (v : Valuation R Γ₀) {s : A}
    (hs : s ∈ R) (hcomm : ∀ a : A, Commute s a) (hpow : ∀ a : A, ∃ n : ℕ, s ^ n * a ∈ R)
    (h0 : v ⟨s, hs⟩ ≠ 0) (hu : IsUnit s) (hle : ∀ a, v a ≤ 1)
    (hv : ∀ a, v a ≠ 0 → ∃ n : ℕ, v ⟨s, hs⟩ ^ n < v a) :
    (v.extendOfPowMulMem hs hcomm hpow h0).IsContinuous := by
  set w := v.extendOfPowMulMem hs hcomm hpow h0
  have hw (a : R) : w a = v a := v.extendOfPowMulMem_coe hs hcomm hpow h0 a
  refine (isContinuous_iff_forall_ne_zero w).mpr fun b hb ↦ ?_
  obtain ⟨k, hk⟩ := hpow b
  have hbk : v ⟨_, hk⟩ = v ⟨s, hs⟩ ^ k * w b := by rw [← hw, map_mul, map_pow, ← hw]
  obtain ⟨n, hn⟩ := hv ⟨_, hk⟩ (by rw [hbk]; exact mul_ne_zero (pow_ne_zero k h0) hb)
  have hlt : v ⟨s, hs⟩ ^ n < w b :=
    hn.trans_le (hbk.trans_le (mul_le_of_le_one_left' (pow_le_one₀ zero_le (hle _))))
  -- the open set `s ^ n * R` lies in the additive subgroup of elements of value `< w b`
  rw [← coe_ltAddSubgroupOfNeZero hb]
  refine AddSubgroup.isOpen_of_mem_nhds _ (g := 0) (Filter.mem_of_superset
    (((hu.pow n).isOpenMap_smul _ hR).mem_nhds ⟨0, R.zero_mem, smul_zero _⟩) ?_)
  rintro _ ⟨a, ha, rfl⟩
  simp only [coe_ltAddSubgroupOfNeZero, Set.mem_ofPred_eq, smul_eq_mul, map_mul, map_pow]
  rw [hw ⟨s, hs⟩, hw ⟨a, ha⟩]
  exact (mul_le_of_le_one_right' (hle _)).trans_lt hlt

end Valuation
