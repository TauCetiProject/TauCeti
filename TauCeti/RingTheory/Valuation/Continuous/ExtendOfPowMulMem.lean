/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.Continuous.Basic
public import TauCeti.RingTheory.Valuation.ExtendOfPowMulMem
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Continuity of the extension of a valuation from an open subring

Let `R` be an open subring of a topological ring `A`, and let `s ∈ R` be a central element such that
some power of `s` carries each element of `A` into `R`. A valuation `v` of `R` with `v s ≠ 0` has a
unique extension to `A`, `Valuation.extendOfPowMulMem`. This file shows that the extension is
continuous if and only if `v` is, and gives a criterion by the powers of `v s` when `s` is a unit of
`A`. It applies to a ring of integral elements `A⁺` of a Tate ring and a pseudouniformiser `s ∈ A⁺`.

## Main results

* `Valuation.isContinuous_extendOfPowMulMem_iff`: the extension is continuous if and only if `v` is.
* `Valuation.isContinuous_extendOfPowMulMem`: the extension is continuous if `s` is a unit of `A`,
  `v ≤ 1` and the powers of `v s` fall below every nonzero value of `v`.

## References

* P. Scholze, *Perfectoid spaces*, Publ. Math. IHÉS 116 (2012), §6, proof of
  Corollary 6.7.
-/

public section

namespace Valuation

variable {A : Type*} [Ring A] [TopologicalSpace A] [SeparatelyContinuousAdd A]
  [ContinuousConstSMul A A] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {R : Subring A}

/-- Let `R` be an open subring of `A` and `s ∈ R` a central element with powers that carry each
element of `A` into `R`. The extension to `A` of a valuation `v` of `R` with `v s ≠ 0` is continuous
if and only if `v` is continuous. -/
theorem isContinuous_extendOfPowMulMem_iff (hR : IsOpen (R : Set A)) (v : Valuation R Γ₀) {s : A}
    (hs : s ∈ R) (hcomm : ∀ a : A, Commute s a) (hpow : ∀ a : A, ∃ n : ℕ, s ^ n * a ∈ R)
    (h0 : v ⟨s, hs⟩ ≠ 0) :
    (v.extendOfPowMulMem hs hcomm hpow h0).IsContinuous ↔ v.IsContinuous := by
  set w := v.extendOfPowMulMem hs hcomm hpow h0
  have hw (a : R) : w a = v a := v.extendOfPowMulMem_coe hs hcomm hpow h0 a
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hv : w.comap R.subtype = v := Valuation.ext hw
    exact hv ▸ h.comap continuous_subtypeVal
  refine (isContinuous_iff_of_hasBasis_nhds_zero (nhds (0 : A)).basis_sets).mpr fun b hb ↦ ?_
  obtain ⟨k, hk⟩ := hpow b
  have hsk : w (s ^ k) ≠ 0 := by
    rw [map_pow, hw ⟨s, hs⟩]
    exact pow_ne_zero k h0
  -- the elements `a` with `s ^ k * a ∈ R` and `v (s ^ k * a) < v (s ^ k * b)` form an open set
  have hU := (hR.isOpenMap_subtypeVal _ (isContinuous_def.mp h ⟨_, hk⟩)).preimage
    (continuous_const_smul (s ^ k))
  refine ⟨_, hU.mem_nhds ⟨0, ?_, (smul_zero _).symm⟩, ?_⟩
  · have hpos : v 0 < v ⟨_, hk⟩ := by
      rw [map_zero, ← hw, map_mul]
      exact pos_iff_ne_zero.mpr (mul_ne_zero hsk hb)
    exact hpos
  · rintro a ⟨x, hx, hxa⟩
    have hlt : v x < v ⟨_, hk⟩ := hx
    rw [← hw, ← hw, hxa] at hlt
    simp only [smul_eq_mul, map_mul] at hlt
    exact lt_of_mul_lt_mul_left' hlt

/-- Let `R` be an open subring of `A` and `s ∈ R` a central unit of `A` with powers that carry each
element of `A` into `R`. If `v ≤ 1` is a valuation of `R` with `v s ≠ 0`, and the powers of `v s`
fall below every nonzero value of `v`, then the extension of `v` to `A` is continuous. -/
theorem isContinuous_extendOfPowMulMem (hR : IsOpen (R : Set A)) (v : Valuation R Γ₀) {s : A}
    (hs : s ∈ R) (hcomm : ∀ a : A, Commute s a) (hpow : ∀ a : A, ∃ n : ℕ, s ^ n * a ∈ R)
    (h0 : v ⟨s, hs⟩ ≠ 0) (hu : IsUnit s) (hle : ∀ a, v a ≤ 1)
    (hv : ∀ a, v a ≠ 0 → ∃ n : ℕ, v ⟨s, hs⟩ ^ n < v a) :
    (v.extendOfPowMulMem hs hcomm hpow h0).IsContinuous := by
  have : SeparatelyContinuousAdd R :=
    { continuous_const_add := fun {a} ↦ continuous_induced_rng.mpr
        ((SeparatelyContinuousAdd.continuous_const_add (a := (a : A))).comp continuous_subtypeVal)
      continuous_add_const := fun {a} ↦ continuous_induced_rng.mpr
        ((SeparatelyContinuousAdd.continuous_add_const (a := (a : A))).comp
          continuous_subtypeVal) }
  refine (isContinuous_extendOfPowMulMem_iff hR v hs hcomm hpow h0).mpr
    ((isContinuous_iff_of_hasBasis_nhds_zero (nhds (0 : R)).basis_sets).mpr fun b hb ↦ ?_)
  obtain ⟨n, hn⟩ := hv b hb
  -- the neighbourhood `s ^ n * R` of `0` consists of elements of value `< v b`
  refine ⟨_, (((hu.pow n).isOpenMap_smul _ hR).preimage continuous_subtypeVal).mem_nhds
    ⟨0, R.zero_mem, smul_zero _⟩, ?_⟩
  rintro x ⟨a, ha, hax⟩
  obtain rfl : ⟨s, hs⟩ ^ n * ⟨a, ha⟩ = x := Subtype.ext hax
  have hlt : v (⟨s, hs⟩ ^ n * ⟨a, ha⟩) < v b := by
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_right' (hle _)).trans_lt hn
  exact hlt

end Valuation
