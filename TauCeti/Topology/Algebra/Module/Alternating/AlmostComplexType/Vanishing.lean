/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Module.Alternating.AlmostComplexType
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Forms of type `(p,q)` vanish beyond the complex dimension

Let `J` be an endomorphism with `J² = -1` of a real vector space `V` of finite dimension `2n`. A
form of type `(p,q)` on `V` vanishes as soon as `n < p` or `n < q`. The results are stated without
naming `n`, with the hypothesis `finrank ℝ V < 2 * p` or `finrank ℝ V < 2 * q`.

A form of type `(k,0)` is complex-linear in each argument, so it vanishes on `v₁, …, v_k` when
these vectors are dependent over `ℂ`, that is when `v₁, J v₁, …, v_k, J v_k` are dependent over
`ℝ`. The other types reduce to this one by contraction: if `ω` has type `(p, q + 1)` then
`ι_v ω + i ι_{J v} ω` has type `(p,q)`, and when these contractions all vanish `ω` is
complex-linear in each argument, so it has type `(k,0)` as well and vanishes.

## Main results

* `ContinuousAlternatingMap.IsOfType.eq_zero_of_finrank_lt_two_mul_left`: a form of type `(p,q)`
  vanishes if `finrank ℝ V < 2 * p`.
* `ContinuousAlternatingMap.IsOfType.eq_zero_of_finrank_lt_two_mul_right`: a form of type `(p,q)`
  vanishes if `finrank ℝ V < 2 * q`.

## References

* Daniel Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005,
  Section 1.2.
-/

public section

noncomputable section

open Complex Module

namespace ContinuousAlternatingMap

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [FiniteDimensional ℝ V]
  {F : Type*} [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]
  [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousConstSMul ℂ F]
  {J : V →L[ℝ] V} {k p q : ℕ} {ω : V [⋀^Fin k]→L[ℝ] F}

/-- A form of type `(k,0)` vanishes if `finrank ℝ V < 2 * k`. -/
private theorem IsOfType.eq_zero_of_finrank_lt_of_zero (hJ : ∀ v, J (J v) = -v)
    (h : ω.IsOfType J k 0) (hk : finrank ℝ V < 2 * k) : ω = 0 := by
  ext v
  -- The `2k` vectors `v i`, `J (v i)` are linearly dependent.
  have hdep : ¬ LinearIndependent ℝ (Sum.elim v (J ∘ v)) := fun hli ↦ by
    have := hli.fintype_card_le_finrank
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    omega
  obtain ⟨g, hg, j, hj⟩ := Fintype.not_linearIndependent_iff.1 hdep
  rw [Fintype.sum_sum_type] at hg
  simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply] at hg
  obtain ⟨i, hi⟩ : ∃ i, g (.inl i) ≠ 0 ∨ g (.inr i) ≠ 0 := by
    rcases j with i | i
    exacts [⟨i, .inl hj⟩, ⟨i, .inr hj⟩]
  -- Substitute the relation for the argument `v i`: only the terms in `v i` and `J (v i)` survive.
  have hJv (l : Fin k) : ω (Function.update v i (J (v l))) =
      I • ω (Function.update v i (v l)) := by
    simpa using h.apply_update_eq_I_smul hJ (Function.update v i (v l)) i
  have hne (l : Fin k) (hl : l ≠ i) : ω (Function.update v i (v l)) = 0 :=
    ω.map_eq_zero_of_eq _ (i := l) (j := i) (by simp [hl]) hl
  have hsum : ((g (.inl i) : ℂ) + g (.inr i) * I) • ω v = 0 := by
    have h₀ : ω (Function.update v i
        (∑ l, g (.inl l) • v l + ∑ l, g (.inr l) • J (v l))) = 0 := by
      rw [hg]
      exact ω.map_coord_zero i (by simp)
    rw [ω.map_update_add, ← coe_toAlternatingMap, AlternatingMap.map_update_sum,
      AlternatingMap.map_update_sum] at h₀
    simp only [AlternatingMap.map_update_smul, coe_toAlternatingMap, hJv] at h₀
    rw [Finset.sum_eq_single i (fun l _ hl ↦ by simp [hne l hl]) (by simp),
      Finset.sum_eq_single i (fun l _ hl ↦ by simp [hne l hl]) (by simp),
      Function.update_eq_self] at h₀
    have hr (r : ℝ) (x : F) : (r : ℂ) • x = r • x := algebraMap_smul ℂ r x
    rw [add_smul, mul_smul, hr, hr, h₀]
  refine (smul_eq_zero.1 hsum).resolve_left fun h₀ ↦ ?_
  have hre := congrArg re h₀
  have him := congrArg im h₀
  simp at hre him
  simp [hre, him] at hi

/-- **Forms of type `(p,q)` vanish beyond the complex dimension.** For `J² = -1` on a real vector
space of dimension less than `2 * p`, every form of type `(p,q)` vanishes. -/
theorem IsOfType.eq_zero_of_finrank_lt_two_mul_left (hJ : ∀ v, J (J v) = -v)
    (h : ω.IsOfType J p q) (hp : finrank ℝ V < 2 * p) : ω = 0 := by
  induction q generalizing k with
  | zero =>
    obtain rfl : p = k := h.add_eq
    exact h.eq_zero_of_finrank_lt_of_zero hJ hp
  | succ q ih =>
    obtain rfl : p + q + 1 = k := h.add_eq
    have : ContinuousConstSMul ℝ F := IsScalarTower.continuousConstSMul ℝ ℂ F
    -- The contractions `ι_v ω + i ι_{J v} ω` have type `(p,q)`, so they vanish.
    have hι (v : V) : ω.curryLeftTopological (J v) = I • ω.curryLeftTopological v := by
      have h₀ := ih (h.curryLeftTopological_add_I_smul hJ v)
      rw [← sub_eq_zero, ← smul_eq_zero_iff_right I_ne_zero, smul_sub, smul_smul, I_mul_I,
        neg_one_smul, sub_neg_eq_add]
      exact (add_comm _ _).trans h₀
    -- So `ω` is complex-linear in the first argument, hence in each argument by antisymmetry.
    have h' : ω.IsOfType J (p + q + 1) 0 := by
      refine isOfType_of_apply_update_eq_I_smul fun v i ↦ ?_
      have h0 (w : Fin (p + q + 1) → V) :
          ω (Function.update w 0 (J (w 0))) = I • ω w := by
        have := congrArg (fun φ ↦ φ (Fin.tail w)) (hι (w 0))
        have hw : Function.update w 0 (J (w 0)) = Fin.cons (J (w 0)) (Fin.tail w) := by
          ext l
          refine Fin.cases ?_ (fun _ ↦ ?_) l <;> simp [Fin.tail]
        rw [hw]
        simpa [curryLeftTopological_apply_apply, Matrix.vecCons] using this
      have hswap (w : Fin (p + q + 1) → V) (i : Fin (p + q + 1)) (hi : i ≠ 0) :
          ω (w ∘ Equiv.swap 0 i) = -ω w := ω.toAlternatingMap.map_swap w hi.symm
      rcases eq_or_ne i 0 with rfl | hi
      · exact h0 v
      · have := h0 (v ∘ Equiv.swap 0 i)
        rw [hswap v i hi, Function.comp_apply, Equiv.swap_apply_left, smul_neg] at this
        rw [← neg_inj, ← this, ← hswap _ i hi, Function.update_comp_equiv]
        simp
    exact h.eq_zero_of_ne h' (by simp)

/-- **Forms of type `(p,q)` vanish beyond the complex dimension.** For `J² = -1` on a real vector
space of dimension less than `2 * q`, every form of type `(p,q)` vanishes. -/
theorem IsOfType.eq_zero_of_finrank_lt_two_mul_right (hJ : ∀ v, J (J v) = -v)
    (h : ω.IsOfType J p q) (hq : finrank ℝ V < 2 * q) : ω = 0 := by
  -- `J³ = -J` exchanges the types `(p,q)` and `(q,p)`.
  have hJ' (v : V) : (J ∘L J ∘L J) v = -J v := hJ (J v)
  exact (h.of_forall_apply_eq_neg hJ').eq_zero_of_finrank_lt_two_mul_left
    (fun v ↦ by simp [hJ', hJ]) hq

end ContinuousAlternatingMap
