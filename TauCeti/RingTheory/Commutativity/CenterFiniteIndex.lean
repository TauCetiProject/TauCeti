/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# A division ring whose central units have finite index is commutative

Let `D` be a division ring such that the center of the unit group `Dˣ` has finite index in `Dˣ`.
Then every element of `D` is central.

## Main statements

* `Units.val_mem_subringCenter_iff`: a unit of `D` is central in `D` if and only if it is central
  in `Dˣ`.
* `TauCeti.mem_center_of_finiteIndex`: if the center of `Dˣ` has finite index in `Dˣ`, then
  every element of `D` lies in the center of `D`.

## Implementation notes

If `D` is finite, it is commutative by `littleWedderburn`. If `D` is infinite, some coset of the
center of `Dˣ` is infinite, so the center is infinite. Then two of the elements `x + l`, with `l`
central, lie in the same coset, and this shows that `x` is a quotient of central elements.

## References

* R. Hazrat, M. Mahdavi-Hezavehi and M. Motiee, *Multiplicative groups of division rings*,
  arXiv:1302.0596v2, §1, p. 3: this is the last step of the proof of Herstein's theorem there.
-/

public section

namespace TauCeti

variable {D : Type*} [DivisionRing D]

/-- A unit of the division ring `D` lies in the center of `D` if and only if it lies in the
center of the unit group `Dˣ`. -/
theorem _root_.Units.val_mem_subringCenter_iff {u : Dˣ} :
    (u : D) ∈ Subring.center D ↔ u ∈ Subgroup.center Dˣ := by
  rw [← SetLike.mem_coe, ← SetLike.mem_coe (x := u), Subring.coe_center, Subgroup.coe_center,
    Set.center_units_eq, Set.mem_preimage]

/-- If the center of the unit group `Dˣ` has finite index in `Dˣ`, then every element of the
division ring `D` is central. -/
theorem mem_center_of_finiteIndex [(Subgroup.center Dˣ).FiniteIndex] (x : D) :
    x ∈ Subring.center D := by
  rcases finite_or_infinite Dˣ with hD | hD
  · -- A finite division ring is a field by `littleWedderburn`, with the multiplication of `D`.
    have : Finite D := Finite.of_surjective (fun o : Option Dˣ => o.elim 0 Units.val) fun y => by
      rcases eq_or_ne y 0 with rfl | hy
      exacts [⟨none, rfl⟩, ⟨some (Units.mk0 y hy), rfl⟩]
    exact Subring.mem_center_iff.2 fun g => mul_comm g x
  -- `F u` is the coset of `u`; two units in the same coset differ by a central factor.
  let F : Dˣ → Dˣ ⧸ Subgroup.center Dˣ := QuotientGroup.mk
  have hF : ∀ u v, F u = F v → ((v⁻¹ * u : Dˣ) : D) ∈ Subring.center D := fun u v h =>
    Units.val_mem_subringCenter_iff.2 (QuotientGroup.eq.1 h.symm)
  -- The center is infinite: `u ↦ v⁻¹ * u` embeds an infinite coset into it.
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber F
  obtain ⟨⟨v, hv⟩⟩ := hy.nonempty
  have : Infinite (Subring.center D) := Infinite.of_injective
    (fun u : F ⁻¹' {y} => (⟨_, hF u v ((Set.mem_singleton_iff.1 u.property).trans
      (Set.mem_singleton_iff.1 hv).symm)⟩ : Subring.center D))
    fun u w huw => Subtype.ext (mul_left_cancel (Units.ext (congrArg Subtype.val huw)))
  by_contra hx
  have hne : ∀ l : Subring.center D, x + l ≠ 0 := fun l h =>
    hx (eq_neg_of_add_eq_zero_left h ▸ neg_mem l.property)
  -- Two of the elements `x + l` with `l` central lie in the same coset.
  obtain ⟨l, m, hlm, hG⟩ := Finite.exists_ne_map_eq_of_infinite fun l : Subring.center D =>
    F (Units.mk0 _ (hne l))
  have hc := hF _ _ hG
  set c := (((Units.mk0 _ (hne m))⁻¹ * Units.mk0 _ (hne l) : Dˣ) : D) with hc_def
  have h : x + l = (x + m) * c := by simp [hc_def, mul_inv_cancel_left₀ (hne m)]
  rcases eq_or_ne c 1 with hc₁ | hc₁
  · rw [hc₁, mul_one, add_right_inj] at h
    exact hlm (Subtype.ext h)
  -- From `x * (1 - c) = m * c - l` and `c ≠ 1`, the element `x` is a quotient of central ones.
  have h' : x * (1 - c) = m * c - l := by linear_combination (norm := noncomm_ring) h
  rw [← eq_div_iff (sub_ne_zero.2 hc₁.symm)] at h'
  -- The quotient of two elements of the field `Subring.center D` is again in it.
  apply hx
  rw [h', ← Subring.center.coe_div ⟨_, sub_mem (mul_mem m.property hc) l.property⟩
    ⟨_, sub_mem (one_mem _) hc⟩]
  exact SetLike.coe_mem _

end TauCeti
