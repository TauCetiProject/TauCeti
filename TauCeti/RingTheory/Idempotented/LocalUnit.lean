/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.GroupWithZero.Subgroup
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Algebra.Ring.Idempotent
import Mathlib.Algebra.Module.BigOperators
import TauCeti.Algebra.GroupAction.Pointwise

/-!
# Left units for finite lists of idempotents

Let `e₁, …, eₙ` be idempotents of a ring such that for all `j < i` there is `k < i` with
`eₖ eᵢ eⱼ = eᵢ eⱼ`. Then the right ideal `∑ eᵢ R` contains a left unit for all the `eᵢ`.
Consequently, let `e` be a family of idempotents in which every finite set lies in a list with this
order condition, and let `N` be a submodule of a module `M`. If `N` is contained in the sum of the
subgroups `e_a M`, then `N` is the sum of the subgroups `e_a N`.

The order condition holds for the idempotents attached to the vertices of a tree, listed by
distance from a root, in the systems of idempotents on buildings of Meyer and Solleveld.

## Main results

* `TauCeti.exists_forall_sum_mul_mul_eq_of_exists_lt`: the left unit for a finite list of
  idempotents with the order condition.
* `TauCeti.iSup_smul_eq_of_exists_lt`: under the order condition, a submodule contained in the sum
  of the subgroups `e_a M` is the sum of its subgroups `e_a N`.

## References

* R. Meyer and M. Solleveld, *Resolutions for representations of reductive p-adic groups via
  their buildings*, J. Reine Angew. Math. 647 (2010), for the consistency conditions on
  systems of idempotents. The induction on the list used here is elementary.
-/

public section

open scoped Pointwise

namespace TauCeti

/-- Let `e₁, …, eₙ` be idempotents such that for all `j < i` there is `k < i` with
`eₖ eᵢ eⱼ = eᵢ eⱼ`. Then some element `∑ eᵢ rᵢ` fixes every `eⱼ` under left multiplication. -/
theorem exists_forall_sum_mul_mul_eq_of_exists_lt {R : Type*} [NonUnitalRing R] {n : ℕ}
    (e : Fin n → R) (he : ∀ i, IsIdempotentElem (e i))
    (h : ∀ i j, j < i → ∃ k < i, e k * e i * e j = e i * e j) :
    ∃ r : Fin n → R, ∀ j, (∑ i, e i * r i) * e j = e j := by
  suffices ∀ m ≤ n, ∃ r : Fin n → R, ∀ j : Fin n, (j : ℕ) < m → (∑ i, e i * r i) * e j = e j by
    obtain ⟨r, hr⟩ := this n le_rfl
    exact ⟨r, fun j => hr j j.isLt⟩
  intro m
  induction m with
  | zero => exact fun _ => ⟨0, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro hm
    obtain ⟨r, hr⟩ := ih (by omega)
    let a : Fin n := ⟨m, hm⟩
    let u := ∑ i, e i * r i
    -- The new element is `u + e a - u * e a`.
    have hu : ∑ i, e i * (r i - r i * e a + Pi.single (M := fun _ => R) a (e a) i) =
        u - u * e a + e a := by
      simp [u, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← mul_assoc, ← Finset.sum_mul, Pi.single_apply, (he a).eq]
    refine ⟨fun i => r i - r i * e a + Pi.single (M := fun _ => R) a (e a) i, fun j hj => ?_⟩
    rw [hu, add_mul, sub_mul, mul_assoc u]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · obtain ⟨k, hk, hkj⟩ := h a j hj
      have key : u * (e a * e j) = e a * e j := by
        rw [← hkj]
        simp only [← mul_assoc]
        rw [(hr k hk : u * e k = e k)]
      rw [key, (hr j hj : u * e j = e j), sub_add_cancel]
    · obtain rfl : j = a := Fin.ext hj
      rw [(he a).eq, sub_self, zero_add]

/-- Let `e` be a family of idempotents of `R` in which every finite set of indices lies in a list
`x₁, …, xₙ` such that for all `j < i` there is `k < i` with `e(xₖ) e(xᵢ) e(xⱼ) = e(xᵢ) e(xⱼ)`.
If a submodule `N` of an `R`-module `M` is contained in the sum of the subgroups `e a • M`, then
`N` is the sum of the subgroups `e a • N`. -/
theorem iSup_smul_eq_of_exists_lt {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (e : ι → R) (he : ∀ a, IsIdempotentElem (e a))
    (h : ∀ s : Finset ι, ∃ (n : ℕ) (x : Fin n → ι), (∀ a ∈ s, a ∈ Set.range x) ∧
      ∀ i j, j < i → ∃ k < i, e (x k) * e (x i) * e (x j) = e (x i) * e (x j))
    (N : Submodule R M) (hN : N.toAddSubgroup ≤ ⨆ a, e a • (⊤ : AddSubgroup M)) :
    ⨆ a, e a • N.toAddSubgroup = N.toAddSubgroup := by
  refine le_antisymm (iSup_le fun a y hy => ?_) fun m hm => ?_
  · obtain ⟨z, hz, rfl⟩ := (AddSubgroup.mem_smul_pointwise_iff_exists _ _ _).1 hy
    exact N.smul_mem _ hz
  obtain ⟨s, hs⟩ := AddSubgroup.exists_finset_forall_smul_eq_self_of_mem_iSup_smul e (hN hm)
  obtain ⟨n, x, hx, hlt⟩ := h s
  obtain ⟨r, hr⟩ := exists_forall_sum_mul_mul_eq_of_exists_lt (fun i => e (x i))
    (fun i => he (x i)) hlt
  have hum : (∑ i, e (x i) * r i) • m = m := hs _ fun a ha => by
    obtain ⟨i, rfl⟩ := hx a ha
    exact hr i
  rw [← hum, Finset.sum_smul]
  refine sum_mem fun i _ => AddSubgroup.mem_iSup_of_mem (x i) ?_
  rw [mul_smul]
  exact AddSubgroup.smul_mem_pointwise_smul _ _ _ (N.smul_mem _ hm)

end TauCeti
