/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BigOperators.MultiIndexChoose
public import TauCeti.RingTheory.Derivation.Coordinates
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Sub.Prod

/-!
# Multivariate Leibniz rule for commuting derivations

The operator `multiIndexDeriv` differentiates along a family of commuting derivations.
In the product formula the summation index records the derivatives falling on the
**second** factor. Pascal's rule handles one further derivative in any direction.
-/

public section

open Finset

namespace TauCeti

variable {R A ι : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [Fintype ι]
  [DecidableEq ι]

/-- Product rule for a multi-index of commuting derivations, in arbitrary characteristic. -/
theorem multiIndexDeriv_mul (d : ι → Derivation R A A)
    (hd : ∀ i j, Commute (d i : Module.End R A) (d j)) (α : ι → ℕ) (f g : A) :
    multiIndexDeriv d hd α (f * g) =
      ∑ β ∈ Iic α, multiIndexChoose α β •
        (multiIndexDeriv d hd (α - β) f * multiIndexDeriv d hd β g) := by
  induction α using WellFounded.induction (measure (fun a : ι → ℕ ↦ ∑ i, a i)).wf with
  | h α ih =>
    by_cases h : α = 0
    · subst α
      simp
    obtain ⟨γ, i, rfl, hγ⟩ := exists_eq_add_single h
    have ht : ∑ j, γ j < ∑ j, (γ + Pi.single i 1 : ι → ℕ) j := by
      rw [hγ]
      exact Nat.lt_succ_self _
    rw [multiIndexDeriv_add_single', mul_apply_eq_comp, ih γ ht, map_sum,
      sum_Iic_add_single_multiIndexChoose]
    refine sum_congr rfl fun β hβ ↦ ?_
    have hsub : γ + Pi.single i 1 - β = γ - β + Pi.single i 1 :=
      (tsub_add_eq_add_tsub (mem_Iic.mp hβ)).symm
    rw [map_nsmul, Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      add_tsub_add_eq_tsub_right,
      hsub, multiIndexDeriv_add_single', multiIndexDeriv_add_single', mul_apply_eq_comp,
      mul_apply_eq_comp, mul_comm (multiIndexDeriv d hd β g), Derivation.coeFn_coe]

end TauCeti
