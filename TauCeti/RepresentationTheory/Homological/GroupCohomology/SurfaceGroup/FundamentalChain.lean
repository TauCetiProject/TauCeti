/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.SurfaceGroup.CupPairing

/-!
# Evaluating two-cochains on the fundamental chain of a closed surface group

Let `π = S⁺(g, 0)` be the fundamental group of the closed orientable surface of genus `g`. The
fundamental class of the surface is represented by the bar two-chain which runs through the letters
of the relator `[a₁, b₁] ⋯ [a_g, b_g]`, `[a, b] = a⁻¹ b⁻¹ a b`: the `i`-th handle, read after the
product `q` of the earlier handles, contributes

`[q a⁻¹ b⁻¹ | a] - [q a⁻¹ | a] + [q a⁻¹ b⁻¹ a | b] - [q a⁻¹ b⁻¹ | b]`.

This file defines the evaluation of a function of two variables `z : π → π → M` on this chain
(`TauCeti.SurfaceGroup.Orientable.evalFundamentalChain`), and proves the two facts which make it
the evaluation of classes in `H²(π; M)` on the fundamental class:

* the chain is a cycle: the coboundary `(γ, δ) ↦ c δ - c (γ δ) + c γ` of a one-cochain evaluates to
  zero (`TauCeti.SurfaceGroup.Orientable.evalFundamentalChain_coboundary`);
* the cup product pairing `Representation.orientableCocyclesPairing` of two one-cocycles `u`, `u'`
  is the value of their cup product `(γ, δ) ↦ B (u γ) (ρ γ (u' δ))`
  (`Representation.orientableCocyclesPairing_eq_evalFundamentalChain`).

## References

* W. M. Goldman, *The symplectic nature of fundamental groups of surfaces*, Advances in
  Mathematics 54 (1984), 200–225, §§1.4–1.5.
* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter II, §5 (the two-cycle of a one-relator presentation) and Chapter V, §3.
-/

public section

open TauCeti.SurfaceGroup groupCohomology
open FreeGroup (of)

namespace TauCeti.SurfaceGroup.Orientable

variable {g : ℕ} {M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- The product of the first `n` handle commutators, in the surface group. -/
private def handleProd (g n : ℕ) : Orientable g 0 :=
  PresentedGroup.mk _ ((List.ofFn (orientableHandle g 0)).take n).prod

private theorem handleProd_succ (i : Fin g) :
    handleProd g (i + 1) = handleProd g i * (a g 0 i)⁻¹ * (b g 0 i)⁻¹ * a g 0 i * b g 0 i := by
  rw [handleProd, handleProd, List.prod_take_succ _ _ (by simp), List.getElem_ofFn, map_mul,
    map_orientableHandle]
  simp only [a_def, b_def, PresentedGroup.of, mul_assoc]

private theorem handleProd_self : handleProd g g = handleProd g 0 := by
  rw [handleProd, handleProd, List.take_of_length_le (by simp), ← orientableRelator_zero_eq_prod,
    List.take_zero, List.prod_nil, map_one]
  exact PresentedGroup.one_of_mem (Set.mem_singleton _)

/-- **Evaluation on the fundamental chain of a closed surface group**: the value of a function
`z : π → π → M`, for `π = S⁺(g, 0)`, on the bar two-chain of the relator
`[a₁, b₁] ⋯ [a_g, b_g]` representing the fundamental class of the surface
(`TauCeti.SurfaceGroup.Orientable.evalFundamentalChain_apply`). -/
def evalFundamentalChain : (Orientable g 0 → Orientable g 0 → M) →+ M where
  toFun z := ∑ i : Fin g,
    (z (handleProd g i * (a g 0 i)⁻¹ * (b g 0 i)⁻¹) (a g 0 i) -
        z (handleProd g i * (a g 0 i)⁻¹) (a g 0 i) +
      (z (handleProd g i * (a g 0 i)⁻¹ * (b g 0 i)⁻¹ * a g 0 i) (b g 0 i) -
        z (handleProd g i * (a g 0 i)⁻¹ * (b g 0 i)⁻¹) (b g 0 i)))
  map_zero' := by simp
  map_add' z z' := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.add_apply]
    abel

/-- The defining formula of `TauCeti.SurfaceGroup.Orientable.evalFundamentalChain`, with `q` the
product of the handles before the `i`-th one. -/
theorem evalFundamentalChain_apply (z : Orientable g 0 → Orientable g 0 → M) :
    evalFundamentalChain z = ∑ i : Fin g,
      let q : Orientable g 0 := PresentedGroup.mk _ ((List.ofFn (orientableHandle g 0)).take i).prod
      (z (q * (a g 0 i)⁻¹ * (b g 0 i)⁻¹) (a g 0 i) - z (q * (a g 0 i)⁻¹) (a g 0 i) +
        (z (q * (a g 0 i)⁻¹ * (b g 0 i)⁻¹ * a g 0 i) (b g 0 i) -
          z (q * (a g 0 i)⁻¹ * (b g 0 i)⁻¹) (b g 0 i))) :=
  (rfl)

/-- Evaluation on the fundamental chain is natural in the coefficients. -/
theorem map_evalFundamentalChain (φ : M →+ N) (z : Orientable g 0 → Orientable g 0 → M) :
    φ (evalFundamentalChain z) = evalFundamentalChain fun γ δ ↦ φ (z γ δ) := by
  simp only [evalFundamentalChain_apply, map_sum, map_add, map_sub]

/-- In genus zero the fundamental chain is empty. -/
theorem evalFundamentalChain_eq_zero_of_genus_zero (z : Orientable 0 0 → Orientable 0 0 → M) :
    evalFundamentalChain z = 0 := by
  rw [evalFundamentalChain_apply, Finset.univ_eq_empty, Finset.sum_empty]

/-- **The fundamental chain is a cycle**: the coboundary of a one-cochain evaluates to zero. -/
theorem evalFundamentalChain_coboundary (c : Orientable g 0 → M) :
    evalFundamentalChain (fun γ δ ↦ c δ - c (γ * δ) + c γ) = 0 := by
  have h (i : Fin g) :
      (c (a g 0 i) - c (handleProd g i * (a g 0 i)⁻¹ * (b g 0 i)⁻¹ * a g 0 i) +
            c (handleProd g i * (a g 0 i)⁻¹ * (b g 0 i)⁻¹) -
          (c (a g 0 i) - c (handleProd g i * (a g 0 i)⁻¹ * a g 0 i) +
            c (handleProd g i * (a g 0 i)⁻¹)) +
        (c (b g 0 i) - c (handleProd g i * (a g 0 i)⁻¹ * (b g 0 i)⁻¹ * a g 0 i * b g 0 i) +
            c (handleProd g i * (a g 0 i)⁻¹ * (b g 0 i)⁻¹ * a g 0 i) -
          (c (b g 0 i) - c (handleProd g i * (a g 0 i)⁻¹ * (b g 0 i)⁻¹ * b g 0 i) +
            c (handleProd g i * (a g 0 i)⁻¹ * (b g 0 i)⁻¹)))) =
      c (handleProd g i) - c (handleProd g (i + 1)) := by
    rw [handleProd_succ, inv_mul_cancel_right, inv_mul_cancel_right]
    abel
  refine (evalFundamentalChain_apply _).trans ((Finset.sum_congr rfl fun i _ ↦ h i).trans ?_)
  rw [Fin.sum_univ_eq_sum_range (fun n ↦ c (handleProd g n) - c (handleProd g (n + 1))) g,
    Finset.sum_range_sub' (fun n ↦ c (handleProd g n)) g, handleProd_self, sub_self]

/-- **Hyperbolic pairs of characters.** Let `P` and `Q` be homomorphisms from the surface group to
the additive group of a ring such that `P` is `1` at `a_j` and `0` at the other `a_i`, and `Q` is
`1` at `b_j` and `0` at the other `b_i` and at every `a_i`. Then their cup product has the value
`1` on the fundamental chain. -/
theorem evalFundamentalChain_mul_eq_one {R : Type*} [Ring R] (j : Fin g)
    {P Q : Orientable g 0 →* Multiplicative R}
    (hPa : ∀ i, P (a g 0 i) = .ofAdd (if i = j then 1 else 0)) (hQa : ∀ i, Q (a g 0 i) = 1)
    (hQb : ∀ i, Q (b g 0 i) = .ofAdd (if i = j then 1 else 0)) :
    evalFundamentalChain (fun γ δ ↦ (P γ).toAdd * (Q δ).toAdd) = 1 := by
  rw [evalFundamentalChain_apply]
  simp [hPa, hQa, hQb]

end TauCeti.SurfaceGroup.Orientable

namespace Representation

variable {g : ℕ} {k : Type} [CommRing k] {V : Type} [AddCommGroup V] [Module k V]
  (ρ : Representation k (Orientable g 0) V) (B : LinearMap.BilinForm k V)

/-- **The cup product pairing is the cup product evaluated on the fundamental chain.** For
one-cocycles `u`, `u'` of `S⁺(g, 0)`, the pairing `Representation.orientableCocyclesPairing` is the
value of the cup product `(γ, δ) ↦ B (u γ) (ρ γ (u' δ))` on the fundamental chain of the surface
group. -/
theorem orientableCocyclesPairing_eq_evalFundamentalChain (u u' : cocycles₁ (Rep.of ρ)) :
    orientableCocyclesPairing ρ B u u' =
      Orientable.evalFundamentalChain fun γ δ ↦ B (u γ) (ρ γ (u' δ)) := by
  rw [orientableCocyclesPairing_apply, orientableCupPairing_apply,
    Orientable.evalFundamentalChain_apply]
  simp only [foxMap_cocyclesEvalOf, cocyclesEvalOf_apply, Orientable.a_def, Orientable.b_def,
    PresentedGroup.of, map_mul, map_inv, MonoidHom.comp_apply]

end Representation
