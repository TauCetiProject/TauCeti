/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import TauCeti.RingTheory.Invariant.Basic

/-!
# Prime counts in a tower with a finite group action

If the image of the intermediate ring contains the invariants of a finite group acting on the
top ring, the number of primes in each fibre of contraction is bounded by the order of the group.
This bound does not require the rings to be Noetherian or the top ring to be module-finite.
-/

public section

open scoped Pointwise

namespace Ideal

variable {A B C G : Type*} [CommRing A] [CommRing B] [CommRing C] [Algebra A B]
  [Algebra A C] [Algebra B C] [IsScalarTower A B C] [Group G] [Finite G]
  [MulSemiringAction G C] [Algebra.IsInvariant B C G]

/-- If the image of the middle ring contains the invariants of the finite group `G`, the number
of primes above `p` grows by at most `Nat.card G`. The extended cardinality also records
finiteness upstairs when there are only finitely many primes at the middle level. -/
theorem encard_primesOver_le_mul_of_isInvariant (p : Ideal A) :
    (p.primesOver C).encard ≤ (p.primesOver B).encard * Nat.card G := by
  classical
  let contract (Q : p.primesOver C) : p.primesOver B := by
    have := Q.property.1
    have := Q.property.2
    exact ⟨Q.val.under B, inferInstance, inferInstance⟩
  let lift (P : Set.range contract) : p.primesOver C := P.property.choose
  have hlift (P : Set.range contract) : contract (lift P) = P.val := P.property.choose_spec
  let index (Q : p.primesOver C) : Set.range contract := ⟨contract Q, Set.mem_range_self Q⟩
  -- Choose an orbit representative over each prime in the image of contraction.
  have horbit (Q : p.primesOver C) : ∃ g : G, Q.val = g • (lift (index Q)).val := by
    have := (lift (index Q)).property.1
    have := Q.property.1
    exact exists_smul_eq_of_under_eq B G (lift (index Q)).val Q.val
      (congrArg Subtype.val (hlift (index Q)))
  let label (Q : p.primesOver C) : Set.range contract × G := (index Q, (horbit Q).choose)
  have hinj : Function.Injective label := by
    intro Q Q' h
    apply Subtype.ext
    have hi : index Q = index Q' := congrArg Prod.fst h
    have hg : (horbit Q).choose = (horbit Q').choose := congrArg Prod.snd h
    have he := congrArg₂ (· • ·) hg (congrArg (fun P ↦ (lift P).val) hi)
    exact (horbit Q).choose_spec.trans (he.trans (horbit Q').choose_spec.symm)
  calc
    _ ≤ ENat.card (Set.range contract × G) := ENat.card_le_card_of_injective hinj
    _ ≤ _ := by
      rw [ENat.card_prod, ENat.card_eq_coe_natCard G]
      gcongr
      exact ENat.card_le_card_of_injective Subtype.val_injective

end Ideal
