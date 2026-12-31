/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic.LinearCombination

/-!
# Biderivations and algebra generators

A biderivation of a commutative `R`-algebra `A` with values in an `A`-module `M` is an `R`-bilinear
map `A × A → M` that is a derivation in each argument. We write it as a derivation
`δ : Derivation R A (Derivation R A M)`, with values `δ a b`. The results below test identities of
a biderivation on a set of `R`-algebra generators of `A`.

## Main results

* `Derivation.apply_add_apply_swap_eq_zero_of_adjoin_eq_top`: skew-symmetry is tested on generators.
* `Derivation.apply_self_eq_zero_of_adjoin_eq_top`: a biderivation that is alternating and
  skew-symmetric on generators is alternating.
* `Derivation.map_apply_eq_lie_of_adjoin_eq_top`: for `M = A` and a biderivation that is
  skew-symmetric on generators, the Jacobi identity is tested on generators.
-/

public section

open Algebra

namespace Derivation

section Module

variable {R A M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [AddCommMonoid M]
  [Module R M] [Module A M] [SMulCommClass R A M]
  (δ : Derivation R A (Derivation R A M)) {s : Set A}

/-- A biderivation that is skew-symmetric on algebra generators is skew-symmetric. -/
theorem apply_add_apply_swap_eq_zero_of_adjoin_eq_top (hs : adjoin R s = ⊤)
    (hskew : ∀ a ∈ s, ∀ b ∈ s, δ a b + δ b a = 0) (a b : A) : δ a b + δ b a = 0 := by
  have step (c : A) (hc : ∀ b ∈ s, δ c b + δ b c = 0) (b : A) : δ c b + δ b c = 0 := by
    induction (hs ▸ mem_top : b ∈ adjoin R s) using adjoin_induction with
    | mem b hb => exact hc b hb
    | algebraMap r => simp
    | add x y _ _ hx hy =>
      rw [map_add, map_add, add_apply, add_add_add_comm, hx, hy, add_zero]
    | mul x y _ _ hx hy =>
      rw [leibniz, leibniz, add_apply, smul_apply, smul_apply, add_add_add_comm, ← smul_add,
        ← smul_add, hx, hy, smul_zero, smul_zero, add_zero]
  exact step a (fun c hc ↦ (add_comm _ _).trans (step c (hskew c hc) a)) b

/-- A biderivation that is alternating and skew-symmetric on algebra generators is alternating. -/
theorem apply_self_eq_zero_of_adjoin_eq_top (hs : adjoin R s = ⊤) (hself : ∀ a ∈ s, δ a a = 0)
    (hskew : ∀ a ∈ s, ∀ b ∈ s, δ a b + δ b a = 0) (a : A) : δ a a = 0 := by
  have h := δ.apply_add_apply_swap_eq_zero_of_adjoin_eq_top hs hskew
  induction (hs ▸ mem_top : a ∈ adjoin R s) using adjoin_induction with
  | mem a ha => exact hself a ha
  | algebraMap r => simp
  | add x y _ _ hx hy => simp [hx, hy, h x y]
  | mul x y _ _ hx hy => simp [hx, hy, smul_comm y x, ← smul_add, h y x]

end Module

section Lie

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  (δ : Derivation R A (Derivation R A A)) {s : Set A}

/-- If a biderivation `δ` of `A` is skew-symmetric and satisfies the Jacobi identity in cyclic form
on algebra generators, then the derivation `δ (δ a b)` is the commutator of `δ a` and `δ b` for all
`a` and `b`. -/
theorem map_apply_eq_lie_of_adjoin_eq_top (hs : adjoin R s = ⊤)
    (hskew : ∀ a ∈ s, ∀ b ∈ s, δ a b + δ b a = 0)
    (hjacobi : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s,
      δ a (δ b c) + δ b (δ c a) + δ c (δ a b) = 0) (a b : A) :
    δ (δ a b) = ⁅δ a, δ b⁆ := by
  have hneg (x y : A) : δ x y = -δ y x :=
    eq_neg_of_add_eq_zero_left (δ.apply_add_apply_swap_eq_zero_of_adjoin_eq_top hs hskew x y)
  -- The identity is a derivation in its last argument, so it is enough to test it on `s` there.
  have hext {a b : A} (h : ∀ c ∈ s, δ (δ a b) c = ⁅δ a, δ b⁆ c) : δ (δ a b) = ⁅δ a, δ b⁆ :=
    ext_of_adjoin_eq_top s hs h
  -- It is invariant under rotation, so each argument can be moved to the last place in turn.
  have hrot {a b c : A} (h : δ (δ a b) = ⁅δ a, δ b⁆) : δ (δ b c) a = ⁅δ b, δ c⁆ a := by
    have h := congr($h c)
    simp only [commutator_apply] at h ⊢
    rw [hneg (δ b c) a, hneg c a, hneg b a, map_neg, map_neg, hneg c (δ a b), h]
    ring
  have h₁ (a : A) (ha : a ∈ s) (b : A) (hb : b ∈ s) : δ (δ a b) = ⁅δ a, δ b⁆ :=
    hext fun c hc ↦ by
      have h := hjacobi a ha b hb c hc
      rw [hneg c a, map_neg] at h
      rw [hneg, commutator_apply]
      linear_combination -h
  have h₂ (a : A) (ha : a ∈ s) (b : A) : δ (δ a b) = ⁅δ a, δ b⁆ :=
    hext fun c hc ↦ hrot (h₁ c hc a ha)
  exact hext fun c hc ↦ hrot (h₂ c hc a)

end Lie

end Derivation
