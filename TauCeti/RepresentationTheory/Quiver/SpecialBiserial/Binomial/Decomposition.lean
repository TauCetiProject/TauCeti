/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.SpecialBiserial.Basic

/-!
# Decomposing relations by their initial arrows

Right multiplication by a vertex idempotent picks out the paths starting at that
vertex. With at most two outgoing arrows, each such component of a relation in the
arrow ideal is a difference of two branch elements or lies on a single branch.
This reduction uses neither admissibility nor unique continuation.
-/

public section

namespace TauCeti.PathAlgebra

open _root_.Quiver

universe u v w

variable {k : Type w} {Q : Type u} [Quiver.{v} Q] [Finite Q]

/-- At each source, an element of the arrow ideal is a sum of left multiples of
the outgoing arrows. -/
theorem mul_vertexIdempotent_mem_iSup_span_ofArrow [CommSemiring k] {x : pathAlgebra k Q}
    (hx : x ∈ arrowIdeal k Q) (i : Q) :
    x * vertexIdempotent k i ∈ ⨆ a : Σ j : Q, i ⟶ j, Ideal.span {ofArrow a.2} := by
  rw [arrowIdeal_eq_span_arrows] at hx
  induction hx using Submodule.span_induction with
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul c x _ ha => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ ha
  | mem u hu =>
    obtain ⟨⟨s, t, a⟩, rfl⟩ := hu
    change ofArrow a * vertexIdempotent k i ∈ _
    by_cases h : i = s
    · subst s
      rw [ofArrow_mul_vertexIdempotent_self]
      exact Ideal.mem_iSup_of_mem (⟨t, a⟩ : Σ j : Q, i ⟶ j) (Ideal.mem_span_singleton_self _)
    · rw [ofArrow_eq_ofPath, ofPath_mul_vertexIdempotent_of_ne _ h]
      exact Submodule.zero_mem _

/-- To contain all relations, a submodule need only contain the relations on single
branches and the differences between elements on two distinct branches at one source. -/
theorem restrictScalars_le_of_branch_pairs [CommRing k]
    (hout : ∀ i : Q, ENat.card (Σ j : Q, i ⟶ j) ≤ 2)
    {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided] (hi : I ≤ arrowIdeal k Q)
    {S : Submodule k (pathAlgebra k Q)}
    (hs : ∀ {i j : Q} (a : i ⟶ j) {x : pathAlgebra k Q},
      x ∈ Ideal.span {ofArrow a} → x ∈ I → x ∈ S)
    (hp : ∀ {i j l : Q} (a : i ⟶ j) (b : i ⟶ l),
      (⟨i, j, a⟩ : Σ s t : Q, s ⟶ t) ≠ ⟨i, l, b⟩ → ∀ {x y : pathAlgebra k Q},
      x ∈ Ideal.span {ofArrow a} → y ∈ Ideal.span {ofArrow b} → x - y ∈ I → x - y ∈ S) :
    I.restrictScalars k ≤ S := by
  let := Fintype.ofFinite Q
  intro x hx
  change x ∈ I at hx
  rw [← mul_one x, one_def, Finset.mul_sum]
  refine S.sum_mem fun i _ ↦ ?_
  have hxi := I.mul_mem_right (vertexIdempotent k i) hx
  have hm := mul_vertexIdempotent_mem_iSup_span_ofArrow (hi hx) i
  rcases (hout i).eq_or_lt with he | hl
  · have hn : Nat.card (Σ j : Q, i ⟶ j) = 2 := by
      rw [← ENat.toNat_card, he, ENat.toNat_ofNat]
    obtain ⟨a, b, hab, hu⟩ := Nat.card_eq_two_iff.mp hn
    rw [← iSup_univ, ← hu, iSup_pair] at hm
    obtain ⟨u, hu, v, hv, heq⟩ := Submodule.mem_sup.mp hm
    have hne : (⟨i, a⟩ : Σ s t : Q, s ⟶ t) ≠ ⟨i, b⟩ :=
      fun h' ↦ hab (eq_of_heq (Sigma.mk.inj h').2)
    rw [← heq, ← sub_neg_eq_add] at hxi ⊢
    exact hp a.2 b.2 hne hu (Submodule.neg_mem _ hv) hxi
  · have : Subsingleton (Σ j : Q, i ⟶ j) :=
      (ENat.card_le_one_iff_subsingleton _).mp (Order.le_of_lt_succ hl)
    rcases isEmpty_or_nonempty (Σ j : Q, i ⟶ j) with hem | hne
    · rw [iSup_of_empty, Submodule.mem_bot] at hm
      rw [hm]
      exact S.zero_mem
    · obtain ⟨a⟩ := hne
      rw [ciSup_subsingleton a] at hm
      exact hs a.2 hm hxi

end TauCeti.PathAlgebra
