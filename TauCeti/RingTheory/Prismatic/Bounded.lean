/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Prism
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.ProjectiveIdeal
import TauCeti.RingTheory.Ideal.Annihilator
import TauCeti.RingTheory.Ideal.Dual
import TauCeti.RingTheory.Ideal.Quotient.Regular

/-!
# Classical completeness of bounded prisms

A prism `(B, J)` is derived `(p, J)`-complete by definition. It is classically `J`-adically
complete, since `J` is invertible (`TauCeti.Prism.isAdicComplete_ideal`). If it is bounded, that is,
`B ⧸ J` has bounded `p`-power torsion, then every `B ⧸ J ^ n` has bounded `p`-power torsion, and `B`
is classically `(p, J)`-adically complete (Bhatt and Scholze, Lemma 3.7(1)).

The source argues locally, where `J` is principal. Here functionals on the projective module `J`
take the place of division by a local generator, so no localization is needed.

## Main results

* `TauCeti.Prism.annihilator_ideal_pow`: a prism `(B, J)` has no `J ^ n`-torsion.
* `TauCeti.Prism.isAdicComplete_ideal`: every prism is classically `J`-adically complete.
* `TauCeti.Prism.IsTransversal.isLeftRegular_natCast_quotient_ideal_pow`: for a transversal prism,
  `B ⧸ J ^ n` has no `p`-torsion.
* `TauCeti.Prism.IsBounded.exists_forall_pow_mul_mem_pow`: for a bounded prism, a power of `p` kills
  the `p`-power torsion of `B ⧸ J ^ n`.
* `TauCeti.Prism.IsBounded.isAdicComplete_quotient_pow`: for a bounded prism, `B ⧸ J ^ n` is
  classically `p`-adically complete.
* `TauCeti.Prism.IsBounded.isAdicComplete`: a bounded prism is classically `(p, J)`-adically
  complete.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Lemma 3.7.
-/

public section

namespace TauCeti.Prism

variable {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B] [DeltaRing p B] (P : Prism p B)

/-- A prism `(B, J)` has no `J ^ n`-torsion (Bhatt and Scholze, Lemma 3.7(2) for `M = B`): only `0`
is killed by `J ^ n`. -/
theorem annihilator_ideal_pow (n : ℕ) : (P.ideal ^ n).annihilator = ⊥ :=
  P.ideal.annihilator_pow_eq_bot n

/-- **A prism is complete for its ideal.** Every prism `(B, J)`, bounded or not, is classically
`J`-adically complete. -/
theorem isAdicComplete_ideal : IsAdicComplete P.ideal B :=
  (P.isDerivedComplete.of_le le_sup_right).isAdicComplete_of_projective P.fg_ideal

/-- Boundedness of a prism `(B, J)` in terms of elements of `B`: a power of `p` multiplies into `J`
every element that some power of `p` multiplies into `J`. -/
theorem isBounded_iff_exists_forall_pow_mul_mem :
    P.IsBounded ↔ ∃ k : ℕ, ∀ m x, (p : B) ^ m * x ∈ P.ideal → (p : B) ^ k * x ∈ P.ideal := by
  have h (m : ℕ) (x : B) : (p : B) ^ m * x ∈ P.ideal ↔
      (p : B ⧸ P.ideal) ^ m * Ideal.Quotient.mk P.ideal x = 0 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow, map_natCast]
  simp only [P.isBounded_iff, Ideal.Quotient.mk_surjective.forall, forall_exists_index, h]
  exact exists_congr fun _ ↦ forall_comm

/-- For a transversal prism `(B, J)`, `p` is a nonzerodivisor on every quotient `B ⧸ J ^ n`. -/
theorem IsTransversal.isLeftRegular_natCast_quotient_ideal_pow {P : Prism p B}
    (h : P.IsTransversal) (n : ℕ) : IsLeftRegular (p : B ⧸ P.ideal ^ n) := by
  have hp := P.isTransversal_iff.1 h
  rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.isLeftRegular_mk_iff] at hp ⊢
  intro x hx
  simpa using P.ideal.pow_mul_mem_pow_of_forall_mul_mem (c := 1) (by simpa using hp) n hx

namespace IsBounded

variable {P}

/-- **Bounded torsion modulo `J ^ n`** (Bhatt and Scholze, Lemma 3.7(2) for `M = B`). For a bounded
prism `(B, J)` and every `n`, the `p`-power torsion of `B ⧸ J ^ n` is killed by a power of `p`; if
`p ^ k` works for `n = 1`, then `p ^ (k * n)` works for `n`. -/
theorem exists_forall_pow_mul_mem_pow (h : P.IsBounded) :
    ∃ k : ℕ, ∀ n m x, (p : B) ^ m * x ∈ P.ideal ^ n → (p : B) ^ (k * n) * x ∈ P.ideal ^ n := by
  obtain ⟨k, hk⟩ := P.isBounded_iff_exists_forall_pow_mul_mem.1 h
  refine ⟨k, fun n m x hx ↦ ?_⟩
  rw [pow_mul]
  exact P.ideal.pow_mul_mem_pow_of_forall_mul_mem (hk m) n hx

/-- For a bounded prism `(B, J)`, every quotient `B ⧸ J ^ n` is classically `p`-adically
complete. -/
theorem isAdicComplete_quotient_pow (h : P.IsBounded) (n : ℕ) :
    IsAdicComplete (Ideal.span {(p : B)}) (B ⧸ P.ideal ^ n) := by
  obtain ⟨k, hk⟩ := P.isBounded_iff_exists_forall_pow_mul_mem.1 h
  exact (P.isDerivedComplete.of_le le_sup_left).isAdicComplete_span_singleton_quotient_pow
    P.fg_ideal hk n

/-- **Bounded prisms are classically complete** (Bhatt and Scholze, Lemma 3.7(1)). If `(B, J)` is a
bounded prism, then `B` is classically `(p, J)`-adically complete. -/
theorem isAdicComplete (h : P.IsBounded) :
    IsAdicComplete (Ideal.span {(p : B)} ⊔ P.ideal) B := by
  obtain ⟨k, hk⟩ := P.isBounded_iff_exists_forall_pow_mul_mem.1 h
  exact P.isDerivedComplete.isAdicComplete_span_singleton_sup P.fg_ideal hk

end IsBounded

end TauCeti.Prism
