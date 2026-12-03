/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Semisimple rings from simple left ideals in corners

Let `φ : R →+* S` be a surjective ring homomorphism whose kernel is nil, and suppose that `R`
has no infinite family of nonzero orthogonal idempotents. If every nonzero idempotent `e` of `S`
has a nonzero idempotent `f` in the corner `e S e` generating a simple left ideal `S f`, then
`S` is a semisimple ring.

Indeed, starting from `e = 1`, peel off such an `f`, lift it along `φ` to an idempotent of `R`
in the corresponding corner (`exists_isIdempotentElem_mul_eq_zero_of_ker_isNilpotent`), and
continue with `e - f`. The left ideals peeled off so far, together with `S e`, span `S`. The
lifted idempotents are orthogonal, so the process stops, and then the finitely many simple left
ideals span `S`. Taking `φ` to be the identity gives the statement for `S` alone. This is the
argument of Bass, *Finitistic dimension and a homological generalization of semi-primary
rings*, Trans. Amer. Math. Soc. 95 (1960), proof of Theorem P, (7) implies (1), p. 470, where
`S = R ⧸ J(R)`, written with corner idempotents in place of minimal right ideals.
-/

public section

variable {R S : Type*} [Ring R] [Ring S]

/-- Let `f` be a sequence of idempotents and `s` a sequence with each `f n` in the corner
`s n R s n` and `s (n + 1) = s n - f n`. Then the `f n` are orthogonal. -/
theorem OrthogonalIdempotents.of_succ_eq_sub {s f : ℕ → R} (hf : ∀ n, IsIdempotentElem (f n))
    (hl : ∀ n, s n * f n = f n) (hr : ∀ n, f n * s n = f n)
    (hsucc : ∀ n, s (n + 1) = s n - f n) : OrthogonalIdempotents f := by
  -- Each `f n` is killed by every later `s`, on either side.
  have hlater (n k : ℕ) : f n * s (n + k + 1) = 0 ∧ s (n + k + 1) * f n = 0 := by
    induction k with
    | zero => exact ⟨by rw [add_zero, hsucc, mul_sub, hr, (hf n).eq, sub_self],
        by rw [add_zero, hsucc, sub_mul, hl, (hf n).eq, sub_self]⟩
    | succ k ih =>
      have h₁ : f n * f (n + k + 1) = 0 := by
        rw [← hl (n + k + 1), ← mul_assoc, ih.1, zero_mul]
      have h₂ : f (n + k + 1) * f n = 0 := by
        rw [← hr (n + k + 1), mul_assoc, ih.2, mul_zero]
      rw [show n + (k + 1) + 1 = n + k + 1 + 1 from rfl, hsucc, mul_sub, sub_mul, ih.1, ih.2, h₁,
        h₂, sub_zero]
      exact ⟨rfl, rfl⟩
  refine ⟨hf, fun n m hnm ↦ ?_⟩
  rcases lt_or_gt_of_ne hnm with hlt | hlt
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    rw [← hl (n + k + 1), ← mul_assoc, (hlater n k).1, zero_mul]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    rw [← hr (m + k + 1), mul_assoc, (hlater m k).2, mul_zero]

/-- Idempotents in corners lift along ring homomorphisms with nil kernel: if `e : R` is
idempotent and `f` is an idempotent in the image of `φ` with `φ e * f = f = f * φ e`, then `f`
lifts to an idempotent `f'` of `R` with `e * f' = f' = f' * e`. -/
theorem exists_isIdempotentElem_corner_of_ker_isNilpotent (φ : R →+* S)
    (hker : ∀ x ∈ RingHom.ker φ, IsNilpotent x) {e : R} (he : IsIdempotentElem e) {f : S}
    (hf : f ∈ φ.range) (hf' : IsIdempotentElem f) (hef : φ e * f = f) (hfe : f * φ e = f) :
    ∃ f' : R, IsIdempotentElem f' ∧ φ f' = f ∧ e * f' = f' ∧ f' * e = f' := by
  obtain ⟨f', hf'', rfl, h₁, h₂⟩ := exists_isIdempotentElem_mul_eq_zero_of_ker_isNilpotent φ hker
    f hf hf' (1 - e) he.one_sub (by rw [map_sub, map_one, mul_sub, mul_one, hfe, sub_self])
    (by rw [map_sub, map_one, sub_mul, one_mul, hef, sub_self])
  refine ⟨f', hf'', rfl, ?_, ?_⟩
  · rwa [sub_mul, one_mul, sub_eq_zero, eq_comm] at h₂
  · rwa [mul_sub, mul_one, sub_eq_zero, eq_comm] at h₁

/-- Let `φ : R →+* S` be surjective with nil kernel, and suppose that `R` has no infinite family of
nonzero orthogonal idempotents. If every nonzero idempotent `e` of `S` has a nonzero idempotent
`f` with `e * f = f = f * e` such that the left ideal `S f` is simple, then `S` is a semisimple
ring. -/
theorem IsSemisimpleRing.of_exists_isSimpleModule_span_corner (φ : R →+* S)
    (hφ : Function.Surjective φ) (hker : ∀ x ∈ RingHom.ker φ, IsNilpotent x)
    (hfin : ∀ e : ℕ → R, OrthogonalIdempotents e → ∃ n, e n = 0)
    (h : ∀ e : S, IsIdempotentElem e → e ≠ 0 → ∃ f : S, IsIdempotentElem f ∧ f ≠ 0 ∧
      e * f = f ∧ f * e = f ∧ IsSimpleModule S (Submodule.span S {f})) :
    IsSemisimpleRing S := by
  by_contra hS
  -- An idempotent `e` of `R` is admissible if `S` is spanned by `S (φ e)` together with the
  -- simple left ideals.
  let Q (e : R) : Prop := IsIdempotentElem e ∧
    Submodule.span S {φ e} ⊔ sSup {m : Submodule S S | IsSimpleModule S m} = ⊤
  -- From an admissible `e`, peel off a nonzero idempotent `f` in the corner of `e`.
  have step (e : R) : ∃ f : R, Q e → IsIdempotentElem f ∧ f ≠ 0 ∧ e * f = f ∧ f * e = f ∧
      Q (e - f) := by
    by_cases hQe : Q e
    swap
    · exact ⟨0, fun h ↦ (hQe h).elim⟩
    obtain ⟨he, hspan⟩ := hQe
    have hφe : φ e ≠ 0 := by
      intro h0
      rw [h0, Submodule.span_zero_singleton, bot_sup_eq] at hspan
      exact hS (.of_sSup_simples_eq_top hspan)
    obtain ⟨f, hf, hf0, hef, hfe, hsimple⟩ := h (φ e) (he.map φ) hφe
    obtain ⟨f', hf', rfl, h₁, h₂⟩ :=
      exists_isIdempotentElem_corner_of_ker_isNilpotent φ hker he (hφ f) hf hef hfe
    refine ⟨f', fun _ ↦ ⟨hf', fun h0 ↦ hf0 (by rw [h0, map_zero]), h₁, h₂, ?_, top_unique ?_⟩⟩
    · rw [IsIdempotentElem, sub_mul, mul_sub, mul_sub, he.eq, h₁, h₂, hf'.eq]
      abel
    · -- `S (φ e)` lies in `S (φ (e - f')) ⊔ S (φ f')`, and `S (φ f')` is simple.
      rw [← hspan]
      refine sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) le_sup_right
      rw [show φ e = φ (e - f') + φ f' by rw [map_sub, sub_add_cancel]]
      exact add_mem (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
        (Submodule.mem_sup_right ((le_sSup (s := {m : Submodule S S | IsSimpleModule S m})
          hsimple) (Submodule.mem_span_singleton_self _)))
  choose g hg using step
  -- Iterate the step from `e = 1`; the idempotents peeled off are orthogonal and nonzero.
  let s (n : ℕ) : R := Nat.rec 1 (fun _ e ↦ e - g e) n
  have hQ (n : ℕ) : Q (s n) := by
    induction n with
    | zero => exact ⟨.one, by simp [s]⟩
    | succ n ih => exact (hg _ ih).2.2.2.2
  obtain ⟨n, hn⟩ := hfin _ (OrthogonalIdempotents.of_succ_eq_sub (fun n ↦ (hg _ (hQ n)).1)
    (fun n ↦ (hg _ (hQ n)).2.2.1) (fun n ↦ (hg _ (hQ n)).2.2.2.1) fun _ ↦ rfl)
  exact (hg _ (hQ n)).2.1 hn
