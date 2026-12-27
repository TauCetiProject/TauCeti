/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
public import TauCeti.RepresentationTheory.Langlands.IsobaricTwists

/-!
# Degree of formal global parameters

In the block notation of Mok, *Endoscopic classification of representations of quasi-split
unitary groups*, §2.3, a cuspidal label of degree `m` paired with the irreducible of dimension
`n + 1` contributes `m * (n + 1)` to the degree. We count this degree after expanding the
isobaric twists and classify the parameters of degree one at the level of labels.
-/

public section

namespace TauCeti.Langlands

open Multiset

variable {α : Type*}

/-- Total degree of a multiset of blocks, with cuspidal degrees given by `m`. Repeated
blocks contribute once for each occurrence. -/
def parameterDegree (m : α → ℕ) (s : Multiset (α × ℕ)) : ℕ :=
  (s.map fun p => m p.1 * (p.2 + 1)).sum

/-- Expanding the blocks into twists preserves total degree, since every twist has the
degree of its cuspidal label. -/
theorem sum_map_isobaricTwists (m : α → ℕ) (s : Multiset (α × ℕ)) :
    ((isobaricTwists s).map fun p => m p.1).sum = parameterDegree m s := by
  induction s using Multiset.induction_on with
  | empty => simp [parameterDegree]
  | cons p s ih =>
    rw [isobaricTwists_cons, map_add, sum_add, ih]
    simp [parameterDegree, map_map, Nat.mul_add, Nat.mul_comm, Nat.add_comm]

/-- Degree one forces a single degree-one cuspidal label with the trivial SL₂ factor.
Positivity is needed only for labels occurring in the parameter. -/
theorem parameterDegree_eq_one_iff {m : α → ℕ} {s : Multiset (α × ℕ)}
    (hm : ∀ p ∈ s, 0 < m p.1) :
    parameterDegree m s = 1 ↔ ∃ a, m a = 1 ∧ s = {(a, 0)} := by
  constructor
  · intro h
    by_cases hs : s = 0
    · simp [hs, parameterDegree] at h
    obtain ⟨⟨a, n⟩, hp⟩ := exists_mem_of_ne_zero hs
    obtain ⟨t, rfl⟩ := exists_cons_of_mem hp
    have ha : 0 < m a := hm (a, n) (by simp)
    by_cases ht : t = 0
    · subst t
      have hmn : m a = 1 ∧ n = 0 := by simpa [parameterDegree] using h
      exact ⟨a, hmn.1, by simp [hmn.2]⟩
    · obtain ⟨q, hq⟩ := exists_mem_of_ne_zero ht
      obtain ⟨u, rfl⟩ := exists_cons_of_mem hq
      have hq : 0 < m q.1 := hm q (by simp)
      have h₁ : 0 < m a * (n + 1) := Nat.mul_pos ha (Nat.succ_pos n)
      have h₂ : 0 < m q.1 * (q.2 + 1) := Nat.mul_pos hq (Nat.succ_pos q.2)
      simp only [parameterDegree, map_cons, sum_cons] at h
      omega
  · rintro ⟨a, ha, rfl⟩
    simp [parameterDegree, ha]

/-- For a degree-one parameter, stability under duality reduces to a fixed label.
For character labels this tests `χ = χ⁻¹` or, with conjugate duality, `χ = (χᶜ)⁻¹`. -/
theorem parameterDegree_eq_one_and_map_eq_self_iff {m : α → ℕ} {s : Multiset (α × ℕ)}
    (hm : ∀ p ∈ s, 0 < m p.1) (d : α → α) :
    parameterDegree m s = 1 ∧ s.map (Prod.map d id) = s ↔
      ∃ a, m a = 1 ∧ d a = a ∧ s = {(a, 0)} := by
  rw [parameterDegree_eq_one_iff hm]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hd⟩
    exact ⟨a, ha, by simpa using hd, rfl⟩
  · rintro ⟨a, ha, hd, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, by simp [hd]⟩

end TauCeti.Langlands
