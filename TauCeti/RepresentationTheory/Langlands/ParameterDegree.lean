/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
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

/-- Compute the degree by summing the individual block degrees. -/
theorem parameterDegree_def (m : α → ℕ) (s : Multiset (α × ℕ)) :
    parameterDegree m s = (s.map fun p => m p.1 * (p.2 + 1)).sum := by
  rw [parameterDegree]

@[simp]
theorem parameterDegree_zero (m : α → ℕ) : parameterDegree m 0 = 0 := by
  simp [parameterDegree_def]

@[simp]
theorem parameterDegree_singleton (m : α → ℕ) (p : α × ℕ) :
    parameterDegree m {p} = m p.1 * (p.2 + 1) := by
  simp [parameterDegree_def]

@[simp]
theorem parameterDegree_cons (m : α → ℕ) (p : α × ℕ) (s : Multiset (α × ℕ)) :
    parameterDegree m (p ::ₘ s) = m p.1 * (p.2 + 1) + parameterDegree m s := by
  simp [parameterDegree_def]

@[simp]
theorem parameterDegree_add (m : α → ℕ) (s t : Multiset (α × ℕ)) :
    parameterDegree m (s + t) = parameterDegree m s + parameterDegree m t := by
  simp [parameterDegree_def]

/-- Relabelling blocks pulls the degree function back along the label map. -/
@[simp]
theorem parameterDegree_map_prodMap {β : Type*} (m : β → ℕ) (d : α → β)
    (s : Multiset (α × ℕ)) :
    parameterDegree m (s.map (Prod.map d id)) = parameterDegree (m ∘ d) s := by
  rw [parameterDegree_def, map_map, parameterDegree_def]
  rfl

/-- Repeating a formal sum multiplies its degree by the multiplicity. -/
@[simp]
theorem parameterDegree_nsmul (m : α → ℕ) (k : ℕ) (s : Multiset (α × ℕ)) :
    parameterDegree m (k • s) = k * parameterDegree m s := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, parameterDegree_add, ih, Nat.succ_mul]

/-- Expanding the blocks into twists preserves total degree, since every twist has the
degree of its cuspidal label. -/
theorem sum_map_isobaricTwists (m : α → ℕ) (s : Multiset (α × ℕ)) :
    ((isobaricTwists s).map fun p => m p.1).sum = parameterDegree m s := by
  rw [isobaricTwists_def, map_bind, sum_bind]
  simp [parameterDegree_def, map_map, Nat.mul_add, Nat.mul_comm, Nat.add_comm]

/-- Degree one forces a single degree-one cuspidal label with the trivial SL₂ factor.
Positivity is needed only for labels occurring in the parameter. -/
theorem parameterDegree_eq_one_iff {m : α → ℕ} {s : Multiset (α × ℕ)}
    (hm : ∀ p ∈ s, 0 < m p.1) :
    parameterDegree m s = 1 ↔ ∃ a, m a = 1 ∧ s = {(a, 0)} := by
  constructor
  · intro h
    have hs : s ≠ 0 := by
      rintro rfl
      simp at h
    have hle : s.card ≤ parameterDegree m s := by
      rw [parameterDegree_def]
      have bound := Multiset.card_nsmul_le_sum (a := 1)
        (s := s.map fun p => m p.1 * (p.2 + 1)) (by
          intro x hx
          obtain ⟨p, hp, rfl⟩ := mem_map.mp hx
          exact Nat.mul_pos (hm p hp) (Nat.succ_pos _))
      simpa using bound
    obtain ⟨⟨a, n⟩, rfl⟩ := Multiset.card_eq_one.mp
      (le_antisymm (hle.trans_eq h) (Multiset.card_pos.mpr hs))
    have hmn : m a = 1 ∧ n = 0 := by simpa using h
    exact ⟨a, hmn.1, by rw [hmn.2]⟩
  · rintro ⟨a, ha, rfl⟩
    simp [ha]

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
