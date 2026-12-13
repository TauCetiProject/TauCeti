/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Logic.Embedding.Basic
import Mathlib.Order.Filter.Cofinite
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Enumerating a summable family in decreasing order

A summable family `a : ι → ℝ` of positive reals has, for every `r > 0`, only finitely many terms
`≥ r`. Hence its terms can be listed in decreasing order: there is an injection `c : ℕ ↪ ι ⊕ ℕ`
whose range contains every `Sum.inl i`, along which `Sum.elim a 0` is antitone
(`TauCeti.exists_antitone_enumeration`). The right summand `ℕ` supplies the zero padding needed
when `ι` is finite. Along such an enumeration the padded family has the same sum
(`TauCeti.hasSum_sumElim_zero_comp_of_forall_inl_mem_range`).

## Main results

* `TauCeti.exists_notMem_forall_le_of_summable`: a nonnegative summable real family on an
  infinite type attains its maximum off every finite set.
* `TauCeti.exists_antitone_enumeration`: the decreasing enumeration of a positive summable family.
* `TauCeti.hasSum_sumElim_zero_comp_of_forall_inl_mem_range`: the padded family has the same sum
  along an enumeration that meets every `Sum.inl i`.

## References

This decreasing enumeration is the standard ordering of the eigenvalues of a compact positive
operator; see F. Riesz and B. Sz.-Nagy, *Functional Analysis*, Ungar, 1955, §§ 93–97.
The proofs are adapted from B. Braams, `lean-CKMA`
(<https://github.com/bjbraams/lean-CKMA>), `CKMA/Analysis/IntegralEquation/Mercer.lean`.
-/

public section

open Set Filter

namespace TauCeti

/-- A nonnegative summable real family on an infinite type attains its maximum on the
complement of every finite set. -/
theorem exists_notMem_forall_le_of_summable {κ : Type*} [Infinite κ] {b : κ → ℝ}
    (hb : ∀ i, 0 ≤ b i) (hs : Summable b) (s : Finset κ) :
    ∃ i, i ∉ s ∧ ∀ j, j ∉ s → b j ≤ b i := by
  classical
  by_cases h : ∃ i, i ∉ s ∧ 0 < b i
  · obtain ⟨i, hi, hip⟩ := h
    let t : Set κ := {j | j ∉ s ∧ b i ≤ b j}
    have ht : t.Finite := by
      have h := hs.tendsto_cofinite_zero.eventually (gt_mem_nhds hip)
      simp only [eventually_cofinite, not_lt] at h
      exact h.subset fun _ hj ↦ hj.2
    have hiₜ : i ∈ t := ⟨hi, le_rfl⟩
    obtain ⟨m, hm, hmax⟩ := ht.toFinset.exists_max_image b ⟨i, ht.mem_toFinset.mpr hiₜ⟩
    refine ⟨m, (ht.mem_toFinset.mp hm).1, fun j hj ↦ ?_⟩
    by_cases hj' : b i ≤ b j
    · exact hmax j (ht.mem_toFinset.mpr ⟨hj, hj'⟩)
    · exact (le_of_not_ge hj').trans (hmax i (ht.mem_toFinset.mpr hiₜ))
  · push Not at h
    obtain ⟨i, hi⟩ := s.exists_notMem
    exact ⟨i, hi, fun j hj ↦ (h j hj).trans (hb i)⟩

/-- **Decreasing enumeration.** The terms of a positive summable real family `a : ι → ℝ`,
padded with zeros indexed by `ℕ`, can be enumerated in decreasing order: there is an injection
`c : ℕ ↪ ι ⊕ ℕ` meeting every `Sum.inl i` along which `Sum.elim a 0` is antitone. -/
theorem exists_antitone_enumeration {ι : Type*} (a : ι → ℝ) (ha : ∀ i, 0 < a i)
    (hs : Summable a) :
    ∃ c : ℕ ↪ ι ⊕ ℕ, (∀ i, Sum.inl i ∈ range c) ∧ Antitone (Sum.elim a (fun _ ↦ 0) ∘ c) := by
  classical
  let b : ι ⊕ ℕ → ℝ := Sum.elim a (fun _ ↦ 0)
  have hb (i : ι ⊕ ℕ) : 0 ≤ b i := by cases i <;> simp [b, (ha _).le]
  have hsl : HasSum (b ∘ Sum.inl) (∑' i, a i) := hs.hasSum
  have hs' : Summable b := (hsl.sum (hasSum_zero : HasSum (b ∘ Sum.inr) 0)).summable
  choose f hf using exists_notMem_forall_le_of_summable hb hs'
  let s : ℕ → Finset (ι ⊕ ℕ) := Nat.rec ∅ fun _ u ↦ insert (f u) u
  let g (n : ℕ) := f (s n)
  have hstep (n : ℕ) : s (n + 1) = insert (g n) (s n) := rfl
  have hsmono : Monotone s :=
    monotone_nat_of_le_succ fun n ↦ by rw [hstep]; exact Finset.subset_insert _ _
  have hless {m n : ℕ} (h : m < n) : g m ≠ g n := by
    intro hmn
    have hm : g m ∈ s n :=
      hsmono (Nat.succ_le_of_lt h) (by rw [hstep]; exact Finset.mem_insert_self _ _)
    rw [hmn] at hm
    exact (hf (s n)).1 hm
  have hginj : Function.Injective g := fun m n h ↦
    le_antisymm (le_of_not_gt fun hn ↦ hless hn h.symm) (le_of_not_gt fun hm ↦ hless hm h)
  refine ⟨⟨g, hginj⟩, fun i ↦ ?_, fun m n h ↦
    (hf (s m)).2 (g n) fun hn ↦ (hf (s n)).1 (hsmono h hn)⟩
  by_contra hi
  have hmem (n : ℕ) : Sum.inl i ∉ s n := by
    induction n with
    | zero => exact Finset.notMem_empty _
    | succ n ih =>
      rw [hstep, Finset.mem_insert]
      exact fun h ↦ h.elim (fun he ↦ hi ⟨n, he.symm⟩) ih
  have hfin : {j | a i ≤ b j}.Finite := by
    have h := hs'.tendsto_cofinite_zero.eventually (gt_mem_nhds (ha i))
    simpa only [eventually_cofinite, not_lt] using h
  refine (infinite_range_of_injective hginj) (hfin.subset ?_)
  rintro _ ⟨n, rfl⟩
  exact (hf (s n)).2 (Sum.inl i) (hmem n)

/-- Along an injection `c : ℕ ↪ ι ⊕ ℕ` meeting every `Sum.inl i`, the family `f` padded with
zeros has the same sum as `f`. -/
theorem hasSum_sumElim_zero_comp_of_forall_inl_mem_range {ι E : Type*} [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {c : ℕ ↪ ι ⊕ ℕ} (hc : ∀ i, Sum.inl i ∈ range c)
    {f : ι → E} {a : E} (hf : HasSum f a) :
    HasSum (Sum.elim f (fun _ ↦ 0) ∘ c) a := by
  let g : ι ⊕ ℕ → E := Sum.elim f (fun _ ↦ 0)
  have hfl : HasSum (g ∘ Sum.inl) a := hf
  have hs : HasSum g a := by
    simpa only [add_zero] using hfl.sum (hasSum_zero : HasSum (g ∘ Sum.inr) 0)
  refine (c.injective.hasSum_iff ?_).2 hs
  rintro (i | n) h
  · exact (h (hc i)).elim
  · rfl

end TauCeti
