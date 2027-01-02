/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.Data.Set.Countable
import TauCeti.RingTheory.Ideal.KrullIntersection

/-!
# Countable prime avoidance in complete local rings

Mathlib's `Ideal.subset_union_prime_finite` is prime avoidance for finitely many primes: an ideal
contained in the union of finitely many primes is contained in one of them. For countably many
primes this fails in general: the localization of `ℚ[x, y]` at `(x, y)` has only countably many
primes, and its maximal ideal is the union of the others. It holds again in a Noetherian local
ring `R` that is complete for its maximal ideal `𝔪` (`Ideal.subset_union_prime_countable`).
Only precompleteness is used, the existence of limits of `𝔪`-adic Cauchy sequences.

Given an ideal `J` contained in none of the primes `P₀, P₁, …`, the proof builds an `𝔪`-adic
Cauchy sequence in `J` whose `n`-th term lies outside `P₀, …, P_{n-1}`, far enough from each of
them that the limit stays outside it too. This uses Krull's intersection theorem in the form
`P = ⨅ c, P ⊔ 𝔪 ^ c` (`Ideal.iInf_sup_pow_eq_of_le_jacobson`), which also keeps the limit in `J`.

Countable prime avoidance is the input for producing primes of a prescribed dimension that avoid
countably many ideals of smaller dimension, as needed to find generic primes on deformation rings.

## References

* R. Y. Sharp and P. Vámos, *Baire's category theorem and prime avoidance in complete local
  rings*, Archiv der Mathematik **44** (1985), 243–248.
-/

public section

namespace Ideal

open IsLocalRing

variable {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

/-- One step of the construction: an element `x ∈ J` kept away from `P₀, …, P_{n-1}` modulo
`𝔪 ^ c` can be moved by an element of `𝔪 ^ c` inside `J`, so that it is also away from `P_n`,
modulo a strictly larger power of `𝔪`. -/
private lemma exists_step {P : ℕ → Ideal R} (hP : ∀ i, (P i).IsPrime) {J : Ideal R}
    (hJm : J ≤ maximalIdeal R) (hJ : ∀ i, ¬J ≤ P i) (n : ℕ) (s : R × ℕ)
    (hs : s.1 ∈ J ∧ ∀ i < n, s.1 ∉ P i ⊔ maximalIdeal R ^ s.2) :
    ∃ s' : R × ℕ, (s'.1 ∈ J ∧ ∀ i < n + 1, s'.1 ∉ P i ⊔ maximalIdeal R ^ s'.2) ∧
      s.2 + 1 ≤ s'.2 ∧ s'.1 - s.1 ∈ maximalIdeal R ^ s.2 := by
  obtain ⟨x, c⟩ := s
  obtain ⟨hxJ, hx⟩ := hs
  dsimp only at hxJ hx ⊢
  -- First move `x` inside `J` by some `t ∈ 𝔪 ^ c` to get out of `P n`.
  obtain ⟨t, htJ, htc, hxt⟩ : ∃ t ∈ J, t ∈ maximalIdeal R ^ c ∧ x + t ∉ P n := by
    by_cases hxn : x ∈ P n
    · have : ¬J ⊓ maximalIdeal R ^ c ≤ P n := fun h ↦ by
        rcases (hP n).inf_le.mp h with h | h
        · exact hJ n h
        · exact hJ n (hJm.trans ((hP n).le_of_pow_le h))
      obtain ⟨t, ht, htn⟩ := not_le_iff_exists_mem_notMem.mp this
      exact ⟨t, ht.1, ht.2, ((P n).add_mem_iff_right hxn).not.mpr htn⟩
    · exact ⟨0, J.zero_mem, zero_mem _, by simpa using hxn⟩
  -- Then choose a power of `𝔪` modulo which `x + t` stays out of `P n`.
  -- This exists because `P n` is closed in the `𝔪`-adic topology.
  obtain ⟨e, he⟩ : ∃ e : ℕ, x + t ∉ P n ⊔ maximalIdeal R ^ e := by
    by_contra! h
    refine hxt ?_
    rw [← (maximalIdeal R).iInf_sup_pow_eq_of_le_jacobson (ringJacobson_eq_maximalIdeal R).ge
      (P n)]
    exact Submodule.mem_iInf _ |>.mpr h
  refine ⟨⟨x + t, max (c + 1) e⟩, ⟨J.add_mem hxJ htJ, fun i hi ↦ ?_⟩, le_max_left _ _,
    by simpa using htc⟩
  dsimp only
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
  · refine fun hmem ↦ hx i hi ?_
    have hle : P i ⊔ maximalIdeal R ^ max (c + 1) e ≤ P i ⊔ maximalIdeal R ^ c :=
      sup_le_sup_left (pow_le_pow_right (by omega)) _
    simpa using sub_mem (hle hmem) (mem_sup_right htc)
  · exact fun hmem ↦ he (sup_le_sup_left (pow_le_pow_right (le_max_right (c + 1) e)) (P i) hmem)

/-- Countable prime avoidance for a sequence of primes; see `Ideal.subset_union_prime_countable`.
-/
private lemma exists_mem_forall_notMem_of_nat [IsPrecomplete (maximalIdeal R) R]
    {P : ℕ → Ideal R} (hP : ∀ i, (P i).IsPrime) {J : Ideal R} (hJ : ∀ i, ¬J ≤ P i) :
    ∃ x ∈ J, ∀ i, x ∉ P i := by
  by_cases hJt : J = ⊤
  · exact ⟨1, hJt ▸ Submodule.mem_top, fun i ↦ (P i).ne_top_iff_one.mp (hP i).ne_top⟩
  have hJm := le_maximalIdeal hJt
  set m := maximalIdeal R
  choose! g hg using exists_step hP hJm hJ
  -- The sequence `f n = (x_n, c_n)`, with `x_n ∈ J` away from `P₀, …, P_{n-1}` modulo `𝔪 ^ c_n`.
  -- By its recursive definition, `f (n + 1)` unfolds to `g n (f n)`.
  let f : ℕ → R × ℕ := fun n ↦ Nat.rec (0, 0) (fun n s ↦ g n s) n
  have hf : ∀ n, (f n).1 ∈ J ∧ ∀ i < n, (f n).1 ∉ P i ⊔ m ^ (f n).2 := by
    intro n
    induction n with
    | zero => exact ⟨J.zero_mem, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
    | succ n ih => exact (hg n (f n) ih).1
  have hc : ∀ n, (f n).2 + 1 ≤ (f (n + 1)).2 := fun n ↦ (hg n (f n) (hf n)).2.1
  have hd : ∀ n, (f (n + 1)).1 - (f n).1 ∈ m ^ (f n).2 := fun n ↦ (hg n (f n) (hf n)).2.2
  have hcn : ∀ n, n ≤ (f n).2 := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact (Nat.succ_le_succ ih).trans (hc n)
  have hmono : ∀ a b, a ≤ b → (f a).2 ≤ (f b).2 := fun _ _ hab ↦
    monotone_nat_of_le_succ (f := fun n ↦ (f n).2) (fun n ↦ (hc n).trans' le_self_add) hab
  -- Later terms differ from `x_a` by an element of `𝔪 ^ c_a`.
  have hcauchy : ∀ a b, a ≤ b → (f b).1 - (f a).1 ∈ m ^ (f a).2 := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih =>
      rw [← sub_add_sub_cancel]
      exact add_mem (pow_le_pow_right (hmono _ _ hab) (hd b)) ih
  obtain ⟨L, hL⟩ := IsPrecomplete.prec ‹_› (f := fun n ↦ (f n).1) fun {a b} hab ↦ by
    rw [SModEq.sub_mem, smul_eq_mul, mul_top, ← neg_mem_iff, neg_sub]
    exact pow_le_pow_right (hcn a) (hcauchy a b hab)
  have hLf : ∀ n, L - (f n).1 ∈ m ^ (f n).2 := by
    intro n
    have h := SModEq.sub_mem.mp (hL (f n).2)
    rw [smul_eq_mul, mul_top, ← neg_mem_iff, neg_sub] at h
    rw [← sub_add_sub_cancel L (f (f n).2).1]
    exact add_mem h (hcauchy n _ (hcn n))
  refine ⟨L, ?_, fun i hLi ↦ ?_⟩
  · rw [← m.iInf_sup_pow_eq_of_le_jacobson (ringJacobson_eq_maximalIdeal R).ge J]
    refine Submodule.mem_iInf _ |>.mpr fun c ↦ ?_
    rw [← sub_add_cancel L (f c).1]
    exact add_mem (mem_sup_right (pow_le_pow_right (hcn c) (hLf c))) (mem_sup_left (hf c).1)
  · refine (hf (i + 1)).2 i (Nat.lt_succ_self i) ?_
    simpa using sub_mem (mem_sup_left hLi) (mem_sup_right (hLf (i + 1)))

/-- **Countable prime avoidance** (Sharp–Vámos). In a Noetherian local ring that is complete for
its maximal ideal, an ideal `I` contained in the union of countably many primes `f i`, `i ∈ s`, is
contained in one of them. -/
theorem subset_union_prime_countable [IsPrecomplete (maximalIdeal R) R] {ι : Type*} {s : Set ι}
    (hs : s.Countable) {f : ι → Ideal R} (hp : ∀ i ∈ s, (f i).IsPrime) {I : Ideal R} :
    ((I : Set R) ⊆ ⋃ i ∈ s, f i) ↔ ∃ i ∈ s, I ≤ f i := by
  refine ⟨fun h ↦ ?_, fun ⟨i, his, hi⟩ ↦ Set.subset_iUnion₂_of_subset i his hi⟩
  by_contra! hI
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simpa using h I.zero_mem
  obtain ⟨g, rfl⟩ := hs.exists_eq_range hne
  obtain ⟨x, hxI, hx⟩ := exists_mem_forall_notMem_of_nat (P := f ∘ g)
    (fun i ↦ hp _ ⟨i, rfl⟩) fun i ↦ hI _ ⟨i, rfl⟩
  obtain ⟨_, ⟨i, rfl⟩, hxi⟩ := Set.mem_iUnion₂.mp (h hxI)
  exact hx i hxi

end Ideal
