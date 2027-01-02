/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.AdicCompletion.Basic

/-!
# Successive approximation modulo the powers of an element

Let `r` be an element of a commutative ring `A`. This file states facts about `(r)`-adically
precomplete and Hausdorff `A`-modules in terms of the elements `r ^ k • z`, without quotients:

* a sequence `x k` with `x (k + 1) - x k ∈ r ^ k M` has a limit in a precomplete module
  (`IsPrecomplete.exists_forall_eq_add_pow_smul`);
* an element which is divisible by all powers of `r` in a Hausdorff module is zero
  (`IsHausdorff.eq_zero_of_forall_exists_eq_pow_smul`).

For `r = p` a natural number, `IsPrecomplete.exists_forall_eq_add_pow_nsmul` and
`IsHausdorff.eq_zero_of_forall_exists_eq_pow_nsmul` state the same with natural number multiples.
Successive approximation itself is `IsPrecomplete.exists_seq_forall_eq_add_pow_nsmul`: if a family
which has a property modulo `p ^ k` can be corrected by a multiple of `p ^ k` to have it modulo
`p ^ (k + 1)`, then the corrections converge.

## References

* Adapted from the W2 drafts in `dadaurs/TauCeti`, files
  `RingTheory/AdicCompletion/SpanSingleton.lean` and
  `Algebra/Category/ModuleCat/FiniteProjective/Descent/PadicLift/Invariants.lean` of
  `drafts/W2/final/TauCeti`
  at commit `1818de12c886526fc8e7164b51a314b9d85dab2b`.
-/

public section

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] {r : A}

/-- A sequence `x k` in an `(r)`-adically precomplete module with `x (k + 1) - x k ∈ r ^ k M` has a
limit `L`, that is, `L - x k ∈ r ^ k M` for all `k`. -/
theorem IsPrecomplete.exists_forall_eq_add_pow_smul [IsPrecomplete (Ideal.span {r}) M] {x : ℕ → M}
    (h : ∀ k, ∃ z, x (k + 1) = x k + r ^ k • z) : ∃ L, ∀ k, ∃ z, L = x k + r ^ k • z := by
  obtain ⟨L, hL⟩ := IsPrecomplete.exists_forall_sub_mem_of_succ_sub_mem
    (I := Ideal.span {r}) (u := x) fun k ↦ by
      obtain ⟨z, hz⟩ := h k
      rw [Ideal.span_singleton_pow, Submodule.mem_span_singleton_smul_top_iff]
      exact ⟨z, by rw [hz, add_sub_cancel_left]⟩
  refine ⟨L, fun k ↦ ?_⟩
  have hk := hL k
  rw [Ideal.span_singleton_pow, Submodule.mem_span_singleton_smul_top_iff] at hk
  obtain ⟨z, hz⟩ := hk
  exact ⟨-z, by rw [smul_neg, hz]; abel⟩

/-- An element of an `(r)`-adically Hausdorff module which is divisible by all powers of `r` is
zero. -/
theorem IsHausdorff.eq_zero_of_forall_exists_eq_pow_smul [IsHausdorff (Ideal.span {r}) M] {x : M}
    (h : ∀ k, ∃ z, x = r ^ k • z) : x = 0 :=
  IsHausdorff.haus' (I := Ideal.span {r}) x fun k ↦ SModEq.zero.mpr <| by
    rw [Ideal.span_singleton_pow, Submodule.mem_span_singleton_smul_top_iff]
    exact (h k).imp fun _ ↦ Eq.symm

section Adic

variable (A : Type*) {M : Type*} [CommRing A] [AddCommGroup M] [Module A M] {p : ℕ}

/-- In a `(p)`-adically precomplete module, a sequence with `x (k + 1) - x k ∈ p ^ k M` has a limit
`L`, that is, `L - x k ∈ p ^ k M` for all `k`. -/
theorem IsPrecomplete.exists_forall_eq_add_pow_nsmul [IsPrecomplete (Ideal.span {(p : A)}) M]
    {x : ℕ → M} (h : ∀ k, ∃ z, x (k + 1) = x k + p ^ k • z) :
    ∃ L, ∀ k, ∃ z, L = x k + p ^ k • z := by
  simp only [← Nat.cast_smul_eq_nsmul A, Nat.cast_pow] at h ⊢
  exact IsPrecomplete.exists_forall_eq_add_pow_smul h

/-- An element of a `(p)`-adically Hausdorff module which is divisible by all powers of `p` is
zero. -/
theorem IsHausdorff.eq_zero_of_forall_exists_eq_pow_nsmul [IsHausdorff (Ideal.span {(p : A)}) M]
    {x : M} (h : ∀ k, ∃ z, x = p ^ k • z) : x = 0 := by
  simp only [← Nat.cast_smul_eq_nsmul A, Nat.cast_pow] at h
  exact IsHausdorff.eq_zero_of_forall_exists_eq_pow_smul h

/-- **Successive approximation.** Let `M i` be `(p)`-adically precomplete modules, and let `P k` be
properties of families of elements such that a family `x` with `P k` can be changed by a multiple of
`p ^ k` to have `P (k + 1)`. Then a family `x₀` with `P 0` gives families `x k` with `P k` and a
family `L` with `L - x k` divisible by `p ^ k` for all `k`. -/
theorem IsPrecomplete.exists_seq_forall_eq_add_pow_nsmul {ι : Type*} (A : ι → Type*)
    {M : ι → Type*} [∀ i, CommRing (A i)] [∀ i, AddCommGroup (M i)] [∀ i, Module (A i) (M i)]
    [∀ i, IsPrecomplete (Ideal.span {(p : A i)}) (M i)] {P : ℕ → (∀ i, M i) → Prop}
    {x₀ : ∀ i, M i} (h₀ : P 0 x₀) (h : ∀ k x, P k x → ∃ z, P (k + 1) (x + p ^ k • z)) :
    ∃ (x : ℕ → ∀ i, M i) (L : ∀ i, M i), (∀ k, P k (x k)) ∧
      ∀ k i, ∃ w, L i = x k i + p ^ k • w := by
  choose z hz using h
  let x (k : ℕ) : {x // P k x} :=
    Nat.rec ⟨x₀, h₀⟩ (fun k x ↦ ⟨x.val + p ^ k • z k x x.property, hz k x x.property⟩) k
  choose L hL using fun i ↦ IsPrecomplete.exists_forall_eq_add_pow_nsmul (A i)
    (p := p) (x := fun k ↦ (x k).val i) fun k ↦ ⟨z k (x k).val (x k).property i, rfl⟩
  exact ⟨fun k ↦ (x k).val, L, fun k ↦ (x k).property, fun k i ↦ hL i k⟩

end Adic
