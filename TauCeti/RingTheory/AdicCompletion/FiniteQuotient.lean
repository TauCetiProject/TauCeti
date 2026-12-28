/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.CategoryTheory.CofilteredSystem

/-!
# Compatible approximations modulo powers of an ideal with finite quotients

Let `I` be an ideal of a commutative ring `R` such that every quotient `R ⧸ I ^ N` is finite, for
instance the maximal ideal of the ring of integers of a nonarchimedean local field. Given conditions
`P N` on coordinate families `ι → R` over a finite index type, each satisfiable and weakening as `N`
decreases, König's lemma produces a sequence `y N` with `P N (y N)` whose terms are congruent
modulo `I ^ N` from index `N` on. Over an `I`-adically precomplete ring, such a sequence has a limit
by `TauCeti.exists_forall_sub_mem_pow`; this is the compactness argument turning solutions modulo
every power of `I` into exact solutions.

## Main statements

* `TauCeti.exists_seq_sub_mem_pow`: König's lemma for reductions modulo powers of `I`.

## Implementation notes

The reductions modulo `I ^ N` of the families satisfying `P N` form an inverse system of finite
nonempty sets, which has a compatible family of elements by
`nonempty_sections_of_finite_inverse_system`; representatives of these elements form the sequence.
-/

public section

open CategoryTheory Opposite

namespace TauCeti

variable {R ι : Type*} [CommRing R] [Finite ι]

/-- **König's lemma for reductions modulo powers of `I`.** If `R ⧸ I ^ N` is finite for every `N`
and `P N` is a satisfiable condition on coordinate families `ι → R` over a finite index type,
weakening as `N` decreases, then there is a sequence `y N` with `P N (y N)` whose terms are
congruent modulo `I ^ N` from index `N` on. -/
theorem exists_seq_sub_mem_pow (I : Ideal R) (hfin : ∀ N, Finite (R ⧸ I ^ N))
    (P : ℕ → (ι → R) → Prop) (hP : ∀ {N N'} x, N ≤ N' → P N' x → P N x)
    (hne : ∀ N, ∃ x, P N x) :
    ∃ y : ℕ → ι → R, (∀ N, P N (y N)) ∧ ∀ {N N'}, N ≤ N' → ∀ i, y N i - y N' i ∈ I ^ N := by
  -- The reductions modulo `I ^ N` of families satisfying `P N` form a finite inverse system.
  let F : ℕᵒᵖ ⥤ Type _ :=
    { obj N := {u : ι → R ⧸ I ^ N.unop // ∃ x, P N.unop x ∧ Ideal.Quotient.mk _ ∘ x = u}
      map {N N'} f := ↾fun u ↦ ⟨Ideal.Quotient.factor
          (Ideal.pow_le_pow_right (leOfHom f.unop)) ∘ u.val, by
        obtain ⟨x, hx, hxu⟩ := u.property
        refine ⟨x, hP x (leOfHom f.unop) hx, ?_⟩
        rw [← hxu]
        simp only [Function.comp_def, Ideal.Quotient.factor_mk]⟩ }
  have (N : ℕᵒᵖ) : Nonempty (F.obj N) := by
    obtain ⟨x, hx⟩ := hne N.unop
    exact ⟨⟨_, x, hx, rfl⟩⟩
  have (N : ℕᵒᵖ) : Finite (F.obj N) := by
    have := hfin N.unop
    exact Subtype.finite
  obtain ⟨u, hu⟩ := nonempty_sections_of_finite_inverse_system F
  -- Representatives of a section are congruent modulo `I ^ N` from index `N` on.
  choose y hy hyu using fun N : ℕ ↦ (u (op N)).property
  refine ⟨y, hy, fun {N N'} hNN' i ↦ ?_⟩
  have h1 : Ideal.Quotient.factor (Ideal.pow_le_pow_right hNN') ∘ (u (op N')).val =
      (u (op N)).val := congr_arg Subtype.val (hu (homOfLE hNN').op)
  have h2 := congr_fun h1 i
  have h3 := congr_fun (hyu N) i
  have h4 := congr_fun (hyu N') i
  simp only [Function.comp_apply, unop_op] at h2 h3 h4
  rw [← Ideal.Quotient.mk_eq_mk_iff_sub_mem, h3, ← h2, ← h4, Ideal.Quotient.factor_mk]

end TauCeti
