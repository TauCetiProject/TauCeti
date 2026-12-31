/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Tactic.TFAE
public import TauCeti.RingTheory.TraceFunctional.Expectation

import TauCeti.RingTheory.Finiteness.Subalgebra

/-!
# Commuting squares

Let `τ` be a tracial linear functional on an algebra `A` over a field, and consider a square of
subalgebras
```
A₀ ⊆ A₁
 ∩     ∩
B₀ ⊆ A
```
in which `A₀`, `A₁` and `B₀` are finite-dimensional with nondegenerate trace pairing
`(x, y) ↦ τ (x * y)`. Write `E_C = C.traceExpectation τ` for the `τ`-preserving conditional
expectation onto such a subalgebra `C`. The square *commutes* when `E_{A₁} ∘ E_{B₀} = E_{A₀}`.

Symmetric commuting squares of finite-dimensional algebras with a Markov trace are the input of
Ocneanu's compactness theorem, which computes the relative commutants of the resulting hyperfinite
subfactor from the finite-dimensional tower of basic constructions. This file provides the general
commuting-square calculus used there: the standard equivalent forms of the commuting condition and
their invariance under trace-preserving isomorphisms.

Only the algebraic structure is used: no positivity, normalization or Markov condition. For a
faithful positive trace on a finite-dimensional C⋆-algebra the nondegeneracy hypotheses hold for
every star-subalgebra, and each `E_C` is then the orthogonal projection of `L²(A, τ)` onto `C`.

## Main definitions

* `Subalgebra.IsCommutingSquare A₀ A₁ B₀ τ`: the square commutes, `E_{A₁} ∘ E_{B₀} = E_{A₀}`.

## Main results

* `Subalgebra.isCommutingSquare_tfae`: for `A₀ ≤ A₁` and `A₀ ≤ B₀`, the following are equivalent:
  the square commutes; `E_{B₀} ∘ E_{A₁} = E_{A₀}`; `E_{B₀}` agrees with `E_{A₀}` on `A₁`; and
  `E_{A₁}` commutes with `E_{B₀}` while `A₁ ⊓ B₀ = A₀`.
* `Subalgebra.isCommutingSquare_comm`: the commuting condition is symmetric in `A₁` and `B₀`.
* `Subalgebra.IsCommutingSquare.nondegenerate_left` and
  `Subalgebra.IsCommutingSquare.nondegenerate_right`: in a commuting square with nondegenerate trace
  pairing on `A₀`, the trace pairings on `A₁` and on `B₀` are nondegenerate.
* `Subalgebra.isCommutingSquare_iff_forall_traceExpectation_mem`: the square commutes exactly when
  `E_{A₁}` maps `B₀` into `A₀`; for tracial `τ`, also exactly when `E_{B₀}` maps `A₁` into `A₀`
  (`Subalgebra.isCommutingSquare_iff_forall_traceExpectation_mem_of_comm`).
* `Subalgebra.IsCommutingSquare.traceExpectation_eq_of_mem` and
  `Subalgebra.IsCommutingSquare.traceExpectation_mem_of_mem`: in a commuting square, `E_{B₀}`
  agrees with `E_{A₀}` on `A₁`, so it maps `A₁` into itself.
* `Subalgebra.isCommutingSquare_map_iff`: commuting squares are carried to commuting squares by
  trace-preserving algebra isomorphisms.

## References

* V. F. R. Jones and V. S. Sunder, *Introduction to subfactors*, LMS Lecture Note Series 234,
  Cambridge University Press, 1997, §5.1.
* F. M. Goodman, P. de la Harpe and V. F. R. Jones, *Coxeter graphs and towers of algebras*,
  MSRI Publications 14, Springer, 1989, §4.2.
-/

public section

namespace Subalgebra

variable {K A A' : Type*} [Field K] [Ring A] [Algebra K A] [Ring A'] [Algebra K A']

/-- The square of subalgebras `A₀ ⊆ A₁`, `A₀ ⊆ B₀` of `A` *commutes* for the trace `τ` when
expecting onto `B₀` and then onto `A₁` is the expectation onto `A₀`. -/
def IsCommutingSquare (A₀ A₁ B₀ : Subalgebra K A) (τ : A →ₗ[K] K) : Prop :=
  A₁.traceExpectation τ ∘ₗ B₀.traceExpectation τ = A₀.traceExpectation τ

variable {A₀ A₁ B₀ : Subalgebra K A} {τ : A →ₗ[K] K}

/-- Unfolding the commuting condition as an identity of linear maps. -/
theorem isCommutingSquare_def : IsCommutingSquare A₀ A₁ B₀ τ ↔
    A₁.traceExpectation τ ∘ₗ B₀.traceExpectation τ = A₀.traceExpectation τ :=
  Iff.rfl

/-- The commuting condition, tested on each element. -/
theorem isCommutingSquare_iff :
    IsCommutingSquare A₀ A₁ B₀ τ ↔ ∀ a, A₁.traceExpectation τ (B₀.traceExpectation τ a) =
      A₀.traceExpectation τ a :=
  LinearMap.ext_iff

/-- In a commuting square, expecting onto `B₀` and then onto `A₁` is expecting onto `A₀`. -/
theorem IsCommutingSquare.traceExpectation_traceExpectation (h : IsCommutingSquare A₀ A₁ B₀ τ)
    (a : A) :
    A₁.traceExpectation τ (B₀.traceExpectation τ a) = A₀.traceExpectation τ a :=
  isCommutingSquare_iff.mp h a

/-- A trace-preserving algebra isomorphism carries a square to a commuting square exactly when the
original square commutes. -/
theorem isCommutingSquare_map_iff (e : A ≃ₐ[K] A') {τ' : A' →ₗ[K] K} (he : ∀ a, τ' (e a) = τ a) :
    IsCommutingSquare (A₀.map (e : A →ₐ[K] A')) (A₁.map (e : A →ₐ[K] A'))
      (B₀.map (e : A →ₐ[K] A')) τ' ↔ IsCommutingSquare A₀ A₁ B₀ τ := by
  have hmap (C : Subalgebra K A) (a : A) :
      (C.map (e : A →ₐ[K] A')).traceExpectation τ' (e a) = e (C.traceExpectation τ a) :=
    traceExpectation_map (e : A →ₐ[K] A') e.injective he a
  simp only [isCommutingSquare_iff, e.surjective.forall, hmap, e.injective.eq_iff]

variable [FiniteDimensional K A₀] [FiniteDimensional K A₁] [FiniteDimensional K B₀]
  (h₀ : ∀ x ∈ A₀, (∀ y ∈ A₀, τ (x * y) = 0) → x = 0)
  (h₁ : ∀ x ∈ A₁, (∀ y ∈ A₁, τ (x * y) = 0) → x = 0)
  (hB : ∀ x ∈ B₀, (∀ y ∈ B₀, τ (x * y) = 0) → x = 0)

omit [FiniteDimensional K A₁] [FiniteDimensional K B₀] in
include h₀ in
/-- The corner `A₀` of a commuting square lies in `A₁`. -/
theorem IsCommutingSquare.le (h : IsCommutingSquare A₀ A₁ B₀ τ) : A₀ ≤ A₁ := fun a ha ↦ by
  rw [← traceExpectation_of_mem h₀ ha, ← h.traceExpectation_traceExpectation]
  exact traceExpectation_mem _

omit [FiniteDimensional K A₁] [FiniteDimensional K B₀] in
include h₀ in
/-- In a commuting square with nondegenerate trace pairing on `A₀`, the trace pairing on the side
`A₁` is nondegenerate: otherwise `E_{A₁} = 0`, so `E_{A₀} = 0` and `A` is trivial. -/
theorem IsCommutingSquare.nondegenerate_left (h : IsCommutingSquare A₀ A₁ B₀ τ) :
    ∀ x ∈ A₁, (∀ y ∈ A₁, τ (x * y) = 0) → x = 0 := by
  by_contra hA₁
  have := subsingleton_of_traceExpectation_eq_zero h₀ <| by
    rw [← isCommutingSquare_def.mp h, traceExpectation_of_not fun hc ↦ hA₁ hc.2,
      LinearMap.zero_comp]
  exact hA₁ fun x _ _ ↦ Subsingleton.elim x 0

omit [FiniteDimensional K A₁] [FiniteDimensional K B₀] in
include h₀ in
/-- In a commuting square with nondegenerate trace pairing on `A₀`, the trace pairing on the side
`B₀` is nondegenerate: otherwise `E_{B₀} = 0`, so `E_{A₀} = 0` and `A` is trivial. -/
theorem IsCommutingSquare.nondegenerate_right (h : IsCommutingSquare A₀ A₁ B₀ τ) :
    ∀ x ∈ B₀, (∀ y ∈ B₀, τ (x * y) = 0) → x = 0 := by
  by_contra hB₀
  have := subsingleton_of_traceExpectation_eq_zero h₀ <| by
    rw [← isCommutingSquare_def.mp h, traceExpectation_of_not fun hc ↦ hB₀ hc.2,
      LinearMap.comp_zero]
  exact hB₀ fun x _ _ ↦ Subsingleton.elim x 0

omit [FiniteDimensional K A₁] in
include h₀ hB in
/-- A square with `A₀ ≤ B₀` commutes exactly when the expectations onto `A₁` and onto `A₀`
agree on `B₀`. -/
theorem isCommutingSquare_iff_forall_mem (hAB : A₀ ≤ B₀) :
    IsCommutingSquare A₀ A₁ B₀ τ ↔
      ∀ b ∈ B₀, A₁.traceExpectation τ b = A₀.traceExpectation τ b := by
  refine ⟨fun h b hb ↦ ?_, fun h ↦ isCommutingSquare_iff.mpr fun a ↦ ?_⟩
  · simpa [traceExpectation_of_mem hB hb] using h.traceExpectation_traceExpectation b
  · rw [h _ (traceExpectation_mem a), traceExpectation_traceExpectation_of_le h₀ hB hAB]

omit [FiniteDimensional K A₀] in
include h₀ in
/-- For a tracial functional, a commuting square stays commuting when `A₁` and `B₀` are
exchanged. Only the trace pairing on `A₀` is assumed nondegenerate; those on `A₁` and `B₀` are then
nondegenerate too. -/
theorem IsCommutingSquare.symm (hτ : ∀ a b, τ (a * b) = τ (b * a)) (hAB : A₀ ≤ B₀)
    (h : IsCommutingSquare A₀ A₁ B₀ τ) : IsCommutingSquare A₀ B₀ A₁ τ := by
  have : FiniteDimensional K A₀ := finiteDimensional_of_le hAB
  have h₁ := h.nondegenerate_left h₀
  have hB := h.nondegenerate_right h₀
  refine isCommutingSquare_iff.mpr fun a ↦ (traceExpectation_eq_iff hB
    (hAB (traceExpectation_mem a))).mpr fun y hy ↦ ?_
  rw [← apply_mul_traceExpectation h₀ hτ, ← h.traceExpectation_traceExpectation,
    traceExpectation_of_mem hB hy, apply_mul_traceExpectation h₁ hτ]

omit [FiniteDimensional K A₀] in
include h₀ in
/-- For a tracial functional, the commuting condition is symmetric in `A₁` and `B₀`. -/
theorem isCommutingSquare_comm (hτ : ∀ a b, τ (a * b) = τ (b * a)) (hA : A₀ ≤ A₁)
    (hAB : A₀ ≤ B₀) : IsCommutingSquare A₀ A₁ B₀ τ ↔ IsCommutingSquare A₀ B₀ A₁ τ :=
  ⟨IsCommutingSquare.symm h₀ hτ hAB, IsCommutingSquare.symm h₀ hτ hA⟩

include h₀ h₁ hB in
/-- A square commutes exactly when the expectations onto its two sides commute and the two sides
intersect in the corner `A₀`. -/
theorem isCommutingSquare_iff_commute_and_inf_eq (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hA : A₀ ≤ A₁) (hAB : A₀ ≤ B₀) :
    IsCommutingSquare A₀ A₁ B₀ τ ↔
      Commute (A₁.traceExpectation τ) (B₀.traceExpectation τ) ∧ A₁ ⊓ B₀ = A₀ := by
  refine ⟨fun h ↦ ⟨?_, le_antisymm (fun x hx ↦ ?_) (le_inf hA hAB)⟩, fun ⟨hc, hinf⟩ ↦ ?_⟩
  · rw [commute_iff_eq, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      isCommutingSquare_def.mp h, isCommutingSquare_def.mp (h.symm h₀ hτ hAB)]
  · obtain ⟨hx₁, hx₂⟩ := Algebra.mem_inf.mp hx
    rw [← traceExpectation_of_mem h₁ hx₁, ← traceExpectation_of_mem hB hx₂,
      h.traceExpectation_traceExpectation]
    exact traceExpectation_mem x
  · refine isCommutingSquare_iff.mpr fun a ↦ ((traceExpectation_eq_iff h₀ ?_).mpr ?_).symm
    · have hcomm := LinearMap.congr_fun hc.eq a
      simp only [mul_apply_eq_comp] at hcomm
      exact hinf.le (Algebra.mem_inf.mpr ⟨traceExpectation_mem _, hcomm ▸ traceExpectation_mem _⟩)
    · intro y hy
      obtain ⟨hy₁, hy₂⟩ := Algebra.mem_inf.mp (hinf.ge hy)
      rw [apply_traceExpectation_mul h₁ _ hy₁, apply_traceExpectation_mul hB _ hy₂]

omit [FiniteDimensional K A₀] in
include h₀ h₁ hB in
/-- A square commutes exactly when the expectation onto `A₁` maps `B₀` into the corner `A₀`. -/
theorem isCommutingSquare_iff_forall_traceExpectation_mem (hA : A₀ ≤ A₁) (hAB : A₀ ≤ B₀) :
    IsCommutingSquare A₀ A₁ B₀ τ ↔ ∀ b ∈ B₀, A₁.traceExpectation τ b ∈ A₀ := by
  have : FiniteDimensional K A₀ := finiteDimensional_of_le hAB
  rw [isCommutingSquare_iff_forall_mem h₀ hB hAB]
  refine forall₂_congr fun b _ ↦ ⟨fun h ↦ h ▸ traceExpectation_mem b, fun h ↦ ?_⟩
  rw [← traceExpectation_traceExpectation_of_le h₀ h₁ hA, traceExpectation_of_mem h₀ h]

omit [FiniteDimensional K A₀] in
include h₀ h₁ hB in
/-- For a tracial functional, a square commutes exactly when the expectation onto `B₀` maps `A₁`
into the corner `A₀`. This is `Subalgebra.isCommutingSquare_iff_forall_traceExpectation_mem` with
the sides `A₁` and `B₀` exchanged. -/
theorem isCommutingSquare_iff_forall_traceExpectation_mem_of_comm
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (hA : A₀ ≤ A₁) (hAB : A₀ ≤ B₀) :
    IsCommutingSquare A₀ A₁ B₀ τ ↔ ∀ a ∈ A₁, B₀.traceExpectation τ a ∈ A₀ :=
  (isCommutingSquare_comm h₀ hτ hA hAB).trans
    (isCommutingSquare_iff_forall_traceExpectation_mem h₀ hB h₁ hAB hA)

omit [FiniteDimensional K A₀] in
include h₀ in
/-- For a tracial functional, in a commuting square the expectation onto `B₀` agrees on `A₁` with
the expectation onto `A₀`. -/
theorem IsCommutingSquare.traceExpectation_eq_of_mem (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hAB : A₀ ≤ B₀) (h : IsCommutingSquare A₀ A₁ B₀ τ) {x : A} (hx : x ∈ A₁) :
    B₀.traceExpectation τ x = A₀.traceExpectation τ x := by
  have : FiniteDimensional K A₀ := finiteDimensional_of_le hAB
  exact (isCommutingSquare_iff_forall_mem h₀ (h.nondegenerate_left h₀) (h.le h₀)).mp
    (h.symm h₀ hτ hAB) x hx

omit [FiniteDimensional K A₀] in
include h₀ in
/-- For a tracial functional, in a commuting square the expectation onto `B₀` maps `A₁` into itself
(into `A₀`, in fact). -/
theorem IsCommutingSquare.traceExpectation_mem_of_mem (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hAB : A₀ ≤ B₀) (h : IsCommutingSquare A₀ A₁ B₀ τ) {x : A} (hx : x ∈ A₁) :
    B₀.traceExpectation τ x ∈ A₁ := by
  have : FiniteDimensional K A₀ := finiteDimensional_of_le hAB
  rw [h.traceExpectation_eq_of_mem h₀ hτ hAB hx]
  exact h.le h₀ (traceExpectation_mem x)

include h₀ h₁ hB in
/-- **Commuting squares.** For a tracial functional and a square `A₀ ≤ A₁`, `A₀ ≤ B₀` of
finite-dimensional subalgebras with nondegenerate trace pairings, the following are equivalent:
the square commutes, `E_{A₁} ∘ E_{B₀} = E_{A₀}`; the reversed composite is `E_{A₀}`,
`E_{B₀} ∘ E_{A₁} = E_{A₀}`; `E_{B₀}` agrees with `E_{A₀}` on `A₁`; and `E_{A₁}` commutes with
`E_{B₀}` while `A₁ ⊓ B₀ = A₀`. -/
theorem isCommutingSquare_tfae (hτ : ∀ a b, τ (a * b) = τ (b * a)) (hA : A₀ ≤ A₁)
    (hAB : A₀ ≤ B₀) :
    List.TFAE [IsCommutingSquare A₀ A₁ B₀ τ, IsCommutingSquare A₀ B₀ A₁ τ,
      ∀ a ∈ A₁, B₀.traceExpectation τ a = A₀.traceExpectation τ a,
      Commute (A₁.traceExpectation τ) (B₀.traceExpectation τ) ∧ A₁ ⊓ B₀ = A₀] := by
  tfae_have 1 ↔ 2 := isCommutingSquare_comm h₀ hτ hA hAB
  tfae_have 2 ↔ 3 := isCommutingSquare_iff_forall_mem h₀ h₁ hA
  tfae_have 1 ↔ 4 := isCommutingSquare_iff_commute_and_inf_eq h₀ h₁ hB hτ hA hAB
  tfae_finish

end Subalgebra
