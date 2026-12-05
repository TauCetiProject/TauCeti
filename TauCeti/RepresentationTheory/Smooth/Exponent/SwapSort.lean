/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Basic
public import TauCeti.RepresentationTheory.Smooth.Exponent.UOperator

import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.PiLex
import Mathlib.Order.SuccPred.LinearLocallyFinite

/-!
# Sorting smooth-representation exponents by adjacent swaps

Let `ρ` be a smooth `A`-linear representation of a topological group `G` on an `A`-module `V`,
`C` a compact subgroup with invertible pro-order `hC : TauCeti.HasUnitProOrder A C`, and `T` a
submonoid whose `U`-operators commute on `V^C`. Given a `(T, ξ)`-exponent `ℓ : V →ₗ[A] W`, a
linear map `S : V →ₗ[A] W'` satisfying the `(T, η)`-exponent identity on `ker ℓ`, and `w ∈ T`, the
kernel-shifted map `ℓ' := S ∘ₗ (ρ w ∘ₗ e_C - ξ w • id)` is a `(T, η)`-exponent by
`Representation.IsExponent.comp_sub_smul`. This file proves nonvanishing of `ℓ'` at `y : V` in both
branches of an adjacent-swap step — the kernel branch (`ℓ y = 0`) and the quadratic-relation branch
(`q • S (ρ w (e_C y)) = α • S y + (q - 1) • (ξ w • S y)`) — and iterates them over a finite
linearly ordered index type `m` via lexicographic maximality of `f ∘ σ` to obtain `σ : Equiv.Perm m`
with `Antitone (f ∘ σ)` carrying a nonzero exponent.

## Main results

* `Representation.IsExponent.comp_sub_smul_and_ne_zero_of_ker`: kernel-branch nonvanishing.
* `Representation.IsExponent.comp_sub_smul_and_ne_zero_of_quadratic`: quadratic-relation
  nonvanishing.
* `Representation.IsExponent.exists_comp_sub_smul_ne_zero`: unified adjacent-swap step.
* `Representation.IsExponent.exists_antitone_of_swap`: sorts exponents so `f ∘ σ` is antitone.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995).
* I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive `𝔭`-adic groups. I*,
  Ann. Sci. École Norm. Sup. **10** (1977), 441–472.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), files
`src/Lib/LocalGL/Iwahori/SortedExponents.lean` (`New.IsExponent.exists_sorted`) and
`src/Lib/General/LinearAlgebra/Eigenvalues.lean` (`New.exists_antitone_of_swap`), generalized from
pro-`p` Iwahori exponents of `GL_N(F)` over `ℂ` to arbitrary commutative rings `A`, compact
subgroups `C` of invertible pro-order, submonoids `T`, and finite linearly ordered index types `m`.
-/

public section

namespace Representation

section SingleStep

variable {A G V W W' : Type*} [CommRing A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]
  [AddCommGroup W'] [Module A W']
  {ρ : Representation A G V} [IsSmooth ρ]
  {C : Subgroup G} [CompactSpace C] {hC : TauCeti.HasUnitProOrder A C}
  {T : Submonoid G} {ξ η : T →* A} {ℓ : V →ₗ[A] W}

/-- **Kernel branch of an exponent swap.** If `ℓ` is a `(T, ξ)`-exponent, `S` satisfies the
`(T, η)`-exponent identity on `ker ℓ`, `U_w` commutes with `U_t` on `V^C`, and `y ∈ ker ℓ` with
`(η w - ξ w) • S y ≠ 0`, then `S ∘ (ρ w ∘ e_C - ξ w • id)` is a `(T, η)`-exponent nonzero at `y`. -/
theorem IsExponent.comp_sub_smul_and_ne_zero_of_ker (hℓ : IsExponent ρ C hC T ξ ℓ) {S : V →ₗ[A] W'}
    (hS : ∀ (t : T) (z : V), ℓ z = 0 →
      S (ρ t (smoothAverage (ρ.comp C.subtype) hC z)) = η t • S z)
    (w : T)
    (hcomm : ∀ (t : T) (v : V), v ∈ invariants (ρ.comp C.subtype) →
      ρ.uOperator C hC w (ρ.uOperator C hC t v) = ρ.uOperator C hC t (ρ.uOperator C hC w v))
    {y : V} (hy : ℓ y = 0) (hne : (η w - ξ w) • S y ≠ 0) :
    IsExponent ρ C hC T η (S ∘ₗ (ρ w ∘ₗ smoothAverage (ρ.comp C.subtype) hC - ξ w • LinearMap.id))
      ∧ (S ∘ₗ (ρ w ∘ₗ smoothAverage (ρ.comp C.subtype) hC - ξ w • LinearMap.id)) y ≠ 0 := by
  refine ⟨hℓ.comp_sub_smul hS w hcomm, ?_⟩
  simpa only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    map_sub, map_smul, hS w y hy, ← sub_smul] using hne

/-- **Quadratic-relation branch of an exponent swap.** If `ℓ` is a `(T, ξ)`-exponent, `S` satisfies
the `(T, η)`-exponent identity on `ker ℓ`, `U_w` commutes with `U_t` on `V^C`, and
`q • S (ρ w (e_C y)) = α • S y + (q - 1) • (ξ w • S y)` with `(α - ξ w) • S y ≠ 0`, then
`S ∘ (ρ w ∘ e_C - ξ w • id)` is a `(T, η)`-exponent nonzero at `y`. -/
theorem IsExponent.comp_sub_smul_and_ne_zero_of_quadratic (hℓ : IsExponent ρ C hC T ξ ℓ)
    {S : V →ₗ[A] W'}
    (hS : ∀ (t : T) (z : V), ℓ z = 0 →
      S (ρ t (smoothAverage (ρ.comp C.subtype) hC z)) = η t • S z)
    (w : T)
    (hcomm : ∀ (t : T) (v : V), v ∈ invariants (ρ.comp C.subtype) →
      ρ.uOperator C hC w (ρ.uOperator C hC t v) = ρ.uOperator C hC t (ρ.uOperator C hC w v))
    {y : V} {q α : A}
    (hquad : q • S (ρ w (smoothAverage (ρ.comp C.subtype) hC y)) = α • S y + (q - 1) • (ξ w • S y))
    (hne : (α - ξ w) • S y ≠ 0) :
    IsExponent ρ C hC T η (S ∘ₗ (ρ w ∘ₗ smoothAverage (ρ.comp C.subtype) hC - ξ w • LinearMap.id))
      ∧ (S ∘ₗ (ρ w ∘ₗ smoothAverage (ρ.comp C.subtype) hC - ξ w • LinearMap.id)) y ≠ 0 := by
  refine ⟨hℓ.comp_sub_smul hS w hcomm, fun hzero ↦ hne ?_⟩
  have hmul : q • (S (ρ w (smoothAverage (ρ.comp C.subtype) hC y)) - ξ w • S y) = 0 := by
    simpa only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      map_sub, map_smul, smul_zero] using congrArg (q • ·) hzero
  rw [smul_sub, hquad, add_sub_assoc, ← sub_smul, sub_sub_cancel_left, neg_smul, one_smul,
    ← sub_eq_add_neg, ← sub_smul] at hmul
  exact hmul

/-- **Unified adjacent-swap step.** Either the kernel branch or the quadratic-relation branch at `y`
produces a `(T, η)`-exponent not vanishing at `y`. -/
theorem IsExponent.exists_comp_sub_smul_ne_zero (hℓ : IsExponent ρ C hC T ξ ℓ) {S : V →ₗ[A] W'}
    (hS : ∀ (t : T) (z : V), ℓ z = 0 →
      S (ρ t (smoothAverage (ρ.comp C.subtype) hC z)) = η t • S z)
    (w : T)
    (hcomm : ∀ (t : T) (v : V), v ∈ invariants (ρ.comp C.subtype) →
      ρ.uOperator C hC w (ρ.uOperator C hC t v) = ρ.uOperator C hC t (ρ.uOperator C hC w v))
    {y : V}
    (hbranch : (ℓ y = 0 ∧ (η w - ξ w) • S y ≠ 0) ∨
      ∃ q α : A, q • S (ρ w (smoothAverage (ρ.comp C.subtype) hC y)) =
        α • S y + (q - 1) • (ξ w • S y) ∧ (α - ξ w) • S y ≠ 0) :
    ∃ ℓ' : V →ₗ[A] W', IsExponent ρ C hC T η ℓ' ∧ ℓ' y ≠ 0 := by
  rcases hbranch with ⟨hy, hne⟩ | ⟨q, α, hquad, hne⟩
  · exact ⟨_, hℓ.comp_sub_smul_and_ne_zero_of_ker hS w hcomm hy hne⟩
  · exact ⟨_, hℓ.comp_sub_smul_and_ne_zero_of_quadratic hS w hcomm hquad hne⟩

end SingleStep

section SwapSort

variable {A G V W m α : Type*} [CommRing A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]
  [Finite m] [LinearOrder m] [LinearOrder α]
  {ρ : Representation A G V} [IsSmooth ρ]
  {C : Subgroup G} [CompactSpace C] {hC : TauCeti.HasUnitProOrder A C} {T : Submonoid G}

/-- **Sorting exponents to an antitone order by adjacent swaps.** Let `f : m → α` score a finite
linearly ordered index type `m`, let `ξ : Equiv.Perm m → (T →* A)` and `v : Equiv.Perm m → V` be
permutation-indexed families of characters and vectors, and suppose `U`-operators for `T` commute
on `V^C`. If some permutation carries a nonzero exponent and every adjacent ascent `i ⋖ j` with
`f (σ i) < f (σ j)` admits a kernel-intertwining map `S` and `w ∈ T` satisfying either the kernel
or quadratic-relation nonvanishing condition at `v (σ * Equiv.swap i j)`, then some `σ` has
`Antitone (f ∘ σ)` and carries a nonzero exponent at `v σ`. -/
theorem IsExponent.exists_antitone_of_swap (f : m → α) (ξ : Equiv.Perm m → (T →* A))
    (v : Equiv.Perm m → V)
    (hstart : ∃ σ : Equiv.Perm m, ∃ ℓ : V →ₗ[A] W, IsExponent ρ C hC T (ξ σ) ℓ ∧ ℓ (v σ) ≠ 0)
    (hcomm : ∀ (t₁ t₂ : T) (z : V), z ∈ invariants (ρ.comp C.subtype) →
      ρ.uOperator C hC t₁ (ρ.uOperator C hC t₂ z) = ρ.uOperator C hC t₂ (ρ.uOperator C hC t₁ z))
    (hstep : ∀ (σ : Equiv.Perm m) (i j : m), i ⋖ j → f (σ i) < f (σ j) →
      ∀ (ℓ : V →ₗ[A] W), IsExponent ρ C hC T (ξ σ) ℓ → ℓ (v σ) ≠ 0 →
        ∃ (w : T) (S : V →ₗ[A] W),
          (∀ (t : T) (z : V), ℓ z = 0 →
            S (ρ t (smoothAverage (ρ.comp C.subtype) hC z)) = ξ (σ * Equiv.swap i j) t • S z) ∧
          ((ℓ (v (σ * Equiv.swap i j)) = 0 ∧
              (ξ (σ * Equiv.swap i j) w - ξ σ w) • S (v (σ * Equiv.swap i j)) ≠ 0) ∨
            ∃ q c : A,
              q • S (ρ w (smoothAverage (ρ.comp C.subtype) hC (v (σ * Equiv.swap i j)))) =
                c • S (v (σ * Equiv.swap i j)) + (q - 1) • (ξ σ w • S (v (σ * Equiv.swap i j))) ∧
              (c - ξ σ w) • S (v (σ * Equiv.swap i j)) ≠ 0)) :
    ∃ σ : Equiv.Perm m, Antitone (f ∘ σ) ∧
      ∃ ℓ : V →ₗ[A] W, IsExponent ρ C hC T (ξ σ) ℓ ∧ ℓ (v σ) ≠ 0 := by
  classical
  let _ : Fintype m := Fintype.ofFinite m
  let _ : LocallyFiniteOrder m := Fintype.toLocallyFiniteOrder
  let P : Equiv.Perm m → Prop :=
    fun σ ↦ ∃ ℓ : V →ₗ[A] W, IsExponent ρ C hC T (ξ σ) ℓ ∧ ℓ (v σ) ≠ 0
  obtain ⟨τ, hτ, hτ_max⟩ :
      ∃ τ : Equiv.Perm m, P τ ∧ ∀ σ : Equiv.Perm m, P σ → toLex (f ∘ σ) ≤ toLex (f ∘ τ) :=
    Set.exists_max_image {σ : Equiv.Perm m | P σ} (fun σ ↦ toLex (f ∘ σ)) (Set.toFinite _) hstart
  refine ⟨τ, (antitone_iff_forall_covBy (f ∘ τ)).mpr fun i j hij ↦ le_of_not_gt fun hlt ↦ ?_, hτ⟩
  obtain ⟨ℓ, hℓ, hℓv⟩ := hτ
  obtain ⟨w, S, hS, hbranch⟩ := hstep τ i j hij hlt ℓ hℓ hℓv
  have hP_swap : P (τ * Equiv.swap i j) :=
    hℓ.exists_comp_sub_smul_ne_zero hS w (hcomm w) hbranch
  have hlt_lex : toLex (f ∘ τ) < toLex (f ∘ ⇑(τ * Equiv.swap i j)) := by
    refine ⟨i, fun r hr ↦ ?_, ?_⟩
    · simp [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hr.ne (hr.trans hij.lt).ne]
    · simpa [Function.comp_apply] using hlt
  exact (hτ_max _ hP_swap).not_gt hlt_lex

end SwapSort

end Representation
