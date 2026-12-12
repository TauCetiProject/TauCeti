/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.FiniteIndexIdeal
import TauCeti.Algebra.Group.AddChar.Reduction

/-!
# The primitive additive character modulo a completed ideal

Let `R` be a Dedekind domain with fraction field `K`, `ψ` an additive character of the finite
adeles `𝔸_f` with conductor `Ô`, that is, `ψ(z u) = 1` for every `u ∈ Ô` exactly when `z ∈ Ô`,
`N` a nonzero ideal of `R` and `t` a finite idele representing `N`. Then `N Ô = t Ô`
(`IsDedekindDomain.FiniteAdeleRing.completedIdeal_eq_span_singleton`), and the formula
`ψ_N(x mod N Ô) = ψ(t⁻¹ x)` defines a primitive additive character `ψ_N` of `Ô / N Ô`: for every
nonzero `a`, the character `x ↦ ψ_N(a x)` is nontrivial.

## Main declarations

* `IsDedekindDomain.FiniteAdeleRing.completedIdealAddChar`: the character `ψ_N` of `Ô / N Ô`,
  with `completedIdealAddChar_mk`, `isPrimitive_completedIdealAddChar` and
  `eq_completedIdealAddChar`: its defining formula, primitivity and uniqueness.

## References

The character follows `New.Modulus.exists_isPrimitive_addChar`, `New.Modulus.primAddChar`,
`New.Modulus.primAddChar_reduction` and `New.Modulus.isPrimitive_primAddChar` in
`grh/src/Lib/Weil/DualPair/Defs.lean` of
https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/
(lsernau/grh-lean at `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC), stated there for the
self-dual character of a CM field and residues in `𝒪_E / 𝔪`.
-/

public section
noncomputable section

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {M : Type*} [CommMonoid M] (ψ : AddChar (FiniteAdeleRing R K) M)
  (hψ : ∀ z, (∀ u ∈ integralAdeles R K, ψ (z * u) = 1) ↔ z ∈ integralAdeles R K)
  {N : Ideal R} (hN : N ≠ ⊥) {t : (FiniteAdeleRing R K)ˣ}
  (ht : toFractionalIdeal t = FractionalIdeal.mk0 K ⟨N, mem_nonZeroDivisors_of_ne_zero hN⟩)

include hψ ht in
/-- **The primitive character modulo `N Ô`.** Let `ψ` be an additive character of the finite
adeles with conductor `Ô` and `t` a finite idele representing a nonzero ideal `N` of `R`. Then
there is a primitive additive character `ψ_N` of `Ô / N Ô` with `ψ_N(x mod N Ô) = ψ(t⁻¹ x)` for
`x ∈ Ô`. -/
theorem exists_isPrimitive_addChar_quotient_completedIdeal :
    ∃ φ : AddChar (integralAdeles R K ⧸ completedIdeal K N) M, φ.IsPrimitive ∧
      ∀ x : integralAdeles R K,
        φ (Ideal.Quotient.mk _ x) = ψ ((t⁻¹ : (FiniteAdeleRing R K)ˣ) * x) :=
  TauCeti.exists_isPrimitive_addChar_apply_eq (O := (integralAdeles R K).toSubring)
    (coe_mem_integralAdeles_of_toFractionalIdeal_eq hN ht) Ideal.Quotient.mk_surjective
    ((Ideal.mk_ker).trans (completedIdeal_eq_span_singleton hN ht)) (hψ ·)

/-- The primitive additive character `ψ_N(x mod N Ô) = ψ(t⁻¹ x)` of `Ô / N Ô`, for an additive
character `ψ` of the finite adeles with conductor `Ô` and a finite idele `t` representing a
nonzero ideal `N` of `R` (`IsDedekindDomain.FiniteAdeleRing.completedIdealAddChar_mk`,
`IsDedekindDomain.FiniteAdeleRing.isPrimitive_completedIdealAddChar`). -/
def completedIdealAddChar : AddChar (integralAdeles R K ⧸ completedIdeal K N) M :=
  (exists_isPrimitive_addChar_quotient_completedIdeal ψ hψ hN ht).choose

/-- The defining formula `ψ_N(x mod N Ô) = ψ(t⁻¹ x)` of
`IsDedekindDomain.FiniteAdeleRing.completedIdealAddChar`. -/
@[simp]
theorem completedIdealAddChar_mk (x : integralAdeles R K) :
    completedIdealAddChar ψ hψ hN ht (Ideal.Quotient.mk _ x) =
      ψ ((t⁻¹ : (FiniteAdeleRing R K)ˣ) * x) :=
  (exists_isPrimitive_addChar_quotient_completedIdeal ψ hψ hN ht).choose_spec.2 x

/-- The character `IsDedekindDomain.FiniteAdeleRing.completedIdealAddChar` of `Ô / N Ô` is
primitive: for every nonzero `a`, the character `x ↦ ψ_N(a x)` is nontrivial. -/
theorem isPrimitive_completedIdealAddChar : (completedIdealAddChar ψ hψ hN ht).IsPrimitive :=
  (exists_isPrimitive_addChar_quotient_completedIdeal ψ hψ hN ht).choose_spec.1

/-- **Uniqueness.** A character `φ` of `Ô / N Ô` with `φ(x mod N Ô) = ψ(t⁻¹ x)` for every `x ∈ Ô`
is `IsDedekindDomain.FiniteAdeleRing.completedIdealAddChar`. -/
theorem eq_completedIdealAddChar {φ : AddChar (integralAdeles R K ⧸ completedIdeal K N) M}
    (hφ : ∀ x : integralAdeles R K,
      φ (Ideal.Quotient.mk _ x) = ψ ((t⁻¹ : (FiniteAdeleRing R K)ˣ) * x)) :
    φ = completedIdealAddChar ψ hψ hN ht := by
  ext a
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [hφ, completedIdealAddChar_mk]

end IsDedekindDomain.FiniteAdeleRing
