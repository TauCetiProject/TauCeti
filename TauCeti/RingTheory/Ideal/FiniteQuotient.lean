/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.FieldTheory.Finite.Basic

/-!
# Ideals with finite quotient

If `S ⧸ J` is a finite ring, every prime ideal over `J` has a finite domain, hence a field, as
quotient, so it is maximal: the Jacobson radical of `J` is its radical. If a maximal ideal `𝔪` has
a finite residue field with `p ^ f` elements, then `p ∈ 𝔪`, and the `p ^ m`-th power map is the
identity modulo `𝔪` for every multiple `m` of `f`.

## Main results

* `Ideal.jacobson_eq_radical_of_finite`: if `S ⧸ J` is finite, then `J.jacobson = J.radical`.
* `Ideal.natCast_mem_of_card_quotient_eq_pow`: if `S ⧸ 𝔪` is a finite field with `p ^ f`
  elements, then `(p : S) ∈ 𝔪`.
* `Ideal.pow_pow_sub_mem_of_card_quotient_eq_pow`: if moreover `f ∣ m`, then `t ^ p ^ m - t ∈ 𝔪`
  for every `t : S`.
-/

public section

namespace Ideal

variable {S : Type*} [CommRing S]

/-- If `S ⧸ J` is finite, the Jacobson radical of `J` is its radical: every prime ideal over `J`
has a finite domain as quotient, so it is maximal. -/
theorem jacobson_eq_radical_of_finite (J : Ideal S) [Finite (S ⧸ J)] : J.jacobson = J.radical := by
  refine le_antisymm ?_ radical_le_jacobson
  rw [radical_eq_sInf]
  refine sInf_le_sInf fun P ⟨hJP, hP⟩ ↦ ⟨hJP, ?_⟩
  have : Finite (S ⧸ P) := Finite.of_surjective _ (Quotient.factor_surjective hJP)
  exact Quotient.maximal_of_isField _ (Finite.isField_of_domain (S ⧸ P))

/-- If the residue field `S ⧸ 𝔪` is finite with `p ^ f` elements, then `p ∈ 𝔪`. -/
theorem natCast_mem_of_card_quotient_eq_pow {𝔪 : Ideal S} [𝔪.IsMaximal] [Finite (S ⧸ 𝔪)]
    {p f : ℕ} (hcard : Nat.card (S ⧸ 𝔪) = p ^ f) : (p : S) ∈ 𝔪 := by
  let := Quotient.field 𝔪
  have := Fintype.ofFinite (S ⧸ 𝔪)
  have hf : f ≠ 0 := by
    rintro rfl
    exact (Finite.one_lt_card (α := S ⧸ 𝔪)).ne' (hcard.trans (pow_zero p))
  rw [← Quotient.eq_zero_iff_mem, map_natCast]
  have h := Nat.cast_card_eq_zero (S ⧸ 𝔪)
  rw [← Nat.card_eq_fintype_card, hcard, Nat.cast_pow] at h
  exact (pow_eq_zero_iff hf).mp h

/-- If the residue field `S ⧸ 𝔪` is finite with `p ^ f` elements and `f ∣ m`, then the
`p ^ m`-th power map is the identity modulo `𝔪`. -/
theorem pow_pow_sub_mem_of_card_quotient_eq_pow {𝔪 : Ideal S} [𝔪.IsMaximal] [Finite (S ⧸ 𝔪)]
    {p f m : ℕ} (hf : f ∣ m) (hcard : Nat.card (S ⧸ 𝔪) = p ^ f) (t : S) :
    t ^ p ^ m - t ∈ 𝔪 := by
  let := Quotient.field 𝔪
  have := Fintype.ofFinite (S ⧸ 𝔪)
  rw [Nat.card_eq_fintype_card] at hcard
  obtain ⟨c, rfl⟩ := hf
  rw [← Quotient.eq, map_pow, pow_mul, ← hcard, FiniteField.pow_card_pow]

end Ideal

end
