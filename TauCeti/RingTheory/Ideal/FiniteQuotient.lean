/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.RingTheory.Ideal.Extended

/-!
# Ideals with finite quotient

If `S ⧸ J` is a finite ring, every prime ideal over `J` has a finite domain, hence a field, as
quotient, so it is maximal: the Jacobson radical of `J` is its radical. In particular, for an
algebra `S` over `R` and an ideal `I` of `R` with `S ⧸ I S` finite, an element of every maximal
ideal of `S` over `I` is `I`-adically topologically nilpotent. If a maximal ideal `𝔪` has
a finite residue field with `p ^ f` elements, then `p ∈ 𝔪`, and the `p ^ m`-th power map is the
identity modulo `𝔪` for every multiple `m` of `f`.

## Main results

* `Ideal.jacobson_eq_radical_of_finite`: if `S ⧸ J` is finite, then `J.jacobson = J.radical`.
* `Ideal.exists_pow_mem_smul_top_of_forall_isMaximal`: if `S ⧸ I S` is finite, an element of
  every maximal ideal over `I` has a power in `I ^ k • S`, for every `k`.
* `Ideal.natCast_mem_of_card_quotient_eq_pow`: if `S ⧸ 𝔪` is a finite field with `p ^ f`
  elements, then `(p : S) ∈ 𝔪`.
* `Ideal.pow_pow_sub_mem_of_card_quotient_eq_pow`: if moreover `f ∣ m`, then `t ^ p ^ m - t ∈ 𝔪`
  for every `t : S`.
* `Ideal.eq_top_of_natCast_mem_of_natCard_modEq`: if `S ⧸ I` has `≡ 1 (mod m)` elements, then `I`
  contains no natural number `n ∣ m` unless `I = ⊤`.
* `dvd_natCard_units_of_natCard_modEq`: if a domain has `≡ 1 (mod m)` elements, then `m` divides
  the order of its unit group.
* `Ideal.finrank_zmod_quotient_dvd_iff_forall_mk_pow_eq` and
  `Ideal.finrank_zmod_quotient_dvd_iff_forall_pow_sub_mem`: for a maximal ideal `P` whose residue
  field is a finite `ZMod p`-algebra, `Module.finrank (ZMod p) (S ⧸ P) ∣ n` iff
  `x ^ p ^ n ≡ x (mod P)` for every `x : S`.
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

/-- If `S ⧸ I S` is finite, an element of every maximal ideal over `I` is `I`-adically
topologically nilpotent, since it lies in the Jacobson radical of `I S`, which is the radical. -/
theorem exists_pow_mem_smul_top_of_forall_isMaximal {R : Type*} [CommRing R] [Algebra R S]
    {I : Ideal R} [Finite (S ⧸ I.map (algebraMap R S))] {x : S}
    (hx : ∀ 𝔪 : Ideal S, 𝔪.IsMaximal → I.map (algebraMap R S) ≤ 𝔪 → x ∈ 𝔪) (k : ℕ) :
    ∃ j, x ^ j ∈ I ^ k • (⊤ : Submodule R S) := by
  obtain ⟨j, hj⟩ : x ∈ (I.map (algebraMap R S)).radical := by
    rw [← jacobson_eq_radical_of_finite, jacobson, Submodule.mem_sInf]
    exact fun 𝔪 ⟨hI, h𝔪⟩ ↦ hx 𝔪 h𝔪 hI
  refine ⟨j * k, ?_⟩
  rw [pow_mul, ← mem_map_algebraMap_iff, Ideal.map_pow]
  exact pow_mem_pow hj k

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

/-- **Frobenius-order criterion for residue-field degree.** For a maximal ideal `P` of `S` whose
residue field `S ⧸ P` is a finite `ZMod p`-algebra, `Module.finrank (ZMod p) (S ⧸ P)` divides `n`
iff `x ^ p ^ n = x` in `S ⧸ P` for every `x : S`. -/
theorem finrank_zmod_quotient_dvd_iff_forall_mk_pow_eq {P : Ideal S} [P.IsMaximal] [Finite (S ⧸ P)]
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) (S ⧸ P)] (n : ℕ) :
    Module.finrank (ZMod p) (S ⧸ P) ∣ n ↔
      ∀ x : S, Ideal.Quotient.mk P x ^ p ^ n = Ideal.Quotient.mk P x := by
  let _ : Field (S ⧸ P) := Ideal.Quotient.field P
  have _ : CharP (S ⧸ P) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (S ⧸ P)).injective p
  calc
    Module.finrank (ZMod p) (S ⧸ P) ∣ n
      ↔ FiniteField.frobeniusAlgHom (ZMod p) (S ⧸ P) ^ n = 1 := by
        rw [← FiniteField.orderOf_frobeniusAlgHom, orderOf_dvd_iff_pow_eq_one]
    _ ↔ ∀ x : S, Ideal.Quotient.mk P x ^ p ^ n = Ideal.Quotient.mk P x := by
        simp [AlgHom.ext_iff, Ideal.Quotient.mk_surjective.forall,
          FiniteField.coe_frobeniusAlgHom]

/-- Ideal-membership form of `Ideal.finrank_zmod_quotient_dvd_iff_forall_mk_pow_eq`. -/
theorem finrank_zmod_quotient_dvd_iff_forall_pow_sub_mem {P : Ideal S} [P.IsMaximal]
    [Finite (S ⧸ P)] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) (S ⧸ P)] (n : ℕ) :
    Module.finrank (ZMod p) (S ⧸ P) ∣ n ↔ ∀ x : S, x ^ p ^ n - x ∈ P := by
  simpa only [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero] using
    finrank_zmod_quotient_dvd_iff_forall_mk_pow_eq (P := P) (p := p) n

/-- If the quotient `S ⧸ I` has `≡ 1 (mod m)` elements and `(n : S) ∈ I` for some `n ∣ m`, then
`I = ⊤`. -/
theorem eq_top_of_natCast_mem_of_natCard_modEq {I : Ideal S} {n m : ℕ} (hn : (n : S) ∈ I)
    (hnm : n ∣ m) (h : Nat.card (S ⧸ I) ≡ 1 [MOD m]) : I = ⊤ := by
  -- The additive order of `1` in `S ⧸ I` divides `n` and the cardinality of `S ⧸ I`, which is
  -- `≡ 1` modulo `n`; so it divides `1`.
  have hd : addOrderOf (1 : S ⧸ I) ∣ n :=
    addOrderOf_dvd_of_nsmul_eq_zero <| by
      rw [nsmul_one, ← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]
      exact hn
  have h1 : addOrderOf (1 : S ⧸ I) ∣ 1 :=
    Nat.modEq_zero_iff_dvd.1 <| (h.of_dvd (hd.trans hnm)).symm.trans
      (Nat.modEq_zero_iff_dvd.2 (addOrderOf_dvd_natCard _))
  have h0 : (1 : S ⧸ I) = 0 := AddMonoid.addOrderOf_eq_one_iff.1 (Nat.dvd_one.1 h1)
  rw [← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem] at h0
  exact (Ideal.eq_top_iff_one _).2 h0

end Ideal

/-- If a domain has `≡ 1 (mod m)` elements, then `m` divides the order of its unit group. -/
theorem dvd_natCard_units_of_natCard_modEq {A : Type*} [CommRing A] [IsDomain A] {m : ℕ}
    (h : Nat.card A ≡ 1 [MOD m]) : m ∣ Nat.card Aˣ := by
  rcases Nat.eq_zero_or_pos (Nat.card A) with h0 | h0
  · -- An infinite domain forces `m = 1`.
    rw [h0] at h
    rw [Nat.dvd_one.1 (Nat.modEq_zero_iff_dvd.1 h.symm)]
    exact one_dvd _
  · -- A finite domain is a field, with `card - 1` units.
    have : Finite A := Nat.finite_of_card_ne_zero h0.ne'
    let _ : Field A := (Finite.isField_of_domain _).toField
    rw [Nat.card_units]
    exact h.symm.dvd'

end
