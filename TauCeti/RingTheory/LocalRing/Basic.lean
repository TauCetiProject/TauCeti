/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Factorization.Basic
import TauCeti.Algebra.Group.Pow

/-!
# Basic facts about local rings

This file records basic facts about possibly noncommutative local rings. Their only idempotents
are `0` and `1`; this fact applies to endomorphism rings in the Krull-Schmidt theorem. In
characteristic two the idempotent criterion identifies the zeros of the Artin–Schreier map
`t ↦ t² + t`, without a finiteness assumption.

## Main results

* `TauCeti.DivisionRing.isLocalRing`: a possibly noncommutative division ring is a local ring.
* `IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing`: an idempotent of a local ring is `0`
  or `1`.
* `TauCeti.IsLocalRing.isDedekindFiniteMonoid`: a local ring is Dedekind-finite.
* `TauCeti.IsLocalRing.maximalIdeal_pow_ne_top`: a positive power of the maximal ideal is proper.
* `TauCeti.isUnit_add_of_isUnit_of_not_isUnit`: adding a nonunit to a unit in a local ring
  yields a unit.
* `TauCeti.isUnit_sub_of_not_isUnit_of_isUnit`: subtracting a unit from a nonunit in a local ring
  yields a unit.
* `TauCeti.IsLocalRing.exists_isUnit_add_eq`: in a local ring, an element is the sum of two
  units when `2` is a unit or the element is not.
* `TauCeti.IsLocalRing.exists_isUnit_sum_mul_eq_zero`: in a local ring, weights of
  which two are units admit unit coefficients with `∑ w_k u_k = 0`, when `2` is a unit or the sum
  of the other weights is not.
* `TauCeti.IsLocalRing.sq_add_self_eq_zero_iff`: in characteristic two, `t² + t = 0` exactly
  when `t = 0` or `t = 1`.
* `TauCeti.IsLocalRing.pow_eq_self_iff`: `x ^ n = x` with `n ≠ 0` exactly when `x = 0` or
  `x ^ (n - 1) = 1`.
* `TauCeti.IsLocalRing.mul_self_eq_one_iff`: when `2` is a unit, `z * z = 1` exactly when
  `z = 1` or `z = -1`.
* `Nat.Coprime.isUnit_natCast`: if a natural number is not a unit, every coprime natural
  number is a unit.
* `Nat.Prime.exists_natCast_mul_eq_prime_pow`: a nonzero natural number divides a power of a
  nonunit prime when the exponent bounds its prime multiplicity.
* `IsCoprime.isUnit_or_isUnit`: of two coprime elements of a commutative local semiring, one is a
  unit.
* `IsLocalRing.sub_one_mem_maximalIdeal_of_card_residueField_eq_two`: when the residue field has
  two elements, every unit is congruent to `1` modulo the maximal ideal, and
  `IsLocalRing.two_mem_maximalIdeal_of_card_residueField_eq_two`: `2` lies in the maximal ideal,
  and `IsLocalRing.isUnit_three_of_card_residueField_eq_two`: `3` is a unit.
* `AlgHom.ker_isMaximal_residueField`: the kernel of an algebra map from a possibly
  noncommutative algebra to the residue field of a commutative local ring is a maximal ideal.
* `TauCeti.IsLocalRing.algHom_residueField_eq_of_ker_eq`: two algebra maps to the residue field of
  a commutative local ring with the same kernel coincide.
* `IsLocalRing.residue_eq_of_map_eq`: elements with equal images under a ring homomorphism to a
  nontrivial ring have equal residues.
* `IsLocalRing.isUnit_iff_map_ne_zero`: a ring homomorphism from a commutative local semiring to a
  nontrivial semiring whose kernel contains the maximal ideal sends an element to a nonzero value
  iff it is a unit.
* `AlgHom.ker_residue_comp_eq_comap_maximalIdeal` and `AlgHom.comap_ker_residueField`: the kernel
  of a reduced retraction and the preimage of the kernel of an algebra map to the residue field.
-/

public section

namespace IsLocalRing

/-- In a commutative local semiring `R`, a ring homomorphism `θ : R →+* F` to a nontrivial semiring
whose kernel contains `maximalIdeal R` satisfies `IsUnit r ↔ θ r ≠ 0`. -/
theorem isUnit_iff_map_ne_zero {R F : Type*} [CommSemiring R] [IsLocalRing R] [Semiring F]
    [Nontrivial F] (θ : R →+* F) (h : maximalIdeal R ≤ RingHom.ker θ) (r : R) :
    IsUnit r ↔ θ r ≠ 0 := by
  have hker : RingHom.ker θ = maximalIdeal R :=
    ((maximalIdeal.isMaximal R).eq_of_le (RingHom.ker_ne_top θ) h).symm
  exact not_iff_not.mp <|
    (mem_maximalIdeal r).symm.trans <| by rw [← hker, RingHom.mem_ker, not_not]

/-- If two elements of a commutative local ring have the same image under a ring homomorphism
to a nontrivial ring, then they have the same residue. -/
theorem residue_eq_of_map_eq {R S : Type*} [CommRing R] [IsLocalRing R] [Ring S] [Nontrivial S]
    {f : R →+* S} {a a' : R} (h : f a = f a') :
    IsLocalRing.residue R a = IsLocalRing.residue R a' := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff]
  exact fun hu ↦ (hu.map f).ne_zero (by rw [map_sub, h, sub_self])

end IsLocalRing

/-- An idempotent of a possibly noncommutative local ring is `0` or `1`. -/
theorem IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing {R : Type*} [Ring R] [IsLocalRing R]
    {a : R} (ha : IsIdempotentElem a) : a = 0 ∨ a = 1 := by
  -- One of `a` and `1 - a` is a unit, and an idempotent unit is `1`.
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self a with hu | hu
  · exact Or.inr ((IsIdempotentElem.iff_eq_one_of_isUnit hu).mp ha)
  · exact Or.inl (sub_eq_self.mp ((IsIdempotentElem.iff_eq_one_of_isUnit hu).mp ha.one_sub))

namespace TauCeti

/-- A division ring is a local ring, since every element is either zero or a unit. This
generalizes Mathlib's instance for fields to noncommutative division rings. -/
instance (priority := 100) DivisionRing.isLocalRing {D : Type*} [DivisionRing D] :
    IsLocalRing D :=
  .of_isUnit_or_isUnit_one_sub_self fun a ↦
    (em (a = 0)).elim (fun h ↦ .inr (by simp [h])) fun h ↦ .inl (.mk0 a h)

/-- A local ring is Dedekind-finite: a left inverse is also a right inverse. -/
instance IsLocalRing.isDedekindFiniteMonoid {R : Type*} [Ring R] [IsLocalRing R] :
    IsDedekindFiniteMonoid R where
  mul_eq_one_symm {p q} hpq := by
    -- `q * p` is idempotent, so it is `0` or `1`; it is not `0`, as `p * (q * p) * q = 1`.
    have he : IsIdempotentElem (q * p) := by
      rw [IsIdempotentElem, mul_assoc, ← mul_assoc p, hpq, one_mul]
    refine he.eq_zero_or_eq_one_of_isLocalRing.resolve_left fun h0 ↦ one_ne_zero (α := R) ?_
    simpa only [mul_assoc, hpq, mul_one, mul_zero, zero_mul] using congr(p * $h0 * q)

/-- A positive power of the maximal ideal of a commutative local semiring is a proper ideal. -/
theorem IsLocalRing.maximalIdeal_pow_ne_top {R : Type*} [CommSemiring R] [IsLocalRing R]
    {n : ℕ} (hn : n ≠ 0) : IsLocalRing.maximalIdeal R ^ n ≠ ⊤ :=
  ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal R).ne_top (Ideal.pow_le_self hn)

/-- In a local ring, adding a nonunit to a unit yields a unit. -/
theorem isUnit_add_of_isUnit_of_not_isUnit {R : Type*} [Ring R] [IsLocalRing R] {a b : R}
    (ha : IsUnit a) (hb : ¬ IsUnit b) : IsUnit (a + b) :=
  -- `(a + b) + -b = a` is a unit and `-b` is not.
  (IsLocalRing.isUnit_or_isUnit_of_isUnit_add (b := -b)
    (by rwa [add_neg_cancel_right])).resolve_right ((IsUnit.neg_iff b).not.mpr hb)

/-- In a local ring, subtracting a unit from a nonunit yields a unit. -/
theorem isUnit_sub_of_not_isUnit_of_isUnit {R : Type*} [Ring R] [IsLocalRing R] {a b : R}
    (ha : ¬ IsUnit a) (hb : IsUnit b) : IsUnit (a - b) := by
  have h := isUnit_add_of_isUnit_of_not_isUnit hb
    ((IsUnit.neg_iff a).not.mpr ha)
  simpa only [sub_eq_add_neg, neg_add_rev, neg_neg] using h.neg

/-- In a local ring, an element `c` is the sum of two units when `2` is a unit or `c` is not a
unit. -/
theorem IsLocalRing.exists_isUnit_add_eq {R : Type*} [Ring R] [IsLocalRing R] (c : R)
    (hc : IsUnit (2 : R) ∨ ¬IsUnit c) : ∃ s t : R, IsUnit s ∧ IsUnit t ∧ s + t = c := by
  by_cases h1 : IsUnit (c - 1)
  · exact ⟨1, c - 1, isUnit_one, h1, add_sub_cancel 1 c⟩
  rcases hc with h2 | hc
  · refine ⟨2, c - 1 - 1, h2, isUnit_sub_of_not_isUnit_of_isUnit h1 isUnit_one, ?_⟩
    rw [sub_sub, one_add_one_eq_two, add_sub_cancel]
  · exact absurd (isUnit_sub_of_not_isUnit_of_isUnit hc isUnit_one) h1

open Finset in
/-- In a local ring, weights `w` of which two, `w i` and `w j`, are units admit unit
coefficients `u` with `∑ w_k u_k = 0`, when `2` is a unit or the sum of the other weights is not
a unit. -/
theorem IsLocalRing.exists_isUnit_sum_mul_eq_zero {R ι : Type*} [Ring R] [IsLocalRing R]
    [Fintype ι] [DecidableEq ι] (w : ι → R) {i j : ι} (hij : i ≠ j) (hi : IsUnit (w i))
    (hj : IsUnit (w j)) (h : IsUnit (2 : R) ∨ ¬IsUnit (∑ k ∈ (univ.erase i).erase j, w k)) :
    ∃ u : ι → R, (∀ k, IsUnit (u k)) ∧ ∑ k, w k * u k = 0 := by
  obtain ⟨s, t, hs, ht, hst⟩ := IsLocalRing.exists_isUnit_add_eq
    (-∑ k ∈ (univ.erase i).erase j, w k) (h.imp_right fun h hS => h (by simpa using hS.neg))
  refine ⟨fun k => if k = i then ↑hi.unit⁻¹ * s else if k = j then ↑hj.unit⁻¹ * t else 1,
    fun k => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact (Units.isUnit _).mul hs
    · exact (Units.isUnit _).mul ht
    · exact isUnit_one
  · rw [← add_sum_erase _ _ (mem_univ i),
      ← add_sum_erase _ _ (mem_erase.2 ⟨hij.symm, mem_univ j⟩)]
    have hrest : ∑ k ∈ (univ.erase i).erase j,
        w k * (if k = i then ↑hi.unit⁻¹ * s else if k = j then ↑hj.unit⁻¹ * t else 1) =
        ∑ k ∈ (univ.erase i).erase j, w k := by
      refine sum_congr rfl fun k hk => ?_
      obtain ⟨hkj, hki⟩ : k ≠ j ∧ k ≠ i := by simpa using hk
      simp [hkj, hki]
    rw [hrest]
    simp only [↓reduceIte, hij.symm, ← mul_assoc, IsUnit.mul_val_inv, one_mul]
    rw [← add_assoc, hst, neg_add_cancel]

/-- Over a local ring of characteristic two, the zeros of `t ↦ t² + t` are `0` and `1`. -/
@[simp]
theorem IsLocalRing.sq_add_self_eq_zero_iff {R : Type*} [Ring R] [IsLocalRing R] [CharP R 2]
    (t : R) : t ^ 2 + t = 0 ↔ t = 0 ∨ t = 1 := by
  rw [CharTwo.add_eq_zero, pow_two]
  constructor
  · exact IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing
  · rintro (rfl | rfl) <;> simp

/-- Over a local ring, `x ^ n = x` with `n ≠ 0` holds exactly when `x = 0` or `x ^ (n - 1) = 1`.
For `n > 1` this says that `x` is `0` or a root of unity of order dividing `n - 1`; for `n = 1`
both sides always hold. -/
theorem IsLocalRing.pow_eq_self_iff {R : Type*} [Ring R] [IsLocalRing R] {n : ℕ} (hn : n ≠ 0)
    {x : R} : x ^ n = x ↔ x = 0 ∨ x ^ (n - 1) = 1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [Nat.succ_sub_one]
    rcases m with _ | m
    · exact Or.inr (pow_zero x)
    -- `x ^ (m + 1)` is idempotent: its square contains the factor `x ^ (m + 2) = x`.
    have hexp : m + 1 + (m + 1) = m + 1 + 1 + m := by omega
    have he : IsIdempotentElem (x ^ (m + 1)) := by
      rw [IsIdempotentElem]
      calc x ^ (m + 1) * x ^ (m + 1) = x ^ (m + 1 + 1) * x ^ m := by
            rw [← pow_add, ← pow_add, hexp]
        _ = x ^ (m + 1) := by rw [h, ← pow_succ']
    refine he.eq_zero_or_eq_one_of_isLocalRing.imp_left fun h0 ↦ ?_
    rw [← h, pow_succ, h0, zero_mul]
  · rintro (rfl | h)
    · exact zero_pow hn
    · exact pow_eq_self_of_pow_sub_one_eq_one hn h

/-- Over a local ring in which `2` is a unit, the square roots of `1` are `1` and `-1`. -/
theorem IsLocalRing.mul_self_eq_one_iff {R : Type*} [Ring R] [IsLocalRing R]
    (h2 : IsUnit (2 : R)) {z : R} : z * z = 1 ↔ z = 1 ∨ z = -1 := by
  refine ⟨fun hz ↦ ?_, by rintro (rfl | rfl) <;> simp⟩
  have hprod : (z + 1) * (z - 1) = 0 := by
    simp only [add_mul, mul_sub, hz, mul_one, one_mul]
    abel
  -- `(z + 1) + -(z - 1) = 2` is a unit, so one of the two factors is a unit.
  have hsum : IsUnit ((z + 1) + -(z - 1)) := by
    rwa [show (z + 1) + -(z - 1) = 1 + 1 by abel, one_add_one_eq_two]
  rcases _root_.IsLocalRing.isUnit_or_isUnit_of_isUnit_add hsum with hu | hu
  · exact Or.inl (sub_eq_zero.1 (hu.mul_right_eq_zero.1 hprod))
  · exact Or.inr (eq_neg_of_add_eq_zero_left
      (((IsUnit.neg_iff _).1 hu).mul_left_eq_zero.1 hprod))

end TauCeti

/-- Of two coprime elements of a commutative local semiring, one is a unit: a relation
`u * a + v * b = 1` makes one of the two summands a unit. -/
theorem IsCoprime.isUnit_or_isUnit {R : Type*} [CommSemiring R] [IsLocalRing R] {a b : R}
    (h : IsCoprime a b) : IsUnit a ∨ IsUnit b := by
  obtain ⟨u, v, huv⟩ := h
  exact (IsLocalRing.isUnit_or_isUnit_of_add_one huv).imp isUnit_of_mul_isUnit_right
    isUnit_of_mul_isUnit_right

/-- In a possibly noncommutative local ring, a natural number coprime to a nonunit natural
number is a unit. -/
theorem Nat.Coprime.isUnit_natCast {R : Type*} [Ring R] [IsLocalRing R] {m n : ℕ}
    (h : m.Coprime n) (hn : ¬IsUnit (n : R)) : IsUnit (m : R) := by
  have hab := Nat.gcd_eq_gcd_ab m n
  rw [h.gcd_eq_one, Nat.cast_one] at hab
  have hab' : (m : R) * (m.gcdA n : R) + n * (m.gcdB n : R) = 1 := by
    exact_mod_cast congrArg (Int.cast : ℤ → R) hab.symm
  exact ((IsLocalRing.isUnit_or_isUnit_of_add_one hab').imp isUnit_of_mul_isUnit_left
    isUnit_of_mul_isUnit_left).resolve_right hn

/-- In a local ring where the prime `p` is not a unit, a nonzero natural number `n` divides
`p ^ e` if `e` is at least the multiplicity of `p` in `n`. -/
theorem Nat.Prime.exists_natCast_mul_eq_prime_pow {R : Type*} [Ring R] [IsLocalRing R]
    {n p e : ℕ} (hp : p.Prime) (hpR : ¬IsUnit (p : R)) (hn : n ≠ 0)
    (he : n.factorization p ≤ e) : ∃ c : R, (n : R) * c = (p : R) ^ e := by
  have hu : IsUnit ((n / p ^ n.factorization p : ℕ) : R) :=
    (Nat.coprime_ordCompl hp hn).symm.isUnit_natCast hpR
  obtain ⟨u, hu⟩ := hu
  have hsplit : (n : R) = (p : R) ^ n.factorization p * ↑u := by
    rw [hu]
    simpa only [Nat.cast_mul, Nat.cast_pow] using
      congrArg (Nat.cast : ℕ → R) (Nat.ordProj_mul_ordCompl_eq_self n p).symm
  refine ⟨↑u⁻¹ * (p : R) ^ (e - n.factorization p), ?_⟩
  calc
    (n : R) * (↑u⁻¹ * (p : R) ^ (e - n.factorization p)) =
        (p : R) ^ n.factorization p * (p : R) ^ (e - n.factorization p) := by
      rw [hsplit, mul_assoc, ← mul_assoc (↑u : R), Units.mul_inv, one_mul]
    _ = (p : R) ^ e := by rw [← pow_add, Nat.add_sub_of_le he]

/-- When the residue field of a commutative local ring has two elements, every unit is congruent
to `1` modulo the maximal ideal: its residue is a nonzero element of `𝔽₂`. -/
theorem IsLocalRing.sub_one_mem_maximalIdeal_of_card_residueField_eq_two {R : Type*} [CommRing R]
    [IsLocalRing R] (hR : Nat.card (IsLocalRing.ResidueField R) = 2) {u : R} (hu : IsUnit u) :
    u - 1 ∈ IsLocalRing.maximalIdeal R := by
  rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_one, sub_eq_zero]
  obtain ⟨y, -, hy⟩ := (Nat.card_eq_two_iff' (0 : IsLocalRing.ResidueField R)).mp hR
  rw [hy _ ((IsLocalRing.residue_ne_zero_iff_isUnit u).mpr hu), hy 1 one_ne_zero]

/-- When the residue field of a commutative local ring has two elements, `2` lies in the maximal
ideal: the residue field has characteristic two. -/
theorem IsLocalRing.two_mem_maximalIdeal_of_card_residueField_eq_two {R : Type*} [CommRing R]
    [IsLocalRing R] (hR : Nat.card (IsLocalRing.ResidueField R) = 2) :
    (2 : R) ∈ IsLocalRing.maximalIdeal R := by
  have h := (IsLocalRing.maximalIdeal R).neg_mem
    (IsLocalRing.sub_one_mem_maximalIdeal_of_card_residueField_eq_two hR isUnit_one.neg)
  rwa [show -(-1 - 1 : R) = 2 by ring] at h

/-- When the residue field of a commutative local ring has two elements, `3` is a unit: it is
coprime to the nonunit `2`. -/
theorem IsLocalRing.isUnit_three_of_card_residueField_eq_two {R : Type*} [CommRing R]
    [IsLocalRing R] (hR : Nat.card (IsLocalRing.ResidueField R) = 2) : IsUnit (3 : R) := by
  have h2 : ¬IsUnit (2 : R) :=
    (IsLocalRing.mem_maximalIdeal _).mp
      (IsLocalRing.two_mem_maximalIdeal_of_card_residueField_eq_two hR)
  exact_mod_cast Nat.Coprime.isUnit_natCast (m := 3) (n := 2) (by decide) (by exact_mod_cast h2)

/-- The kernel of a map from a possibly noncommutative `A`-algebra to the residue field of a
commutative local ring `A` is a maximal ideal: the map is surjective, since the residue field is
generated by the image of `A`. -/
theorem AlgHom.ker_isMaximal_residueField {A B : Type*} [CommRing A] [IsLocalRing A] [Ring B]
    [Algebra A B] (φ : B →ₐ[A] IsLocalRing.ResidueField A) :
    (RingHom.ker (φ : B →+* IsLocalRing.ResidueField A)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun y ↦ by
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
    exact ⟨algebraMap A _ a, by
      rw [RingHom.coe_coe, AlgHom.commutes, IsLocalRing.ResidueField.algebraMap_eq]⟩

namespace AlgHom

section ResidueField

open IsLocalRing

variable {R S : Type*} [CommRing R] [IsLocalRing R] [Ring S] [Algebra R S]

/-- The kernel of the reduction `S → R → ResidueField R` of an `R`-algebra retraction `τ : S → R`
is `τ⁻¹(𝔪_R)`. -/
@[simp]
theorem ker_residue_comp_eq_comap_maximalIdeal (τ : S →ₐ[R] R) :
    RingHom.ker ((Algebra.ofId R (ResidueField R)).comp τ : S →+* ResidueField R) =
      (maximalIdeal R).comap (τ : S →+* R) := by
  ext s
  simp [RingHom.mem_ker, ResidueField.algebraMap_eq]

/-- The kernel of an `R`-algebra map from `S` to `ResidueField R` lies over `𝔪_R`. -/
@[simp]
theorem comap_ker_residueField (ψ : S →ₐ[R] ResidueField R) :
    (RingHom.ker (ψ : S →+* ResidueField R)).comap (algebraMap R S) = maximalIdeal R := by
  ext r
  simp [Ideal.mem_comap, RingHom.mem_ker, ResidueField.algebraMap_eq]

end ResidueField

end AlgHom

namespace TauCeti.IsLocalRing

section ResidueField

open _root_.IsLocalRing

variable {R S : Type*} [CommRing R] [IsLocalRing R] [Ring S] [Algebra R S]

/-- Two `R`-algebra maps from a possibly noncommutative `R`-algebra `S` to `ResidueField R` with
the same kernel coincide, because `R → ResidueField R` is surjective. -/
theorem algHom_residueField_eq_of_ker_eq {ψ₁ ψ₂ : S →ₐ[R] ResidueField R}
    (hker : RingHom.ker (ψ₁ : S →+* ResidueField R) = RingHom.ker (ψ₂ : S →+* ResidueField R)) :
    ψ₁ = ψ₂ := by
  ext s
  obtain ⟨r, hr⟩ := residue_surjective (ψ₁ s)
  have hmem : s - algebraMap R S r ∈ RingHom.ker (ψ₁ : S →+* ResidueField R) := by
    rw [RingHom.mem_ker, RingHom.coe_coe, map_sub, AlgHom.commutes, ResidueField.algebraMap_eq, hr,
      sub_self]
  have hmem₂ : s - algebraMap R S r ∈ RingHom.ker (ψ₂ : S →+* ResidueField R) := hker ▸ hmem
  rw [RingHom.mem_ker, RingHom.coe_coe, map_sub, AlgHom.commutes, sub_eq_zero,
    ResidueField.algebraMap_eq, hr] at hmem₂
  exact hmem₂.symm

end ResidueField

end TauCeti.IsLocalRing
