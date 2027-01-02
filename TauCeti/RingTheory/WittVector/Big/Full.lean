/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.PNat.Prime
public import TauCeti.RingTheory.WittVector.Big.Teichmuller

import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.MvPolynomial.Basic
import TauCeti.RingTheory.Localization.Int

/-!
# The full big Witt vectors

The full big Witt vectors `W(R)` of a commutative ring `R` are the big Witt vectors indexed by all
positive integers. Their ghost components are ring homomorphisms `w_n : W(R) → R`, one for every
`n : ℕ+`, and since the set of positive integers is stable under multiplication, the Frobenius
maps are ring endomorphisms `F_n` of `W(R)`, with `w_m ∘ F_n = w_{mn}`, `F_1 = id` and
`F_m ∘ F_n = F_{mn}`. For a prime `p`, the endomorphism `F_p` lifts the `p`-th power map modulo
`p`. More generally, whenever the positive integers act on a commutative ring `R` by ring
endomorphisms `ψ_n` such that each `ψ_p` lifts the `p`-th power map modulo `p`, the sequences
`n ↦ ψ_n(a)` are sequences of ghost components.

## Main definitions

* `TauCeti.BigWittVector.ghostComponent n`: the ghost component `w_n : W(R) →+* R`, `n : ℕ+`.
* `TauCeti.BigWittVector.frobeniusEnd n`: the Frobenius `F_n` as an endomorphism of `W(R)`;
  `TauCeti.BigWittVector.frobeniusEndMonoidHom` is the resulting action of `ℕ+`.

## Main results

* `TauCeti.BigWittVector.eq_of_ghostComponent_eq`: over a torsion-free ring, full big Witt vectors
  are determined by their ghost components.
* `TauCeti.BigWittVector.frobeniusEnd_frobeniusEnd`: `F_m ∘ F_n = F_{mn}`.
* `TauCeti.BigWittVector.frobeniusEnd_sub_pow_mem_span`: `F_p(x) ≡ x ^ p` modulo `p`.
* `TauCeti.BigWittVector.exists_ghostComponent_eq`: Dwork's criterion for the sequences
  `n ↦ ψ_n(a)`.
* `TauCeti.BigWittVector.coeff_natCast_self_mul`: the `p`-th coordinate of `p * x`; for an
  integer `x = m` this is `TauCeti.BigWittVector.coeff_natCast_mul`.
* `TauCeti.BigWittVector.frobeniusEnd_teichmuller`: `F_n([r]) = [r ^ n]`.
* `TauCeti.BigWittVector.isUnit_natCast_iff`: a natural number is invertible in `W_S(R)`, for any
  nonempty truncation set `S`, exactly when it is invertible in `R`.

## References

* L. Hesselholt, *The big de Rham–Witt complex*, Acta Math. 214 (2015), §1; Lemmas 1.1,
  1.4 and 1.18 of arXiv:1006.3125v3.
-/

public section

noncomputable section

namespace TauCeti.BigWittVector

open BigWitt _root_.MvPolynomial Function

variable {R R' : Type*} [CommRing R] [CommRing R']

/-- The ghost component `w_n(x) = ∑_{d ∣ n} d * x_d ^ (n / d)` of the full big Witt vectors, as a
ring homomorphism `W(R) →+* R`. -/
def ghostComponent (n : ℕ+) : BigWittVector ⊤ R →+* R :=
  (Pi.evalRingHom _ ⟨n, TruncationSet.mem_top.2 n.pos⟩).comp ghostMap

theorem ghostComponent_apply (n : ℕ+) (x : BigWittVector ⊤ R) :
    ghostComponent n x = ghostPolynomial n x.coeff :=
  ghostMap_apply x _

/-- The first ghost component is the first Witt coordinate. -/
@[simp]
theorem ghostComponent_one (x : BigWittVector ⊤ R) : ghostComponent 1 x = x.coeff 1 := by
  simp [ghostComponent_apply]

/-- For a prime `p`, `w_p(x) = x_1 ^ p + p * x_p`. -/
theorem ghostComponent_prime {p : ℕ+} (hp : p.Prime) (x : BigWittVector ⊤ R) :
    ghostComponent p x = x.coeff 1 ^ (p : ℕ) + p * x.coeff p := by
  rw [ghostComponent_apply, ghostPolynomial_prime hp]

/-- Ghost components commute with coefficient maps. -/
@[simp]
theorem ghostComponent_map (n : ℕ+) (f : R →+* R') (x : BigWittVector ⊤ R) :
    ghostComponent n (map f x) = f (ghostComponent n x) :=
  ghostMap_map f x _

/-- Over a torsion-free ring, full big Witt vectors with equal ghost components are equal. -/
theorem eq_of_ghostComponent_eq [HasUniqueDiv R] {x y : BigWittVector ⊤ R}
    (h : ∀ n, ghostComponent n x = ghostComponent n y) : x = y :=
  ghostMap_injective
    (fun _ _ hp _ _ hab ↦ nsmul_right_injective hp.ne_zero (by simpa using hab))
    (funext fun n ↦ h ⟨n, TruncationSet.mem_top.1 n.property⟩)

/-- The ghost components of a Teichmüller representative are the powers of the coefficient. -/
@[simp]
theorem ghostComponent_teichmuller (n : ℕ+) (r : R) :
    ghostComponent n (teichmuller ⊤ r) = r ^ (n : ℕ) :=
  ghostMap_teichmuller r _

/-- The `p`-th Witt coordinate of `p * x`, for a prime `p`, is `w_p(x) - p ^ (p - 1) * x_1 ^ p`. -/
theorem coeff_natCast_self_mul {p : ℕ+} (hp : p.Prime) (x : BigWittVector ⊤ R) :
    ((p : BigWittVector ⊤ R) * x).coeff p =
      ghostComponent p x - p ^ ((p : ℕ) - 1) * x.coeff 1 ^ (p : ℕ) := by
  -- Reduce to the torsion-free ring `ℤ[R]`, where `w_p(p * x) = p * w_p(x)` can be divided by `p`.
  obtain ⟨x, rfl⟩ := map_surjective (S := ⊤) (counit R) (counit_surjective R) x
  suffices h : ((p : BigWittVector ⊤ (MvPolynomial R ℤ)) * x).coeff p =
      ghostComponent p x - p ^ ((p : ℕ) - 1) * x.coeff 1 ^ (p : ℕ) by
    have h' := congrArg (counit R) h
    rw [← coeff_map, map_mul, map_natCast] at h'
    simpa using h'
  have h₁ := ghostComponent_prime hp ((p : BigWittVector ⊤ (MvPolynomial R ℤ)) * x)
  rw [map_mul, map_natCast, ← ghostComponent_one, map_mul, map_natCast, ghostComponent_one,
    mul_pow] at h₁
  refine nsmul_right_injective (M := MvPolynomial R ℤ) p.ne_zero ?_
  simp only [nsmul_eq_mul]
  rw [mul_sub, ← mul_assoc, mul_pow_sub_one p.ne_zero]
  exact eq_sub_of_add_eq' h₁.symm

/-- The `p`-th Witt coordinate of the integer `p * m`, for a prime `p`: it is
`((p * m) - (p * m) ^ p) / p`. -/
theorem coeff_natCast_mul {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ((p * m : ℕ) : BigWittVector ⊤ R).coeff p = m - m * (p * m : R) ^ (p - 1) := by
  have h := coeff_natCast_self_mul (p := ⟨p, hp.pos⟩) hp (m : BigWittVector ⊤ R)
  rw [map_natCast, ← ghostComponent_one, map_natCast, PNat.mk_coe] at h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 hp.pos
  rw [Nat.cast_mul, h, Nat.add_sub_cancel]
  ring

/-- The Frobenius `F_n`, for a positive integer `n`, as an endomorphism of the full big Witt
vectors `W(R)`. -/
def frobeniusEnd (n : ℕ+) : BigWittVector ⊤ R →+* BigWittVector ⊤ R :=
  (restrict (TruncationSet.top_div n.ne_zero).ge).comp (frobenius n)

theorem frobeniusEnd_apply (n : ℕ+) (x : BigWittVector ⊤ R) :
    frobeniusEnd n x = restrict (TruncationSet.top_div n.ne_zero).ge (frobenius n x) :=
  (rfl)

/-- Frobenius raises the coefficient of a Teichmüller representative to its `n`-th power. -/
@[simp]
theorem frobeniusEnd_teichmuller (n : ℕ+) (r : R) :
    frobeniusEnd n (teichmuller ⊤ r) = teichmuller ⊤ (r ^ (n : ℕ)) := by
  rw [frobeniusEnd_apply, frobenius_teichmuller, restrict_teichmuller]

/-- Frobenius shifts ghost components: `w_m(F_n(x)) = w_{mn}(x)`. -/
@[simp]
theorem ghostComponent_frobeniusEnd (m n : ℕ+) (x : BigWittVector ⊤ R) :
    ghostComponent m (frobeniusEnd n x) = ghostComponent (m * n) x := by
  rw [mul_comm]
  exact (ghostMap_restrict _ _ _).trans (ghostMap_frobenius _ _ _)

/-- Frobenius commutes with coefficient maps. -/
@[simp]
theorem frobeniusEnd_map (n : ℕ+) (f : R →+* R') (x : BigWittVector ⊤ R) :
    frobeniusEnd n (map f x) = map f (frobeniusEnd n x) := by
  rw [frobeniusEnd_apply, frobenius_map, ← map_restrict, frobeniusEnd_apply]

@[simp]
theorem frobeniusEnd_one : frobeniusEnd 1 = RingHom.id (BigWittVector ⊤ R) := by
  refine RingHom.ext ((map_surjective (S := ⊤) (counit R) (counit_surjective R)).forall.2
    fun x ↦ ?_)
  rw [frobeniusEnd_map, RingHom.id_apply]
  exact congrArg _ (eq_of_ghostComponent_eq fun k ↦ by simp)

/-- The Frobenius endomorphisms multiply their indices. -/
@[simp]
theorem frobeniusEnd_frobeniusEnd (m n : ℕ+) (x : BigWittVector ⊤ R) :
    frobeniusEnd m (frobeniusEnd n x) = frobeniusEnd (m * n) x := by
  obtain ⟨x, rfl⟩ := map_surjective (S := ⊤) (counit R) (counit_surjective R) x
  simp only [frobeniusEnd_map]
  exact congrArg _ (eq_of_ghostComponent_eq fun k ↦ by simp [mul_left_comm, mul_assoc])

variable (R) in
/-- The Frobenius endomorphisms as an action of the multiplicative monoid of positive integers on
`W(R)` by ring endomorphisms. -/
def frobeniusEndMonoidHom : ℕ+ →* (BigWittVector ⊤ R →+* BigWittVector ⊤ R) where
  toFun := frobeniusEnd
  map_one' := frobeniusEnd_one
  map_mul' m n := RingHom.ext fun x ↦ (frobeniusEnd_frobeniusEnd m n x).symm

@[simp]
theorem frobeniusEndMonoidHom_apply (n : ℕ+) : frobeniusEndMonoidHom R n = frobeniusEnd n :=
  (rfl)

/-- The Frobenius endomorphism `F_p` of `W(R)` lifts the `p`-th power map modulo `p`. -/
theorem frobeniusEnd_sub_pow_mem_span {p : ℕ+} (hp : p.Prime) (x : BigWittVector ⊤ R) :
    frobeniusEnd p x - x ^ (p : ℕ) ∈ Ideal.span {(p : BigWittVector ⊤ R)} := by
  have h := Ideal.mem_map_of_mem (restrict (TruncationSet.top_div p.ne_zero).ge)
    (frobenius_sub_pow_mem_span hp x)
  have hx : restrict (TruncationSet.top_div p.ne_zero).ge
      (restrict (TruncationSet.div_le_self ⊤ p) x) = x := by
    rw [restrict_restrict, restrict_self, RingHom.id_apply]
  rwa [Ideal.map_span, Set.image_singleton, map_natCast, map_sub, map_pow, hx,
    ← frobeniusEnd_apply] at h

/-- **Dwork's criterion for an action of the positive integers.** Let the multiplicative monoid of
positive integers act on `R` by ring endomorphisms `ψ_n` such that `ψ_p` lifts the `p`-th power map
modulo `p` for every prime `p`. Then for every `a : R` the sequence `ψ_n(a)` is the sequence of
ghost components of a full big Witt vector. -/
theorem exists_ghostComponent_eq (ψ : ℕ+ →* (R →+* R))
    (hψ : ∀ p : ℕ+, p.Prime → ∀ a, ψ p a - a ^ (p : ℕ) ∈ Ideal.span {(p : R)}) (a : R) :
    ∃ x : BigWittVector ⊤ R, ∀ n, ghostComponent n x = ψ n a := by
  have hprime {p : ℕ} (hp : p.Prime) : (p.toPNat' : ℕ) = p := by simp [hp.pos]
  obtain ⟨y, hy⟩ := (ghost_image ⊤ (fun p ↦ ψ p.toPNat')
    (fun p hp _ a ↦ by
      simpa only [hprime hp] using hψ p.toPNat' (by rwa [PNat.Prime, hprime hp]) a)
    fun n ↦ ψ n.toPNat' a).2 fun p hp n hn hpn ↦ by
      have h : p.toPNat' * (n / p).toPNat' = n.toPNat' := PNat.eq (by
        have hn := TruncationSet.mem_top.1 hn
        simp [hp.pos, hn, Nat.div_pos (Nat.le_of_dvd hn hpn) hp.pos, Nat.mul_div_cancel' hpn])
      rw [← h, map_mul, RingHom.mul_def, RingHom.comp_apply, sub_self]
      exact Submodule.zero_mem _
  refine ⟨mk' y, fun n ↦ ?_⟩
  have hn := hy n (TruncationSet.mem_top.2 n.pos)
  rw [PNat.coe_toPNat'] at hn
  rw [ghostComponent_apply, ← hn]
  exact ghostPolynomial_congr fun d hd ↦
    coeff_mk'_of_mem _ (TruncationSet.mem_top.2 (Nat.pos_of_dvd_of_pos hd n.pos))

/-- A natural number that is invertible in `R` is invertible in `W_S(R)`. -/
theorem isUnit_natCast {S : TruncationSet} {n : ℕ} (hn : IsUnit (n : R)) :
    IsUnit (n : BigWittVector S R) := by
  rcases eq_or_ne n 0 with rfl | hn₀
  · have : Subsingleton R := isUnit_zero_iff.1 (by simpa using hn) |> subsingleton_of_zero_eq_one
    exact isUnit_of_subsingleton _
  -- Over `ℤ[1/n]` the constant sequence `1/n` is a sequence of ghost components by Dwork's
  -- criterion, and the big Witt vector it comes from is the inverse of `n`.
  let A := Localization.Away (n : ℤ)
  have hA : IsUnit (n : A) := isUnit_natCast_localizationAway_self n
  have hn₀' : (n : ℤ) ≠ 0 := by exact_mod_cast hn₀
  have : IsDomain A :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hn₀')
  have : CharZero A := charZero_localizationAway hn₀' A
  obtain ⟨x, hx⟩ := exists_ghostComponent_eq (1 : ℕ+ →* (A →+* A)) (fun p hp a ↦ by
    rw [← neg_sub, neg_mem_iff, Ideal.mem_span_singleton]
    exact natCast_dvd_pow_sub_self_of_isLocalization_int (.powers (n : ℤ)) hp a) (hA.unit⁻¹ : Aˣ)
  have h1 : (n : BigWittVector ⊤ A) * x = 1 := eq_of_ghostComponent_eq fun k ↦ by
    simp [hx]
  let f : A →+* R := IsLocalization.Away.lift (n : ℤ) (g := Int.castRingHom R) (by simpa using hn)
  have h2 := (isUnit_iff_exists_inv.2 ⟨x, h1⟩).map ((restrict (le_top : S ≤ ⊤)).comp (map f))
  simpa using h2

/-- A natural number is invertible in `W_S(R)`, for a nonempty truncation set `S`, exactly when it
is invertible in `R`. -/
theorem isUnit_natCast_iff {S : TruncationSet} (h1 : 1 ∈ S) {n : ℕ} :
    IsUnit (n : BigWittVector S R) ↔ IsUnit (n : R) :=
  ⟨fun h ↦ by simpa using h.map ((Pi.evalRingHom _ ⟨1, h1⟩).comp (ghostMap (S := S) (R := R))),
    isUnit_natCast⟩

end TauCeti.BigWittVector
