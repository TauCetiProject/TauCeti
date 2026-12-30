/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Kaehler
public import TauCeti.RingTheory.Connection.BaseChange.Basic
import TauCeti.RingTheory.Derivation.Basic
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Horizontal sections of a localized connection

Let `n ≠ 0` be zero in `A`, for instance a prime characteristic. Then `d (s ^ n) = 0` for every
`s : A`, and horizontal sections of a connection commute with localization: a section over a
localization `B` of `A` at `S` is horizontal if and only if it is `m / s ^ n` for a horizontal
section `m` over `A` and some `s ∈ S`. This is the compatibility used to reduce Cartier descent to
a Zariski-local statement. Without the hypothesis on `n`, for instance over `ℚ`, a horizontal
section over `B` need not have a multiple by an element of `S` that comes from a horizontal section
over `A`.

## Main results

* `TauCeti.ModuleConnection.baseChange_pow_smul_of_natCast_eq_zero`: when `(n : A) = 0`, the
  pullback connection is `s ^ n`-linear for every `s : A`.
* `TauCeti.ModuleConnection.baseChange_one_tmul_eq_zero_iff_of_isLocalization`: `1 ⊗ m` is
  horizontal over a localization at `S` iff some `s ∈ S` kills `c m`.
* `TauCeti.ModuleConnection.baseChange_apply_eq_zero_iff_of_isLocalization`: the statement for
  derivations `d : A → Ω` and `d' : B → Ω'` with `B ⊗[A] Ω ≃ Ω'`.
* `TauCeti.ModuleConnection.baseChange_kaehlerD_apply_eq_zero_iff_of_isLocalization`: the statement
  for the universal derivations.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, Theorem 5.1.
  <https://www.numdam.org/item/PMIHES_1970__39__175_0/>
-/

public section

open TensorProduct

namespace TauCeti.ModuleConnection

/-- If `(n : A) = 0`, the pullback connection commutes with scalar multiplication by `s ^ n`
for every `s : A`. -/
theorem baseChange_pow_smul_of_natCast_eq_zero {R A T B Ω Ω' M : Type*} [CommSemiring R]
    [CommSemiring A] [Algebra R A] [CommSemiring T] [CommSemiring B] [Algebra T B] [Algebra A B]
    [AddCommMonoid Ω] [Module A Ω] [Module R Ω] [AddCommMonoid Ω'] [Module B Ω'] [Module T Ω']
    [AddCommMonoid M] [Module A M] {d : Derivation R A Ω} (c : ModuleConnection d M)
    (d' : Derivation T B Ω') (φ : B ⊗[A] Ω →ₗ[B] Ω')
    (hφ : ∀ a, φ ((1 : B) ⊗ₜ[A] d a) = d' (algebraMap A B a))
    {n : ℕ} (hnA : (n : A) = 0) (s : A) (y : B ⊗[A] M) :
    c.baseChange d' φ hφ (s ^ n • y) = algebraMap A B (s ^ n) • c.baseChange d' φ hφ y := by
  rw [← algebraMap_smul B (s ^ n) y, leibniz, ← hφ, d.map_pow_eq_zero_of_natCast_eq_zero hnA,
    tmul_zero, map_zero, tmul_zero, add_zero]

/-- Over a localization `B` of `A` at `S`, the section `1 ⊗ m` is horizontal for the pullback
connection if and only if some `s ∈ S` annihilates `c m`. -/
theorem baseChange_one_tmul_eq_zero_iff_of_isLocalization {R A T B Ω Ω' M : Type*} [CommSemiring R]
    [CommSemiring A] [Algebra R A] [CommSemiring T] [CommSemiring B] [Algebra T B] [Algebra A B]
    [AddCommMonoid Ω] [Module A Ω] [Module R Ω] [AddCommMonoid Ω'] [Module B Ω'] [Module T Ω']
    [AddCommMonoid M] [Module A M] {d : Derivation R A Ω} (c : ModuleConnection d M)
    (d' : Derivation T B Ω') (φ : B ⊗[A] Ω ≃ₗ[B] Ω')
    (hφ : ∀ a, φ.toLinearMap ((1 : B) ⊗ₜ[A] d a) = d' (algebraMap A B a))
    (S : Submonoid A) [IsLocalization S B] (m : M) :
    c.baseChange d' φ.toLinearMap hφ ((1 : B) ⊗ₜ[A] m) = 0 ↔ ∃ s ∈ S, s • c m = 0 := by
  rw [baseChange_tmul, d'.map_one_eq_zero, tmul_zero, add_zero]
  constructor
  · intro h
    have h0 : (1 : B) ⊗ₜ[A] c m = 0 := by
      simpa using (φ.lTensor (B ⊗[A] M)).map_eq_zero_iff.mp h
    obtain ⟨⟨s, hs⟩, hsm⟩ :=
      (IsLocalizedModule.eq_zero_iff S (TensorProduct.mk A B (M ⊗[A] Ω) 1)).mp h0
    exact ⟨s, hs, hsm⟩
  · rintro ⟨s, hs, hsm⟩
    have h0 : (1 : B) ⊗ₜ[A] c m = 0 :=
      (IsLocalizedModule.eq_zero_iff S (TensorProduct.mk A B (M ⊗[A] Ω) 1)).mpr ⟨⟨s, hs⟩, hsm⟩
    simp [h0]

/-- Let `d : A → Ω` and `d' : B → Ω'` be derivations with a compatible isomorphism
`φ : B ⊗[A] Ω ≃ₗ[B] Ω'`, where `B` is a localization of `A` at `S`. If `n ≠ 0` is zero in `A`, a
section of the pullback connection on `B ⊗[A] M` is horizontal if and only if it is `m / s ^ n` for
a horizontal section `m` over `A` and some `s ∈ S`. -/
theorem baseChange_apply_eq_zero_iff_of_isLocalization {R A T B Ω Ω' M : Type*} [CommSemiring R]
    [CommSemiring A] [Algebra R A] [CommSemiring T] [CommSemiring B] [Algebra T B] [Algebra A B]
    [AddCommMonoid Ω] [Module A Ω] [Module R Ω] [AddCommMonoid Ω'] [Module B Ω'] [Module T Ω']
    [AddCommMonoid M] [Module A M] {d : Derivation R A Ω} (c : ModuleConnection d M)
    (d' : Derivation T B Ω') (φ : B ⊗[A] Ω ≃ₗ[B] Ω')
    (hφ : ∀ a, φ.toLinearMap ((1 : B) ⊗ₜ[A] d a) = d' (algebraMap A B a))
    (S : Submonoid A) [IsLocalization S B] {n : ℕ} (hn : n ≠ 0) (hnA : (n : A) = 0)
    {x : B ⊗[A] M} : c.baseChange d' φ.toLinearMap hφ x = 0 ↔
      ∃ m, c m = 0 ∧ ∃ s ∈ S, s ^ n • x = (1 : B) ⊗ₜ[A] m := by
  have hs := baseChange_pow_smul_of_natCast_eq_zero c d' φ.toLinearMap hφ hnA
  constructor
  · intro hx
    obtain ⟨⟨m, s, hsS⟩, h⟩ := IsLocalizedModule.surj S (TensorProduct.mk A B M 1) x
    simp only [Submonoid.mk_smul, TensorProduct.mk_apply] at h
    have hm : s ^ n • x = (1 : B) ⊗ₜ[A] (s ^ (n - 1) • m) := by
      rw [← pow_sub_one_mul hn, mul_smul, tmul_smul, h]
    have h0 : (1 : B) ⊗ₜ[A] c (s ^ (n - 1) • m) = 0 := by
      have h1 := hs s x
      rw [hx, smul_zero, hm, baseChange_tmul, d'.map_one_eq_zero, tmul_zero, add_zero] at h1
      simpa using (φ.lTensor (B ⊗[A] M)).map_eq_zero_iff.mp h1
    obtain ⟨⟨t, htS⟩, ht⟩ :=
      (IsLocalizedModule.eq_zero_iff S (TensorProduct.mk A B (M ⊗[A] Ω) 1)).mp h0
    rw [Submonoid.mk_smul] at ht
    refine ⟨t ^ n • s ^ (n - 1) • m, ?_, t * s, S.mul_mem htS hsS, ?_⟩
    · rw [leibniz, d.map_pow_eq_zero_of_natCast_eq_zero hnA, tmul_zero, add_zero,
        ← pow_sub_one_mul hn, mul_smul, ht, smul_zero]
    · rw [mul_pow, mul_smul, hm, ← tmul_smul]
  · rintro ⟨m, hm, s, hsS, h⟩
    have h1 := hs s x
    rw [h, baseChange_tmul, hm, d'.map_one_eq_zero] at h1
    have hu := (IsLocalization.map_units B (⟨s, hsS⟩ : S)).pow n
    rw [← map_pow] at hu
    exact hu.smul_eq_zero.mp (by simpa using h1.symm)

open scoped KaehlerDifferential in
/-- If `n ≠ 0` is zero in `A`, a horizontal section over a localization of `A` at `S`, for the
pullback of a connection with values in `Ω[A⁄R]`, is `m / s ^ n` for a horizontal section `m` over
`A` and some `s ∈ S`, and conversely. -/
theorem baseChange_kaehlerD_apply_eq_zero_iff_of_isLocalization {R A B M : Type*} [CommRing R]
    [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [AddCommGroup M] [Module A M] (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (S : Submonoid A) [IsLocalization S B] {n : ℕ} (hn : n ≠ 0) (hnA : (n : A) = 0)
    {x : B ⊗[A] M} : c.baseChange (KaehlerDifferential.D R B)
      ((KaehlerDifferential.map R R A B).liftBaseChange B) (fun a ↦ by simp) x = 0 ↔
      ∃ m, c m = 0 ∧ ∃ s ∈ S, s ^ n • x = (1 : B) ⊗ₜ[A] m := by
  have : Algebra.FormallyEtale A B := .of_isLocalization S
  have hb : Function.Bijective ((KaehlerDifferential.map R R A B).liftBaseChange B) :=
    (KaehlerDifferential.isBaseChange_of_formallyEtale R A B).liftBaseChange_bijective
  exact baseChange_apply_eq_zero_iff_of_isLocalization c _ (.ofBijective _ hb) _ S hn hnA

end TauCeti.ModuleConnection
