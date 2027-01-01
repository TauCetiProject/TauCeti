/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.LinearAlgebra.Quotient.Basic

public import Mathlib.RingTheory.Etale.Kaehler
public import TauCeti.RingTheory.Connection.BaseChange.Basic
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RingTheory.Derivation.Basic
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Horizontal sections of a localized connection

Let `n ≠ 0` be zero in `A`, for instance a prime characteristic. Then `d (s ^ n) = 0` for every
`s : A`, and horizontal sections of a connection commute with localization: a section over a
localization `B` of `A` at `S` is horizontal if and only if it is `m / s ^ n` for a horizontal
section `m` over `A` and some `s ∈ S`. This is the compatibility used to reduce Cartier descent to
a Zariski-local statement.

When the derivation kills the denominators, every horizontal section of the localized
connection has a horizontal numerator. If the localized horizontal sections span and the
module is finite, one denominator carries the entire module into the span of its horizontal
sections.

## Main results

* `TauCeti.ModuleConnection.baseChange_apply_eq_zero_iff_of_isLocalization`: the statement for
  derivations `d : A → Ω` and `d' : B → Ω'` with `B ⊗[A] Ω ≃ Ω'`.
* `TauCeti.ModuleConnection.baseChange_kaehlerD_apply_eq_zero_iff_of_isLocalization`: the statement
  for the universal derivations.
* `TauCeti.ModuleConnection.exists_horizontal_numerator_of_baseChange_apply_eq_zero`: a
  horizontal section has a horizontal numerator when the derivation kills the denominators.
* `TauCeti.ModuleConnection.exists_smul_mem_span_of_baseChange_span_eq_top`: horizontal spanning
  after localization at such denominators yields one denominator for the whole finite module.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, Theorem 5.1.
  <https://www.numdam.org/item/PMIHES_1970__39__175_0/>
-/

public section

open TensorProduct

namespace TauCeti.ModuleConnection

private theorem exists_horizontal_numerator_of_dvd
    {R A T B Ω Ω' M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    [CommSemiring T] [CommSemiring B] [Algebra T B] [Algebra A B]
    [AddCommMonoid Ω] [Module A Ω] [Module R Ω]
    [AddCommMonoid Ω'] [Module B Ω'] [Module T Ω']
    [AddCommMonoid M] [Module A M] {d : Derivation R A Ω} (c : ModuleConnection d M)
    (d' : Derivation T B Ω') (φ : B ⊗[A] Ω ≃ₗ[B] Ω')
    (hφ : ∀ a, φ.toLinearMap ((1 : B) ⊗ₜ[A] d a) = d' (algebraMap A B a))
    (U : Submonoid A) [IsLocalization U B] (g : A →* A)
    (hg : ∀ s ∈ U, s ∣ g s) (hU : ∀ s ∈ U, d (g s) = 0)
    {x : B ⊗[A] M} (hx : c.baseChange d' φ.toLinearMap hφ x = 0) :
    ∃ m, c m = 0 ∧ ∃ s ∈ U, g s • x = (1 : B) ⊗ₜ[A] m := by
  obtain ⟨⟨m, s, hs⟩, h⟩ := IsLocalizedModule.surj U (TensorProduct.mk A B M 1) x
  simp only [Submonoid.mk_smul, TensorProduct.mk_apply] at h
  obtain ⟨a, ha⟩ := hg s hs
  have hm : g s • x = (1 : B) ⊗ₜ[A] (a • m) := by
    rw [ha, mul_comm, mul_smul, h, ← tmul_smul]
  have hconn : c.baseChange d' φ.toLinearMap hφ (g s • x) = 0 := by
    rw [← algebraMap_smul B (g s) x, leibniz, ← hφ, hU s hs, tmul_zero, map_zero,
      tmul_zero, add_zero, hx, smul_zero]
  rw [hm, baseChange_tmul, d'.map_one_eq_zero, tmul_zero, add_zero] at hconn
  have h0 : (1 : B) ⊗ₜ[A] c (a • m) = 0 := by
    simpa using (φ.lTensor (B ⊗[A] M)).map_eq_zero_iff.mp hconn
  obtain ⟨⟨t, ht⟩, hz⟩ :=
    (IsLocalizedModule.eq_zero_iff U (TensorProduct.mk A B (M ⊗[A] Ω) 1)).mp h0
  rw [Submonoid.mk_smul] at hz
  refine ⟨g t • a • m, ?_, t * s, U.mul_mem ht hs, ?_⟩
  · obtain ⟨b, hb⟩ := hg t ht
    rw [leibniz, hU t ht, tmul_zero, add_zero, hb, mul_comm, mul_smul, hz, smul_zero]
  · rw [map_mul, mul_smul, hm, ← tmul_smul]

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
  have hs (s : A) (y : B ⊗[A] M) : c.baseChange d' φ.toLinearMap hφ (s ^ n • y) =
      algebraMap A B (s ^ n) • c.baseChange d' φ.toLinearMap hφ y := by
    rw [← algebraMap_smul B (s ^ n) y, leibniz, ← hφ, d.map_pow_eq_zero_of_natCast_eq_zero hnA,
      tmul_zero, map_zero, tmul_zero, add_zero]
  constructor
  · exact c.exists_horizontal_numerator_of_dvd d' φ hφ S (powMonoidHom n)
      (fun s _ ↦ ⟨s ^ (n - 1), by
        rw [powMonoidHom_apply, mul_comm, pow_sub_one_mul hn]⟩)
      (fun s _ ↦ d.map_pow_eq_zero_of_natCast_eq_zero hnA s)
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

/-- If the derivations are compatible through the differential isomorphism `φ` and
the original derivation kills the denominators in `U`, each horizontal vector in the
localized connection has a horizontal numerator. -/
theorem exists_horizontal_numerator_of_baseChange_apply_eq_zero
    {R A T B Ω Ω' M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    [CommSemiring T] [CommSemiring B] [Algebra T B] [Algebra A B]
    [AddCommMonoid Ω] [Module A Ω] [Module R Ω]
    [AddCommMonoid Ω'] [Module B Ω'] [Module T Ω']
    [AddCommMonoid M] [Module A M] {d : Derivation R A Ω} (c : ModuleConnection d M)
    (d' : Derivation T B Ω') (φ : B ⊗[A] Ω ≃ₗ[B] Ω')
    (hφ : ∀ a, φ.toLinearMap ((1 : B) ⊗ₜ[A] d a) = d' (algebraMap A B a))
    (U : Submonoid A) [IsLocalization U B] (hU : ∀ u ∈ U, d u = 0)
    {x : B ⊗[A] M} (hx : c.baseChange d' φ.toLinearMap hφ x = 0) :
    ∃ (m : M), c m = 0 ∧ ∃ s ∈ U, s • x = (1 : B) ⊗ₜ[A] m := by
  exact c.exists_horizontal_numerator_of_dvd d' φ hφ U (MonoidHom.id A)
    (fun s _ ↦ dvd_rfl) hU hx

/-- Suppose the derivations are compatible through the differential isomorphism `φ`,
the original derivation kills the denominators in `U`, and the horizontal sections span
after localization. Then one denominator carries the entire finite module into the span
of its horizontal sections. -/
theorem exists_smul_mem_span_of_baseChange_span_eq_top
    {R A T B Ω Ω' M : Type*} [CommSemiring R] [CommRing A] [Algebra R A]
    [CommSemiring T] [CommRing B] [Algebra T B] [Algebra A B]
    [AddCommMonoid Ω] [Module A Ω] [Module R Ω]
    [AddCommMonoid Ω'] [Module B Ω'] [Module T Ω']
    [AddCommGroup M] [Module A M] [Module.Finite A M]
    {d : Derivation R A Ω} (c : ModuleConnection d M)
    (d' : Derivation T B Ω') (φ : B ⊗[A] Ω ≃ₗ[B] Ω')
    (hφ : ∀ a, φ.toLinearMap ((1 : B) ⊗ₜ[A] d a) = d' (algebraMap A B a))
    (U : Submonoid A) [IsLocalization U B] (hU : ∀ u ∈ U, d u = 0)
    (h : Submodule.span B {x : B ⊗[A] M | c.baseChange d' φ.toLinearMap hφ x = 0} = ⊤) :
    ∃ u : U, ∀ m : M, (u : A) • m ∈ Submodule.span A {m : M | c m = 0} := by
  let P := Submodule.span A {m : M | c m = 0}
  have hP : P.baseChange B = ⊤ := by
    apply top_le_iff.mp
    rw [← h]
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨m, hm, s, hs, he⟩ :=
      c.exists_horizontal_numerator_of_baseChange_apply_eq_zero d' φ hφ U hU hx
    have hm' : (1 : B) ⊗ₜ[A] m ∈ P.baseChange B :=
      Submodule.tmul_mem_baseChange_of_mem 1 (Submodule.subset_span hm)
    have hmul : algebraMap A B s • x ∈ P.baseChange B := by
      rw [algebraMap_smul B s x, he]
      exact hm'
    exact (Submodule.smul_mem_iff_of_isUnit (P.baseChange B)
      (IsLocalization.map_units B (⟨s, hs⟩ : U))).mp hmul
  let f := TensorProduct.mk A B (M ⧸ P) 1
  have : Subsingleton (B ⊗[A] (M ⧸ P)) :=
    (P.baseChange_eq_top_iff_subsingleton (A := B)).mp hP
  have heq : f ∘ₗ P.mkQ = f ∘ₗ 0 := LinearMap.ext fun _ ↦ Subsingleton.elim _ _
  obtain ⟨u, hu⟩ := Module.Finite.exists_smul_of_comp_eq_of_isLocalizedModule U
    (TensorProduct.mk A B (M ⧸ P) 1) P.mkQ 0 (by simpa only [f] using heq)
  refine ⟨u, fun m ↦ ?_⟩
  have hz : P.mkQ ((u : A) • m) = 0 := by
    simpa [Submonoid.smul_def, map_smul] using LinearMap.congr_fun hu m
  simpa only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, P] using hz

end TauCeti.ModuleConnection
