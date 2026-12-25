/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Extension.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Etale.Field
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.RingTheory.Ideal.Quotient.Frobenius
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient
import TauCeti.RingTheory.Perfect.Basic

/-!
# Unique lifting for formally étale algebras

Combines `Algebra.FormallySmooth.liftOfSurjective` and `Algebra.FormallyUnramified.ext'` into a
single unique-lifting statement for formally étale algebras along surjective algebra homomorphisms
with nilpotent kernel, together with specializations to separable field extensions over a
localization and to squared-kernel thickenings `R ⧸ (ker θ)² →ₐ[A] B` (`AlgHom.kerSquareLift`).

A perfect algebra `A` over a perfect ring of characteristic `p` is formally étale. If `J` is a
square-zero ideal of `B`, the Frobenius of `B` kills `J`, so ring maps from perfect rings lift
uniquely along `B → B ⧸ J` (`Ideal.bijective_mk_comp_ringHom`). In particular maps from a perfect
algebra over a finite field lift uniquely along surjections with nilpotent kernel.

## Main results

* `Algebra.FormallyEtale.existsUnique_lift_of_surjective`: every `A`-algebra map from a formally
  étale `A`-algebra `K` lifts uniquely along any surjective `A`-algebra map `π : B →ₐ[A] C` with
  nilpotent kernel.
* `Algebra.FormallyEtale.existsUnique_lift_of_isSeparable`: specialization to a separable field
  extension `K / F` over a localization `F` of `A` (such as `ℤ_p → ℚ_p → ℚ_p^alg`).
* `Algebra.FormallyEtale.of_perfectRing`: a perfect algebra over a perfect ring of characteristic
  `p` is formally étale.
* `Algebra.FormallyEtale.existsUnique_lift_of_perfectRing`: unique lifting for maps from a perfect
  algebra over the finite residue field of a local ring `O`, stated for `O`-algebra maps.
* `AlgHom.existsUnique_lift_kerSquareLift`: unique lifting along `θ.kerSquareLift` for any
  surjective `θ : R →ₐ[A] B`.
-/

public section

namespace Algebra.FormallyEtale

/-- Every `A`-algebra homomorphism from a formally étale `A`-algebra `K` lifts uniquely along any
surjective `A`-algebra homomorphism `π : B →ₐ[A] C` with nilpotent kernel. -/
theorem existsUnique_lift_of_surjective
    {A K B C : Type*} [CommRing A] [CommRing K] [Algebra A K] [Algebra.FormallyEtale A K]
    [CommRing B] [Algebra A B] [CommRing C] [Algebra A C]
    (π : B →ₐ[A] C) (hπ : Function.Surjective π)
    (hI : IsNilpotent (RingHom.ker (π : B →+* C))) (s : K →ₐ[A] C) :
    ∃! ρ : K →ₐ[A] B, π.comp ρ = s := by
  let ρ := Algebra.FormallySmooth.liftOfSurjective s π hπ hI
  have hρ : π.comp ρ = s :=
    AlgHom.ext (Algebra.FormallySmooth.liftOfSurjective_apply s π hπ hI)
  refine ⟨ρ, hρ, fun ρ' hρ' ↦
    Algebra.FormallyUnramified.ext' (π : B →+* C) hI ρ' ρ fun z ↦
      (AlgHom.congr_fun hρ' z).trans (AlgHom.congr_fun hρ z).symm⟩

/-- Specialization of `existsUnique_lift_of_surjective` to a separable field extension `K / F`
where `F` is a localization of `A` (for example `ℤ_p → ℚ_p → ℚ_p^alg`). -/
theorem existsUnique_lift_of_isSeparable
    {A F K B C : Type*} [CommRing A] [Field F] [Field K]
    [Algebra A F] [Algebra A K] [Algebra F K] [IsScalarTower A F K]
    {S : Submonoid A} [IsLocalization S F] [Algebra.IsSeparable F K]
    [CommRing B] [Algebra A B] [CommRing C] [Algebra A C]
    (π : B →ₐ[A] C) (hπ : Function.Surjective π)
    (hI : IsNilpotent (RingHom.ker (π : B →+* C))) (s : K →ₐ[A] C) :
    ∃! ρ : K →ₐ[A] B, π.comp ρ = s := by
  have : Algebra.FormallyEtale A F := .of_isLocalization S
  have : Algebra.FormallyEtale F K := .of_isSeparable F K
  have : Algebra.FormallyEtale A K := .comp A F K
  exact existsUnique_lift_of_surjective π hπ hI s

/-- **Perfect algebras are formally étale.** An algebra over a perfect ring of characteristic `p` on
which the `p`-th power map is bijective is formally étale. -/
theorem of_perfectRing (R A : Type*) (p : ℕ) [hp : Fact p.Prime] [CommRing R] [CharP R p]
    [PerfectRing R p] [CommRing A] [Algebra R A] [PerfectRing A p] :
    Algebra.FormallyEtale R A := by
  refine iff_comp_bijective.2 fun B _ _ J hJ ↦ ?_
  cases subsingleton_or_nontrivial B with
  | inl _ =>
    have : Subsingleton (B ⧸ J) := Ideal.Quotient.mk_surjective.subsingleton
    exact ⟨fun _ _ _ ↦ AlgHom.ext fun _ ↦ Subsingleton.elim _ _,
      fun _ ↦ ⟨default, AlgHom.ext fun _ ↦ Subsingleton.elim _ _⟩⟩
  | inr _ =>
    have : CharP B p := TauCeti.charP_of_ringHom_of_prime (algebraMap R B) p
    have hp0 : (p : B) = 0 := CharP.cast_eq_zero B p
    -- The Frobenius of `B` kills `J`, so ring maps from perfect rings lift uniquely along
    -- `B → B ⧸ J`.
    have hker (x : B) (hx : x ∈ J) : x ^ p = 0 := by
      have h : x ^ 2 ∈ J ^ 2 := Ideal.pow_mem_pow hx 2
      rw [hJ, Ideal.mem_bot] at h
      exact pow_eq_zero_of_le hp.out.two_le h
    have : Nontrivial (B ⧸ J) := Ideal.Quotient.nontrivial_iff.2 <| by
      rintro rfl
      simp [Ideal.top_pow] at hJ
    have hA (ψ : A →ₐ[R] B ⧸ J) : CharP A p :=
      have : Nontrivial A := (ψ : A →+* B ⧸ J).domain_nontrivial
      TauCeti.charP_of_ringHom_of_prime (algebraMap R A) p
    refine ⟨fun f g hfg ↦ ?_, fun ψ ↦ ?_⟩
    · have := hA ((Ideal.Quotient.mkₐ R J).comp f)
      exact AlgHom.toRingHom_injective <| (Ideal.bijective_mk_comp_ringHom hp0 hker).1 <|
        RingHom.ext fun a ↦ by simpa using DFunLike.congr_fun hfg a
    · have := hA ψ
      obtain ⟨g, hg⟩ := (Ideal.bijective_mk_comp_ringHom hp0 hker).2 (ψ : A →+* B ⧸ J)
      -- The lift is `R`-linear, since `R` is perfect too.
      have hR : g.comp (algebraMap R A) = algebraMap R B :=
        (Ideal.bijective_mk_comp_ringHom hp0 hker).1 <| RingHom.ext fun r ↦ by
          simpa using DFunLike.congr_fun hg (algebraMap R A r)
      exact ⟨{ g with commutes' := DFunLike.congr_fun hR },
        AlgHom.ext fun a ↦ by simpa using DFunLike.congr_fun hg a⟩

open IsLocalRing TauCeti in
/-- **Lifting maps out of a perfect algebra.** Let `O` be a local ring with finite residue field
with `q` elements, and let `A` and `B` be `O`-algebras in which the maximal ideal of `O` vanishes,
such that `a ↦ a ^ q` is bijective on `A`. Every `O`-algebra map from `A` lifts uniquely along a
surjective `O`-algebra map `B → C` with nilpotent kernel. -/
theorem existsUnique_lift_of_perfectRing {O A B C : Type*} [CommRing O] [IsLocalRing O]
    [Finite (ResidueField O)] [CommRing A] [Algebra O A] [CommRing B] [Algebra O B] [CommRing C]
    [Algebra O C] [PerfectRing A (Nat.card (ResidueField O))]
    (hA : maximalIdeal O ≤ RingHom.ker (algebraMap O A))
    (hB : maximalIdeal O ≤ RingHom.ker (algebraMap O B)) (π : B →ₐ[O] C)
    (hπ : Function.Surjective π) (hI : IsNilpotent (RingHom.ker (π : B →+* C))) (s : A →ₐ[O] C) :
    ∃! φ : A →ₐ[O] B, π.comp φ = s := by
  have hC : maximalIdeal O ≤ RingHom.ker (algebraMap O C) := fun x hx ↦ by
    rw [RingHom.mem_ker, ← π.commutes, RingHom.mem_ker.1 (hB hx), map_zero]
  -- The three algebras are algebras over the residue field, and `O`-algebra maps between them are
  -- maps over the residue field.
  let := (residueFieldLift (algebraMap O A) hA).toAlgebra
  let := (residueFieldLift (algebraMap O B) hB).toAlgebra
  let := (residueFieldLift (algebraMap O C) hC).toAlgebra
  have : IsScalarTower O (ResidueField O) A := .of_algebraMap_eq fun x ↦
    (residueFieldLift_residue (algebraMap O A) hA x).symm
  have : IsScalarTower O (ResidueField O) B := .of_algebraMap_eq fun x ↦
    (residueFieldLift_residue (algebraMap O B) hB x).symm
  have : IsScalarTower O (ResidueField O) C := .of_algebraMap_eq fun x ↦
    (residueFieldLift_residue (algebraMap O C) hC x).symm
  have hO : Function.Surjective (algebraMap O (ResidueField O)) := residue_surjective
  let := Fintype.ofFinite (ResidueField O)
  obtain ⟨p, hchar, f, hp, hq⟩ := FiniteField.card' (ResidueField O)
  have : Fact p.Prime := ⟨hp⟩
  have : PerfectRing A p := .of_dvd (n := Nat.card (ResidueField O)) <| by
    rw [Nat.card_eq_fintype_card, hq]
    exact dvd_pow_self p f.ne_zero
  have := of_perfectRing (ResidueField O) A p
  obtain ⟨φ, hφ, huniq⟩ := existsUnique_lift_of_surjective (π.extendScalarsOfSurjective hO) hπ hI
    (s.extendScalarsOfSurjective hO)
  -- Extending and restricting scalars does not change the underlying functions, so the values below
  -- agree by definition.
  exact ⟨φ.restrictScalars O, AlgHom.ext fun a ↦ DFunLike.congr_fun hφ a, fun ψ hψ ↦
    AlgHom.ext fun a ↦ DFunLike.congr_fun (huniq (ψ.extendScalarsOfSurjective hO)
      (AlgHom.ext fun b ↦ DFunLike.congr_fun hψ b)) a⟩

end Algebra.FormallyEtale

namespace AlgHom

/-- Every `A`-algebra map from a formally étale `A`-algebra `K` into `B` lifts uniquely along
`θ.kerSquareLift : R ⧸ (ker θ)² →ₐ[A] B` for any surjective `θ : R →ₐ[A] B`. -/
theorem existsUnique_lift_kerSquareLift
    {A R B K : Type*} [CommRing A] [CommRing R] [CommRing B] [CommRing K]
    [Algebra A R] [Algebra A B] [Algebra A K] [Algebra.FormallyEtale A K]
    (θ : R →ₐ[A] B) (hθ : Function.Surjective θ) (s : K →ₐ[A] B) :
    ∃! ρ : K →ₐ[A] R ⧸ RingHom.ker (θ : R →+* B) ^ 2, θ.kerSquareLift.comp ρ = s :=
  Algebra.FormallyEtale.existsUnique_lift_of_surjective θ.kerSquareLift
    (fun b ↦ let ⟨r, hr⟩ := hθ b; ⟨Ideal.Quotient.mk _ r, (θ.kerSquareLift_mk r).trans hr⟩)
    ⟨2, by rw [← AlgHom.toRingHom_eq_coe, θ.ker_kerSquareLift, Ideal.cotangentIdeal_square,
      Ideal.zero_eq_bot]⟩ s

end AlgHom
