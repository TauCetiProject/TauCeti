/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.Etale
public import TauCeti.RingTheory.Ideal.Maps
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Ideal.Quotient.PowTransition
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

A formally étale map `L → L'` that induces an isomorphism `L ⧸ I ≃ L' ⧸ I'` induces isomorphisms
modulo all powers of `I` and `I'`, since the inverse lifts along the reductions
`L ⧸ I ^ n → L ⧸ I`.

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
* `TauCeti.Algebra.FormallyEtale.quotientMap_pow_bijective`: a formally étale map which is bijective
  modulo `I` and `I'` is bijective modulo `I ^ n` and `I' ^ n`.
* `AlgHom.existsUnique_lift_kerSquareLift`: unique lifting along `θ.kerSquareLift` for any
  surjective `θ : R →ₐ[A] B`.
* `AlgHom.formallyEtale_iff_existsUnique_lift_quotient`: a homomorphism of `R`-algebras is formally
  étale if and only if it has unique infinitesimal lifts, tested on homomorphisms of `R`-algebras.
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

/-- **Infinitesimal invariance of formally étale maps.** Let `L → L'` be formally étale and carry
the ideal `I` into `I'`. If the map `L ⧸ I → L' ⧸ I'` is an isomorphism, then so is
`L ⧸ I ^ n → L' ⧸ I' ^ n` for every `n`. No finiteness is required. The induced map of adic
completions is then an isomorphism by `AdicCompletion.mapₐ_bijective`. -/
theorem TauCeti.Algebra.FormallyEtale.quotientMap_pow_bijective {L L' : Type*} [CommRing L]
    [CommRing L'] [Algebra L L'] [Algebra.FormallyEtale L L'] {I : Ideal L} {I' : Ideal L'}
    (hI : I ≤ I'.comap (algebraMap L L'))
    (h : Function.Bijective (Ideal.quotientMap I' (algebraMap L L') hI)) (n : ℕ) :
    Function.Bijective (Ideal.quotientMap (I' ^ n) (algebraMap L L')
      (Ideal.pow_le_comap_pow_of_le_comap (algebraMap L L') hI n)) := by
  obtain rfl | hn := eq_or_ne n 0
  · have h₁ : Subsingleton (L ⧸ I ^ 0) := Ideal.Quotient.subsingleton_iff.2 (by simp)
    have h₂ : Subsingleton (L' ⧸ I' ^ 0) := Ideal.Quotient.subsingleton_iff.2 (by simp)
    exact ⟨Function.injective_of_subsingleton _, Function.surjective_to_subsingleton _⟩
  -- The reductions `p` and `q` have nilpotent kernels.
  let p : L ⧸ I ^ n →ₐ[L] L ⧸ I := Ideal.Quotient.factorₐ L (Ideal.pow_le_self hn)
  let q : L' ⧸ I' ^ n →ₐ[L] L' ⧸ I' := Ideal.Quotient.factorₐ L (Ideal.pow_le_self hn)
  have hp : RingHom.ker (p : L ⧸ I ^ n →+* L ⧸ I) ^ n = ⊥ := by
    rw [Ideal.Quotient.coe_factorₐ, Ideal.Quotient.factor_ker, ← Ideal.map_pow,
      Ideal.map_quotient_self]
  have hq : RingHom.ker (q : L' ⧸ I' ^ n →+* L' ⧸ I') ^ n = ⊥ := by
    rw [Ideal.Quotient.coe_factorₐ, Ideal.Quotient.factor_ker, ← Ideal.map_pow,
      Ideal.map_quotient_self]
  let e : (L ⧸ I) ≃ₐ[L] L' ⧸ I' := .ofBijective (Ideal.quotientMapₐ I' (Algebra.ofId L L') hI) h
  let φ := Ideal.quotientMapₐ (I' ^ n) (Algebra.ofId L L')
    (Ideal.pow_le_comap_pow_of_le_comap _ hI n)
  -- The inverse `g` lifts the reduction `L' → L' ⧸ I' ≃ L ⧸ I` to `L ⧸ I ^ n`.
  obtain ⟨g, hg, -⟩ := Algebra.FormallyEtale.existsUnique_lift_of_surjective p
    (Ideal.Quotient.factor_surjective (Ideal.pow_le_self hn)) ⟨n, hp⟩
    ((e.symm : (L' ⧸ I') →ₐ[L] L ⧸ I).comp (Ideal.Quotient.mkₐ L I'))
  have hφg : φ.comp g = Ideal.Quotient.mkₐ L (I' ^ n) := by
    refine Algebra.FormallyUnramified.lift_unique' q ⟨n, hq⟩ _ _ ?_
    have hφ : q.comp φ = (e : (L ⧸ I) →ₐ[L] L' ⧸ I').comp p :=
      Ideal.Quotient.algHom_ext _ (Subsingleton.elim _ _)
    refine AlgHom.ext fun y ↦ (DFunLike.congr_fun hφ (g y)).trans ?_
    simpa [q] using congrArg e (DFunLike.congr_fun hg y)
  have hker : ∀ x ∈ I' ^ n, g x = 0 := by
    have hle₁ : I' ≤ (RingHom.ker (p : L ⧸ I ^ n →+* L ⧸ I)).comap (g : L' →+* L ⧸ I ^ n) :=
      fun x hx ↦ congr($hg x).trans <| by
        rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2 hx,
          map_zero]
    intro x hx
    have := Ideal.map_mem_pow_of_le_comap _ hle₁ hx
    rwa [hp] at this
  have hgφ : (Ideal.Quotient.liftₐ (I' ^ n) g hker).comp φ = .id L _ :=
    Ideal.Quotient.algHom_ext _ (Subsingleton.elim _ _)
  refine ⟨Function.LeftInverse.injective (g := Ideal.Quotient.liftₐ (I' ^ n) g hker)
    fun x ↦ congr($hgφ x), fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨g x, congr($hφg x)⟩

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

/-- A homomorphism `μ : S → T` of `R`-algebras is formally étale if and only if it has unique
infinitesimal lifts, tested on homomorphisms of `R`-algebras: for every `R`-algebra `C` with a
square-zero ideal `I`, every `g : S → C` and every `f₀ : T → C ⧸ I` that agrees with `g` on `S`
modulo `I`, there is a unique `f : T → C` that restricts to `g` and reduces to `f₀`.

The test algebras `C` range over any one universe `max v w t` above those of `S` and `T`. -/
theorem formallyEtale_iff_existsUnique_lift_quotient.{t, u₀, v, w} {R : Type u₀}
    {S : Type v} {T : Type w} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    (μ : S →ₐ[R] T) :
    μ.toRingHom.FormallyEtale ↔
      ∀ (C : Type (max v w t)) [CommRing C] [Algebra R C] (I : Ideal C), I ^ 2 = ⊥ →
        ∀ (g : S →ₐ[R] C) (f₀ : T →ₐ[R] C ⧸ I), f₀.comp μ = (Ideal.Quotient.mkₐ R I).comp g →
          ∃! f : T →ₐ[R] C, f.comp μ = g ∧ (Ideal.Quotient.mkₐ R I).comp f = f₀ := by
  algebraize [μ.toRingHom]
  have : IsScalarTower R S T := .of_algebraMap_eq' μ.comp_algebraMap.symm
  -- `μ` is the structure map of the `S`-algebra `T`, by the definition of that algebra.
  refine RingHom.formallyEtale_algebraMap.trans ⟨fun _ C _ _ I hI g f₀ h ↦ ?_, fun H ↦ ?_⟩
  · -- Make `C` an `S`-algebra through `g`, and lift as `S`-algebras.
    algebraize [g.toRingHom]
    have : IsScalarTower R S C := .of_algebraMap_eq' g.comp_algebraMap.symm
    obtain ⟨f, hf, huniq⟩ := (Algebra.FormallyEtale.comp_bijective S T I hI).existsUnique
      { toRingHom := f₀.toRingHom, commutes' := AlgHom.congr_fun h }
    refine ⟨f.restrictScalars R, ⟨AlgHom.ext f.commutes, ?_⟩, fun k hk ↦ ?_⟩
    · ext x
      simpa using AlgHom.congr_fun hf x
    · have := huniq { toRingHom := k.toRingHom, commutes' := AlgHom.congr_fun hk.1 }
        (by ext x; simpa using AlgHom.congr_fun hk.2 x)
      ext x
      simpa using AlgHom.congr_fun this x
  · -- Mathlib's criterion for `ULift T` over `S` tests on algebras in the universe of `C`.
    let e : ULift.{t} T ≃ₐ[S] T := ULift.algEquiv
    suffices Algebra.FormallyEtale S (ULift.{t} T) from .of_equiv e
    refine Algebra.FormallyEtale.iff_comp_bijective.mpr fun C _ _ I hI ↦
      Function.bijective_iff_existsUnique _ |>.mpr fun f₀ ↦ ?_
    -- Make the `S`-algebra `C` an `R`-algebra through `S`.
    let _ : Algebra R C := Algebra.compHom C (algebraMap R S)
    have : IsScalarTower R S C := .of_algebraMap_eq fun _ ↦ rfl
    obtain ⟨f, ⟨hfg, hf⟩, huniq⟩ := H C I hI (IsScalarTower.toAlgHom R S C)
      ((f₀.comp e.symm.toAlgHom).restrictScalars R)
      (AlgHom.ext (f₀.comp e.symm.toAlgHom).commutes)
    let f' : T →ₐ[S] C := { toRingHom := f.toRingHom, commutes' := AlgHom.congr_fun hfg }
    refine ⟨f'.comp e.toAlgHom, ?_, fun k hk ↦ ?_⟩
    · ext x
      simpa [f'] using AlgHom.congr_fun hf (e x)
    · have := huniq ((k.comp e.symm.toAlgHom).restrictScalars R)
        ⟨AlgHom.ext (k.comp e.symm.toAlgHom).commutes, by
          ext x; simpa using AlgHom.congr_fun hk (e.symm x)⟩
      ext x
      simpa [f'] using AlgHom.congr_fun this (e x)

end AlgHom

namespace AlgHom

variable {R S A B C : Type*} [CommRing R] [CommRing S] [CommRing A]
  [CommRing B] [CommRing C] [Algebra R S] [Algebra R A] [Algebra R B] [Algebra R C]

/-- A formally étale map uniquely lifts an algebra map through a nilpotent surjection
when a lift of the source map has been fixed. -/
theorem existsUnique_lift_of_surjective_of_formallyEtale
    (μ : S →ₐ[R] A) (hμ : μ.toRingHom.FormallyEtale)
    (π : B →ₐ[R] C) (hπ : Function.Surjective π)
    (hn : IsNilpotent (RingHom.ker π.toRingHom))
    (g : S →ₐ[R] B) (f : A →ₐ[R] C) (h : f.comp μ = π.comp g) :
    ∃! k : A →ₐ[R] B, π.comp k = f ∧ k.comp μ = g := by
  let : Algebra S A := μ.toRingHom.toAlgebra
  let : Algebra S B := g.toRingHom.toAlgebra
  let : Algebra S C := (π.comp g).toRingHom.toAlgebra
  let : Algebra.FormallyEtale S A := hμ
  let πS : B →ₐ[S] C := { toRingHom := π.toRingHom, commutes' := fun _ ↦ rfl }
  let fS : A →ₐ[S] C :=
    { toRingHom := f.toRingHom, commutes' := fun s ↦ AlgHom.congr_fun h s }
  obtain ⟨kS, hkS, huniq⟩ :=
    Algebra.FormallyEtale.existsUnique_lift_of_surjective πS hπ hn fS
  let k : A →ₐ[R] B :=
    { toRingHom := kS.toRingHom
      commutes' := fun r ↦ calc
        kS (algebraMap R A r) = kS (μ (algebraMap R S r)) := by rw [μ.commutes]
        _ = g (algebraMap R S r) := kS.commutes _
        _ = algebraMap R B r := g.commutes r }
  refine ⟨k, ⟨AlgHom.ext (fun a ↦ AlgHom.congr_fun hkS a),
    AlgHom.ext (fun s ↦ kS.commutes s)⟩, ?_⟩
  intro j hj
  let jS : A →ₐ[S] B :=
    { toRingHom := j.toRingHom, commutes' := fun s ↦ AlgHom.congr_fun hj.2 s }
  have hjS : πS.comp jS = fS := AlgHom.ext (fun a ↦ AlgHom.congr_fun hj.1 a)
  exact AlgHom.ext (fun a ↦ AlgHom.congr_fun (huniq jS hjS) a)

end AlgHom
