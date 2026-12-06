/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.Filtration
public import TauCeti.RingTheory.Perfectoid.BDeRham.Thickening

/-!
# Formally étale sections of `θ : B_dR⁺ → R[1/p]`

For a `p`-adically complete commutative ring `R` in which `p` is not a unit, we establish the
lifting and equivariance properties of `fontaineThetaBDeRhamPlus R p : BDeRhamPlus R p →+* R[1/p]`
for formally étale and formally unramified `A`-algebras `K`:

* `TauCeti.bDeRhamPlusMap_apply_eq_of_formallyUnramified`: naturality (hence Galois equivariance)
  of lifts from formally unramified `A`-algebras along `bDeRhamPlusMap`.
* `TauCeti.bDeRhamPlusLift`, `TauCeti.fontaineThetaBDeRhamPlus_bDeRhamPlusLift`,
  `TauCeti.eq_bDeRhamPlusLift`, `TauCeti.existsUnique_lift_bDeRhamPlus`: the unique section of
  `fontaineThetaBDeRhamPlus R p` from a formally étale `A`-algebra `K` into `BDeRhamPlus R p`.
* `TauCeti.algebraMap_mem_bDeRhamFil_zero_and_notMem_one`: elements of `BDeRhamPlus R p` with
  nonzero `fontaineThetaBDeRhamPlus`-image lie in `Fil⁰ \ Fil¹` (so `bDeRhamPlusLift … s z` does
  whenever `s z ≠ 0`).

## Provenance

Adapted from `New.Period.thetaBdR_algebraMap_padicAlgCl` and
`New.Period.BdR.smul_algebraMap_padicAlgCl` in `src/Lib/PadicHodge/PeriodRings/DeRhamPeriods.lean`
of `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized to Mathlib's native `BDeRhamPlus` and `BDeRham`.
-/

public section

open Ideal WittVector

namespace TauCeti

variable {A K R : Type*} [CommRing A] [CommRing K] [Algebra A K] [CommRing R] (p : ℕ)
  [Fact p.Prime] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  [Algebra A (Localization.Away (p : WittVector p (PreTilt R p)))]
  [Algebra A (BDeRhamPlus R p)]
  [IsScalarTower A (Localization.Away (p : WittVector p (PreTilt R p))) (BDeRhamPlus R p)]

/-- Functoriality (and Galois equivariance) of lifts from a formally unramified `A`-algebra `K`
into `BDeRhamPlus`. -/
theorem bDeRhamPlusMap_apply_eq_of_formallyUnramified {S : Type*} [CommRing S]
    [Fact ¬IsUnit (p : S)] [IsAdicComplete (span {(p : S)}) S] [Algebra.FormallyUnramified A K]
    [Algebra A (Localization.Away (p : WittVector p (PreTilt S p)))] [Algebra A (BDeRhamPlus S p)]
    [IsScalarTower A (Localization.Away (p : WittVector p (PreTilt S p))) (BDeRhamPlus S p)]
    (f : R →+* S)
    (hfA : ∀ a : A, Localization.awayNatCastMap p (WittVector.map (PreTilt.map p f))
      (algebraMap A (Localization.Away (p : WittVector p (PreTilt R p))) a) =
        algebraMap A (Localization.Away (p : WittVector p (PreTilt S p))) a)
    (ρR : K →ₐ[A] BDeRhamPlus R p) (ρS : K →ₐ[A] BDeRhamPlus S p)
    (hproj : ∀ z : K, Localization.awayNatCastMap p f (fontaineThetaBDeRhamPlus R p (ρR z)) =
      fontaineThetaBDeRhamPlus S p (ρS z)) (z : K) :
    bDeRhamPlusMap p f (ρR z) = ρS z := by
  apply AdicCompletion.ext_evalₐ; intro n; rw [evalₐ_bDeRhamPlusMap]
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ n =>
    let evR : BDeRhamPlus R p →ₐ[A] fontaineThickening R p (n + 1) :=
      @AdicCompletion.evalₐOfTower _ _ A _ _ (RingHom.ker (fontaineThetaInvertP R p))
        ‹Algebra A (BDeRhamPlus R p)›
        (IsScalarTower.algebraMap_apply A
          (Localization.Away (p : WittVector p (PreTilt R p))) (BDeRhamPlus R p)) (n + 1)
    let evS : BDeRhamPlus S p →ₐ[A] fontaineThickening S p (n + 1) :=
      @AdicCompletion.evalₐOfTower _ _ A _ _ (RingHom.ker (fontaineThetaInvertP S p))
        ‹Algebra A (BDeRhamPlus S p)›
        (IsScalarTower.algebraMap_apply A
          (Localization.Away (p : WittVector p (PreTilt S p))) (BDeRhamPlus S p)) (n + 1)
    have hR (w : K) : evR (ρR w) = AdicCompletion.evalₐ _ (n + 1) (ρR w) :=
      @AdicCompletion.evalₐOfTower_apply _ _ A _ _ _ ‹Algebra A (BDeRhamPlus R p)› _ _ (ρR w)
    have hS (w : K) : evS (ρS w) = AdicCompletion.evalₐ _ (n + 1) (ρS w) :=
      @AdicCompletion.evalₐOfTower_apply _ _ A _ _ _ ‹Algebra A (BDeRhamPlus S p)› _ _ (ρS w)
    have hres := fontaineThickeningMap_apply_eq_of_formallyUnramified p (n + 1) (Nat.succ_ne_zero n)
      f (fun a ↦ by
        rw [IsScalarTower.algebraMap_apply A (Localization.Away (p : WittVector p (PreTilt R p)))
            (fontaineThickening R p (n + 1)), IsScalarTower.algebraMap_apply A
            (Localization.Away (p : WittVector p (PreTilt S p))) (fontaineThickening S p (n + 1)),
          Ideal.Quotient.algebraMap_eq, Ideal.Quotient.algebraMap_eq, fontaineThickeningMap_mk,
          hfA])
      (evR.comp ρR) (evS.comp ρS)
      (fun w ↦ by
        rw [AlgHom.comp_apply, AlgHom.comp_apply, hR w, hS w, fontaineThickeningProj_evalₐ,
          fontaineThickeningProj_evalₐ]
        exact hproj w) z
    rwa [AlgHom.comp_apply, AlgHom.comp_apply, hR z, hS z] at hres

/-- When `θ[1/p]` is surjective and compatible with `A`, every `A`-algebra map from a formally
étale `A`-algebra `K` into `R[1/p]` lifts uniquely along `fontaineThetaBDeRhamPlus R p`. -/
theorem existsUnique_lift_bDeRhamPlus [Algebra.FormallyEtale A K]
    [Algebra A (Localization.Away (p : R))]
    (hsurj : Function.Surjective (fontaineThetaInvertP R p))
    (hcomp : ∀ a : A, fontaineThetaInvertP R p (algebraMap A _ a) = algebraMap A _ a)
    (s : K →ₐ[A] Localization.Away (p : R)) :
    ∃! ρ : K →ₐ[A] BDeRhamPlus R p, ∀ z : K, fontaineThetaBDeRhamPlus R p (ρ z) = s z := by
  let huniq (n : ℕ) (hn : n ≠ 0) := existsUnique_lift_fontaineThickening p n hn hsurj (fun a ↦ by
    rw [IsScalarTower.algebraMap_apply A (Localization.Away (p : WittVector p (PreTilt R p)))
      (fontaineThickening R p n), Ideal.Quotient.algebraMap_eq, fontaineThickeningProj_mk, hcomp]) s
  let liftN : (n : ℕ) → K →ₐ[A] fontaineThickening R p n
    | 0 => (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right (Nat.zero_le 1))).comp
        (huniq 1 one_ne_zero).choose
    | n + 1 => (huniq (n + 1) (Nat.succ_ne_zero n)).choose
  have hcompat : ∀ {m n : ℕ} (hle : m ≤ n),
      (Ideal.Quotient.factorPow (RingHom.ker (fontaineThetaInvertP R p)) hle).comp
        (liftN n).toRingHom = (liftN m).toRingHom := fun {m n} hle ↦ by
    cases m with
    | zero => exact RingHom.ext fun _ ↦ Subsingleton.elim _ _
    | succ m =>
      cases n with
      | zero => omega
      | succ n =>
        exact congrArg AlgHom.toRingHom ((huniq (m + 1) (Nat.succ_ne_zero m)).choose_spec.right
          ((Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right hle)).comp (liftN (n + 1))) fun z ↦ by
            obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (liftN (n + 1) z)
            have hproj := (huniq (n + 1) (Nat.succ_ne_zero n)).choose_spec.left z
            rw [← hy, fontaineThickeningProj_mk] at hproj
            simpa only [AlgHom.comp_apply, ← hy, Ideal.Quotient.factorₐ_apply,
              Ideal.Quotient.factor_mk, fontaineThickeningProj_mk] using hproj)
  let ρHom : K →+* BDeRhamPlus R p :=
    AdicCompletion.liftRingHom _ (fun n ↦ (liftN n).toRingHom) hcompat
  have hρev (n : ℕ) (z : K) : AdicCompletion.evalₐ _ n (ρHom z) = liftN n z :=
    AdicCompletion.evalₐ_liftRingHom _ _ hcompat n z
  have hcomm : ∀ a : A, ρHom (algebraMap A K a) = algebraMap A (BDeRhamPlus R p) a := fun a ↦
    AdicCompletion.ext_evalₐ fun n ↦ by
      rw [hρev, AlgHom.commutes, IsScalarTower.algebraMap_apply A
          (Localization.Away (p : WittVector p (PreTilt R p))) (BDeRhamPlus R p),
        IsScalarTower.algebraMap_apply A
          (Localization.Away (p : WittVector p (PreTilt R p))) (fontaineThickening R p n)]
      exact ((AdicCompletion.evalₐ _ n).commutes _).symm
  let ρ : K →ₐ[A] BDeRhamPlus R p := { ρHom with commutes' := hcomm }
  have hρ : ∀ z : K, fontaineThetaBDeRhamPlus R p (ρ z) = s z := fun z ↦ by
    rw [← fontaineThickeningProj_evalₐ p 1 one_ne_zero]
    exact (congrArg _ (hρev 1 z)).trans ((huniq 1 one_ne_zero).choose_spec.left z)
  exact ⟨ρ, hρ, fun ρ' hρ' ↦ AlgHom.ext fun z ↦ by
    simpa using bDeRhamPlusMap_apply_eq_of_formallyUnramified p (RingHom.id R)
      (fun _ ↦ by simp) ρ' ρ (fun w ↦ by simp [hρ' w, hρ w]) z⟩

/-- The unique `A`-algebra lift `K →ₐ[A] BDeRhamPlus R p` of `s : K →ₐ[A] R[1/p]` along
`fontaineThetaBDeRhamPlus R p` for a formally étale `A`-algebra `K`. -/
noncomputable def bDeRhamPlusLift [Algebra.FormallyEtale A K]
    [Algebra A (Localization.Away (p : R))]
    (hsurj : Function.Surjective (fontaineThetaInvertP R p))
    (hcomp : ∀ a : A, fontaineThetaInvertP R p (algebraMap A _ a) = algebraMap A _ a)
    (s : K →ₐ[A] Localization.Away (p : R)) : K →ₐ[A] BDeRhamPlus R p :=
  (existsUnique_lift_bDeRhamPlus p hsurj hcomp s).choose

/-- `bDeRhamPlusLift` is a section of `fontaineThetaBDeRhamPlus R p` over `s`. -/
@[simp]
theorem fontaineThetaBDeRhamPlus_bDeRhamPlusLift [Algebra.FormallyEtale A K]
    [Algebra A (Localization.Away (p : R))]
    (hsurj : Function.Surjective (fontaineThetaInvertP R p))
    (hcomp : ∀ a : A, fontaineThetaInvertP R p (algebraMap A _ a) = algebraMap A _ a)
    (s : K →ₐ[A] Localization.Away (p : R)) (z : K) :
    fontaineThetaBDeRhamPlus R p (bDeRhamPlusLift p hsurj hcomp s z) = s z :=
  (existsUnique_lift_bDeRhamPlus p hsurj hcomp s).choose_spec.left z

/-- Any `A`-algebra map `K →ₐ[A] BDeRhamPlus R p` lifting `s` along `fontaineThetaBDeRhamPlus R p`
equals `bDeRhamPlusLift`. -/
theorem eq_bDeRhamPlusLift [Algebra.FormallyEtale A K] [Algebra A (Localization.Away (p : R))]
    (hsurj : Function.Surjective (fontaineThetaInvertP R p))
    (hcomp : ∀ a : A, fontaineThetaInvertP R p (algebraMap A _ a) = algebraMap A _ a)
    (s : K →ₐ[A] Localization.Away (p : R)) (ρ : K →ₐ[A] BDeRhamPlus R p)
    (hρ : ∀ z : K, fontaineThetaBDeRhamPlus R p (ρ z) = s z) :
    ρ = bDeRhamPlusLift p hsurj hcomp s :=
  (existsUnique_lift_bDeRhamPlus p hsurj hcomp s).choose_spec.right ρ hρ

/-- An element of `BDeRhamPlus R p` whose image under `fontaineThetaBDeRhamPlus R p` is nonzero
maps into `Fil⁰ \ Fil¹` in `BDeRham R p`. -/
theorem algebraMap_mem_bDeRhamFil_zero_and_notMem_one {t : BDeRhamPlus R p}
    (ht : IsUnit (algebraMap (BDeRhamPlus R p) (BDeRham R p) t))
    (htker : RingHom.ker (fontaineThetaBDeRhamPlus R p) = span {t})
    (hinj : Function.Injective (algebraMap (BDeRhamPlus R p) (BDeRham R p)))
    {y : BDeRhamPlus R p} (hy : fontaineThetaBDeRhamPlus R p y ≠ 0) :
    algebraMap (BDeRhamPlus R p) (BDeRham R p) y ∈ bDeRhamFil ht 0 ∧
      algebraMap (BDeRhamPlus R p) (BDeRham R p) y ∉ bDeRhamFil ht 1 :=
  ⟨(bDeRhamFil_zero ht).symm ▸ ⟨y, rfl⟩,
    mt (algebraMap_mem_bDeRhamFil_one_iff_fontaineThetaBDeRhamPlus_eq_zero ht htker hinj y).mp hy⟩

end TauCeti
