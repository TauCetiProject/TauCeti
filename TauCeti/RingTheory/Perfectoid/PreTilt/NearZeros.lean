/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.Algebra.Module.Submodule.NearZeros
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map

import TauCeti.RingTheory.Localization.Away.Basic

/-!
# Near-zero ideals in tilts and kernel transfer to the generic fibre

When `A` is a localization of `R` away from a prime `p` and `R` admits idempotent divisibility
splits against powers of `p`, any ring homomorphism `f : R →+* S` into a `p`-adically separated
ring `S` whose tilt kills the tilt near-zero ideal of `I : Ideal A` has its compatible
generic-fibre map `fLoc : A →+* T` killing `I`.

## Main results

* `PreTilt.constOfIdempotent_mem_nearZeros`: idempotents mapping into `I : Ideal A` lift into
  `Ideal.nearZeros I gLoc (fun i ↦ RingHom.ker (PreTilt.map p (g i)))`.
* `PreTilt.le_ker_of_nearZeros_le_ker`, `PreTilt.le_ker_away_of_nearZeros_le_ker`: kernel transfer
  from the tilt near-zero ideal to `R[1/p]`.

## Provenance

Adapted and generalized from `New.Variety.PadicTest.le_ker_of_tiltNearZeros_le_ker` in
`src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `cf8d57980d503952316f62ee86a46790e7d60e8c`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Ideal
namespace PreTilt
section NearZeros

variable {R A S T : Type*} [CommRing R] [CommRing A] [CommRing S] [CommRing T]
  {ι : Sort*} {B C : ι → Type*} [∀ i, CommRing (B i)] [∀ i, CommRing (C i)]
  (p : ℕ) [hp : Fact p.Prime] [Fact ¬IsUnit (p : R)] [Fact ¬IsUnit (p : S)]
  [∀ i, Fact ¬IsUnit (p : B i)]

/-- An idempotent `e : R` mapping into `I : Ideal A` lifts via `constOfIdempotent p he` into
`Ideal.nearZeros I gLoc (fun i ↦ RingHom.ker (PreTilt.map p (g i)))`. -/
theorem constOfIdempotent_mem_nearZeros [Algebra R A] {I : Ideal A}
    {g : ∀ i : ι, R →+* B i} {gLoc : ∀ i : ι, A →+* C i} {φ : ∀ i : ι, B i →+* C i}
    (hcomm : ∀ i, (φ i).comp (g i) = (gLoc i).comp (algebraMap R A))
    (hinj : ∀ i, Function.Injective (φ i)) {e : R} (he : IsIdempotentElem e)
    (heI : algebraMap R A e ∈ I) :
    constOfIdempotent p he ∈
      Ideal.nearZeros I gLoc (fun i ↦ RingHom.ker (PreTilt.map p (g i))) := by
  refine Ideal.mem_nearZeros.mpr ⟨algebraMap R A e, heI, fun i hunit ↦ ?_⟩
  have hone : gLoc i (1 - algebraMap R A e) = 1 :=
    hunit.mul_left_cancel (by rw [(((he.map (algebraMap R A)).one_sub).map (gLoc i)).eq, mul_one])
  rw [map_sub, map_one, sub_eq_self] at hone
  have hge : g i e = 0 := hinj i
    (by rw [map_zero, ← RingHom.comp_apply, hcomm i, RingHom.comp_apply, hone])
  rw [RingHom.mem_ker, map_constOfIdempotent_eq_zero_iff, hge]; exact Ideal.zero_mem _

/-- **Kernel transfer from the tilt near-zero ideal to `A = R[1/p]`.** If `R` admits idempotent
divisibility splits against powers of `p` and `S` is `p`-adically separated, then any
`f : R →+* S` whose tilt kills the tilt near-zero ideal of `I : Ideal A` has its compatible
generic-fibre map `fLoc : A →+* T` killing `I`. -/
theorem le_ker_of_nearZeros_le_ker [Algebra R A] [IsLocalization.Away (p : R) A]
    {I : Ideal A} {g : ∀ i : ι, R →+* B i} {gLoc : ∀ i : ι, A →+* C i}
    {φ : ∀ i : ι, B i →+* C i}
    (hcomm : ∀ i, (φ i).comp (g i) = (gLoc i).comp (algebraMap R A))
    (hinj : ∀ i, Function.Injective (φ i))
    (hcomp : ∀ (r : R) (n : ℕ), ∃ e : R,
      IsIdempotentElem e ∧ r ∣ e * (p : R) ^ n ∧ (p : R) ^ n ∣ (1 - e) * r)
    {f : R →+* S} {fLoc : A →+* T} {ψ : S →+* T}
    (hfcomm : ψ.comp f = fLoc.comp (algebraMap R A))
    (hsep : IsHausdorff (Ideal.span {(p : S)}) S)
    (hf : Ideal.nearZeros I gLoc (fun i ↦ RingHom.ker (PreTilt.map p (g i))) ≤
      RingHom.ker (PreTilt.map p f)) : I ≤ RingHom.ker fLoc := by
  intro a ha
  obtain ⟨⟨r, ⟨_, k, rfl⟩⟩, hr⟩ := IsLocalization.surj (Submonoid.powers (p : R)) a
  have hr_mem : algebraMap R A r ∈ I := hr ▸ I.mul_mem_right _ ha
  have hfr : f r = 0 := hsep.haus' (f r) fun n ↦ by
    obtain ⟨e, he, hdvd₁, hdvd₂⟩ := hcomp r n
    have hunit_p : IsUnit (algebraMap R A ((p : R) ^ n)) :=
      map_pow (algebraMap R A) _ n ▸ (IsLocalization.Away.algebraMap_isUnit (p : R)).pow n
    have heI : algebraMap R A e ∈ I := I.mem_of_dvd (hunit_p.dvd_mul_right.mp
      (by simpa only [map_mul] using map_dvd (algebraMap R A) hdvd₁)) hr_mem
    have hfe_mem : f e ∈ Ideal.span {(p : S)} :=
      (map_constOfIdempotent_eq_zero_iff p f he).mp
        (hf (constOfIdempotent_mem_nearZeros p hcomm hinj he heI))
    have hfe : f e = 0 := hsep.haus' (f e) fun m ↦ by
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
      cases m with
      | zero => simp
      | succ k =>
        exact (he.map f).pow_eq (Nat.succ_ne_zero k) ▸ Ideal.pow_mem_pow hfe_mem (k + 1)
    have hdvd_f : (p : S) ^ n ∣ f r := by
      simpa only [map_mul, map_sub, map_one, map_pow, map_natCast, hfe, sub_zero, one_mul] using
        map_dvd f hdvd₂
    rw [SModEq.zero, Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top]
    exact Ideal.mem_span_singleton.mpr hdvd_f
  have hunit_pk : IsUnit (fLoc (algebraMap R A ((p : R) ^ k))) :=
    map_pow (algebraMap R A) _ k ▸ ((IsLocalization.Away.algebraMap_isUnit (p : R)).pow k).map _
  exact RingHom.mem_ker.mpr <| hunit_pk.mul_left_eq_zero.mp <| by
    rw [← map_mul, hr, ← RingHom.comp_apply, ← hfcomm, RingHom.comp_apply, hfr, map_zero]

/-- Specialization of `PreTilt.le_ker_of_nearZeros_le_ker` to canonical localizations away from `p`
when `S` is `p`-adically separated and each `B i` is `p`-torsion-free. -/
theorem le_ker_away_of_nearZeros_le_ker [IsHausdorff (Ideal.span {(p : S)}) S]
    {I : Ideal (Localization.Away (p : R))} {g : ∀ i : ι, R →+* B i}
    (hreg : ∀ i, IsSMulRegular (B i) p)
    (hcomp : ∀ (r : R) (n : ℕ), ∃ e : R,
      IsIdempotentElem e ∧ r ∣ e * (p : R) ^ n ∧ (p : R) ^ n ∣ (1 - e) * r)
    (f : R →+* S)
    (hf : Ideal.nearZeros I (fun i ↦ IsLocalization.map (M := Submonoid.powers (p : R))
        (T := Submonoid.powers (p : B i)) (Localization.Away (p : B i)) (g i)
        (Submonoid.powers_le.mpr (by simp)))
      (fun i ↦ RingHom.ker (PreTilt.map p (g i))) ≤ RingHom.ker (PreTilt.map p f)) :
    I ≤ RingHom.ker (IsLocalization.map (M := Submonoid.powers (p : R))
      (T := Submonoid.powers (p : S)) (Localization.Away (p : S)) f
      (Submonoid.powers_le.mpr (by simp))) := by
  refine le_ker_of_nearZeros_le_ker p (φ := fun i ↦ algebraMap (B i) _)
    (ψ := algebraMap S (Localization.Away (p : S))) (fun i ↦ (IsLocalization.map_comp _).symm)
    (fun i ↦ (IsLocalization.Away.injective_iff_isRegular (p : B i)).mpr
      (isRegular_natCast.mpr (hreg i))) hcomp
    (IsLocalization.map_comp _).symm inferInstance hf

end NearZeros
end PreTilt
