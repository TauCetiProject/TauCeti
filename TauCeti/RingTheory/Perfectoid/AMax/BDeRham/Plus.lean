/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax.Theta
public import TauCeti.RingTheory.Perfectoid.BDeRham.CompletionEquiv
public import TauCeti.RingTheory.Perfectoid.BDeRham.Map

import TauCeti.Algebra.Divisibility.Hom
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.RingHom
import TauCeti.RingTheory.Perfectoid.AMax.Reduction

/-!
# The map from `B⁺_max` to `B_dR⁺`

Let `A` be a `p`-adically complete ring in which `p` is not a unit and let `ε : A♭` be such that
`ξ = xi p ε` is regular modulo `p` and generates the kernel of Fontaine's map `θ : W(A♭) → A`.
Then `B_dR⁺` is the `ξ`-adic completion of `B⁺_max`. The resulting map `B⁺_max → B_dR⁺` is
injective, it is the only ring homomorphism extending `W(A♭) → B_dR⁺`, and it is compatible with
`θ` and with the maps induced by homomorphisms of `A`, in particular with Galois actions. An element
of `B⁺_max` is divisible by `ξ ^ n` if and only if its image in `B_dR⁺` is.

## Main definitions

* `TauCeti.Perfectoid.BMaxPlus.ofInvertP`: the map `W(S)[1/p] → B⁺_max`.
* `TauCeti.Perfectoid.BMaxPlus.bDeRhamPlusEquiv`: the isomorphism of `B_dR⁺` with the `ξ`-adic
  completion of `B⁺_max`.
* `TauCeti.Perfectoid.BMaxPlus.toBDeRhamPlus`: the map `B⁺_max → B_dR⁺`.

## Main results

* `TauCeti.Perfectoid.BMaxPlus.exists_xi_pow_dvd_sub_ofInvertP`: `W(S)[1/p]` is dense in `B⁺_max`
  for the `ξ`-adic topology.
* `TauCeti.Perfectoid.BMaxPlus.xi_pow_dvd_ofInvertP_iff`: an element of `W(A♭)[1/p]` is divisible by
  `ξ ^ n` if and only if its image in `B⁺_max` is.
* `TauCeti.Perfectoid.BMaxPlus.ringHom_ext_of_isHausdorff`: a ring homomorphism from `B⁺_max` to a
  ring separated for an ideal containing the image of `ξ` is determined by its values on `W(S)`.
* `TauCeti.Perfectoid.BMaxPlus.toBDeRhamPlus_injective`,
  `TauCeti.Perfectoid.BMaxPlus.toBDeRhamPlus_xi_pow_dvd_iff`,
  `TauCeti.Perfectoid.BMaxPlus.eq_toBDeRhamPlus`: injectivity, divisibility by powers of `ξ`, and
  uniqueness.
* `TauCeti.Perfectoid.BMaxPlus.exists_xi_pow_dvd_sub_toBDeRhamPlus`: every element of `B_dR⁺` is
  congruent modulo `ξ ^ n` to the image of an element of `B⁺_max`.
* `TauCeti.Perfectoid.BMaxPlus.isDomain`: `B⁺_max` is an integral domain if `B_dR⁺` is.
* `TauCeti.Perfectoid.BMaxPlus.fontaineThetaBDeRhamPlus_toBDeRhamPlus`,
  `TauCeti.Perfectoid.BMaxPlus.bDeRhamPlusMap_toBDeRhamPlus`: compatibility with `θ` and with the
  maps induced by homomorphisms `A → A'`.

## Provenance

In `src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), descending from `grh-lean`, https://github.com/lsernau/grh-lean,
`New.Period.BdRPlus` is defined as the `ξ`-adic completion of `New.Period.BPlus`. Here the
corresponding statement is proved for Mathlib's `BDeRhamPlus`, the completion of `W(A♭)[1/p]`.

## References

* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  **148** (1998), 485–571.
-/

public section

open _root_.WittVector Ideal

namespace TauCeti.Perfectoid.BMaxPlus

variable (p : ℕ) [Fact p.Prime]

section General

variable {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p] (ε : S)

/-- The map `W(S)[1/p] → B⁺_max` extending `W(S) → B⁺_max`. -/
noncomputable def ofInvertP :
    Localization.Away (p : WittVector p S) →ₐ[WittVector p S] BMaxPlus p ε :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (p : WittVector p S))
    (f := Algebra.ofId (WittVector p S) (BMaxPlus p ε)) <| by
      rintro ⟨_, n, rfl⟩
      simpa using (isUnit_natCast p ε).pow n

/-- Every element of `B⁺_max` is congruent modulo `ξ ^ n` to an element of `W(S)[1/p]`. -/
theorem exists_xi_pow_dvd_sub_ofInvertP (n : ℕ) (y : BMaxPlus p ε) :
    ∃ x, algebraMap (WittVector p S) (BMaxPlus p ε) (xi p ε) ^ n ∣ y - ofInvertP p ε x := by
  induction n generalizing y with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨k, a, z, h⟩ := exists_natCast_pow_mul_eq_algebraMap_add_mu_mul p ε y
    obtain ⟨u, hu⟩ := (IsLocalization.Away.algebraMap_isUnit
      (S := Localization.Away (p : WittVector p S)) (p : WittVector p S)).pow k
    have hu' : (p : BMaxPlus p ε) ^ k * ofInvertP p ε ↑u⁻¹ = 1 := by
      simpa [hu] using congrArg (ofInvertP p ε) u.mul_inv
    obtain ⟨x, w, hx⟩ := ih (ofInvertP p ε ↑u⁻¹ *
      algebraMap (WittVector p S) (BMaxPlus p ε) ((frobeniusEquiv p S).symm (mu p ε)) * z)
    refine ⟨algebraMap _ _ a * ↑u⁻¹ + algebraMap _ _ (xi p ε) * x, w, ?_⟩
    rw [mu_eq_xi_mul_frobeniusEquiv_symm, map_mul] at h
    simp only [map_add, map_mul, AlgHom.commutes, pow_succ]
    linear_combination (ofInvertP p ε ↑u⁻¹) * h - y * hu' +
      algebraMap (WittVector p S) (BMaxPlus p ε) (xi p ε) * hx

variable {p ε} in
/-- A ring homomorphism from `B⁺_max` to a ring that is separated for an ideal containing the image
of `ξ` is determined by its values on `W(S)`. -/
theorem ringHom_ext_of_isHausdorff {T : Type*} [CommRing T] (I : Ideal T) [IsHausdorff I T]
    {g₁ g₂ : BMaxPlus p ε →+* T}
    (hξ : g₁ (algebraMap (WittVector p S) (BMaxPlus p ε) (xi p ε)) ∈ I)
    (h : ∀ a, g₁ (algebraMap (WittVector p S) (BMaxPlus p ε) a) =
      g₂ (algebraMap (WittVector p S) (BMaxPlus p ε) a)) : g₁ = g₂ := by
  have hle (g : BMaxPlus p ε →+* T) (hg : g (algebraMap _ _ (xi p ε)) ∈ I) :
      span {algebraMap (WittVector p S) (BMaxPlus p ε) (xi p ε)} ≤ I.comap g := by
    rwa [span_singleton_le_iff_mem, mem_comap]
  refine IsHausdorff.ringHom_ext_of_forall_exists_sub_mem_pow (ι := (ofInvertP p ε).toRingHom)
    (fun n y ↦ ?_) (hle g₁ hξ) (hle g₂ (h _ ▸ hξ)) <|
      IsLocalization.ringHom_ext (Submonoid.powers (p : WittVector p S))
        (RingHom.ext fun a ↦ by simpa using h a)
  obtain ⟨x, hx⟩ := exists_xi_pow_dvd_sub_ofInvertP p ε n y
  exact ⟨x, by rwa [span_singleton_pow, mem_span_singleton]⟩

end General

section Tilt

variable {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)] [IsAdicComplete (span {(p : A)}) A]
  {ε : PreTilt A p}
  (hξ : IsSMulRegular (WittVector p (PreTilt A p) ⧸ span {(p : WittVector p (PreTilt A p))})
    (xi p ε))
  (hker : RingHom.ker (fontaineTheta A p) = span {xi p ε})

/-- Fontaine's map on `B⁺_max` extends the one on `W(A♭)[1/p]`. -/
@[simp]
theorem theta_ofInvertP (hθ : fontaineTheta A p (xi p ε) = 0)
    (x : Localization.Away (p : WittVector p (PreTilt A p))) :
    theta p ε hξ hθ (ofInvertP p ε x) = fontaineThetaInvertP A p x :=
  RingHom.congr_fun (IsLocalization.ringHom_ext
    (Submonoid.powers (p : WittVector p (PreTilt A p)))
    (j := (theta p ε hξ hθ).comp (ofInvertP p ε).toRingHom) (k := fontaineThetaInvertP A p)
    (RingHom.ext fun a ↦ by simp [fontaineThetaInvertP])) x

include hξ hker in
/-- An element of `W(A♭)[1/p]` is divisible by `ξ ^ n` if and only if its image in `B⁺_max` is. -/
theorem xi_pow_dvd_ofInvertP_iff {n : ℕ} {x : Localization.Away (p : WittVector p (PreTilt A p))} :
    algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) (xi p ε) ^ n ∣ ofInvertP p ε x ↔
      algebraMap _ (Localization.Away (p : WittVector p (PreTilt A p))) (xi p ε) ^ n ∣ x := by
  have hθ := PreTilt.fontaineTheta_xi_eq_zero_of_ker hker
  rw [← (ofInvertP p ε).commutes]
  refine ⟨pow_dvd_of_map_pow_dvd (ofInvertP p ε) ?_ fun a ha ↦ ?_, fun h ↦ ?_⟩
  · rw [AlgHom.commutes, isRegular_iff_mem_nonZeroDivisors]
    exact algebraMap_xi_mem_nonZeroDivisors p ε hξ
  · rw [← mem_span_singleton, ← ker_fontaineThetaInvertP_eq_span A p hker, RingHom.mem_ker,
      ← theta_ofInvertP p hξ hθ]
    obtain ⟨b, hb⟩ := ha
    simp [hb, hθ]
  · simpa using map_dvd (ofInvertP p ε) h

/-- `B_dR⁺` is the `ξ`-adic completion of `B⁺_max`. -/
noncomputable def bDeRhamPlusEquiv : BDeRhamPlus A p ≃+*
    AdicCompletion (span {algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) (xi p ε)})
      (BMaxPlus p ε) :=
  ((ofInvertP p ε).bDeRhamPlusEquiv (ker_fontaineThetaInvertP_eq_span A p hker)
    (fun y ↦ by simpa using exists_xi_pow_dvd_sub_ofInvertP p ε 1 y)
    fun _ _ h ↦ (xi_pow_dvd_ofInvertP_iff p hξ hker).mp (by simpa using h)).trans
    (AdicCompletion.congrₐ (R := BMaxPlus p ε) AlgEquiv.refl (by simp [map_span])).toRingEquiv

/-- The isomorphism `bDeRhamPlusEquiv` extends the map `W(A♭)[1/p] → B⁺_max`. -/
@[simp]
theorem bDeRhamPlusEquiv_of (x : Localization.Away (p : WittVector p (PreTilt A p))) :
    bDeRhamPlusEquiv p hξ hker (AdicCompletion.of (RingHom.ker (fontaineThetaInvertP A p)) _ x) =
      AdicCompletion.of _ _ (ofInvertP p ε x) := by
  refine (RingEquiv.trans_apply _ _ _).trans ?_
  rw [AlgHom.bDeRhamPlusEquiv_of]
  exact AdicCompletion.congrₐ_of ..

/-- The map `B⁺_max → B_dR⁺`. -/
noncomputable def toBDeRhamPlus : BMaxPlus p ε →+* BDeRhamPlus A p :=
  (bDeRhamPlusEquiv p hξ hker).symm.toRingHom.comp (algebraMap _ _)

/-- Under `bDeRhamPlusEquiv`, the map `B⁺_max → B_dR⁺` is the map to the completion. -/
@[simp]
theorem bDeRhamPlusEquiv_toBDeRhamPlus (y : BMaxPlus p ε) :
    bDeRhamPlusEquiv p hξ hker (toBDeRhamPlus p hξ hker y) = AdicCompletion.of _ _ y :=
  (bDeRhamPlusEquiv p hξ hker).apply_symm_apply _

/-- The map `B⁺_max → B_dR⁺` extends `W(A♭)[1/p] → B_dR⁺`. -/
@[simp]
theorem toBDeRhamPlus_ofInvertP (x : Localization.Away (p : WittVector p (PreTilt A p))) :
    toBDeRhamPlus p hξ hker (ofInvertP p ε x) =
      algebraMap (Localization.Away (p : WittVector p (PreTilt A p))) (BDeRhamPlus A p) x := by
  apply (bDeRhamPlusEquiv p hξ hker).injective
  rw [bDeRhamPlusEquiv_toBDeRhamPlus]
  exact (bDeRhamPlusEquiv_of p hξ hker x).symm

/-- The map `B⁺_max → B_dR⁺` extends `W(A♭) → B_dR⁺`. -/
@[simp]
theorem toBDeRhamPlus_algebraMap (a : WittVector p (PreTilt A p)) :
    toBDeRhamPlus p hξ hker (algebraMap _ _ a) = TauCeti.toBDeRhamPlus A p a := by
  apply (bDeRhamPlusEquiv p hξ hker).injective
  rw [bDeRhamPlusEquiv_toBDeRhamPlus, toBDeRhamPlus_eq_of, bDeRhamPlusEquiv_of]
  exact congrArg (AdicCompletion.of _ _) ((ofInvertP p ε).commutes a).symm

/-- The map `B⁺_max → B_dR⁺` is the structure map on `ℚ_p`. -/
@[simp]
theorem toBDeRhamPlus_algebraMap_padic [Algebra ℤ_[p] (WittVector p (PreTilt A p))] (r : ℚ_[p]) :
    toBDeRhamPlus p hξ hker (algebraMap ℚ_[p] (BMaxPlus p ε) r) =
      algebraMap ℚ_[p] (BDeRhamPlus A p) r := by
  refine RingHom.congr_fun (f := (toBDeRhamPlus p hξ hker).comp (algebraMap ℚ_[p] _))
    (IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[p]) (RingHom.ext fun a ↦ ?_)) r
  rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq, RingHom.comp_apply,
    IsScalarTower.algebraMap_apply ℤ_[p] (WittVector p (PreTilt A p)) (BMaxPlus p ε),
    toBDeRhamPlus_algebraMap, RingHom.comp_apply, PadicInt.algebraMap_apply,
    algebraMap_bDeRhamPlus_padicInt, PadicInt.ringHom_eq_of_isHausdorff (algebraMap ℤ_[p] _)
      (TauCeti.WittVector.padicIntHom p (PreTilt A p))]

/-- An element of `B⁺_max` is divisible by `ξ ^ n` if and only if its image in `B_dR⁺` is. -/
theorem toBDeRhamPlus_xi_pow_dvd_iff {n : ℕ} {y : BMaxPlus p ε} :
    TauCeti.toBDeRhamPlus A p (xi p ε) ^ n ∣ toBDeRhamPlus p hξ hker y ↔
      algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) (xi p ε) ^ n ∣ y := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simpa using map_dvd (toBDeRhamPlus p hξ hker) h⟩
  obtain ⟨z, hz⟩ := h
  have hz' := congrArg (fun x ↦ AdicCompletion.evalₐ _ n (bDeRhamPlusEquiv p hξ hker x)) hz
  have h₀ : Ideal.Quotient.mk
      (span {algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) (xi p ε)} ^ n)
      (algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) (xi p ε)) ^ n = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact pow_mem_pow (mem_span_singleton_self _) n
  simp only [map_mul, map_pow, ← toBDeRhamPlus_algebraMap p hξ hker,
    bDeRhamPlusEquiv_toBDeRhamPlus, AdicCompletion.evalₐ_of, h₀, zero_mul] at hz'
  rwa [Ideal.Quotient.eq_zero_iff_mem, span_singleton_pow, mem_span_singleton] at hz'

/-- The map `B⁺_max → B_dR⁺` is injective. -/
theorem toBDeRhamPlus_injective : Function.Injective (toBDeRhamPlus p hξ hker) :=
  (injective_iff_map_eq_zero _).mpr fun y hy ↦ eq_zero_of_forall_pow_dvd p ε hξ 0 fun n ↦ by
    rw [mul_zero, sub_zero, ← toBDeRhamPlus_xi_pow_dvd_iff p hξ hker, hy]
    exact dvd_zero _

include hξ hker in
/-- Let `ξ = xi p ε` be regular modulo `p` and generate the kernel of `θ`. If `B_dR⁺` is a domain,
then so is `B⁺_max`. -/
theorem isDomain [IsDomain (BDeRhamPlus A p)] : IsDomain (BMaxPlus p ε) :=
  (toBDeRhamPlus_injective p hξ hker).isDomain _

/-- Every element of `B_dR⁺` is congruent modulo `ξ ^ n` to the image of an element of `B⁺_max`. -/
theorem exists_xi_pow_dvd_sub_toBDeRhamPlus (n : ℕ) (b : BDeRhamPlus A p) :
    ∃ y, TauCeti.toBDeRhamPlus A p (xi p ε) ^ n ∣ b - toBDeRhamPlus p hξ hker y := by
  have hfg : (RingHom.ker (fontaineThetaInvertP A p)).FG :=
    ker_fontaineThetaInvertP_eq_span A p hker ▸ Submodule.fg_span_singleton _
  -- `BDeRhamPlus A p` is by definition the completion of `W(A♭)[1/p]` at the kernel of `θ`
  obtain ⟨x, hx⟩ : ∃ x, b - algebraMap _ (BDeRhamPlus A p) x ∈
      (RingHom.ker (fontaineThetaInvertP A p) ^ n).map (algebraMap _ (BDeRhamPlus A p)) :=
    AdicCompletion.exists_sub_algebraMap_mem_map_pow hfg n b
  refine ⟨ofInvertP p ε x, ?_⟩
  rw [toBDeRhamPlus_ofInvertP, ← mem_span_singleton, ← span_singleton_pow,
    ← ker_fontaineThetaBDeRhamPlus_eq_span A p hker,
    ker_fontaineThetaBDeRhamPlus_pow_eq_map A p hfg]
  exact hx

/-- The map `B⁺_max → B_dR⁺` is the only ring homomorphism extending `W(A♭) → B_dR⁺`. -/
theorem eq_toBDeRhamPlus {g : BMaxPlus p ε →+* BDeRhamPlus A p}
    (hg : ∀ a, g (algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) a) =
      TauCeti.toBDeRhamPlus A p a) : g = toBDeRhamPlus p hξ hker := by
  have := TauCeti.isHausdorff_bDeRhamPlus A p hker
  exact ringHom_ext_of_isHausdorff (RingHom.ker (fontaineThetaBDeRhamPlus A p))
    (by simp [hg, PreTilt.fontaineTheta_xi_eq_zero_of_ker hker]) fun a ↦ by
      rw [hg, toBDeRhamPlus_algebraMap]

/-- The map `B⁺_max → B_dR⁺` is compatible with `θ`. -/
@[simp]
theorem fontaineThetaBDeRhamPlus_toBDeRhamPlus (hθ : fontaineTheta A p (xi p ε) = 0)
    (y : BMaxPlus p ε) :
    fontaineThetaBDeRhamPlus A p (toBDeRhamPlus p hξ hker y) = theta p ε hξ hθ y := by
  exact RingHom.congr_fun (ringHom_ext_of_isHausdorff ⊥
    (g₁ := (fontaineThetaBDeRhamPlus A p).comp (toBDeRhamPlus p hξ hker))
    (g₂ := theta p ε hξ hθ) (by simp [hθ]) fun a ↦ by simp) y

/-- The map `B⁺_max → B_dR⁺` is natural in `A`: it commutes with the maps induced by a ring
homomorphism `σ : A → A'`. For an automorphism of `A` this is compatibility with Galois actions. -/
theorem bDeRhamPlusMap_toBDeRhamPlus {A' : Type*} [CommRing A'] [Fact ¬IsUnit (p : A')]
    [IsAdicComplete (span {(p : A')}) A'] {ε' : PreTilt A' p}
    (hξ' : IsSMulRegular (WittVector p (PreTilt A' p) ⧸ span {(p : WittVector p (PreTilt A' p))})
      (xi p ε'))
    (hker' : RingHom.ker (fontaineTheta A' p) = span {xi p ε'}) (σ : A →+* A')
    (hσ : WittVector.map (PreTilt.map p σ) (xi p ε) ∈
      span {(p : WittVector p (PreTilt A' p)), xi p ε'}) (y : BMaxPlus p ε) :
    bDeRhamPlusMap p σ (toBDeRhamPlus p hξ hker y) =
      toBDeRhamPlus p hξ' hker' (map (WittVector.map (PreTilt.map p σ)) hσ y) := by
  have := TauCeti.isHausdorff_bDeRhamPlus A' p hker'
  exact RingHom.congr_fun (ringHom_ext_of_isHausdorff
    (RingHom.ker (fontaineThetaBDeRhamPlus A' p))
    (g₁ := (bDeRhamPlusMap p σ).comp (toBDeRhamPlus p hξ hker))
    (g₂ := (toBDeRhamPlus p hξ' hker').comp (map (WittVector.map (PreTilt.map p σ)) hσ))
    (by rw [RingHom.mem_ker, RingHom.comp_apply, toBDeRhamPlus_algebraMap,
      fontaineThetaBDeRhamPlus_bDeRhamPlusMap, TauCeti.fontaineThetaBDeRhamPlus_toBDeRhamPlus,
      PreTilt.fontaineTheta_xi_eq_zero_of_ker hker, map_zero, map_zero]) fun a ↦ by simp) y

end Tilt

end TauCeti.Perfectoid.BMaxPlus
