/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.Algebra.Epi
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Ideal.Quotient.PowTransition
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.LocalProperties.Submodule
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.Algebra.Module.Injective.PrincipalIdealRing
import TauCeti.RingTheory.Flat.Epi
import TauCeti.RingTheory.Unramified.Epi

/-!
# Formally smooth epi algebras over a Dedekind domain

Let `A` be a Dedekind domain and `R` a commutative `A`-algebra which is epi
(`Algebra.IsEpi A R`) and formally smooth. Then `R` is torsion-free over `A`
(`Algebra.IsEpi.isTorsionFree_of_formallySmooth`). No finiteness of `R` is assumed.

Formal smoothness cannot be dropped: `ℤ/2` is epi over `ℤ`, but it is a torsion module. An epi
algebra is formally unramified, so the algebras in question are formally étale. Examples are the
localizations of `A`. The base cannot be an arbitrary domain: if `A` is a valuation ring whose
maximal ideal `m ≠ 0` satisfies `m ^ 2 = m`, then `A/m` is epi and formally étale over `A`.

Localizing at the maximal ideals of `A` reduces to the case of a principal ideal domain, where the
proof has two steps. First, a torsion element `t` of `R` is divisible by every prime `π` of `A`.
Indeed `R/πR` is epi over the field `A/π`, so it is zero or `A/π`. In the second case formal
smoothness lifts `R → A/π` to a homomorphism `h : R → A/π^n` for each `n`. If `a t = 0` with
`a ≠ 0`, take `n` with `π^n ∤ a`. From `a h(t) = 0` it follows that `h(t)` is divisible by `π`, so
`t` is zero in `R/πR`. Hence the torsion submodule `T` of `R` is divisible.

Second, a divisible module over `A` is injective, so there is an `A`-linear retraction `ρ : R → T`.
As `R` is epi over `A`, it is `R`-linear, and therefore `t = t ρ(1)` for `t ∈ T`. Some `b ≠ 0` in
`A` kills `ρ(1)`, and `t = b s`, so `t = s (b ρ(1)) = 0`.

If `A` is a principal ideal domain, then `R` is zero or again a principal ideal domain. Therefore a
finite `R`-algebra which is formally smooth over `A` is a free `R`-module
(`Algebra.IsEpi.free_of_finite_of_formallySmooth`).

## Main results

* `Algebra.IsEpi.isTorsionFree_of_formallySmooth`: a formally smooth epi algebra over a Dedekind
  domain is torsion-free.
* `Algebra.IsEpi.free_of_finite_of_formallySmooth`: a finite algebra over a formally smooth epi
  algebra `A` over a principal ideal domain `D` is free over `A` if it is formally smooth over `D`.
-/

public section

open Ideal TensorProduct

namespace Algebra.IsEpi

variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] [Algebra.IsEpi A R]
  [Algebra.FormallySmooth A R]

section PrincipalIdealDomain

variable [IsDomain A] [IsPrincipalIdealRing A]

/-- A torsion element of a formally smooth epi algebra is divisible by every prime of the base. -/
private theorem algebraMap_dvd_of_smul_eq_zero {π a : A} (hπ : Prime π) (ha : a ≠ 0) {t : R}
    (h : a • t = 0) : algebraMap A R π ∣ t := by
  have : (span {π}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hπ.irreducible
  let _ : Field (A ⧸ span {π}) := Ideal.Quotient.field (span {π})
  let q := R ⧸ (span {π}).map (algebraMap A R)
  have : Algebra.IsEpi R q := isEpi_of_surjective_algebraMap _ _ Ideal.Quotient.mk_surjective
  have : Algebra.IsEpi A q := .trans A R q
  have : Algebra.IsEpi (A ⧸ span {π}) q := .tower_top A _ q
  rw [← mem_span_singleton, ← Set.image_singleton, ← Ideal.map_span,
    ← Ideal.Quotient.eq_zero_iff_mem]
  rcases subsingleton_or_nontrivial q with _ | _
  · exact Subsingleton.elim (α := q) _ _
  -- `R / π R` is the field `A / π`. Lift `R → A / π` to `l : R → A / π ^ (N + 1)`.
  let e : (A ⧸ span {π}) ≃ₐ[A] q := .ofBijective (IsScalarTower.toAlgHom A _ q)
    ⟨(algebraMap (A ⧸ span {π}) q).injective, surjective_algebraMap_of_field _ q⟩
  obtain ⟨N, hN⟩ := FiniteMultiplicity.of_prime_left hπ ha
  have hle : span {π ^ (N + 1)} ≤ span {π} :=
    span_singleton_le_span_singleton.mpr (dvd_pow_self π N.succ_ne_zero)
  let g : (A ⧸ span {π ^ (N + 1)}) →ₐ[A] A ⧸ span {π} := Ideal.Quotient.factorₐ A hle
  have hg : IsNilpotent (RingHom.ker (g : (A ⧸ span {π ^ (N + 1)}) →+* A ⧸ span {π})) := by
    refine ⟨N + 1, ?_⟩
    have hk : RingHom.ker (g : (A ⧸ span {π ^ (N + 1)}) →+* A ⧸ span {π}) =
        (span {π}).map (Ideal.Quotient.mk _) := Ideal.Quotient.factor_ker hle
    rw [hk, ← Ideal.map_pow, span_singleton_pow, Ideal.map_quotient_self, zero_eq_bot]
  let l := FormallySmooth.liftOfSurjective ((e.symm : q →ₐ[A] _).comp (Ideal.Quotient.mkₐ A _)) g
    (Ideal.Quotient.factor_surjective hle) hg
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (l t)
  -- As `a * l t = 0` and `π ^ (N + 1)` does not divide `a`, the prime `π` divides `l t`.
  have hay : π ^ (N + 1) ∣ a * y := by
    rw [← mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_mul, hy]
    simpa [Algebra.smul_def] using congr(l $h)
  have hy' : π ∣ y := by
    by_contra hy'
    exact hN (hπ.pow_dvd_of_dvd_mul_right _ hy' hay)
  have hgl : g (l t) = e.symm (Ideal.Quotient.mk _ t) :=
    FormallySmooth.liftOfSurjective_apply _ g _ hg t
  rw [← hy] at hgl
  refine e.symm.injective (hgl.symm.trans ?_)
  rw [map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton.mpr hy')

/-- The torsion submodule of a formally smooth epi algebra is divisible. -/
private theorem exists_mem_torsion_smul_eq (a : A) (ha : a ≠ 0) (t : R)
    (ht : t ∈ Submodule.torsion A R) : ∃ s ∈ Submodule.torsion A R, a • s = t := by
  induction a using UniqueFactorizationMonoid.induction_on_prime generalizing t with
  | h₁ => exact absurd rfl ha
  | h₂ a h =>
    obtain ⟨u, rfl⟩ := h
    exact ⟨(↑u⁻¹ : A) • t, Submodule.smul_mem _ _ ht, by simp [smul_smul]⟩
  | h₃ a π ha' hπ ih =>
    obtain ⟨b, hb⟩ := (Submodule.mem_torsion_iff _).mp ht
    rw [Submonoid.smul_def] at hb
    obtain ⟨s, rfl⟩ := algebraMap_dvd_of_smul_eq_zero hπ (nonZeroDivisors.coe_ne_zero b) hb
    rw [← Algebra.smul_def] at ht ⊢
    have hs : s ∈ Submodule.torsion A R :=
      (Submodule.mem_torsion_iff _).mpr ⟨b * ⟨π, mem_nonZeroDivisors_of_ne_zero hπ.ne_zero⟩, by
        simpa [Submonoid.smul_def, mul_smul, Algebra.smul_def, mul_assoc] using hb⟩
    obtain ⟨r, hr, rfl⟩ := ih ha' s hs
    exact ⟨r, hr, mul_smul ..⟩

variable (A R) in
/-- The case of a principal ideal domain in `isTorsionFree_of_formallySmooth`. -/
private theorem isTorsionFree_of_formallySmooth_of_isPrincipalIdealRing :
    Module.IsTorsionFree A R := by
  let T : Submodule A R := Submodule.torsion A R
  have hT : Module.Baer A T := .of_surjective_smul fun a ha (t : T) ↦ by
    obtain ⟨s, hs, h⟩ := exists_mem_torsion_smul_eq a ha (t : R) t.property
    exact ⟨⟨s, hs⟩, Subtype.ext h⟩
  -- The divisible module `T` is injective, so it has an `A`-linear retraction `ρ : R → T`.
  obtain ⟨ρ, hρ⟩ := hT.extension_property T.subtype T.injective_subtype LinearMap.id
  rw [Submodule.isTorsionFree_iff_torsion_eq_bot, Submodule.eq_bot_iff]
  intro t ht
  obtain ⟨b, hb⟩ := (Submodule.mem_torsion_iff _).mp (ρ 1).property
  rw [Submonoid.smul_def] at hb
  obtain ⟨s, -, hs⟩ := exists_mem_torsion_smul_eq (b : A) (nonZeroDivisors.coe_ne_zero b) t ht
  -- As `R` is epi over `A`, the retraction is `R`-linear.
  have h1 : t = t * (ρ 1 : R) := by
    have := linearMap_map_smul (T.subtype ∘ₗ ρ) t 1
    have h2 : (ρ t : R) = t := by simpa using congr(($hρ ⟨t, ht⟩ : R))
    simpa [h2] using this
  rw [h1, ← hs, smul_mul_assoc, ← mul_smul_comm, hb, mul_zero]

end PrincipalIdealDomain

variable (A R) in
/-- **Formally smooth epi algebras are torsion-free.** Let `R` be a formally smooth algebra over a
Dedekind domain `A` such that `A → R` is an epimorphism of commutative rings. Then `R` is a
torsion-free `A`-module. -/
theorem isTorsionFree_of_formallySmooth [IsDedekindDomain A] : Module.IsTorsionFree A R := by
  rw [Submodule.isTorsionFree_iff_torsion_eq_bot, Submodule.eq_bot_iff]
  intro t ht
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).mp ht
  -- It suffices that `t` vanishes in the localization `R'` of `R` at every maximal ideal of `A`.
  refine Module.eq_zero_of_localization_maximal
    (fun P _ ↦ Localization (Algebra.algebraMapSubmonoid R P.primeCompl))
    (fun P _ ↦ (IsScalarTower.toAlgHom A R _).toLinearMap) t fun P _ ↦ ?_
  let R' := Localization (Algebra.algebraMapSubmonoid R P.primeCompl)
  have : Algebra.IsEpi A R' := .trans A R R'
  have : Algebra.IsEpi (Localization.AtPrime P) R' := .tower_top A _ R'
  have : IsLocalization (P.primeCompl.map (algebraMap A R)) R' :=
    inferInstanceAs (IsLocalization (Algebra.algebraMapSubmonoid R P.primeCompl) R')
  have : Algebra.FormallySmooth (Localization.AtPrime P) R' :=
    FormallySmooth.localization_map (A := R) P.primeCompl
  have := isTorsionFree_of_formallySmooth_of_isPrincipalIdealRing (Localization.AtPrime P) R'
  have ha' : algebraMap A (Localization.AtPrime P) a ≠ 0 :=
    IsLocalization.to_map_ne_zero_of_mem_nonZeroDivisors _ P.primeCompl_le_nonZeroDivisors
      a.property
  refine (smul_eq_zero_iff_right ha').mp ?_
  rw [algebraMap_smul, ← map_smul, ← Submonoid.smul_def, ha, map_zero]

/-- Let `A` be a formally smooth epi algebra over a principal ideal domain `D`, for instance a
localization of `D`. An `A`-algebra that is formally smooth over `D` and finite over `A` is a free
`A`-module. -/
theorem free_of_finite_of_formallySmooth (D A S : Type*) [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] [CommRing A] [Algebra D A] [Algebra.IsEpi D A]
    [Algebra.FormallySmooth D A] [CommRing S] [Algebra D S] [Algebra A S] [IsScalarTower D A S]
    [Algebra.FormallySmooth D S] [Module.Finite A S] : Module.Free A S := by
  rcases subsingleton_or_nontrivial A with _ | _
  · have := Module.subsingleton A S
    infer_instance
  -- `A` is a principal ideal domain, and `S` is smooth over `A`, hence flat.
  have := isTorsionFree_of_formallySmooth D A
  have := isDomain_of_flat D (S := A)
  have := isPrincipalIdealRing_of_flat D (S := A)
  have : Algebra.FormallySmooth A S := .of_restrictScalars D A S
  have : Algebra.FinitePresentation A S := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.Smooth A S := {}
  exact Module.free_of_finite_type_torsion_free'

end Algebra.IsEpi
