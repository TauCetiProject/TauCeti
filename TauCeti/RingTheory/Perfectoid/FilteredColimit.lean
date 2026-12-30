/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Integral.Colimit
public import TauCeti.RingTheory.Perfectoid.Away
import TauCeti.Algebra.Category.Ring.FilteredColimits
import TauCeti.RingTheory.Ideal.Quotient.Frobenius.Colimit
import TauCeti.Algebra.Ring.NonZeroDivisors

/-!
# Perfectoid Tate rings from completed filtered colimits

Let `F` be a filtered diagram of commutative rings with compatible nonzerodivisors `π j`
satisfying `π j ^ p ∣ p` for a prime `p`. Suppose relative Frobenius modulo `π j` is bijective
at each stage. Write `ϖ` for the common image in the colimit, `R₀` for its `ϖ`-adic completion
and `w` for the image of `ϖ` in `R₀`. Give the localization `R = R₀[1/w]` a uniform ring
topology with zero neighbourhood basis `wⁿ R₀`. Suppose `w` has compatible `p`-power roots
`t n` in `R₀`.

## Main result

`TauCeti.Perfectoid.isPerfectoidTateRing_away_adicCompletion_of_isColimit` gives adic
completeness and integral perfectoidness of `R₀` and a complete Hausdorff perfectoid Tate structure
on `R`.
The image of `R₀` lies in `R°`, and each `t n` multiplies `R°` into that image.
This is the ring-theoretic step of PerfectoidSpaces P1.29(b).

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral p-adic Hodge theory*, Lemmas 3.10 and 3.21.
-/

public section

open CategoryTheory Limits Ideal Topology TauCeti.Huber
open scoped nonZeroDivisors

universe u

namespace TauCeti.Perfectoid

variable {J : Type*} [Category* J] [IsFiltered J] {F : J ⥤ CommRingCat.{u}}
  [PreservesColimit F (forget CommRingCat.{u})] {c : Cocone F}
  {π : ∀ j, F.obj j} {ϖ : c.pt} {p : ℕ} [hp : Fact p.Prime]

/-- For a filtered diagram with compatible regular parameters dividing `p` in their `p`-th
powers and bijective relative Frobenius, the completed colimit is integral perfectoid.
Its localization with the indicated basis is a complete Hausdorff perfectoid Tate ring.
Given compatible roots of the completed parameter, the image of the completion consists of
power-bounded elements, and multiplying any power-bounded element by any root lands in
that image. -/
theorem isPerfectoidTateRing_away_adicCompletion_of_isColimit (hc : IsColimit c)
    (hπ : ∀ ⦃i j⦄ (a : i ⟶ j), F.map a (π i) = π j) (hϖ : ∀ j, c.ι.app j (π j) = ϖ)
    (hreg : ∀ j, π j ∈ (F.obj j)⁰) {h : ∀ j, π j ^ p ∣ (p : F.obj j)}
    (hbij : ∀ j, Function.Bijective (frobeniusModPow p (h j)))
    {R : Type*} [CommRing R] [Algebra (AdicCompletion (span {ϖ}) c.pt) R]
    [IsLocalization.Away (algebraMap c.pt (AdicCompletion (span {ϖ}) c.pt) ϖ) R]
    [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R]
    (hR : (𝓝 (0 : R)).HasBasis (fun _ : ℕ ↦ True) fun n ↦
      (awayNhd (algebraMap c.pt (AdicCompletion (span {ϖ}) c.pt) ϖ) R n : Set R))
    {t : ℕ → AdicCompletion (span {ϖ}) c.pt}
    (ht0 : t 0 = algebraMap c.pt (AdicCompletion (span {ϖ}) c.pt) ϖ)
    (ht : ∀ n, t (n + 1) ^ p = t n) :
    let R₀ := AdicCompletion (span {ϖ}) c.pt
    IsAdicComplete (span {algebraMap c.pt R₀ ϖ}) R₀ ∧ IsIntegralPerfectoid p R₀ ∧
      (∃ (_ : IsTateRing R) (_ : CompleteSpace R) (_ : T2Space R), IsPerfectoidTateRing p R) ∧
      (∀ x ∈ (algebraMap R₀ R).range, IsPowerBounded x) ∧
      ∀ x : R, IsPowerBounded x → ∀ n, algebraMap R₀ R (t n) * x ∈ (algebraMap R₀ R).range := by
  obtain ⟨j⟩ := IsFiltered.nonempty (C := J)
  have hdvd : ϖ ^ p ∣ (p : c.pt) := by
    simpa only [map_pow, map_natCast, hϖ] using map_dvd (c.ι.app j).hom (h j)
  have hregϖ := CommRingCat.mem_nonZeroDivisors_of_isColimit hc hπ hϖ hreg
  have hfrob := frobeniusModPow_bijective_of_isColimit hc hπ hϖ hbij hdvd
  refine ⟨AdicCompletion.isAdicComplete_span_algebraMap ϖ,
    isIntegralPerfectoid_adicCompletion_of_isColimit hc hπ hϖ hreg hbij,
    isPerfectoidTateRing_away_adicCompletion_of_bijective_frobeniusModPow hR hdvd hregϖ hfrob,
    fun _ hx ↦ (isBounded_range_algebraMap_of_hasBasis hR).isPowerBounded_of_mem hx, ?_⟩
  let R₀ := AdicCompletion (span {ϖ}) c.pt
  have hdvd' : algebraMap c.pt R₀ ϖ ^ p ∣ (p : R₀) := by
    simpa using map_dvd (algebraMap c.pt R₀) hdvd
  have hreg' : algebraMap c.pt R₀ ϖ ∈ R₀⁰ := isRegular_iff_mem_nonZeroDivisors.mp
    (isRegular_iff_mem_nonZeroDivisors.mpr hregϖ).adicCompletion
  have hinj := (frobeniusModPow_injective_iff hdvd').mp
    ((frobeniusModPow_adicCompletion_bijective_iff hdvd hdvd').mpr hfrob).1
  -- Injectivity detects divisibility by w on p-th powers. Descend to the first root.
  have hker (z : R₀) (hz : t 0 ∣ z ^ p) (n : ℕ) : t 1 ∣ t n * z := by
    have hpow : t 1 ^ p = algebraMap c.pt R₀ ϖ := (ht 0).trans ht0
    rw [ht0, ← hpow] at hz
    rw [← hpow] at hreg' hinj
    exact (TauCeti.dvd_of_pow_dvd_pow hp.out.ne_zero hreg' hinj hz).mul_left (t n)
  have h0 : t 0 ∈ R₀⁰ := ht0.symm ▸ hreg'
  have : IsLocalization.Away (t 0) R := by
    rw [ht0]
    infer_instance
  have hbasis : (𝓝 (0 : R)).HasBasis (fun _ : ℕ ↦ True) fun n ↦
      (awayNhd (t 0) R n : Set R) := by
    rw [ht0]
    exact hR
  exact fun _ hx ↦ (isPowerBounded_iff_forall_mul_mem_range hbasis hp.out.one_lt ht h0 hker).mp hx

end TauCeti.Perfectoid
