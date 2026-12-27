/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.RingTheory.Localization.Ideal

/-!
# Saturated ideals of unique factorization domains

Let `R` be a unique factorization domain, `M` a submonoid of `R` and `I` an ideal which is
*saturated* with respect to `M`: if `m ∈ M` and `m r ∈ I`, then `r ∈ I`. If `I R_P` is principal
for every prime `P` disjoint from `M`, then `I` is principal. In other words, an ideal contracted
from the localization `M⁻¹ R` is principal as soon as it is locally principal on `Spec M⁻¹ R`.

The generator is the greatest common divisor `g` of the elements of `I`. The ideal `(I : g)` lies
in no prime `P` disjoint from `M`: otherwise a generator of `I R_P` would supply a prime element
of `P` dividing every element of `(I : g)`. So `(I : g)` meets `M`, and `g ∈ I` by saturation.

This is the algebra behind the statement that the closure of a hypersurface in a model with
factorial local rings is again a hypersurface: `R` is a local ring of the model and `M` is the set
of nonzero elements of the base. For `I = (f R[1/π]) ∩ R` the generator is `f` with its factors
dividing `π` removed, not `f` itself.
-/

public section

namespace Ideal

variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]

/-- If `I ≤ (g)` with `(I : g)` contained in a prime `P`, and `I R_P` is principal, then a prime
element `q` of `R` can be added to the common divisor `g` of the elements of `I`. -/
private theorem exists_prime_le_span_singleton_mul {I : Ideal R} (hI : I ≠ ⊥) {g : R}
    (hg : I ≤ span {g}) (P : Ideal R) [P.IsPrime] (hP : ∀ r, g * r ∈ I → r ∈ P)
    (hloc : (I.map (algebraMap R (Localization.AtPrime P))).IsPrincipal) :
    ∃ q, Prime q ∧ I ≤ span {g * q} := by
  -- A generator of `I R_P` can be chosen in `I`.
  obtain ⟨a, haI, ha⟩ : ∃ a ∈ I, ∀ r ∈ I, ∃ s ∉ P, a ∣ s * r := by
    obtain ⟨y, hy⟩ := hloc
    replace hy : I.map (algebraMap R (Localization.AtPrime P)) = span {y} := hy
    obtain ⟨⟨a, s⟩, has⟩ := (IsLocalization.mem_map_algebraMap_iff P.primeCompl _).mp
      (hy.ge (mem_span_singleton_self y))
    refine ⟨a, a.property, fun r hr ↦ ?_⟩
    have hr' : algebraMap R (Localization.AtPrime P) r ∈ (span {(a : R)}).map (algebraMap R _) := by
      rw [map_span, Set.image_singleton, ← has, span_singleton_mul_right_unit
        (IsLocalization.map_units _ s)]
      exact hy.le (mem_map_of_mem _ hr)
    obtain ⟨m, hm, h⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl _ _ _).mp hr'
    exact ⟨m, hm, mem_span_singleton.mp h⟩
  obtain ⟨b, rfl⟩ := mem_span_singleton.mp (hg haI)
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hI (eq_bot_iff.mpr (by simpa using hg))
  have hb0 : b ≠ 0 := by
    rintro rfl
    refine hI (eq_bot_iff.mpr fun r hr ↦ ?_)
    obtain ⟨s, hs, h⟩ := ha r hr
    rw [mul_zero, zero_dvd_iff] at h
    exact (mul_eq_zero.mp h).resolve_left (by rintro rfl; exact hs P.zero_mem)
  -- `b` lies in the prime `P`, so one of its prime factors does.
  obtain ⟨q, hqP, hq, hqb⟩ : ∃ q ∈ P, Prime q ∧ q ∣ b := by
    obtain ⟨f, hf, hfb⟩ := UniqueFactorizationMonoid.exists_prime_factors b hb0
    have : f.prod ∈ P := (P.mem_iff_of_associated hfb).mpr (hP b haI)
    obtain ⟨q, hqf, hqP⟩ := (IsPrime.multiset_prod_mem_iff_exists_mem ‹_› f).mp this
    exact ⟨q, hqP, hf q hqf, (Multiset.dvd_prod hqf).trans hfb.dvd⟩
  refine ⟨q, hq, fun r hr ↦ ?_⟩
  obtain ⟨r, rfl⟩ := mem_span_singleton.mp (hg hr)
  obtain ⟨s, hs, h⟩ := ha _ hr
  rw [mul_left_comm, mul_dvd_mul_iff_left hg0] at h
  refine mem_span_singleton.mpr (mul_dvd_mul_left g ?_)
  exact (hq.dvd_or_dvd (hqb.trans h)).resolve_left fun hqs ↦ hs (P.mem_of_dvd hqs hqP)

/-- **Saturated ideals of a unique factorization domain.** Let `I` be an ideal of a unique
factorization domain `R` that is saturated with respect to a submonoid `M`, and suppose that
`I R_P` is principal for every prime `P` disjoint from `M`. Then `I` is principal. -/
theorem isPrincipal_of_saturated_of_forall_isPrincipal_map {I : Ideal R} (M : Submonoid R)
    (hsat : ∀ m ∈ M, ∀ r, m * r ∈ I → r ∈ I)
    (hloc : ∀ (P : Ideal R) [P.IsPrime], Disjoint (P : Set R) M →
      (I.map (algebraMap R (Localization.AtPrime P))).IsPrincipal) : I.IsPrincipal := by
  rcases eq_or_ne I ⊥ with rfl | hI
  · exact ⟨0, by simp⟩
  obtain ⟨f, hfI, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  -- Among the factorizations `f = g * c` with `I ≤ (g)`, take one with `c` minimal for
  -- divisibility: `g` is the greatest common divisor of the elements of `I`.
  obtain ⟨c, ⟨g, hgc, hg⟩, hmin⟩ := (wellFounded_dvdNotUnit (α := R)).has_min
    {c | ∃ g, g * c = f ∧ I ≤ span {g}} ⟨f, 1, one_mul f, by simp⟩
  suffices g ∈ I from ⟨g, le_antisymm hg ((span_singleton_le_iff_mem I).mpr this)⟩
  by_contra hgI
  let K : Ideal R := Submodule.comap (LinearMap.mulLeft R g) I
  have hK (r : R) : r ∈ K ↔ g * r ∈ I := Iff.rfl
  have hKM : Disjoint (K : Set R) M := Set.disjoint_left.mpr fun m hm hmM ↦
    hgI (hsat m hmM g (mul_comm g m ▸ (hK m).mp hm))
  obtain ⟨P, hP, hKP, hPM⟩ := exists_le_prime_disjoint K M hKM
  obtain ⟨q, hq, hIq⟩ := exists_prime_le_span_singleton_mul hI hg P
    (fun r hr ↦ hKP ((hK r).mpr hr)) (hloc P hPM)
  have hg0 : g ≠ 0 := by rintro rfl; exact hf0 (by rw [← hgc, zero_mul])
  obtain ⟨c', hc'⟩ := mem_span_singleton.mp (hIq hfI)
  have hcc' : c = c' * q := mul_left_cancel₀ hg0 (by rw [hgc, hc']; ring)
  have hc0 : c' ≠ 0 := by rintro rfl; exact hf0 (by rw [hc', mul_zero])
  exact hmin c' ⟨g * q, hc'.symm, hIq⟩ ⟨hc0, q, hq.not_isUnit, hcc'⟩

end Ideal
