/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic

/-!
# Equality of degree-zero localization maps

For a degree-one denominator, equality of degree-zero localization maps is equivalent
to unit rescaling of homogeneous coordinates. This is the algebraic criterion for
comparing scheme-valued points in a standard projective chart, including over rings
with nilpotents.

Conversely, two graded maps that differ in each degree `i` by a factor `r i` induce the
same map on degree-zero homogeneous fractions, provided both maps send the denominators
into the chosen denominator monoid (`HomogeneousLocalization.map_eq_of_rescaling`).
Numerator and denominator have equal degree, so the factors cancel. This is the local
reason scalar matrices act trivially on projective schemes, including over rings with
nilpotents.
-/

public section

namespace HomogeneousLocalization.Away

variable {A B σ : Type*} [CommRing A] [CommRing B] [SetLike σ A]
  [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜]

/-- On a degree-one chart, equal degree-zero localization maps are precisely unit
rescalings of the homogeneous coordinates. -/
theorem lift_eq_iff_exists_unit (f g : A →+* B) {t : A} (ht : t ∈ 𝒜 1)
    (hf : IsUnit (f t)) (hg : IsUnit (g t)) :
    lift 𝒜 f hf = lift 𝒜 g hg ↔
      ∃ c : Bˣ, ∀ n, ∀ a ∈ 𝒜 n, g a = c ^ n * f a := by
  constructor
  · intro h
    refine ⟨hg.unit * hf.unit⁻¹, fun n a ha ↦ ?_⟩
    have ha' : a ∈ 𝒜 (n • (1 : ℕ)) := by simpa using ha
    have he := RingHom.congr_fun h (Away.mk 𝒜 ht n a ha')
    rw [lift_mk, lift_mk] at he
    rw [Units.eq_mul_inv_iff_mul_eq] at he
    simpa only [mul_pow, Units.val_mul, ← inv_pow, Units.val_pow_eq_pow_val,
      mul_assoc, mul_comm, mul_left_comm] using he.symm
  · rintro ⟨c, hc⟩
    exact (lift_eq_of_forall_mem f g c hc ht hg hf).symm

end HomogeneousLocalization.Away

namespace HomogeneousLocalization

variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] {d : ℕ} {f g a : A}

/-- On the overlap of two homogeneous charts of the same positive degree, fractions
transform by multiplication by the ratio of the two denominators. -/
theorem awayMap_mk_one_eq_mul (hf : f ∈ 𝒜 d) (hg : g ∈ 𝒜 d) (ha : a ∈ 𝒜 (1 • d)) :
    awayMap 𝒜 hf (mul_comm f g) (Away.mk 𝒜 hg 1 a ha) =
      awayMap 𝒜 hg (rfl : f * g = f * g) (Away.mk 𝒜 hf 1 a ha) *
        awayMap 𝒜 hf (mul_comm f g)
          (Away.mk 𝒜 hg 1 f (by simpa using hf)) := by
  apply val_injective
  rw [val_mul]
  simp only [awayMap_mk, Away.val_mk, Localization.mk_mul]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [Submonoid.coe_one, Submonoid.coe_mul, pow_one, one_mul]
  ring

end HomogeneousLocalization

namespace HomogeneousLocalization

variable {ι A B σ τ : Type*} [AddCommMonoid ι] [DecidableEq ι] [CommRing A] [CommRing B]
  [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ι → σ} {ℬ : ι → τ} [GradedRing 𝒜] [GradedRing ℬ]

/-- Degreewise rescaling does not change the induced map on homogeneous fractions.
The factors need not be units: it suffices that both maps preserve the denominators. -/
theorem map_eq_of_rescaling (f g : 𝒜 →+*ᵍ ℬ) (r : ι → B)
    (h : ∀ i, ∀ a ∈ 𝒜 i, g a = r i * f a)
    {P : Submonoid A} {Q : Submonoid B}
    (hf : P ≤ Q.comap f) (hg : P ≤ Q.comap g) : map f hf = map g hg := by
  apply RingHom.ext
  intro z
  obtain ⟨a, rfl⟩ := mk_surjective z
  apply val_injective Q
  simp only [map_mk, val_mk]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  simp only [h a.deg a.num a.num.property, h a.deg a.den a.den.property]
  ring

end HomogeneousLocalization
