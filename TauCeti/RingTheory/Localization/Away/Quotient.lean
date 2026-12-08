/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.Ideal
import TauCeti.RingTheory.Localization.Tower

/-!
# Away localizations of quotients

Let `B → A` be a surjective algebra map from a commutative ring `B`, and let `T` be a localization
of `A` away from the image of `b ∈ B`. Then `T` is already a localization of `B` away from `b` if
and only if every element of `ker (B → A)` is annihilated by some power of `b`.

In the other direction, localization away from an element commutes with quotients: if `S` is a
localization of `R` away from `f`, then `S ⧸ I S` is a localization of `R ⧸ I` away from the
image of `f`.

Combining a surjective comparison modulo an ideal with localization lifts primes: if `φ : R →+* R'`
and `π : R' →+* Q` have `π ∘ φ` surjective with kernel contained in the radical of `(f)`, then a
prime of `R` containing `f` lifts through `Q` to `R'`, and a prime avoiding `f` comes from `R_f`,
a localization of `R` away from `f`.

## Main results

* `IsLocalization.Away.iff_exists_pow_mul_eq_zero_of_surjective`: a localization of `A` away from
  the image of `b` is a localization of `B` away from `b` if and only if every element of
  `ker (B → A)` is killed by a power of `b`.
* `IsLocalization.Away.quotient`: `S ⧸ I S` is a localization of `R ⧸ I` away from the image of
  `f` whenever `S` is a localization of `R` away from `f`.
* `TauCeti.exists_isPrime_comap_eq_of_surjective_comp`: if `π ∘ φ : R →+* Q` is surjective with
  kernel contained in the radical of `(f)`, then every prime of `R` comes from a prime of `R'` or
  of `R_f`.

## References

* [The Stacks Project, Section 15.92](https://stacks.math.columbia.edu/tag/0BNI), Lemma 15.92.3.
-/

public section

/-- Let `B → A` be a surjective algebra map from a commutative ring `B`, and let `T` be a
localization of `A` away from the image of `b ∈ B`. Then `T` is a localization of `B` away from `b`
if and only if every element of `ker (B → A)` is annihilated by some power of `b`. -/
theorem IsLocalization.Away.iff_exists_pow_mul_eq_zero_of_surjective {B A T : Type*}
    [CommRing B] [CommSemiring A] [CommSemiring T] [Algebra B A] [Algebra A T] [Algebra B T]
    [IsScalarTower B A T] (hBA : Function.Surjective (algebraMap B A)) {b : B}
    [IsLocalization.Away (algebraMap B A b) T] :
    IsLocalization.Away b T ↔ ∀ x ∈ RingHom.ker (algebraMap B A), ∃ n : ℕ, b ^ n * x = 0 :=
  (IsLocalization.iff_exists_mul_eq_zero_of_surjective (Submonoid.powers b) hBA).trans <| by
    simp [Submonoid.mem_powers_iff]

/-- Localization away from an element commutes with quotients: if `S` is a localization of `R`
away from `f`, then `S ⧸ I S` is a localization of `R ⧸ I` away from the image of `f`. -/
instance IsLocalization.Away.quotient {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (f : R) [IsLocalization.Away f S] (I : Ideal R) :
    IsLocalization.Away (Ideal.Quotient.mk I f) (S ⧸ I.map (algebraMap R S)) := by
  have := (inferInstance : IsLocalization
    (Algebra.algebraMapSubmonoid (R ⧸ I) (Submonoid.powers f)) (S ⧸ I.map (algebraMap R S)))
  rwa [Algebra.algebraMapSubmonoid, Submonoid.map_powers] at this

namespace TauCeti

/-- Let `φ : R →+* R'` and `π : R' →+* Q` be ring homomorphisms such that `π ∘ φ` is surjective
with kernel contained in the radical of `(f)`. Then every prime ideal of `R` is the contraction of
a prime ideal of `R'` or of a localization `R₂` of `R` away from `f`: the maps `Spec R' → Spec R`
and `Spec R_f → Spec R` are jointly surjective (Stacks, Lemma 15.92.3). A prime containing `f`
contains `ker (π ∘ φ)` and lifts through `Q` to `R'`; a prime avoiding `f` lifts to `R₂`. -/
theorem exists_isPrime_comap_eq_of_surjective_comp {R R' Q R₂ : Type*} [CommRing R]
    [CommSemiring R'] [CommSemiring Q] [CommSemiring R₂] [Algebra R R₂]
    {φ : R →+* R'} {π : R' →+* Q} (f : R) [IsLocalization.Away f R₂]
    (hsurj : Function.Surjective (π.comp φ))
    (hker : RingHom.ker (π.comp φ) ≤ (Ideal.span {f}).radical)
    (p : Ideal R) [p.IsPrime] :
    (∃ P : Ideal R', P.IsPrime ∧ P.comap φ = p) ∨
      ∃ P : Ideal R₂, P.IsPrime ∧ P.comap (algebraMap R R₂) = p := by
  by_cases hf : f ∈ p
  · left
    set ψ := π.comp φ
    have hsub : ∀ x y : R, ψ x = ψ y → x - y ∈ p := fun x y hxy ↦
      (Ideal.radical_mono ((Ideal.span_singleton_le_iff_mem p).mpr hf) |>.trans
        ‹p.IsPrime›.radical.le) <| hker <| by
          rw [RingHom.mem_ker, sub_eq_add_neg, map_add, hxy, ← map_add, add_neg_cancel, map_zero]
    have hprime : (p.map ψ).IsPrime := by
      refine ⟨fun htop ↦ ‹p.IsPrime›.ne_top ((Ideal.eq_top_iff_one p).mpr ?_), fun {x y} hxy ↦ ?_⟩
      · obtain ⟨a, ha, ha1⟩ :=
          (Ideal.mem_map_iff_of_surjective ψ hsurj).mp (htop ▸ Submodule.mem_top)
        simpa using p.add_mem ha (hsub 1 a (by rw [map_one, ha1]))
      · obtain ⟨a, rfl⟩ := hsurj x
        obtain ⟨b, rfl⟩ := hsurj y
        obtain ⟨c, hc, hcab⟩ := (Ideal.mem_map_iff_of_surjective ψ hsurj).mp hxy
        have hab : a * b ∈ p := by
          simpa using p.add_mem hc (hsub (a * b) c (by rw [map_mul, hcab]))
        exact (‹p.IsPrime›.mem_or_mem hab).imp (Ideal.mem_map_of_mem ψ) (Ideal.mem_map_of_mem ψ)
    refine ⟨(p.map ψ).comap π, hprime.comap π, ?_⟩
    rw [Ideal.comap_comap]
    refine le_antisymm (fun x hx ↦ ?_) (Ideal.map_le_iff_le_comap.mp le_rfl)
    obtain ⟨a, ha, hax⟩ := (Ideal.mem_map_iff_of_surjective ψ hsurj).mp hx
    simpa using p.add_mem ha (hsub x a hax.symm)
  · right
    have hd : Disjoint (Submonoid.powers f : Set R) p :=
      (Ideal.disjoint_powers_iff_notMem_of_isPrime f).mpr hf
    exact ⟨_, IsLocalization.isPrime_of_isPrime_disjoint _ R₂ p ‹_› hd,
      IsLocalization.under_map_of_isPrime_disjoint _ R₂ ‹_› hd⟩

end TauCeti
