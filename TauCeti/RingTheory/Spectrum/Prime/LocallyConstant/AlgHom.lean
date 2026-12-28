/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.Topology.LocallyConstant.Algebra
public import TauCeti.RingTheory.Spectrum.Prime.LocallyConstant.Basic
import Mathlib.RingTheory.LocalProperties.Basic

/-!
# Canonical algebra homomorphism from locally constant functions on `Spec S`

For a commutative ring `S` over a commutative semiring `R`, a locally constant function
`x : LocallyConstant (PrimeSpectrum S) R` has finite range on `Spec S` and defines
`∑ a ∈ x.range_finite.toFinset, algebraMap R S a * fiberIdempotent x.isLocallyConstant a` in `S`.
In any localization `L` at `q : PrimeSpectrum S`, `fiberIdempotent x.isLocallyConstant a` maps to
`1` if `x q = a` and `0` otherwise, so this sum maps to `algebraMap R L (x q)`. Injectivity of the
product of prime localizations gives the `R`-algebra homomorphism
`PrimeSpectrum.locallyConstantAlgHom R S : LocallyConstant (PrimeSpectrum S) R →ₐ[R] S`, whose
value on `x` is the unique element of `S` mapping to `algebraMap R S_q (x q)` in every prime
localization `S_q`.

## Main definitions

* `PrimeSpectrum.locallyConstantAlgHom`: canonical `R`-algebra homomorphism into `S`.

## Main results

* `PrimeSpectrum.algebraMap_atPrime_sum_algebraMap_mul_fiberIdempotent`: evaluation of
  `R`-coefficient fibre-idempotent sums in any localization at a prime `q`.
* `PrimeSpectrum.algebraMap_atPrime_locallyConstantAlgHom`,
  `PrimeSpectrum.eq_locallyConstantAlgHom_of_algebraMap_atPrime`: localization formula and
  characterization of `locallyConstantAlgHom R S x` by its prime-localization images.
* `PrimeSpectrum.locallyConstantAlgHom_eq_sum`, `PrimeSpectrum.locallyConstantAlgHom_const`: sum
  formula over any finite set containing `Set.range x`, and evaluation on constant functions.
* `PrimeSpectrum.locallyConstantAlgHom_injective`: injectivity over a field.
* `PrimeSpectrum.map_locallyConstantAlgHom`, `PrimeSpectrum.algHom_locallyConstantAlgHom`,
  `PrimeSpectrum.locallyConstantAlgHom_map`: naturality in both the base ring and the algebra.

## Provenance

Adapted and generalized from `New.Variety.exists_ringHom_of_locallyConstant` in
`src/Lib/PadicComparison/Descent/TestCategory.lean` and its naturality in
`New.Variety.locConstToTilt` in `src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean` of
`grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace PrimeSpectrum

/-- Evaluating `∑ a ∈ s, algebraMap R S a * fiberIdempotent hf a` in any localization `L` at `q`
recovers `algebraMap R L (f q)`, whenever `f q ∈ s`. -/
theorem algebraMap_atPrime_sum_algebraMap_mul_fiberIdempotent
    {R S : Type*} [CommSemiring R] [CommRing S] [Algebra R S]
    {f : PrimeSpectrum S → R} (hf : IsLocallyConstant f) {s : Finset R}
    (q : PrimeSpectrum S) (hs : f q ∈ s) {L : Type*} [CommRing L] [Algebra S L] [Algebra R L]
    [IsScalarTower R S L] [IsLocalization.AtPrime L q.asIdeal] :
    algebraMap S L (∑ a ∈ s, algebraMap R S a * fiberIdempotent hf a) = algebraMap R L (f q) := by
  rw [algebraMap_atPrime_sum_mul_fiberIdempotent hf (algebraMap R S) q hs,
    ← IsScalarTower.algebraMap_apply R S L]

private lemma algebraMap_atPrime_sum_range_toFinset {R S : Type*} [CommSemiring R] [CommRing S]
    [Algebra R S] (q : PrimeSpectrum S) (x : LocallyConstant (PrimeSpectrum S) R) {L : Type*}
    [CommRing L] [Algebra S L] [Algebra R L] [IsScalarTower R S L]
    [IsLocalization.AtPrime L q.asIdeal] :
    algebraMap S L
        (∑ a ∈ x.range_finite.toFinset, algebraMap R S a * fiberIdempotent x.isLocallyConstant a) =
      algebraMap R L (x q) :=
  algebraMap_atPrime_sum_algebraMap_mul_fiberIdempotent x.isLocallyConstant q
    (x.range_finite.mem_toFinset.mpr ⟨q, rfl⟩)

variable (R S : Type*) [CommSemiring R] [CommRing S] [Algebra R S]

/-- The canonical `R`-algebra homomorphism `LocallyConstant (PrimeSpectrum S) R →ₐ[R] S` whose
image in every localization `S_q` at a prime `q` equals `algebraMap R S_q (x q)`. -/
noncomputable def locallyConstantAlgHom : LocallyConstant (PrimeSpectrum S) R →ₐ[R] S where
  toFun x :=
    ∑ a ∈ x.range_finite.toFinset, algebraMap R S a * fiberIdempotent x.isLocallyConstant a
  map_one' := sub_eq_zero.mp <| eq_zero_of_localization _ fun J hJ ↦ by
    rw [map_sub, map_one, algebraMap_atPrime_sum_range_toFinset ⟨J, hJ.isPrime⟩]; simp
  map_mul' x y := sub_eq_zero.mp <| eq_zero_of_localization _ fun J hJ ↦ by
    simp only [map_sub, map_mul, algebraMap_atPrime_sum_range_toFinset ⟨J, hJ.isPrime⟩]; simp
  map_zero' := eq_zero_of_localization _ fun J hJ ↦ by
    rw [algebraMap_atPrime_sum_range_toFinset ⟨J, hJ.isPrime⟩]; simp
  map_add' x y := sub_eq_zero.mp <| eq_zero_of_localization _ fun J hJ ↦ by
    simp only [map_sub, map_add, algebraMap_atPrime_sum_range_toFinset ⟨J, hJ.isPrime⟩]; simp
  commutes' r := sub_eq_zero.mp <| eq_zero_of_localization _ fun J hJ ↦ by
    rw [map_sub, algebraMap_atPrime_sum_range_toFinset ⟨J, hJ.isPrime⟩,
      ← IsScalarTower.algebraMap_apply R S]; simp

variable {R S}

/-- In any localization `L` of `S` at a prime `q`, `locallyConstantAlgHom R S x` maps to
`algebraMap R L (x q)`. -/
theorem algebraMap_atPrime_locallyConstantAlgHom (x : LocallyConstant (PrimeSpectrum S) R)
    (q : PrimeSpectrum S) {L : Type*} [CommRing L] [Algebra S L] [Algebra R L]
    [IsScalarTower R S L] [IsLocalization.AtPrime L q.asIdeal] :
    algebraMap S L (locallyConstantAlgHom R S x) = algebraMap R L (x q) :=
  algebraMap_atPrime_sum_range_toFinset q x

/-- Characterization of `locallyConstantAlgHom R S x` by its images in all prime localizations. -/
theorem eq_locallyConstantAlgHom_of_algebraMap_atPrime (x : LocallyConstant (PrimeSpectrum S) R)
    {s : S} (hs : ∀ q : PrimeSpectrum S,
      algebraMap S (Localization.AtPrime q.asIdeal) s =
        algebraMap R (Localization.AtPrime q.asIdeal) (x q)) :
    s = locallyConstantAlgHom R S x :=
  sub_eq_zero.mp <| eq_zero_of_localization _ fun J hJ ↦ by
    rw [map_sub, hs ⟨J, hJ.isPrime⟩, algebraMap_atPrime_locallyConstantAlgHom x ⟨J, hJ.isPrime⟩,
      sub_self]

/-- `locallyConstantAlgHom R S x` equals the fibre-idempotent sum over any finite set `s`
containing `Set.range x`. -/
theorem locallyConstantAlgHom_eq_sum (x : LocallyConstant (PrimeSpectrum S) R) {s : Finset R}
    (hs : Set.range x ⊆ s) :
    locallyConstantAlgHom R S x =
      ∑ a ∈ s, algebraMap R S a * fiberIdempotent x.isLocallyConstant a :=
  (eq_locallyConstantAlgHom_of_algebraMap_atPrime x fun q ↦
    algebraMap_atPrime_sum_algebraMap_mul_fiberIdempotent x.isLocallyConstant q
      (hs ⟨q, rfl⟩)).symm

/-- On a constant function, `locallyConstantAlgHom R S` agrees with `algebraMap R S`. -/
@[simp]
theorem locallyConstantAlgHom_const (r : R) :
    locallyConstantAlgHom R S (LocallyConstant.const (PrimeSpectrum S) r) = algebraMap R S r :=
  (locallyConstantAlgHom R S).commutes r

/-- Over a field `k`, a locally constant function `Spec S → k` is determined by the element of `S`
that it defines. -/
theorem locallyConstantAlgHom_injective (k S : Type*) [Field k] [CommRing S] [Algebra k S] :
    Function.Injective (locallyConstantAlgHom k S) := fun x y h ↦ LocallyConstant.ext fun q ↦
  (algebraMap k (Localization.AtPrime q.asIdeal)).injective <| by
    rw [← algebraMap_atPrime_locallyConstantAlgHom x q, h,
      algebraMap_atPrime_locallyConstantAlgHom y q]

/-- Naturality of `locallyConstantAlgHom` under compatible ring homomorphisms `ψ` and `φ`. -/
theorem map_locallyConstantAlgHom {R' S' : Type*} [CommSemiring R'] [CommRing S'] [Algebra R' S']
    (ψ : R →+* R') (φ : S →+* S') (h : φ.comp (algebraMap R S) = (algebraMap R' S').comp ψ)
    (x : LocallyConstant (PrimeSpectrum S) R) :
    φ (locallyConstantAlgHom R S x) =
      locallyConstantAlgHom R' S'
        ((x.comap ⟨PrimeSpectrum.comap φ, PrimeSpectrum.continuous_comap φ⟩).map ψ) := by
  refine eq_locallyConstantAlgHom_of_algebraMap_atPrime _ fun q ↦ ?_
  let p := PrimeSpectrum.comap φ q
  have hloc (y : S) :
      algebraMap S' (Localization.AtPrime q.asIdeal) (φ y) =
      Localization.localRingHom p.asIdeal q.asIdeal φ (comap_asIdeal φ q)
        (algebraMap S (Localization.AtPrime p.asIdeal) y) :=
    (Localization.localRingHom_to_map p.asIdeal q.asIdeal φ (comap_asIdeal φ q) y).symm
  have h_app : φ (algebraMap R S (x p)) = algebraMap R' S' (ψ (x p)) := RingHom.congr_fun h (x p)
  calc
    algebraMap S' (Localization.AtPrime q.asIdeal) (φ (locallyConstantAlgHom R S x))
        = Localization.localRingHom p.asIdeal q.asIdeal φ (comap_asIdeal φ q)
            (algebraMap S (Localization.AtPrime p.asIdeal) (locallyConstantAlgHom R S x)) :=
          hloc _
    _ = Localization.localRingHom p.asIdeal q.asIdeal φ (comap_asIdeal φ q)
            (algebraMap S (Localization.AtPrime p.asIdeal) (algebraMap R S (x p))) := by
          rw [algebraMap_atPrime_locallyConstantAlgHom x p, IsScalarTower.algebraMap_apply R S]
    _ = algebraMap S' (Localization.AtPrime q.asIdeal) (φ (algebraMap R S (x p))) :=
          (hloc _).symm
    _ = algebraMap R' (Localization.AtPrime q.asIdeal)
          (((x.comap ⟨PrimeSpectrum.comap φ, PrimeSpectrum.continuous_comap φ⟩).map ψ) q) := by
          simp [h_app, ← IsScalarTower.algebraMap_apply R' S', p]

/-- Naturality of `locallyConstantAlgHom` along an `R`-algebra homomorphism `φ : S →ₐ[R] S'`. -/
theorem algHom_locallyConstantAlgHom {S' : Type*} [CommRing S'] [Algebra R S'] (φ : S →ₐ[R] S')
    (x : LocallyConstant (PrimeSpectrum S) R) :
    φ (locallyConstantAlgHom R S x) = locallyConstantAlgHom R S'
      (x.comap ⟨PrimeSpectrum.comap φ.toRingHom, PrimeSpectrum.continuous_comap φ.toRingHom⟩) := by
  simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.coe_id,
    LocallyConstant.map_id, id_eq] using
    map_locallyConstantAlgHom (RingHom.id R) φ.toRingHom (by ext r; simp) x

/-- Naturality of `locallyConstantAlgHom` along a scalar tower `R → R' → S`. -/
theorem locallyConstantAlgHom_map {R' : Type*} [CommSemiring R'] [Algebra R' S] [Algebra R R']
    [IsScalarTower R R' S] (x : LocallyConstant (PrimeSpectrum S) R) :
    locallyConstantAlgHom R' S (x.map (algebraMap R R')) = locallyConstantAlgHom R S x := by
  have hid : (⟨PrimeSpectrum.comap (RingHom.id S),
      PrimeSpectrum.continuous_comap (RingHom.id S)⟩ : C(PrimeSpectrum S, PrimeSpectrum S)) =
      ContinuousMap.id _ := by
    ext q
    simp [PrimeSpectrum.comap_id]
  simpa only [RingHom.id_apply, hid, LocallyConstant.comap_id, id_eq] using
    (map_locallyConstantAlgHom (algebraMap R R') (RingHom.id S)
      (by ext r; simp [IsScalarTower.algebraMap_apply R R' S]) x).symm

end PrimeSpectrum
