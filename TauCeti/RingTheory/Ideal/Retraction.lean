/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.Algebra.Tower
import Mathlib.RingTheory.Ideal.Operations

/-!
# Ideal contraction and quotient divisibility along linear retractions

Let `S` be a commutative ring and `A` a commutative `S`-algebra admitting an `S`-linear map
`f : A →ₗ[S] S`. Because the extended ideal `I.map (algebraMap S A)` coincides with `I • ⊤`,
`f` maps `I.map (algebraMap S A)` into `I` (`Ideal.apply_mem_of_mem_map`). When `f` is an
`S`-linear left inverse of `algebraMap S A`, every ideal `I` of `S` contracts back from its
extension (`Ideal.comap_map_eq_self_of_leftInverse`), so ideal membership and divisibility
descend from `A` to `S`.

For a surjective ring homomorphism `φ : A →+* R` whose kernel is contained in (or equals)
`I.map (algebraMap S A)`, `f` transfers divisibility in `R` by elements of `φ (S)` to
congruences modulo `I` in `S` (`Ideal.exists_sub_mul_mem_of_map_dvd`,
`Ideal.exists_dvd_sub_mul_of_map_dvd`). When `f` is a retraction and
`RingHom.ker φ = I.map (algebraMap S A)`, the image `φ (S) ⊆ R` is closed under divisibility
(`Ideal.exists_map_mul_eq_of_map_dvd`) and under division by left-regular elements and
injectively acting base scalars (`Ideal.exists_map_eq_of_mul_eq_map`,
`Ideal.exists_map_eq_of_smul_eq`).

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
file `src/Lib/PadicHodge/Kisin/Charts.lean` (`New.Lift.Chart.dvd_iff_coe_dvd`,
`New.Lift.Chart.exists_frobE_dvd_sub_of_dvd`, `New.Lift.Chart.exists_thetaPhiInv_eq_of_smul_eq`).
-/

public section

namespace Ideal

section Semiring

variable {S A : Type*} [CommSemiring S] [CommSemiring A] [Algebra S A]

/-- Any `S`-linear map `f : A →ₗ[S] S` carries the extended ideal `I.map (algebraMap S A)` into
`I`. -/
theorem apply_mem_of_mem_map {I : Ideal S} (f : A →ₗ[S] S) {a : A}
    (ha : a ∈ I.map (algebraMap S A)) : f a ∈ I := by
  have hmem : a ∈ I • (⊤ : Submodule S A) := by
    rwa [Ideal.smul_top_eq_map]
  have hf : f a ∈ I • (⊤ : Submodule S S) := Submodule.smul_top_le_comap_smul_top I f hmem
  rwa [smul_eq_mul, Ideal.mul_top] at hf

/-- If `algebraMap S A` admits an `S`-linear left inverse `f : A →ₗ[S] S`, then every ideal `I`
of `S` is contracted back from its extension `I.map (algebraMap S A)`. -/
theorem comap_map_eq_self_of_leftInverse (I : Ideal S) {f : A →ₗ[S] S}
    (hf : Function.LeftInverse f (algebraMap S A)) :
    (I.map (algebraMap S A)).comap (algebraMap S A) = I :=
  le_antisymm (fun s hs ↦ hf s ▸ apply_mem_of_mem_map f hs) le_comap_map

/-- Along an algebra map admitting an `S`-linear left inverse, an element of `S` lies in the
extended ideal `I.map (algebraMap S A)` if and only if it lies in `I`. -/
theorem algebraMap_mem_map_iff_of_leftInverse {I : Ideal S} {f : A →ₗ[S] S}
    (hf : Function.LeftInverse f (algebraMap S A)) {s : S} :
    algebraMap S A s ∈ I.map (algebraMap S A) ↔ s ∈ I := by
  rw [← mem_comap, comap_map_eq_self_of_leftInverse I hf]

/-- Along an algebra map admitting an `S`-linear left inverse, divisibility between elements of
`S` holds in `A` if and only if it holds in `S`. -/
theorem algebraMap_dvd_algebraMap_iff_of_leftInverse {f : A →ₗ[S] S}
    (hf : Function.LeftInverse f (algebraMap S A)) {e s : S} :
    algebraMap S A e ∣ algebraMap S A s ↔ e ∣ s := by
  rw [← mem_span_singleton, ← mem_span_singleton, ← Set.image_singleton, ← map_span,
    algebraMap_mem_map_iff_of_leftInverse hf]

/-- If `RingHom.ker φ = I.map (algebraMap S A)` and `algebraMap S A` admits an `S`-linear left
inverse, then the kernel of the restricted homomorphism `φ.comp (algebraMap S A)` is `I`. -/
theorem ker_comp_algebraMap_of_leftInverse {R : Type*} [Semiring R] {I : Ideal S} {φ : A →+* R}
    (hker : RingHom.ker φ = I.map (algebraMap S A)) {f : A →ₗ[S] S}
    (hf : Function.LeftInverse f (algebraMap S A)) :
    RingHom.ker (φ.comp (algebraMap S A)) = I := by
  ext s
  rw [RingHom.mem_ker, RingHom.comp_apply, ← RingHom.mem_ker, hker,
    algebraMap_mem_map_iff_of_leftInverse hf]

end Semiring

section Ring

variable {S A R : Type*} [CommRing S] [CommRing A] [Algebra S A] [CommRing R]

/-- Let `φ : A →+* R` be surjective with `RingHom.ker φ ≤ I.map (algebraMap S A)`, and let
`f : A →ₗ[S] S` be `S`-linear. If `φ (algebraMap S A α)` divides `φ r` in `R`, then `f r` is
congruent modulo `I` to a multiple of `α` in `S`. -/
theorem exists_sub_mul_mem_of_map_dvd {I : Ideal S} {φ : A →+* R} (hφ : Function.Surjective φ)
    (hker : RingHom.ker φ ≤ I.map (algebraMap S A)) (f : A →ₗ[S] S) {α : S} {r : A}
    (hdvd : φ (algebraMap S A α) ∣ φ r) :
    ∃ x : S, f r - α * x ∈ I := by
  obtain ⟨y, hy⟩ := hdvd
  obtain ⟨a, rfl⟩ := hφ y
  have hmem : r - α • a ∈ I.map (algebraMap S A) := by
    apply hker
    rw [RingHom.mem_ker, map_sub, Algebra.smul_def, map_mul, hy, sub_self]
  refine ⟨f a, ?_⟩
  simpa [map_sub, map_smul, smul_eq_mul] using apply_mem_of_mem_map f hmem

/-- Principal-ideal form of `Ideal.exists_sub_mul_mem_of_map_dvd`: if `φ : A →+* R` is surjective
with kernel contained in the principal ideal generated by `algebraMap S A e`, and
`φ (algebraMap S A α)` divides `φ r` in `R`, then `e ∣ f r - α * x` for some `x : S`. -/
theorem exists_dvd_sub_mul_of_map_dvd {e : S} {φ : A →+* R} (hφ : Function.Surjective φ)
    (hker : ∀ a : A, φ a = 0 → algebraMap S A e ∣ a) (f : A →ₗ[S] S) {α : S} {r : A}
    (hdvd : φ (algebraMap S A α) ∣ φ r) :
    ∃ x : S, e ∣ f r - α * x := by
  have hle : RingHom.ker φ ≤ (span {e}).map (algebraMap S A) := by
    intro a ha
    rw [map_span, Set.image_singleton, mem_span_singleton]
    exact hker a ha
  simpa [mem_span_singleton] using exists_sub_mul_mem_of_map_dvd hφ hle f hdvd

/-- If `φ : A →+* R` is surjective with `RingHom.ker φ = I.map (algebraMap S A)` and
`algebraMap S A` admits an `S`-linear left inverse, then divisibility in `R` between elements of
`φ (S)` is witnessed inside `φ (S)`. -/
theorem exists_map_mul_eq_of_map_dvd {I : Ideal S} {φ : A →+* R} (hφ : Function.Surjective φ)
    (hker : RingHom.ker φ = I.map (algebraMap S A)) {f : A →ₗ[S] S}
    (hf : Function.LeftInverse f (algebraMap S A)) {α s : S}
    (hdvd : φ (algebraMap S A α) ∣ φ (algebraMap S A s)) :
    ∃ x : S, φ (algebraMap S A s) = φ (algebraMap S A α) * φ (algebraMap S A x) := by
  obtain ⟨x, hx⟩ := exists_sub_mul_mem_of_map_dvd hφ hker.le f hdvd
  rw [hf s] at hx
  have hzero : φ (algebraMap S A (s - α * x)) = 0 :=
    hker.ge (mem_map_of_mem (algebraMap S A) hx)
  exact ⟨x, sub_eq_zero.mp (by simpa [map_sub, map_mul] using hzero)⟩

/-- Under a surjective ring homomorphism `φ : A →+* R` with kernel `I.map (algebraMap S A)` and an
`S`-linear retraction `f : A →ₗ[S] S`, the image of `S` in `R` is closed under division by
left-regular elements of `φ (S)`. -/
theorem exists_map_eq_of_mul_eq_map {I : Ideal S} {φ : A →+* R} (hφ : Function.Surjective φ)
    (hker : RingHom.ker φ = I.map (algebraMap S A)) {f : A →ₗ[S] S}
    (hf : Function.LeftInverse f (algebraMap S A)) {α s : S} {z : R}
    (hα : IsLeftRegular (φ (algebraMap S A α)))
    (hz : φ (algebraMap S A s) = φ (algebraMap S A α) * z) :
    ∃ s' : S, z = φ (algebraMap S A s') := by
  obtain ⟨s', hs'⟩ := exists_map_mul_eq_of_map_dvd hφ hker hf ⟨z, hz⟩
  exact ⟨s', hα (hz.symm.trans hs')⟩

/-- Scalar-division form of `Ideal.exists_map_eq_of_mul_eq_map`: for a surjective `C`-algebra
homomorphism `φ : A →ₐ[C] R` with kernel `I.map (algebraMap S A)`, an `S`-linear retraction
`f : A →ₗ[S] S`, and a scalar `a : C` acting injectively on `R`, if `a • z` lies in the image of
`S`, then `z` already lies in the image of `S`. -/
theorem exists_map_eq_of_smul_eq {C : Type*} [CommSemiring C] [Algebra C S] [Algebra C A]
    [Algebra C R] [IsScalarTower C S A] {I : Ideal S} {φ : A →ₐ[C] R}
    (hφ : Function.Surjective φ) (hker : RingHom.ker φ.toRingHom = I.map (algebraMap S A))
    {f : A →ₗ[S] S} (hf : Function.LeftInverse f (algebraMap S A)) {a : C}
    (ha : Function.Injective (a • · : R → R)) {s : S} {z : R}
    (hz : φ (algebraMap S A s) = a • z) :
    ∃ s' : S, z = φ (algebraMap S A s') := by
  have hmap : φ.toRingHom (algebraMap S A (algebraMap C S a)) = algebraMap C R a := by
    rw [← IsScalarTower.algebraMap_apply C S A, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      φ.commutes]
  have hreg : IsLeftRegular (φ.toRingHom (algebraMap S A (algebraMap C S a))) := by
    intro x y hxy
    dsimp only at hxy
    rw [hmap, ← Algebra.smul_def, ← Algebra.smul_def] at hxy
    exact ha hxy
  refine exists_map_eq_of_mul_eq_map hφ hker hf (s := s) hreg ?_
  rw [hmap, ← Algebra.smul_def]
  exact hz

end Ring

end Ideal
