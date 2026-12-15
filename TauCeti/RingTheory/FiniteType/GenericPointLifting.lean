/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import TauCeti.RingTheory.FiniteType.FaithfullyFlatPoints

/-!
# Generic lifting of algebraically closed points

Let `f : A →ₐ[k] B` be an algebra homomorphism of finite presentation into a domain `B`, and let
`K` be an algebraically closed field over `k`. The kernel of `f` is a prime ideal, whose zero locus
is the closure of the image of `Spec B` in `Spec A`. A *generic* `K`-point of this closure lifts to
`B`: there is an element `a` outside the kernel of `f` such that every `K`-point of `A` that
vanishes on the kernel of `f` and does not vanish at `a` is the restriction of a `K`-point of `B`.
Moreover the lift can be chosen away from the zero locus of any prescribed nonzero element of `B`.

By Chevalley's theorem the image of `Spec B` in `Spec A` is constructible, hence a finite union of
sets `V(g₁, …, gₙ) \ V(a)`. One of them contains the image of the generic point of `Spec B`, which
is the kernel of `f`, and therefore contains every prime in `V(ker f) \ V(a)`. A point whose kernel
lies in the image lifts by the Nullstellensatz.

## Main declarations

* `AlgHom.finitePresentation_of_isNoetherianRing`: homomorphisms between algebras of finite type
  over a Noetherian ring are of finite presentation.
* `AlgHom.exists_notMem_ker_forall_exists_comp_eq`: generic points of the closure of the image
  lift.
* `AlgHom.exists_notMem_ker_forall_exists_comp_eq_and_apply_ne_zero`: the lift can be chosen with
  a nonzero value at a prescribed nonzero element.

## References

* J. E. Humphreys, *Linear Algebraic Groups*, Section 4.3 and Theorem 4.4.
* A. Borel, *Linear Algebraic Groups*, AG.10.2.
-/

public section

namespace AlgHom

universe u v w x

variable {k : Type u} {A : Type v} {B : Type w} {K : Type x}
variable [CommRing k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- An algebra homomorphism from a Noetherian algebra to an algebra of finite type over the base
ring is of finite presentation. -/
theorem finitePresentation_of_isNoetherianRing [IsNoetherianRing A] [Algebra.FiniteType k B]
    (f : A →ₐ[k] B) : f.FinitePresentation :=
  FinitePresentation.of_finiteType.mp <|
    RingHom.FiniteType.of_comp_finiteType (f := algebraMap k A) (g := f.toRingHom)
      (f.comp_algebraMap.symm ▸ RingHom.finiteType_algebraMap.mpr inferInstance)

variable [IsDomain B] [Field K] [Algebra k K] [IsAlgClosed K]

/-- **Generic lifting of points.** Let `f : A →ₐ[k] B` be of finite presentation with `B` a
domain. There is an element `a` outside the kernel of `f` such that every point of `A` with values
in an algebraically closed field that vanishes on the kernel of `f` and not at `a` lifts to a
point of `B`. -/
theorem exists_notMem_ker_forall_exists_comp_eq (f : A →ₐ[k] B) (hf : f.FinitePresentation) :
    ∃ a ∉ RingHom.ker (f : A →+* B), ∀ p : A →ₐ[k] K,
      RingHom.ker (f : A →+* B) ≤ RingHom.ker (p : A →+* K) → p a ≠ 0 →
        ∃ q : B →ₐ[k] K, q.comp f = p := by
  obtain ⟨S, hS⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr
    (PrimeSpectrum.isConstructible_range_comap hf)
  -- The image of the generic point of `Spec B` lies in one of the basic constructible pieces.
  have hgen : PrimeSpectrum.comap f.toRingHom ⟨⊥, Ideal.isPrime_bot⟩ ∈ S.toSet :=
    hS ▸ Set.mem_range_self _
  obtain ⟨C, hC, hg, ha⟩ := Set.mem_iUnion₂.mp hgen
  -- The image of the generic point is the preimage of the zero ideal, which is the kernel of `f`
  -- by the definition of `RingHom.ker`.
  have hker : (PrimeSpectrum.comap f.toRingHom ⟨⊥, Ideal.isPrime_bot⟩).asIdeal =
      RingHom.ker (f : A →+* B) := rfl
  rw [PrimeSpectrum.mem_zeroLocus, hker] at hg
  rw [PrimeSpectrum.mem_zeroLocus, hker, Set.singleton_subset_iff] at ha
  refine ⟨C.f, ha, fun p hp hpa ↦ ?_⟩
  have hmem : (⟨RingHom.ker p.toRingHom, RingHom.ker_isPrime p.toRingHom⟩ : PrimeSpectrum A) ∈
      Set.range (PrimeSpectrum.comap f.toRingHom) :=
    hS ▸ Set.mem_biUnion hC ⟨(PrimeSpectrum.mem_zeroLocus _ _).mpr (hg.trans hp),
      fun h ↦ hpa (h (Set.mem_singleton _))⟩
  obtain ⟨P, hP⟩ := hmem
  exact exists_comp_eq_of_comap_eq_ker f (RingHom.FiniteType.of_finitePresentation hf) p P hP

/-- **Generic lifting of points away from a hypersurface.** Let `f : A →ₐ[k] B` be of finite
presentation with `B` a domain, and let `t` be a nonzero element of `B`. There is an element `a`
outside the kernel of `f` such that every point of `A` with values in an algebraically closed
field that vanishes on the kernel of `f` and not at `a` lifts to a point of `B` that does not
vanish at `t`. -/
theorem exists_notMem_ker_forall_exists_comp_eq_and_apply_ne_zero (f : A →ₐ[k] B)
    (hf : f.FinitePresentation) {t : B} (ht : t ≠ 0) :
    ∃ a ∉ RingHom.ker (f : A →+* B), ∀ p : A →ₐ[k] K,
      RingHom.ker (f : A →+* B) ≤ RingHom.ker (p : A →+* K) → p a ≠ 0 →
        ∃ q : B →ₐ[k] K, q.comp f = p ∧ q t ≠ 0 := by
  -- Apply the generic lifting to the composite with the localization away from `t`.
  have : IsDomain (Localization.Away t) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors ht)
  let ι : B →ₐ[k] Localization.Away t := IsScalarTower.toAlgHom k B (Localization.Away t)
  have hι : Function.Injective ι :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors ht)
  have hfp : (ι.comp f).FinitePresentation :=
    RingHom.FinitePresentation.comp (RingHom.finitePresentation_algebraMap.mpr
      (IsLocalization.Away.finitePresentation t)) hf
  have hker : RingHom.ker (ι.comp f : A →+* Localization.Away t) = RingHom.ker (f : A →+* B) :=
    Ideal.ext fun a ↦ by
      simp only [RingHom.mem_ker, RingHom.coe_coe, comp_apply]
      exact map_eq_zero_iff ι hι
  obtain ⟨a, ha, h⟩ := exists_notMem_ker_forall_exists_comp_eq (K := K) (ι.comp f) hfp
  refine ⟨a, hker ▸ ha, fun p hp hpa ↦ ?_⟩
  obtain ⟨q, hq⟩ := h p (hker ▸ hp) hpa
  -- The image of `t` in the localization is a unit, so no point of the localization vanishes
  -- at it.
  have hunit : IsUnit (ι t) := by
    rw [IsScalarTower.toAlgHom_apply]
    exact IsLocalization.Away.algebraMap_isUnit t
  exact ⟨q.comp ι, (comp_assoc q ι f).trans hq, (hunit.map q).ne_zero⟩

end AlgHom
