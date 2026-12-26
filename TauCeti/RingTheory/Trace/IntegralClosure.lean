/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Ideal.IntegralClosure
public import TauCeti.RingTheory.Trace.Projective
import TauCeti.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.LinearAlgebra.Charpoly.Aeval.Basic
import TauCeti.LinearAlgebra.Charpoly.Roots
import TauCeti.RingTheory.Ideal.IntegralClosure.IntegralExtension
import TauCeti.RingTheory.Localization.FractionRing
import TauCeti.RingTheory.Trace.Regular

/-!
# Traces of integral closures and radicals of ideals

Let `R` be an integrally closed domain, `S` an integral `R`-algebra and `I` an ideal of `R`. Suppose
that `S` maps to an algebra `B` which is finite locally free over a localization `A` of `R`: for
instance `A = R[f⁻¹]` and `B = S[f⁻¹]`, when `S` is finite over `R` and `S[f⁻¹]` is finite étale
over `R[f⁻¹]`. The trace of `B` over `A` then maps

* `S`, and more generally every element of `B` integral over `R`, into `R`
  (`Algebra.exists_algebraMap_eq_projectiveTrace`);
* the integral closure of `I S` into the integral closure of `I`
  (`Algebra.exists_mem_integralClosure_algebraMap_eq_projectiveTrace`);
* the radical of `I S` into the radical of `I`
  (`Algebra.exists_mem_radical_algebraMap_eq_projectiveTrace`).

In particular, if `I` is integrally closed, or radical, then the trace maps the integral closure,
respectively the radical, of `I S` into `I`. The map `R → S` may ramify, and `S` need not be a
domain, reduced or flat over `R`. For the reduced boundary of a normal space these statements bound
the traces of functions vanishing on the boundary, along a finite map which is étale only over the
interior.

The same statements hold for the trace of a finite-dimensional algebra over the fraction field `K`
of `R`, and the general case reduces to this one by base change. There the trace of `x` is the sum
of the characteristic roots of `x` in an algebraic closure `Ω` of `K`. Each root `y` satisfies every
polynomial equation over `R` satisfied by `x`, so it lies in the integral closure `R'` of `R` in `Ω`
and is integral over `I R'` if `x` is integral over `I`; hence so is the sum of the roots, and
`(I R')‾ ∩ R = I‾` since `R'` is integral over `R`. For the radical one uses the powers of the
roots.

## Main results

* `Algebra.exists_mem_integralClosure_algebraMap_eq_trace` and
  `Algebra.exists_mem_radical_algebraMap_eq_trace`: the trace of a finite-dimensional algebra over
  the fraction field of `R`.
* `Algebra.exists_algebraMap_eq_projectiveTrace`,
  `Algebra.exists_mem_integralClosure_algebraMap_eq_projectiveTrace` and
  `Algebra.exists_mem_radical_algebraMap_eq_projectiveTrace`: the trace of a finite locally free
  algebra over a localization of `R`.

## References

* P. Scholze, *On torsion in the cohomology of locally symmetric varieties*, Ann. of Math. (2) 182
  (2015), Lemma 4.3.2, where integral closures are treated through valuations.
-/

public section

open Polynomial
open scoped nonZeroDivisors TensorProduct

namespace Algebra

section Field

variable {R K L : Type*} [CommRing R] [IsIntegrallyClosed R] [Field K] [Algebra R K]
  [IsFractionRing R K] [CommRing L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
  [FiniteDimensional K L]

/-- Let `x` be integral over `R` and let `J` be an ideal of the integral closure `R'` of `R` in an
algebraic closure of `K`. If `J` contains every `y ∈ R'` satisfying all polynomial equations over
`R` satisfied by `x`, then the trace of `x` is an element of `R` lying in `J`. -/
private theorem exists_algebraMap_mem_and_algebraMap_eq_trace {x : L} (hx : IsIntegral R x)
    (J : Ideal (integralClosure R (AlgebraicClosure K)))
    (hJ : ∀ y : integralClosure R (AlgebraicClosure K),
      (∀ p : R[X], aeval x p = 0 → aeval y p = 0) → y ∈ J) :
    ∃ r : R, algebraMap R _ r ∈ J ∧ algebraMap R K r = trace K L x := by
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_trace_lmul (K := K) hx)
  refine ⟨r, ?_, hr⟩
  let Ω := AlgebraicClosure K
  have hroot (y : Ω) (hy : y ∈ (lmul K L x).charpoly.aroots Ω) (p : R[X]) (hp : aeval x p = 0) :
      aeval y p = 0 := by
    rw [← aeval_map_algebraMap K] at hp ⊢
    exact LinearMap.aeval_eq_zero_of_mem_aroots_of_aeval_eq_zero _
      (by rw [aeval_algHom_apply, hp, map_zero]) hy
  have hmem : ∀ y ∈ (lmul K L x).charpoly.aroots Ω,
      y ∈ J.toAddSubmonoid.map (integralClosure R Ω).val.toAddMonoidHom := fun y hy ↦ by
    obtain ⟨p, hp, hpx⟩ := hx
    refine ⟨⟨y, p, hp, hroot y hy p hpx⟩, hJ _ fun q hq ↦ ?_, rfl⟩
    exact Subtype.val_injective ((Subalgebra.aeval_coe _ _ q).symm.trans (hroot y hy q hq))
  obtain ⟨z, hz, hzr⟩ := AddSubmonoid.multiset_sum_mem _ _ hmem
  rw [← LinearMap.algebraMap_trace_eq_sum_aroots_charpoly _ (IsAlgClosed.splits _), ← hr] at hzr
  have hrz : algebraMap R (integralClosure R Ω) r = z :=
    Subtype.val_injective ((IsScalarTower.algebraMap_apply R K Ω r).trans hzr.symm)
  exact hrz ▸ hz

variable {S : Type*} [CommRing S] [Algebra R S] [Algebra.IsIntegral R S]

variable (K) in
/-- **The trace maps `(I S)‾` into `I‾`.** Let `R` be an integrally closed domain with fraction
field `K`, `L` a finite-dimensional commutative `K`-algebra and `φ : S → L` a homomorphism from an
integral `R`-algebra. If `x ∈ S` is integral over `I S`, then the trace of `φ x` is an element of
`R` integral over `I`. -/
theorem exists_mem_integralClosure_algebraMap_eq_trace (φ : S →ₐ[R] L) {I : Ideal R} {x : S}
    (hx : x ∈ (I.map (algebraMap R S)).integralClosure) :
    ∃ r ∈ I.integralClosure, algebraMap R K r = trace K L (φ x) := by
  obtain ⟨p, hp, hpI, hpx⟩ := Ideal.mem_integralClosure_map_algebraMap_iff.mp hx
  have hpφ : aeval (φ x) p = 0 := by rw [aeval_algHom_apply, hpx, map_zero]
  obtain ⟨r, hr, hrx⟩ := exists_algebraMap_mem_and_algebraMap_eq_trace (K := K) ⟨p, hp, hpφ⟩
    (I.map (algebraMap R _)).integralClosure fun y hy ↦
      Ideal.mem_integralClosure_map_algebraMap_iff.mpr ⟨p, hp, hpI, hy p hpφ⟩
  have : FaithfulSMul R (integralClosure R (AlgebraicClosure K)) :=
    .tower_bot R _ (AlgebraicClosure K)
  rw [← Ideal.mem_comap, Ideal.comap_integralClosure_map_of_isIntegral] at hr
  exact ⟨r, hr, hrx⟩

variable (K) in
/-- **The trace maps `√(I S)` into `√I`.** Let `R` be an integrally closed domain with fraction
field `K`, `L` a finite-dimensional commutative `K`-algebra and `φ : S → L` a homomorphism from an
integral `R`-algebra. If `x ∈ S` lies in the radical of `I S`, then the trace of `φ x` is an element
of the radical of `I`. -/
theorem exists_mem_radical_algebraMap_eq_trace (φ : S →ₐ[R] L) {I : Ideal R} {x : S}
    (hx : x ∈ (I.map (algebraMap R S)).radical) :
    ∃ r ∈ I.radical, algebraMap R K r = trace K L (φ x) := by
  obtain ⟨n, hn⟩ := hx
  obtain ⟨p, hp, hpI, hpx⟩ :=
    Ideal.mem_integralClosure_map_algebraMap_iff.mp (Ideal.le_integralClosure _ hn)
  obtain ⟨r, hr, hrx⟩ := exists_algebraMap_mem_and_algebraMap_eq_trace (K := K)
    ((Algebra.IsIntegral.isIntegral (R := R) x).map φ)
    (I.map (algebraMap R _)).radical fun y hy ↦ by
      have hyn : aeval (y ^ n) p = 0 := by
        rw [← expand_aeval]
        exact hy _ (by rw [expand_aeval, ← map_pow, aeval_algHom_apply, hpx, map_zero])
      exact Ideal.mem_radical_of_pow_mem (Ideal.integralClosure_le_radical _
        (Ideal.mem_integralClosure_map_algebraMap_iff.mpr ⟨p, hp, hpI, hyn⟩))
  have : FaithfulSMul R (integralClosure R (AlgebraicClosure K)) :=
    .tower_bot R _ (AlgebraicClosure K)
  rw [← Ideal.mem_comap, Ideal.comap_radical_map_of_isIntegral] at hr
  exact ⟨r, hr, hrx⟩

end Field

section Localization

variable {R : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] {M : Submonoid R}
  (hM : M ≤ R⁰) {A B : Type*} [CommRing A] [Algebra R A] [IsLocalization M A] [CommRing B]
  [Algebra A B] [Module.Finite A B] [Module.Projective A B] [Algebra R B] [IsScalarTower R A B]
  {S : Type*} [CommRing S] [Algebra R S] [Algebra.IsIntegral R S]

include hM

omit [IsIntegrallyClosed R] [Algebra.IsIntegral R S] in
/-- The trace of a finite locally free algebra over a localization of `R` can be computed over the
fraction field: if the trace over the fraction field maps `x ∈ S` into `J` for every homomorphism
from `S` to a finite-dimensional algebra, then so does the trace over the localization. -/
private theorem exists_mem_algebraMap_eq_projectiveTrace (φ : S →ₐ[R] B) {J : Ideal R} {x : S}
    (h : ∀ [IsDomain A] [IsFractionRing R (FractionRing A)]
      (ψ : S →ₐ[R] FractionRing A ⊗[A] B), ∃ r ∈ J,
        algebraMap R (FractionRing A) r = trace (FractionRing A) (FractionRing A ⊗[A] B) (ψ x)) :
    ∃ r ∈ J, algebraMap R A r = projectiveTrace A B (φ x) := by
  have : IsDomain A := IsLocalization.isDomain_of_le_nonZeroDivisors A hM
  have : IsFractionRing R (FractionRing A) :=
    TauCeti.IsFractionRing.of_isLocalization_of_isFractionRing M A _ hM
  obtain ⟨r, hr, hrx⟩ := h
    (((TensorProduct.includeRight : B →ₐ[A] FractionRing A ⊗[A] B).restrictScalars R).comp φ)
  refine ⟨r, hr, IsFractionRing.injective A (FractionRing A) ?_⟩
  rw [← IsScalarTower.algebraMap_apply, hrx, ← projectiveTrace_eq_trace, AlgHom.comp_apply,
    AlgHom.restrictScalars_apply, TensorProduct.includeRight_apply, projectiveTrace_tmul, one_mul]

/-- **The trace maps `(I S)‾` into `I‾`.** Let `R` be an integrally closed domain, `A` a
localization of `R` at nonzero elements, `B` a finite locally free `A`-algebra and `φ : S → B` a
homomorphism from an integral `R`-algebra; for instance `A = R[f⁻¹]` and `B = S[f⁻¹]`. If `x ∈ S` is
integral over `I S`, then the trace of `φ x` is an element of `R` integral over `I`. In particular
it lies in `I` if `I` is integrally closed. -/
theorem exists_mem_integralClosure_algebraMap_eq_projectiveTrace (φ : S →ₐ[R] B) {I : Ideal R}
    {x : S} (hx : x ∈ (I.map (algebraMap R S)).integralClosure) :
    ∃ r ∈ I.integralClosure, algebraMap R A r = projectiveTrace A B (φ x) :=
  exists_mem_algebraMap_eq_projectiveTrace hM φ fun ψ ↦
    exists_mem_integralClosure_algebraMap_eq_trace _ ψ hx

/-- **The trace maps `√(I S)` into `√I`.** Let `R` be an integrally closed domain, `A` a
localization of `R` at nonzero elements, `B` a finite locally free `A`-algebra and `φ : S → B` a
homomorphism from an integral `R`-algebra; for instance `A = R[f⁻¹]` and `B = S[f⁻¹]`. If `x ∈ S`
lies in the radical of `I S`, then the trace of `φ x` is an element of the radical of `I`. In
particular it lies in `I` if `I` is radical. -/
theorem exists_mem_radical_algebraMap_eq_projectiveTrace (φ : S →ₐ[R] B) {I : Ideal R} {x : S}
    (hx : x ∈ (I.map (algebraMap R S)).radical) :
    ∃ r ∈ I.radical, algebraMap R A r = projectiveTrace A B (φ x) :=
  exists_mem_algebraMap_eq_projectiveTrace hM φ fun ψ ↦
    exists_mem_radical_algebraMap_eq_trace _ ψ hx

/-- **The trace maps integral elements into `R`.** Let `R` be an integrally closed domain, `A` a
localization of `R` at nonzero elements and `B` a finite locally free `A`-algebra. The trace of an
element of `B` integral over `R` is an element of `R`. In particular, for `A = R[f⁻¹]` and
`B = S[f⁻¹]` with `S` an integral `R`-algebra, the trace maps `S` into `R`. -/
theorem exists_algebraMap_eq_projectiveTrace {b : B} (hb : IsIntegral R b) :
    ∃ r : R, algebraMap R A r = projectiveTrace A B b := by
  obtain ⟨r, -, h⟩ := exists_mem_radical_algebraMap_eq_projectiveTrace hM (A := A)
    (integralClosure R B).val (I := ⊤) (x := ⟨b, hb⟩) (by simp [Ideal.map_top, Ideal.radical_top])
  exact ⟨r, h⟩

end Localization

end Algebra
