/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Trace.Defs
public import TauCeti.RingTheory.PowerSeries.Frobenius.Basis
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.RingTheory.NormTrace.Evaluation
public import TauCeti.RingTheory.PowerSeries.Translation
import TauCeti.RingTheory.PowerSeries.Frobenius.Continuity

/-!
# Coleman norm and trace at the division points

Let p be prime and regular in the p-adically complete coefficient ring. Extend coefficients
continuously to a complete Hausdorff linearly topologized domain with a primitive p-th root
ζ and topologically nilpotent ζ − 1. After Frobenius substitution and coefficient extension,
the norm and trace are the product and sum of the p translates.
See Coleman, *Division Values in Local Fields*, Theorem 11,
and Rodrigues Jacinto and Williams, *An introduction to p-adic L-functions*, Lemma 10.8.
The Vandermonde formulas specialize `Module.Basis.map_norm_eq_prod_of_det_mem_nonZeroDivisors`
and `Module.Basis.map_trace_eq_sum_of_det_mem_nonZeroDivisors` without inverting p.
-/

public section

open scoped PowerSeries.WithPiTopology
namespace PowerSeries
variable {R S : Type*} [CommRing R] [CommRing S] (p : ℕ) [Fact p.Prime]
  [IsAdicComplete (Ideal.span {(p : R)}) R]
  (hp : IsSMulRegular R (p : R))
local notation "N" => @Algebra.norm R⟦X⟧ R⟦X⟧ _ _ (frobeniusAlgebra R p)
local notation "τ" => @Algebra.trace R⟦X⟧ R⟦X⟧ _ _ (frobeniusAlgebra R p)

private theorem vandermonde_apply_frobeniusBasis (t : Fin p → R⟦X⟧ →+* S) (i j : Fin p) :
    Matrix.vandermonde (fun k ↦ t k (1 + X)) i j = t i (frobeniusBasis R p hp j) := by
  rw [Matrix.vandermonde_apply, frobeniusBasis_apply, map_pow]

include hp in
/-- Maps agreeing on all Frobenius scalars with distinct images of `1 + X` split the norm. -/
theorem map_norm_frobeniusAlgebra_eq_prod [IsDomain S] (g : R⟦X⟧ →+* S)
    (t : Fin p → R⟦X⟧ →+* S) (ht : ∀ i a, t i (frobeniusSubst R p a) = g a)
    (hinj : Function.Injective fun i ↦ t i (1 + X)) (f : R⟦X⟧) : g (N f) = ∏ i, t i f := by
  let := frobeniusAlgebra R p
  refine (frobeniusBasis R p hp).map_norm_eq_prod_of_det_mem_nonZeroDivisors g t ?_
    (vandermonde_apply_frobeniusBasis p hp t)
    (mem_nonZeroDivisors_of_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hinj)) f
  intro i a
  rw [algebraMap_frobeniusAlgebra_apply, ht]

include hp in
/-- Maps agreeing on all Frobenius scalars with distinct images of `1 + X` split the trace. -/
theorem map_trace_frobeniusAlgebra_eq_sum [IsDomain S] (g : R⟦X⟧ →+* S)
    (t : Fin p → R⟦X⟧ →+* S) (ht : ∀ i a, t i (frobeniusSubst R p a) = g a)
    (hinj : Function.Injective fun i ↦ t i (1 + X)) (f : R⟦X⟧) : g (τ f) = ∑ i, t i f := by
  let := frobeniusAlgebra R p
  refine (frobeniusBasis R p hp).map_trace_eq_sum_of_det_mem_nonZeroDivisors g t ?_
    (vandermonde_apply_frobeniusBasis p hp t)
    (mem_nonZeroDivisors_of_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hinj)) f
  intro i a
  rw [algebraMap_frobeniusAlgebra_apply, ht]

end PowerSeries

open PowerSeries
variable {R S : Type*} [CommRing R] [CommRing S] [UniformSpace R] [IsUniformAddGroup R]
  [IsTopologicalRing R] [UniformSpace S] [IsUniformAddGroup S] [CompleteSpace S]
  [T2Space S] [IsTopologicalRing S] [IsLinearTopology S S]
variable {ι : R →+* S} (hι : Continuous ι) {ζ : S} (hz : HasEval (ζ - 1)) {p : ℕ} in
/-- The translations by `p`-th roots agree on Frobenius scalars. -/
@[simp] theorem PowerSeries.cyclotomicTranslate_frobeniusSubst (i : ℕ)
    (hi : (ζ ^ i) ^ p = 1) (f : R⟦X⟧) :
    cyclotomicTranslate hι hz i (frobeniusSubst R p f) = map ι (frobeniusSubst R p f) := by
  have hm : Continuous (map ι) := WithPiTopology.continuous_map hι
  refine map_frobeniusSubst_eq_of_continuous_of_eqOn_C_of_one_add_X_pow p
    (t := cyclotomicTranslate hι hz i)
    (g := (map ι).comp (frobeniusSubst R p).toRingHom)
    (continuous_cyclotomicTranslate hι hz i) (hm.comp (continuous_frobeniusSubst p)) ?_ ?_ f
  · intro a
    simp
  · have hc : ((C ζ : S⟦X⟧) ^ i) ^ p = 1 := by rw [← map_pow, ← map_pow, hi, map_one]
    simp [mul_pow, hc]

variable [IsDomain S] {p : ℕ} {ζ : S} {ι : R →+* S}
  [Fact p.Prime] [IsAdicComplete (Ideal.span {(p : R)}) R]
  (hp : IsSMulRegular R (p : R))
include hp

/-- For primitive `ζ` of order `p` with `ζ - 1` topologically nilpotent, substitution and
continuous coefficient extension send the norm to the product of the `p` translates. -/
theorem IsPrimitiveRoot.map_frobeniusSubst_norm_eq_prod_cyclotomicTranslate
    (h : IsPrimitiveRoot ζ p) (hι : Continuous ι) (hz : HasEval (ζ - 1)) (f : R⟦X⟧) :
    map ι (frobeniusSubst R p (@Algebra.norm R⟦X⟧ R⟦X⟧ _ _ (frobeniusAlgebra R p) f)) =
      ∏ i : Fin p, cyclotomicTranslate hι hz i f :=
  map_norm_frobeniusAlgebra_eq_prod p hp ((map ι).comp (frobeniusSubst R p).toRingHom)
    (fun i ↦ cyclotomicTranslate hι hz i) (fun i ↦
      cyclotomicTranslate_frobeniusSubst hι hz i (by rw [pow_right_comm, h.pow_eq_one, one_pow]))
    (h.cyclotomicTranslate_one_add_X_injective hι hz) f

/-- For primitive `ζ` of order `p` with `ζ - 1` topologically nilpotent, substitution and
continuous coefficient extension send the trace to the sum of the `p` translates. -/
theorem IsPrimitiveRoot.map_frobeniusSubst_trace_eq_sum_cyclotomicTranslate
    (h : IsPrimitiveRoot ζ p) (hι : Continuous ι) (hz : HasEval (ζ - 1)) (f : R⟦X⟧) :
    map ι (frobeniusSubst R p (@Algebra.trace R⟦X⟧ R⟦X⟧ _ _ (frobeniusAlgebra R p) f)) =
      ∑ i : Fin p, cyclotomicTranslate hι hz i f :=
  map_trace_frobeniusAlgebra_eq_sum p hp ((map ι).comp (frobeniusSubst R p).toRingHom)
    (fun i ↦ cyclotomicTranslate hι hz i) (fun i ↦
      cyclotomicTranslate_frobeniusSubst hι hz i (by rw [pow_right_comm, h.pow_eq_one, one_pow]))
    (h.cyclotomicTranslate_one_add_X_injective hι hz) f
