/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Gluing
public import TauCeti.RingTheory.IntegralOrder.Basic
public import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Completion of the integral closure

For a commutative algebra `E` over the fraction field of a Dedekind domain `A` admitting an
`A`-order, the image of the integral closure in the completed algebra generates the local
integral closure over the completed integers. This identifies the reference lattice for
testing local maximality, including at split primes.

The approximation theorem `TauCeti.exists_sub_tmul_mem_baseChange_and_forall_ne` reduces the
comparison to a global element integral at one place and in the given order everywhere else.
The local monic relation bounds the powers needed there. Adding just these powers to the order
bounds all powers globally.
-/

public section

open Submodule TensorProduct IsDedekindDomain

namespace Subalgebra

open TauCeti

variable {A F E : Type*} [CommRing A] [IsDedekindDomain A] [Field F] [Algebra A F]
  [IsFractionRing A F] [Ring E] [Algebra A E]

/-- An element in the completions of a finite subalgebra away from one place is integral
if it is integral at the remaining place. -/
theorem isIntegral_of_mem_baseChange_away (O : Subalgebra A E) [Module.Finite A O]
    (v : HeightOneSpectrum A) {x : E}
    (hv : IsIntegral (v.adicCompletionIntegers F) ((1 : v.adicCompletionIntegers F) ⊗ₜ[A] x))
    (haway : ∀ w : HeightOneSpectrum A, w ≠ v →
      (1 : w.adicCompletionIntegers F) ⊗ₜ[A] x ∈ O.baseChange (w.adicCompletionIntegers F)) :
    IsIntegral A x := by
  classical
  obtain ⟨f, hf, hfx⟩ := hv
  let s := (Finset.range f.natDegree).image (x ^ ·)
  let N := O.toSubmodule ⊔ span A (s : Set E)
  have hlocal : (Algebra.adjoin (v.adicCompletionIntegers F)
      {(1 : v.adicCompletionIntegers F) ⊗ₜ[A] x}).toSubmodule ≤
      N.baseChange (v.adicCompletionIntegers F) := by
    rw [← span_range_natDegree_eq_adjoin hf (by rwa [Polynomial.aeval_def]), span_le]
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    rw [Algebra.TensorProduct.tmul_pow, one_pow]
    exact tmul_mem_baseChange_of_mem _ (mem_sup_right (subset_span (Finset.mem_image_of_mem _ hi)))
  have hA : ¬IsField A := _root_.Ring.not_isField_of_ne_of_ne v.ne_bot v.isPrime.ne_top
  have hfg : O.toSubmodule.FG := Module.Finite.iff_fg.mp inferInstance
  have hN : N.FG := hfg.sup (fg_span s.finite_toSet)
  refine IsIntegral.of_mem_of_fg (Algebra.adjoin A {x})
    (hN.of_le ?_) x
    (Algebra.self_mem_adjoin_singleton _ _)
  rw [Algebra.adjoin_eq_span, ← Submonoid.powers_eq_closure, span_le]
  rintro _ ⟨n, rfl⟩
  rw [SetLike.mem_coe, ← glueCompletions_baseChange (K := F) hA N, mem_glueCompletions]
  intro w
  rw [← one_pow n, ← Algebra.TensorProduct.tmul_pow]
  by_cases hw : w = v
  · subst w
    exact hlocal (pow_mem (Algebra.self_mem_adjoin_singleton _ _) _)
  · apply Submodule.baseChange_mono _ (le_sup_left (a := O.toSubmodule))
    rw [← Subalgebra.toSubmodule_baseChange]
    exact pow_mem (haway w hw) _

end Subalgebra

namespace TauCeti.IntegralOrder.IsOrder

variable {A F E : Type*} [CommRing A] [IsDedekindDomain A] [Field F] [Algebra A F]
  [IsFractionRing A F] [CommRing E] [Algebra A E] [Algebra F E] [IsScalarTower A F E]
  {O : Subalgebra A E}

/-- For a commutative algebra admitting an order, completing the integral closure gives
precisely the integral closure of the completed integers in the completed algebra. -/
theorem baseChange_integralClosure (hO : IsOrder F O) (v : HeightOneSpectrum A) :
    (integralClosure A E).baseChange (v.adicCompletionIntegers F) =
      integralClosure (v.adicCompletionIntegers F) (v.adicCompletionIntegers F ⊗[A] E) := by
  have hle : (integralClosure A E).baseChange (v.adicCompletionIntegers F) ≤
      integralClosure (v.adicCompletionIntegers F) (v.adicCompletionIntegers F ⊗[A] E) := by
    rw [← Subalgebra.toSubmodule.le_iff_le, Subalgebra.toSubmodule_baseChange,
      baseChange_le_iff_le_comap]
    exact fun x hx ↦ IsIntegral.tmul _ ((mem_integralClosure_iff _ _).mp hx)
  refine le_antisymm hle fun y hy ↦ ?_
  obtain ⟨x, hx, haway⟩ := exists_sub_tmul_mem_baseChange_and_forall_ne
    (N := O.toSubmodule) hO.span_eq_top v y
  simp only [← Subalgebra.toSubmodule_baseChange, Subalgebra.mem_toSubmodule] at hx haway
  have hdiff := Subalgebra.baseChange_mono _ hO.le_integralClosure hx
  have hv := sub_mem hy (hle hdiff)
  rw [sub_sub_cancel] at hv
  have := hO.finite
  have hi := O.isIntegral_of_mem_baseChange_away v ((mem_integralClosure_iff _ _).mp hv) haway
  simpa using add_mem hdiff
    (Subalgebra.tmul_mem_baseChange ((mem_integralClosure_iff _ _).mpr hi) 1)

end TauCeti.IntegralOrder.IsOrder
