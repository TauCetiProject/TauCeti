/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import TauCeti.RingTheory.Ideal.GoingUp
import TauCeti.RingTheory.Jacobson.Basic

/-!
# The Jacobson radical of an integral algebra

Let `A` be an integral algebra over a commutative ring `R`, for instance one that is finitely
generated as an `R`-module; `A` need not be commutative. The image of the Jacobson radical of `R`
lies in the Jacobson radical of `A` (`Ideal.map_le_ringJacobson_of_isIntegral`). If `R` is local
with maximal ideal `m` and `A` is commutative, the primes of `A` containing `m A` are its maximal
ideals, so the Jacobson radical of `A` is the radical of `m A`.

## Main results

* `TauCeti.Ring.algebraMap_mem_jacobson`: the image of an element of the Jacobson radical of `R`
  lies in the Jacobson radical of an integral `R`-algebra.
* `TauCeti.span_algebraMap_le_jacobson`: if `R` is `ϖ`-adically complete then `ϖ A` lies in the
  Jacobson radical of `A`.
* `TauCeti.Ring.radical_map_maximalIdeal_eq_jacobson`: over a local ring with maximal ideal `m`, the
  Jacobson radical of a commutative integral algebra `A` is the radical of `m A`.

## References

* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., GTM 131, Springer (2001),
  Corollary (5.9).
-/

public section

namespace TauCeti

namespace Ring

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] [Algebra.IsIntegral R A]

/-- **The radical of the base lies in the radical of an integral algebra.** If `A` is an integral
`R`-algebra, not necessarily commutative, and `r` lies in the Jacobson radical of `R`, then
`algebraMap R A r` lies in the Jacobson radical of `A`. -/
theorem algebraMap_mem_jacobson {r : R} (hr : r ∈ Ring.jacobson R) :
    algebraMap R A r ∈ Ring.jacobson A :=
  Ideal.map_le_ringJacobson_of_isIntegral le_rfl (Ideal.mem_map_of_mem _ hr)

/-- **The Jacobson radical of an integral algebra over a local ring.** Let `R` be a local ring with
maximal ideal `m` and `A` a commutative integral `R`-algebra. The Jacobson radical of `A` is the
radical of `m A`. -/
theorem radical_map_maximalIdeal_eq_jacobson (R A : Type*) [CommRing R] [IsLocalRing R]
    [CommRing A] [Algebra R A] [Algebra.IsIntegral R A] :
    ((IsLocalRing.maximalIdeal R).map (algebraMap R A)).radical = Ring.jacobson A := by
  refine le_antisymm ((Ring.isRadical_jacobson A).radical_le_iff.mpr
    (Ideal.map_le_ringJacobson_of_isIntegral (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge)) ?_
  rw [Ideal.radical_eq_sInf]
  refine le_sInf fun p ⟨hmp, hp⟩ ↦ ?_
  have hm : IsLocalRing.maximalIdeal R = p.under R :=
    (IsLocalRing.maximalIdeal.isMaximal R).eq_of_le (hp.comap _).ne_top
      (Ideal.map_le_iff_le_comap.mp hmp)
  have : (p.under R).IsMaximal := hm ▸ IsLocalRing.maximalIdeal.isMaximal R
  have : p.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_under p this
  exact Ring.jacobson_le_of_isMaximal p

end Ring

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] [Algebra.IsIntegral R A]

/-- **`ϖ A` lies in the Jacobson radical** of an integral algebra `A` over a ring that is
`ϖ`-adically complete. -/
theorem span_algebraMap_le_jacobson (ϖ : R) [IsAdicComplete (Ideal.span {ϖ}) R] :
    Ideal.span {algebraMap R A ϖ} ≤ Ring.jacobson A := by
  simpa [Ideal.map_span] using
    Ideal.map_le_ringJacobson_of_isIntegral (B := A) (IsAdicComplete.le_jacobson (Ideal.span {ϖ}))

end TauCeti
