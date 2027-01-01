/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.AddChar
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.Topology.Algebra.RestrictedProduct.Basic

/-!
# A finite adele is the sum of its components

Let `K` be the fraction field of a Dedekind domain `R`. A finite adele `a` of `K` is the
unconditional sum of the finite adeles `single K v (a v)` supported at one place, in the restricted
product topology (`IsDedekindDomain.FiniteAdeleRing.hasSum_single`). This is the case of the finite
adele ring of `RestrictedProduct.hasSum_single`.

It follows that a continuous additive character `ψ` of the finite adeles is the product of its local
components `ψ_v (x) = ψ (single K v x)`, as an unconditional product
(`IsDedekindDomain.FiniteAdeleRing.hasProd_localAddChar`), and as a finite product at a finite adele
`a` with `ψ_v (a_v) = 1` for almost all `v`
(`IsDedekindDomain.FiniteAdeleRing.eq_finprod_localAddChar`).
-/

public section

namespace IsDedekindDomain.FiniteAdeleRing

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- **A finite adele is the sum of its components**, each regarded as a finite adele supported at
one place. -/
theorem hasSum_single (a : FiniteAdeleRing R K) :
    HasSum (fun v ↦ single K v (a v)) a := by
  classical
  have h (v : HeightOneSpectrum R) :
      single K v (a v) = RestrictedProduct.single (fun w ↦ w.adicCompletionIntegers K) v (a v) := by
    refine FiniteAdeleRing.ext K fun w ↦ ?_
    rcases eq_or_ne w v with rfl | hw
    · exact (single_apply_self w _).trans (RestrictedProduct.single_eq_same _ w _).symm
    · exact (single_apply_of_ne hw _).trans (RestrictedProduct.single_eq_of_ne _ _ hw).symm
  rw [funext h]
  -- By definition `FiniteAdeleRing` has the addition and topology of the restricted product.
  exact RestrictedProduct.hasSum_single a

section AddChar

variable {M : Type*} [CommMonoid M] [TopologicalSpace M] {ψ : AddChar (FiniteAdeleRing R K) M}

/-- **A continuous additive character of the finite adeles is the product of its local
components**: `ψ (a) = ∏_v ψ_v (a_v)`. -/
theorem hasProd_localAddChar (hψ : Continuous ψ) (a : FiniteAdeleRing R K) :
    HasProd (fun v ↦ localAddChar ψ v (a v)) (ψ a) := by
  have h := (hψ.tendsto a).comp (hasSum_single a)
  simpa only [HasProd, Function.comp_def, AddChar.map_sum_eq_prod, localAddChar_apply] using h

/-- **The product formula for a continuous additive character as a `finprod`**:
`ψ (a) = ∏ᶠ v, ψ_v (a_v)` if `ψ_v (a_v) = 1` for almost all `v`. -/
theorem eq_finprod_localAddChar [T2Space M] (hψ : Continuous ψ) {a : FiniteAdeleRing R K}
    (ha : Function.HasFiniteMulSupport fun v ↦ localAddChar ψ v (a v)) :
    ψ a = ∏ᶠ v, localAddChar ψ v (a v) :=
  (hasProd_localAddChar hψ a).tprod_eq.symm.trans (tprod_eq_finprod ha)

end AddChar

end IsDedekindDomain.FiniteAdeleRing
