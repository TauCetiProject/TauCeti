/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.PicardGroup
public import TauCeti.RingTheory.IntegralOrder.Basic
import TauCeti.RingTheory.Finiteness.Cardinality
import TauCeti.RingTheory.Ideal.Extended
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.PicardGroup.Conductor

/-!
# Finiteness of the Picard group of an order

Let `R` be a domain with finite quotients, for instance `ℤ` or the ring of integers of a number
field, with fraction field `F`, and let `Λ` be an `R`-order in a commutative `F`-algebra `E`
whose maximal order `𝓞_E`, the integral closure of `R` in `E`, is a finite `R`-module. If the
Picard group of `𝓞_E` is finite, so is the Picard group of `Λ`.

The proof does not compute the kernel of `Pic Λ → Pic 𝓞_E`; it bounds it. Some nonzero `r ∈ R`
multiplies `𝓞_E` into `Λ` (`TauCeti.IntegralOrder.IsOrder.colon_integralClosure_ne_bot`), so the
ideal `r 𝓞_E` of `𝓞_E` lies in `Λ`, and it has finite index as `R ⧸ r` is finite. Every
invertible `Λ`-submodule of `𝓞_E` contains it, so the kernel of `Pic Λ → Pic 𝓞_E` is finite
(`CommRing.finite_relPic_of_finite_quotient`).

## Main results

* `TauCeti.IntegralOrder.IsOrder.finite_pic_of_finite_pic_integralClosure`: an order whose
  maximal order has finite Picard group has finite Picard group.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter I, §12 (orders, the conductor and the Picard
  group).
-/

public section

open CommRing

namespace TauCeti.IntegralOrder.IsOrder

variable {R F E : Type*} [CommRing R] [Field F] [Algebra R F] [IsFractionRing R F] [CommRing E]
  [Algebra F E] [Algebra R E] [IsScalarTower R F E] {Λ : Subalgebra R E}

/-- **Finiteness of the Picard group of an order.** Over a ring `R` with finite quotients and
fraction field `F`, if the integral closure `𝓞_E` of `R` in `E` is a finite `R`-module with finite
Picard group, then the Picard group of every `R`-order `Λ` of `E` is finite. -/
theorem finite_pic_of_finite_pic_integralClosure [Ring.HasFiniteQuotients R]
    [Module.Finite R (integralClosure R E)] [Finite (Pic (integralClosure R E))]
    (hΛ : IsOrder F Λ) : Finite (Pic Λ) := by
  have hle := hΛ.le_integralClosure
  let _ : Algebra Λ (integralClosure R E) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have : FaithfulSMul Λ (integralClosure R E) := Subalgebra.inclusion.faithfulSMul hle
  -- a nonzero `r ∈ R` with `r 𝓞_E ⊆ Λ`
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hΛ.colon_integralClosure_ne_bot
  let 𝔠 : Ideal (integralClosure R E) := (Ideal.span {r}).map (algebraMap R _)
  have h𝔠 : 𝔠.restrictScalars Λ ≤ 1 := by
    intro x hx
    obtain ⟨y, rfl⟩ := (Ideal.mem_map_span_singleton (algebraMap R _)).mp hx
    refine Submodule.mem_one.2
      ⟨⟨r • (y : E), Submodule.mem_colon.1 hr _ y.property⟩, Subtype.ext ?_⟩
    simp [RingHom.algebraMap_toAlgebra, Algebra.smul_def, mul_comm]
  -- `𝓞_E ⧸ r 𝓞_E` is finite, being a finitely generated module over the finite ring `R ⧸ r`
  have : Finite (R ⧸ Ideal.span {r}) :=
    Ring.HasFiniteQuotients.finiteQuotient (by simpa using hr0)
  have := finite_relPic_of_finite_quotient h𝔠
  exact (MonoidHom.finite_iff_finite_ker_range (Pic.mapAlgebra Λ (integralClosure R E))).2
    ⟨this, inferInstance⟩

end TauCeti.IntegralOrder.IsOrder
