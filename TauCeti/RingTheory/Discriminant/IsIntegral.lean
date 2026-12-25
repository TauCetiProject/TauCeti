/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Discriminant
public import TauCeti.RingTheory.Trace.Regular

/-!
# Integrality of discriminants in algebras over a field

Mathlib's `Algebra.discr_isIntegral` shows that the discriminant over a field `K` of a family of
elements of a finite field extension `L`, each integral over `R`, is integral over `R`. The same
holds for any commutative `K`-algebra `L`, such as an étale algebra that is a product of several
fields: every entry of the trace matrix is the trace of an integral element, which is integral by
`Algebra.isIntegral_trace_lmul`.

## Main results

* `TauCeti.Algebra.isIntegral_discr`: the discriminant of a finite family of integral elements of
  a commutative algebra over a field is integral.
-/

public section

namespace TauCeti.Algebra

/-- **The discriminant of integral elements is integral.** Let `K` be a field which is an
`R`-algebra and `L` a commutative `K`-algebra. If every member of the finite family `b` is integral
over `R`, then so is its discriminant over `K`. -/
theorem isIntegral_discr {R K L ι : Type*} [CommRing R] [Field K] [CommRing L] [Algebra K L]
    [Algebra R K] [Algebra R L] [IsScalarTower R K L] [Fintype ι] [DecidableEq ι] {b : ι → L}
    (h : ∀ i, IsIntegral R (b i)) : IsIntegral R (Algebra.discr K b) := by
  rw [Algebra.discr_def]
  refine IsIntegral.det fun i j ↦ ?_
  rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply]
  by_cases hfin : FiniteDimensional K L
  · rw [Algebra.trace_apply]
    exact Algebra.isIntegral_trace_lmul ((h i).mul (h j))
  · -- Without a finite basis the trace is Mathlib's junk value `0`.
    rw [Algebra.trace_eq_zero_of_not_exists_basis K fun ⟨_, ⟨c⟩⟩ ↦ hfin (Module.Finite.of_basis c),
      LinearMap.zero_apply]
    exact isIntegral_zero

end TauCeti.Algebra
