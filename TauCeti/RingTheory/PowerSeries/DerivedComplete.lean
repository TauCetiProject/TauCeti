/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module.Basic
import TauCeti.RingTheory.PowerSeries.Adic.Complete

/-!
# Derived completeness of power series rings

For an `a`-adically complete ring `A`, the power series ring `A⟦u⟧` is derived `(a, f)`-complete
for every series `f` whose constant coefficient lies in `(a)`: it is classically complete for the
ideal `(a, u)` of series with constant coefficient in `(a)`
(`PowerSeries.isAdicComplete_comap_constantCoeff`), which contains `a` and `f`. This is the
completeness condition of prisms whose ring is a power series ring, such as the Breuil–Kisin
prism `(W(k)⟦u⟧, (E))` and the `q`-de Rham prism `(ℤ_p⟦q - 1⟧, ([p]_q))` (Bhatt and Scholze,
Example 2.20).

## Main results

* `TauCeti.isDerivedComplete_powerSeries`: derived `(a, f)`-completeness of `A⟦u⟧`.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Example 2.20.
-/

public section

open scoped PowerSeries

namespace TauCeti

variable {A : Type*} [CommRing A]

/-- **`A⟦u⟧` is derived `(a, f)`-complete** for an `a`-adically complete ring `A` and every
series `f` whose constant coefficient lies in `(a)`: it is complete for the ideal `(a, u)` of
series with constant coefficient in `(a)`, which contains `a` and `f`. -/
theorem isDerivedComplete_powerSeries (a : A) [IsAdicComplete (Ideal.span {a}) A]
    {f : A⟦X⟧} (hf : PowerSeries.constantCoeff f ∈ Ideal.span {a}) :
    IsDerivedComplete (Ideal.span {PowerSeries.C a} ⊔ Ideal.span {f}) A⟦X⟧ := by
  have := PowerSeries.isAdicComplete_comap_constantCoeff (Ideal.span {a})
  refine (IsDerivedComplete.of_isAdicComplete
    (I := (Ideal.span {a}).comap PowerSeries.constantCoeff)).of_le ?_
  rw [sup_le_iff, Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_le_iff_mem,
    Ideal.mem_comap, Ideal.mem_comap, PowerSeries.constantCoeff_C]
  exact ⟨Ideal.mem_span_singleton_self _, hf⟩

end TauCeti
