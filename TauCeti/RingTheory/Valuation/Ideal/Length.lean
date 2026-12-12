/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Valuation.ValuationRing
import TauCeti.LinearAlgebra.Quotient.Prod
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Length.Finiteness

/-!
# Infinite colength in a ring with totally ordered ideals

If `I` lies strictly below an ideal `J` that is not finitely generated, some principal ideal
between them already has infinite colength. Passing to the smaller ideal `I` gives infinite
colength for `I` and for every product submodule with `I` as its first factor.
-/

public section

namespace Ideal

variable {R : Type*} [CommRing R] [PreValuationRing R] {I J : Ideal R}

/-- An ideal strictly below a non-finitely generated ideal in a ring with totally ordered ideals
has infinite colength. -/
theorem length_quotient_eq_top_of_lt_of_not_fg (hle : I < J) (hJ : ¬ J.FG) :
    Module.length R (R ⧸ I) = ⊤ := by
  obtain ⟨x, hxJ, hxI⟩ := exists_mem_notMem_of_lt hle
  have hIx : I ≤ span {x} :=
    ((PreValuationRing.iff_ideal_total.mp inferInstance).total I (span {x})).resolve_right
      fun h ↦ hxI (h (subset_span (Set.mem_singleton x)))
  have hxlen := Submodule.FG.length_quotient_eq_top_of_le_of_not_fg (Submodule.fg_span_singleton x)
    ((span_singleton_le_iff_mem J).mpr hxJ) hJ
  exact top_unique (hxlen ▸ TauCeti.length_quotient_anti hIx)

/-- If `I` lies strictly below a non-finitely generated ideal, `I × Q` has infinite colength
for every submodule `Q` over the same ring. -/
theorem length_quotient_prod_eq_top_of_lt_of_not_fg {M : Type*} [AddCommGroup M] [Module R M]
    (Q : Submodule R M) (hle : I < J) (hJ : ¬ J.FG) :
    Module.length R ((R × M) ⧸ Submodule.prod I Q) = ⊤ := by
  rw [(Submodule.quotientProdEquiv I Q).length_eq, Module.length_prod,
    length_quotient_eq_top_of_lt_of_not_fg hle hJ, top_add]

end Ideal
