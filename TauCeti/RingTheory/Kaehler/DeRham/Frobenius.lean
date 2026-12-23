/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import TauCeti.RingTheory.Kaehler.DeRham.Basic
import TauCeti.RingTheory.Derivation.Basic

/-!
# `p`-th power linearity of the algebraic de Rham differential

For any `[CharP S p]`, the exterior derivative `TauCeti.KaehlerDeRham.extDeriv R S` on
`ExteriorAlgebra S Ω[S⁄R]` commutes with scalar multiplication by `p`-th powers:

`extDeriv R S (s ^ p • ω) = s ^ p • extDeriv R S ω`.

In prime characteristic `p` (`[Fact p.Prime] [CharP S p]`), `frobenius S p` is a ring
endomorphism of `S`, so `extDeriv R S` is linear after restricting scalars along `frobenius S p`;
this is the affine foundation for the `𝒪_{X^{(p)}}`-linearity of the differential of
`F_{X/S,*} Ω^•_{X/S}` ([Kat72, (2.0.2)], [SP, Tag 0FW2]).

## Main results

* `TauCeti.KaehlerDeRham.extDeriv_pow_char_smul`:
  `extDeriv R S (s ^ p • ω) = s ^ p • extDeriv R S ω` for any `p` with `[CharP S p]`.

## References

* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), (2.0.2).
* The Stacks Project, Tag 0FW2.
-/

public section

open scoped KaehlerDifferential

namespace TauCeti.KaehlerDeRham

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- In characteristic `p`, `extDeriv R S` commutes with scalar multiplication by `s ^ p`. -/
theorem extDeriv_pow_char_smul (p : ℕ) [CharP S p] (s : S) (ω : ExteriorAlgebra S Ω[S⁄R]) :
    extDeriv R S (s ^ p • ω) = s ^ p • extDeriv R S ω := by
  rw [extDeriv_smul,
    (KaehlerDifferential.D R S).map_pow_eq_zero_of_natCast_eq_zero (CharP.cast_eq_zero S p),
    map_zero, zero_mul, zero_add]

end TauCeti.KaehlerDeRham
