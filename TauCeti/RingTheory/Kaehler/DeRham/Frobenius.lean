/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Lemmas
public import TauCeti.RingTheory.Kaehler.DeRham.Basic

/-!
# `p`-th power linearity of the algebraic de Rham differential

For any `[CharP S p]`, the exterior derivative `TauCeti.KaehlerDeRham.extDeriv R S` on
`ExteriorAlgebra S Ω[S⁄R]` kills `p`-th powers `algebraMap S _ (s ^ p)` and therefore commutes
with scalar multiplication by `p`-th powers:

`extDeriv R S (s ^ p • ω) = s ^ p • extDeriv R S ω`.

In prime characteristic `p` (`[Fact p.Prime] [CharP S p]`), `frobenius S p` is a ring
endomorphism of `S`, so `extDeriv R S` is linear after restricting scalars along `frobenius S p`;
this is the affine foundation for the `𝒪_{X^{(p)}}`-linearity of the differential of
`F_{X/S,*} Ω^•_{X/S}` ([Kat72, (2.0.2)], [SP, Tag 0FW2]).

## Main results

* `TauCeti.KaehlerDeRham.extDeriv_algebraMap_pow_char`: `extDeriv R S (algebraMap S _ (s ^ p)) = 0`
  for any `p` with `[CharP S p]`.
* `TauCeti.KaehlerDeRham.extDeriv_pow_char_smul`:
  `extDeriv R S (s ^ p • ω) = s ^ p • extDeriv R S ω`.
* `TauCeti.KaehlerDeRham.extDeriv_algebraMap_pow_char_mul`:
  `extDeriv R S (algebraMap S _ (s ^ p) * ω) = algebraMap S _ (s ^ p) * extDeriv R S ω`.
* `TauCeti.KaehlerDeRham.extDeriv_frobenius_smul`: in prime characteristic `p`, `extDeriv R S` is
  linear after restricting scalars along `frobenius S p`.

## References

* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), (2.0.2).
* The Stacks Project, Tag 0FW2.
-/

public section

open scoped KaehlerDifferential

namespace TauCeti.KaehlerDeRham

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- In characteristic `p`, the exterior derivative kills every `p`-th power in `S`. -/
theorem extDeriv_algebraMap_pow_char (p : ℕ) [CharP S p] (s : S) :
    extDeriv R S (algebraMap S (ExteriorAlgebra S Ω[S⁄R]) (s ^ p)) = 0 := by
  rw [extDeriv_algebraMap, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul S p,
    CharP.cast_eq_zero S p, zero_smul, map_zero]

/-- In characteristic `p`, `extDeriv R S` commutes with scalar multiplication by `s ^ p`. -/
theorem extDeriv_pow_char_smul (p : ℕ) [CharP S p] (s : S) (ω : ExteriorAlgebra S Ω[S⁄R]) :
    extDeriv R S (s ^ p • ω) = s ^ p • extDeriv R S ω := by
  rw [extDeriv_smul, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul S p,
    CharP.cast_eq_zero S p, zero_smul, map_zero, zero_mul, zero_add]

/-- In characteristic `p`, `extDeriv R S` commutes with left multiplication by
`algebraMap S _ (s ^ p)`. -/
theorem extDeriv_algebraMap_pow_char_mul (p : ℕ) [CharP S p] (s : S)
    (ω : ExteriorAlgebra S Ω[S⁄R]) :
    extDeriv R S (algebraMap S (ExteriorAlgebra S Ω[S⁄R]) (s ^ p) * ω) =
      algebraMap S (ExteriorAlgebra S Ω[S⁄R]) (s ^ p) * extDeriv R S ω := by
  rw [← Algebra.smul_def, ← Algebra.smul_def, extDeriv_pow_char_smul p]

/-- In characteristic `p`, `extDeriv R S` commutes with right multiplication by
`algebraMap S _ (s ^ p)`. -/
theorem extDeriv_mul_algebraMap_pow_char (p : ℕ) [CharP S p] (ω : ExteriorAlgebra S Ω[S⁄R])
    (s : S) :
    extDeriv R S (ω * algebraMap S (ExteriorAlgebra S Ω[S⁄R]) (s ^ p)) =
      extDeriv R S ω * algebraMap S (ExteriorAlgebra S Ω[S⁄R]) (s ^ p) := by
  rw [extDeriv_mul, extDeriv_algebraMap_pow_char p, mul_zero, add_zero]

/-- In prime characteristic `p`, `extDeriv R S` is linear after restricting scalars along
`frobenius S p` on `ExteriorAlgebra S Ω[S⁄R]`. -/
theorem extDeriv_frobenius_smul (p : ℕ) [Fact p.Prime] [CharP S p] (s : S)
    (ω : ExteriorAlgebra S Ω[S⁄R]) :
    extDeriv R S (frobenius S p s • ω) = frobenius S p s • extDeriv R S ω :=
  extDeriv_pow_char_smul p s ω

end TauCeti.KaehlerDeRham
