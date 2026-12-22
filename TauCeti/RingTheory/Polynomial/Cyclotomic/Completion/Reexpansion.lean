/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Basic
public import TauCeti.RingTheory.PowerSeries.Translation

/-!
# Re-expansion at close cyclotomic roots

Let both roots lie in the same complete Hausdorff linearly topologized coefficient algebra.
If their difference is topologically nilpotent, the Taylor series of a completed element at
the second root is obtained by continuously translating the series at the first root.
In particular, evaluation at the second root is a convergent sum of Taylor coefficients at
the first root, weighted by powers of the difference.

The coordinate at the first root is `q - ζ`. Substituting
`(q - ζ') + (ζ' - ζ)` expresses this coordinate at the second root and fixes the sign
of the translation.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), §1 and the proof of Proposition 3.1.
* S. Garoufalidis, P. Scholze, C. Wheeler, and D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241v2, §1.3, equations (7)–(9).
-/

public section

open Polynomial
open scoped PowerSeries.WithPiTopology

namespace TauCeti.CycloCompletion

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
  [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [IsLinearTopology B B]
  [CompleteSpace B] [T2Space B]
  {S : Set ℕ} {m n : ℕ} {ζ ζ' : B}
  (hm : m ∈ S) (hn : n ∈ S)
  (hζ : aeval ζ (cyclotomic m R) = 0) (hζ' : aeval ζ' (cyclotomic n R) = 0)
  (hclose : PowerSeries.HasEval (ζ' - ζ))

/-- The Taylor expansion at `ζ'` is the convergent translate by `ζ' - ζ` of the
expansion at `ζ`, with both expansions taken in the common coefficient algebra `B`. -/
theorem taylorAt_reexpansion (x : CycloCompletion R S) :
    taylorAt hn ζ' hζ' x = PowerSeries.taylorAlgHom hclose (taylorAt hm ζ hζ x) := by
  refine congrFun ((denseRange_fromPoly R S).equalizer (continuous_taylorAt hn ζ' hζ')
    ((PowerSeries.continuous_taylorAlgHom hclose).comp (continuous_taylorAt hm ζ hζ)) ?_) x
  funext p
  simp only [Function.comp_apply, taylorAt_fromPoly, PowerSeries.taylorAlgHom_coe, taylor_taylor,
    sub_add_cancel]

include hclose in
/-- Every coefficient at `ζ'` is a convergent binomial sum of the coefficients at `ζ`. -/
theorem hasSum_coeff_taylorAt_reexpansion (x : CycloCompletion R S) (j : ℕ) :
    HasSum (fun i : ℕ ↦ ((i + j).choose j : B) *
      PowerSeries.coeff (i + j) (taylorAt hm ζ hζ x) * (ζ' - ζ) ^ i)
      (PowerSeries.coeff j (taylorAt hn ζ' hζ' x)) := by
  rw [taylorAt_reexpansion hm hn hζ hζ' hclose]
  exact PowerSeries.hasSum_coeff_taylorAlgHom hclose _ j

include hclose in
/-- Evaluation at `ζ'` is the sum of the Taylor series at `ζ` evaluated at
the topologically nilpotent difference `ζ' - ζ`. -/
theorem hasSum_evalRoot_reexpansion (x : CycloCompletion R S) :
    HasSum (fun i : ℕ ↦ PowerSeries.coeff i (taylorAt hm ζ hζ x) * (ζ' - ζ) ^ i)
      (evalRoot hn ζ' hζ' x) := by
  simpa only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_taylorAt] using
    hasSum_coeff_taylorAt_reexpansion hm hn hζ hζ' hclose x 0

end TauCeti.CycloCompletion
