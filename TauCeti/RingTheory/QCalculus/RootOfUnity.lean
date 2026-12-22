/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.RingTheory.QCalculus.FormalProduct
import TauCeti.RingTheory.PowerSeries.PiTopology
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Formal q-Pochhammer products at roots of unity

Let `ζ` be a primitive `n`-th root of unity in an integral domain `R`, with `0 < n`. Since
`∏_{j < n} (1 - ζ ^ j y) = 1 - y ^ n`, the positive tails of the formal q-Pochhammer products
at the parameters `ζ ^ j a` multiply to a series in `X ^ n`:

$$\prod_{j<n}\ \prod_{i\ge 1}(1-\zeta^j a X^i) = \prod_{i\ge 1}(1-a^n X^{ni}).$$

This is the formal counterpart of the distribution relation
`TauCeti.prod_qTheta_pow_mul` of the analytic theta product. With `a = 1` it writes the
product of the tails `(ζ ^ j X; X)_∞` as the Euler product evaluated at `X ^ n`, which is how
root-of-unity specializations of q-products are dissected along residue classes modulo `n`.

## Main results

* `IsPrimitiveRoot.prod_formalQPochhammerTail_pow_mul`: the displayed identity, with the
  right-hand side written as `PowerSeries.expand n` of the positive tail at `a ^ n`.

## Reference

* F. G. Garvan, *New combinatorial interpretations of Ramanujan's partition congruences mod 5, 7
  and 11*, Trans. Amer. Math. Soc. 305 (1988), 47–77, §2.
-/

public section

open Finset PowerSeries
open scoped PowerSeries.WithPiTopology

namespace IsPrimitiveRoot

open TauCeti

/-- **The positive q-Pochhammer tails at the twists of a parameter by the `n`-th roots of unity
multiply to a series in `X ^ n`**: `∏_{j < n} (ζ ^ j a X; X)_∞ = (a ^ n X ^ n; X ^ n)_∞` for a
primitive `n`-th root of unity `ζ` in an integral domain. -/
theorem prod_formalQPochhammerTail_pow_mul {R : Type*} [CommRing R] [IsDomain R] {ζ : R} {n : ℕ}
    (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) (a : R) :
    ∏ j ∈ range n, formalQPochhammerTail (ζ ^ j * a) =
      expand n hn.ne' (formalQPochhammerTail (a ^ n)) := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have hC : IsPrimitiveRoot (C ζ : R⟦X⟧) n := hζ.map_of_injective C_injective
  refine (hasProd_prod fun j _ ↦ hasProd_formalQPochhammerTail (ζ ^ j * a)).unique
    (((hasProd_formalQPochhammerTail (a ^ n)).map (expand n hn.ne')
      (WithPiTopology.continuous_expand n hn.ne')).congr_fun fun i ↦ ?_)
  -- Each factor is the reciprocal cyclotomic factorization at `y = a X ^ (i + 1)`.
  have h := hC.prod_one_sub_pow_mul hn (C a * X ^ (i + 1))
  simp only [Function.comp_apply, map_sub, map_one, map_mul, expand_C, map_pow, expand_X]
  simp only [← mul_assoc] at h
  rw [h]
  ring

end IsPrimitiveRoot
