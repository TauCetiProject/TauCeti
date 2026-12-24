/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Isocrystal.DecentBasis.BlockSlopes
public import TauCeti.RingTheory.LaurentSeries.CoefficientFrobenius
import Mathlib.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.PowerSeries.Adic.Complete
import TauCeti.RingTheory.PowerSeries.ResidueField

/-!
# The Dieudonné–Manin classification over `k((X))`

Let `k` be an algebraically closed field of characteristic `p`, and let `σ` be the automorphism of
`k((X))` which fixes `X` and raises each coefficient to the power `p ^ f`, with `f ≠ 0`. It
restricts to the complete discrete valuation ring `k⟦X⟧` and lifts the `p ^ f`-power map of the
residue field `k`. So the general result of `TauCeti.RingTheory.Isocrystal.DecentBasis.BlockSlopes`
applies: every injective `σ`-semilinear endomorphism of a finite-dimensional `k((X))`-vector space
is a direct sum of blocks `D(s, r)` with `s` and `r` coprime, and the multiset of their slopes is
unique.

## Main results

* `TauCeti.LaurentSeries.existsUnique_hasBlockSlopes`: the classification over `k((X))`.
-/

public section

open Function
open scoped LaurentSeries PowerSeries

namespace TauCeti.LaurentSeries

/-- **The Dieudonné–Manin classification over `k((X))`.** Let `k` be algebraically closed of
characteristic `p`, and let `f ≠ 0`. Every injective endomorphism of a finite-dimensional
`k((X))`-vector space which is semilinear for the `p ^ f`-power Frobenius on coefficients is a
direct sum of blocks `D(s, r)` with `s` and `r` coprime, with respect to `X`, and the multiset of
the slopes `s / r` is unique. -/
theorem existsUnique_hasBlockSlopes {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
    [IsAlgClosed k] {f : ℕ} (hf : f ≠ 0) {V : Type*} [AddCommGroup V] [Module k⸨X⸩ V]
    [FiniteDimensional k⸨X⸩ V]
    {Φ : V →ₛₗ[(coefficientFrobenius (k := k) p f : k⸨X⸩ →+* k⸨X⸩)] V} (hΦ : Injective Φ) :
    ∃! S : Multiset ℚ, Φ.HasBlockSlopes (HahnSeries.single 1 1) S := by
  have hσ (x : k⟦X⟧) : (coefficientFrobenius (k := k) p f : k⸨X⸩ →+* k⸨X⸩)
      (algebraMap k⟦X⟧ k⸨X⸩ x) =
        algebraMap k⟦X⟧ k⸨X⸩ (PowerSeries.map (iterateFrobenius k p f) x) :=
    coefficientFrobenius_algebraMap p f x
  simpa only [LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_X] using
    LinearMap.existsUnique_hasBlockSlopes hσ hf (PowerSeries.residue_map_iterateFrobenius p f)
      PowerSeries.irreducible_X (PowerSeries.map_X _) hΦ

end TauCeti.LaurentSeries
