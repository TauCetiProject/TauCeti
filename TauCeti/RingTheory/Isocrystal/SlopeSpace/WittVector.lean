/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing
public import TauCeti.RingTheory.Isocrystal.SlopeSpace.Basic
import TauCeti.Algebra.Ring.Frobenius.Lift
import TauCeti.RingTheory.Isocrystal.SlopeSpace.Existence
import TauCeti.RingTheory.WittVector.Complete
import TauCeti.RingTheory.WittVector.Frobenius.Basic
import TauCeti.RingTheory.WittVector.ResidueField

/-!
# The slope decomposition over the Witt vectors

Let `k` be an algebraically closed field of characteristic `p`, let `L` be the fraction field of the
Witt vectors `W(k)`, and let `σ` be the extension to `L` of a nontrivial power of the Frobenius.
This file states the theorem of Dieudonné and Manin for `L`: the slope spaces of an injective
`σ`-semilinear endomorphism of a finite-dimensional `L`-vector space, with respect to `p`, span it.

## Main results

* `WittVector.iSup_slopeSpace_eq_top`: the slope spaces span.

## References

* M. Demazure, *Lectures on p-divisible groups*, Lecture Notes in Math. 302, Springer, 1972,
  Chapter IV.
-/

public section

namespace WittVector

/-- **The slope spaces span over the Witt vectors.** Let `k` be an algebraically closed field and
let `L` be the fraction field of `W(k)`, so `k` has characteristic `p`
(`WittVector.charP_of_noZeroDivisors`). Moreover let `σ` be the extension to `L` of
the `r`-th power of the Frobenius, `r ≠ 0`. The slope spaces with respect to `p` of an injective
`σ`-semilinear endomorphism of a finite-dimensional `L`-vector space span it. -/
theorem iSup_slopeSpace_eq_top {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [IsAlgClosed k]
    {L : Type*} [Field L] [Algebra (WittVector p k) L]
    [IsFractionRing (WittVector p k) L] {σ : L →+* L} {r : ℕ} (hr : r ≠ 0)
    (hσ : ∀ x, σ (algebraMap (WittVector p k) L x) =
      algebraMap (WittVector p k) L (((frobenius : WittVector p k →+* _) ^ r) x))
    {V : Type*} [AddCommMonoid V] [Module L V] [Module.Finite L V] {Φ : V →ₛₗ[σ] V}
    (hΦ : Function.Injective Φ) : ⨆ q, Φ.slopeSpace (p : L) q = ⊤ := by
  have := (IsFractionRing.injective (WittVector p k) L).isDomain
  have := charP_of_noZeroDivisors p k
  rw [← map_natCast (algebraMap (WittVector p k) L) p]
  exact LinearMap.iSup_slopeSpace_eq_top hσ hr
    ((IsLocalRing.residue _).map_pow_endomorphism_apply residue_frobenius r)
    (irreducible p) (map_natCast _ p) hΦ

end WittVector
