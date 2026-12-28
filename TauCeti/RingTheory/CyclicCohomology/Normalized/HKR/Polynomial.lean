/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Kaehler.Polynomial
public import TauCeti.RingTheory.CyclicCohomology.Normalized.HKR.Antisymmetrization
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.RingTheory.CyclicCohomology.Normalized.HKR.Connes
import TauCeti.RingTheory.CyclicCohomology.Normalized.HochschildHomology
import TauCeti.RingTheory.HochschildHomology.Polynomial
import TauCeti.RingTheory.Kaehler.Polynomial

/-!
# The normalized Hochschild homology of `k[X]` and Connes' operator

Let `k` be a commutative ring. The homology of the normalized Hochschild chains of `k[X]` is `k[X]`
in degree zero and `k[X] dX` in degree one, by the isomorphisms `hkrZeroEquiv` and `hkrOneEquiv` for
commutative algebras, and zero in the other degrees. The vanishing is transported from the
Hochschild complex itself (`TauCeti.isZero_hochschildHomology_polynomial`), where the
Hochschild–Kostant–Rosenberg theorem for `k[X]` is
`TauCeti.formsToHochschildCommHomology_polynomial_bijective`.

Under `HH_0(k[X]/k) ≃ k[X]` and `HH_1(k[X]/k) ≃ Ω[k[X]⁄k] ≃ k[X]`, Connes' operator
`B : HH_0 → HH_1` is the derivative `d/dX`. Its kernel therefore consists of the constant
polynomials when the additive group of `k` is torsion-free, and it is surjective when `k` contains
`ℚ`.

## Main results

* `TauCeti.normalizedHochschildChains.isZero_homology_polynomial`: `HH_n(k[X]/k) = 0` for `n ≥ 2`.
* `TauCeti.normalizedHochschildChains.hkrAntisymmetrization_polynomial_bijective`: `ε_n` is
  bijective for `k[X]`.
* `TauCeti.normalizedHochschildChains.polynomialEquiv_hkrOneEquiv_homologyB`: Connes' operator is
  the derivative.
* `TauCeti.normalizedHochschildChains.homologyB_polynomial_eq_zero_iff`: its kernel when the
  additive group of `k` is torsion-free.
* `TauCeti.normalizedHochschildChains.homologyB_polynomial_surjective`: its surjectivity when `k`
  contains `ℚ`.

## References

* J.-L. Loday, *Cyclic Homology*, §§2.3 and 3.1.
-/

public section

open CategoryTheory Function Polynomial
open scoped KaehlerDifferential

namespace TauCeti.normalizedHochschildChains

universe u

variable (k : Type u) [CommRing k]

/-- The normalized Hochschild homology of `k[X]` vanishes above degree one. -/
theorem isZero_homology_polynomial {n : ℕ} (hn : 2 ≤ n) :
    Limits.IsZero ((chainComplex k k[X]).homology n) :=
  (isZero_hochschildHomology_polynomial (k := k) k[X] hn).of_iso
    (hochschildHomologySelfIso k k[X] n).symm

/-- **The Hochschild–Kostant–Rosenberg theorem for `k[X]`**, on normalized Hochschild chains: the
antisymmetrization map `ε_n : Ωⁿ → HH_n(k[X]/k)` is bijective in every degree, over every
commutative ring `k`. -/
theorem hkrAntisymmetrization_polynomial_bijective (n : ℕ) :
    Bijective (hkrAntisymmetrization k k[X] n) := by
  obtain hn | hn := Nat.lt_or_ge n 2
  · exact hkrAntisymmetrization_bijective_of_le_one k k[X] (Nat.le_of_lt_succ hn)
  · have := KaehlerDifferential.subsingleton_exteriorPower_polynomial k hn
    have := ModuleCat.subsingleton_of_isZero (isZero_homology_polynomial k hn)
    exact ⟨injective_of_subsingleton _, surjective_to_subsingleton _⟩

/-- Under `HH₀(k[X]) ≃ k[X]` and `HH₁(k[X]) ≃ Ω[k[X]⁄k] ≃ k[X]`, Connes' operator is the
derivative. -/
theorem polynomialEquiv_hkrOneEquiv_homologyB (x : (chainComplex k k[X]).homology 0) :
    KaehlerDifferential.polynomialEquiv k (hkrOneEquiv k k[X] (homologyB k k[X] 0 x)) =
      derivative (hkrZeroEquiv k k[X] x) := by
  obtain ⟨p, rfl⟩ := (hkrZeroEquiv k k[X]).symm.surjective x
  rw [LinearEquiv.apply_symm_apply, hkrZeroEquiv_symm_apply, ← hkrAntisymmetrization_zero,
    homologyB_hkrAntisymmetrization, hkrOneEquiv_hkrAntisymmetrization,
    DeRham.oneEquiv_d_zeroEquiv_symm, KaehlerDifferential.polynomialEquiv_D]

variable {k} in
/-- If the additive group of `k` is torsion-free, the kernel of Connes' operator
`HH_0(k[X]/k) → HH_1(k[X]/k)` consists of the classes of constant polynomials. -/
theorem homologyB_polynomial_eq_zero_iff [HasUniqueDiv k] (x : (chainComplex k k[X]).homology 0) :
    homologyB k k[X] 0 x = 0 ↔ ∃ c : k, hkrZeroEquiv k k[X] x = C c := by
  rw [← (hkrOneEquiv k k[X]).map_eq_zero_iff,
    ← (KaehlerDifferential.polynomialEquiv k).map_eq_zero_iff,
    polynomialEquiv_hkrOneEquiv_homologyB]
  exact ⟨fun h ↦ ⟨_, eq_C_of_derivative_eq_zero h⟩, fun ⟨c, hc⟩ ↦ by rw [hc, derivative_C]⟩

/-- If `k` is a `ℚ≥0`-algebra, that is, if `k` contains `ℚ`, Connes' operator
`HH_0(k[X]/k) → HH_1(k[X]/k)` is surjective, since every polynomial has an antiderivative. -/
theorem homologyB_polynomial_surjective [Algebra ℚ≥0 k] :
    Surjective (homologyB k k[X] 0) := fun y ↦ by
  obtain ⟨p, hp⟩ := derivative_surjective
    (KaehlerDifferential.polynomialEquiv k (hkrOneEquiv k k[X] y))
  refine ⟨(hkrZeroEquiv k k[X]).symm p, (hkrOneEquiv k k[X]).injective <|
    (KaehlerDifferential.polynomialEquiv k).injective ?_⟩
  rw [polynomialEquiv_hkrOneEquiv_homologyB, LinearEquiv.apply_symm_apply, hp]

end TauCeti.normalizedHochschildChains
