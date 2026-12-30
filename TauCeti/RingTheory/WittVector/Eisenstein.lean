/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing
public import TauCeti.RingTheory.WittVector.ResidueAlgebra

import TauCeti.RingTheory.DiscreteValuationRing.TotallyRamified
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient
import TauCeti.RingTheory.WittVector.TotallyRamified

/-!
# Discrete valuation rings of mixed characteristic over the Witt vectors

Let `k` be a perfect field of characteristic `p`, and let `A` be a discrete valuation ring in which
`p ≠ 0`, with a local ring homomorphism `W(k) → A` such that `W(k)` maps onto the residue field of
`A`. Then `W(k) → A` is injective, so `A` is totally ramified over `W(k)`, and the results of
`TauCeti.RingTheory.DiscreteValuationRing.TotallyRamified` apply. This file states them with the
uniformizer `p` of `W(k)`. Let `π` be a uniformizer of `A` and `e` the ramification index.

## Main definitions

* `TauCeti.WittVector.uniformizerResidueBasis`: the basis `1, π, …, π ^ (e - 1)` of `A / p`
  over `k`.

## Main results

* `TauCeti.WittVector.exists_minpoly_eq_X_pow_add_C_natCast_mul`: the minimal polynomial of `π`
  over `W(k)` is `X ^ e + p θ`, with `θ(π)` a unit and `π ^ e = -p θ(π)`.

## References

* L. Hesselholt and I. Madsen, *On the K-theory of local fields*, Ann. of Math. 158 (2003),
  §2.2, equation (2.2.1).
-/

public section

noncomputable section

open IsLocalRing Module Polynomial

namespace TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
variable {A : Type*} [CommRing A] [Algebra (WittVector p k) A] [IsDomain A]
  [_root_.IsDiscreteValuationRing A]
  [IsLocalHom (algebraMap (WittVector p k) A)] (hp : (p : A) ≠ 0)
  (hres : Function.Surjective (algebraMap (ResidueField (WittVector p k)) (ResidueField A)))
  {π : A} (hπ : Irreducible π)

include hp hres hπ in
/-- **The Eisenstein polynomial of a uniformizer over `W(k)`.** Let `A` be a discrete valuation ring
in which `p ≠ 0`, let `W(k)` map onto its residue field, let `π` be a uniformizer and `e` the
ramification index of `A` over `W(k)`. Then the minimal polynomial of `π` over `W(k)` is
`φ = X ^ e + p θ` with `deg θ < e` and `θ(0)` a unit, `π ^ e = -p θ(π)` with `θ(π)` a unit, and
`π φ'(π) = p (π θ'(π) - e θ(π))`. -/
theorem exists_minpoly_eq_X_pow_add_C_natCast_mul :
    ∃ θ : (WittVector p k)[X],
      minpoly (WittVector p k) π =
        X ^ (maximalIdeal A).ramificationIdx (WittVector p k) + C (p : WittVector p k) * θ ∧
      θ.degree < (maximalIdeal A).ramificationIdx (WittVector p k) ∧ IsUnit (θ.coeff 0) ∧
      IsUnit (aeval π θ) ∧
      π ^ (maximalIdeal A).ramificationIdx (WittVector p k) = -(p * aeval π θ) ∧
      π * aeval π (derivative (minpoly (WittVector p k) π)) = p * (π * aeval π (derivative θ) -
        (maximalIdeal A).ramificationIdx (WittVector p k) * aeval π θ) := by
  have := moduleFinite_of_surjective_algebraMap_residueField hp
    (surjective_algebraMap_residueField_iff.1 hres)
  simpa using IsDiscreteValuationRing.exists_minpoly_eq_X_pow_add_C_mul hres hπ
    (_root_.WittVector.irreducible p)

attribute [local instance] residueAlgebra

/-- **The basis of `A / p` attached to a uniformizer.** Let `A` be a discrete valuation ring in
which `p ≠ 0`, let `W(k)` map onto its residue field, let `π` be a uniformizer and `e` the
ramification index of `A` over `W(k)`. Then the classes of `1, π, …, π ^ (e - 1)` form a basis of
`A / p` over `k`, which acts through `TauCeti.WittVector.residueAlgebra`. -/
def uniformizerResidueBasis :
    Basis (Fin ((maximalIdeal A).ramificationIdx (WittVector p k))) k (ModP A p) :=
  haveI := moduleFinite_of_surjective_algebraMap_residueField hp
    (surjective_algebraMap_residueField_iff.1 hres)
  ((IsDiscreteValuationRing.powerBasisOfIrreducible hres hπ).basis.reindex
    (finCongr (IsDiscreteValuationRing.powerBasisOfIrreducible_dim hres hπ))).residueWittVector

@[simp]
theorem uniformizerResidueBasis_apply
    (i : Fin ((maximalIdeal A).ramificationIdx (WittVector p k))) :
    uniformizerResidueBasis hp hres hπ i = Ideal.Quotient.mk _ (π ^ (i : ℕ)) := by
  simp [uniformizerResidueBasis]

end TauCeti.WittVector
