/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RamificationInertia.Ramification
public import TauCeti.RingTheory.WittVector.ResidueAlgebra

import TauCeti.RingTheory.DiscreteValuationRing.TotallyRamified
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient
import TauCeti.RingTheory.WittVector.Complete
import TauCeti.RingTheory.WittVector.Units

/-!
# Discrete valuation rings of mixed characteristic over the Witt vectors

Let `k` be a perfect field of characteristic `p`, and let `A` be a discrete valuation ring in which
`p ≠ 0`, with a ring homomorphism `W(k) → A` such that `W(k)` maps onto the residue field of `A`.
Then `W(k) → A` is local and injective, so `A` is totally ramified over `W(k)`, and the results of
`TauCeti.RingTheory.DiscreteValuationRing.TotallyRamified` apply. This file states them with the
uniformizer `p` of `W(k)`. Let `π` be a uniformizer of `A` and `e` the ramification index.

## Main definitions

* `WittVector.uniformizerResidueBasis`: the basis `1, π, …, π ^ (e - 1)` of `A / p` over `k`.

## Main results

* `WittVector.exists_minpoly_eq_X_pow_add_C_natCast_mul`: the minimal polynomial of `π` over `W(k)`
  is `X ^ e + p θ`, with `θ(π)` a unit and `π ^ e = -p θ(π)`.

## References

* L. Hesselholt and I. Madsen, *On the K-theory of local fields*, Ann. of Math. 158 (2003),
  §2.2, equation (2.2.1).
-/

public section

noncomputable section

open IsLocalRing Module Polynomial

namespace WittVector

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
variable {A : Type*} [CommRing A] [Algebra (WittVector p k) A]

/-- If `W(k)` maps onto the residue field of a local ring `A`, then `W(k) → A` is local. -/
theorem isLocalHom_algebraMap_of_surjective_residueField [IsLocalRing A]
    (hres : Function.Surjective (algebraMap (WittVector p k) (ResidueField A))) :
    IsLocalHom (algebraMap (WittVector p k) A) := by
  rw [IsScalarTower.algebraMap_eq _ A (ResidueField A)] at hres
  have := IsLocalHom.of_surjective _ hres
  exact isLocalHom_of_comp _ (algebraMap A (ResidueField A))

/-- If `p ≠ 0` in a reduced `W(k)`-algebra `A`, then `W(k) → A` is injective. -/
theorem faithfulSMul_of_natCast_ne_zero [IsReduced A] (hp : (p : A) ≠ 0) :
    FaithfulSMul (WittVector p k) A :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (RingHom.injective_of_not_isNilpotent_natCast _ (isNilpotent_iff_eq_zero.not.mpr hp))

variable [IsDomain A] [IsDiscreteValuationRing A] (hp : (p : A) ≠ 0)
  (hres : Function.Surjective (algebraMap (WittVector p k) (ResidueField A)))
  {π : A} (hπ : Irreducible π)

include hp hres hπ in
/-- **The Eisenstein polynomial of a uniformizer over `W(k)`.** Let `A` be a discrete valuation ring
in which `p ≠ 0`, let `W(k)` map onto its residue field, let `π` be a uniformizer and `e` the
ramification index of `A` over `W(k)`. Then the minimal polynomial of `π` over `W(k)` is
`X ^ e + p θ` with `deg θ < e` and `θ(0)` a unit, and `π ^ e = -p θ(π)` with `θ(π)` a unit. -/
theorem exists_minpoly_eq_X_pow_add_C_natCast_mul :
    ∃ θ : (WittVector p k)[X],
      minpoly (WittVector p k) π =
        X ^ (maximalIdeal A).ramificationIdx (WittVector p k) + C (p : WittVector p k) * θ ∧
      θ.degree < (maximalIdeal A).ramificationIdx (WittVector p k) ∧ IsUnit (θ.coeff 0) ∧
      IsUnit (aeval π θ) ∧
      π ^ (maximalIdeal A).ramificationIdx (WittVector p k) = -(p * aeval π θ) := by
  have := isLocalHom_algebraMap_of_surjective_residueField hres
  have := faithfulSMul_of_natCast_ne_zero (k := k) hp
  simpa using TauCeti.IsDiscreteValuationRing.exists_minpoly_eq_X_pow_add_C_mul
    (TauCeti.surjective_algebraMap_residueField_iff.mpr hres) hπ (WittVector.irreducible p)

attribute [local instance] residueAlgebra

/-- **The basis of `A / p` attached to a uniformizer.** Let `A` be a discrete valuation ring in
which `p ≠ 0`, let `W(k)` map onto its residue field, let `π` be a uniformizer and `e` the
ramification index of `A` over `W(k)`. Then the classes of `1, π, …, π ^ (e - 1)` form a basis of `A / p` over
`k`, which acts through `WittVector.residueAlgebra`. -/
def uniformizerResidueBasis :
    Basis (Fin ((maximalIdeal A).ramificationIdx (WittVector p k))) k (ModP A p) :=
  haveI := isLocalHom_algebraMap_of_surjective_residueField hres
  haveI := faithfulSMul_of_natCast_ne_zero (k := k) hp
  have hres' := TauCeti.surjective_algebraMap_residueField_iff.mpr hres
  residueBasis ((TauCeti.IsDiscreteValuationRing.powerBasisOfIrreducible hres' hπ).basis.reindex
    (finCongr (TauCeti.IsDiscreteValuationRing.powerBasisOfIrreducible_dim hres' hπ)))

@[simp]
theorem uniformizerResidueBasis_apply
    (i : Fin ((maximalIdeal A).ramificationIdx (WittVector p k))) :
    uniformizerResidueBasis hp hres hπ i = Ideal.Quotient.mk _ (π ^ (i : ℕ)) := by
  simp [uniformizerResidueBasis]

end WittVector
