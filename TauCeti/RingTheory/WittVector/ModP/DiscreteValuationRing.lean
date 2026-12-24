/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RamificationInertia.Ramification
public import TauCeti.RingTheory.WittVector.ModP.Basis

import TauCeti.RingTheory.DiscreteValuationRing.TotallyRamified
import TauCeti.RingTheory.WittVector.Complete
import TauCeti.RingTheory.WittVector.Units

/-!
# Witt vectors modulo `p` of a discrete valuation ring of mixed characteristic

Let `k` be a perfect field of characteristic `p`, and let `A` be a discrete valuation ring in which
`p ≠ 0`, with a ring homomorphism `W(k) → A` such that `W(k)` maps onto the residue field of `A`.
For example `A` can be any complete discrete valuation ring of mixed characteristic with residue
field `k`, by `TauCeti.WittVector.existsUnique_comp_eq_constantCoeff`. Let `π` be a uniformizer of
`A`, and let `e` be the absolute ramification index, so that `p` is a unit times `π ^ e`.

This file computes `W_n(A) / p` as a `k`-algebra, where `k` acts through the residue coefficient map
`ρ_n`. Writing `T(a) = [v] V(a)` for the modified Verschiebung of a unit `v` of `A`, the elements
`T^s([π] ^ i)`, for `s < n` and `i < e`, form a basis, so `W_n(A) / p` has dimension `n e`.

The unit to use is `v = θ(π)`, where `X ^ e + p θ(X)` is the minimal polynomial of `π` over `W(k)`.
Then `π ^ e = -p v`, and for odd `p` the products of basis elements are given by
`WittVector.teichmuller_pow_mul_iterate_modifiedVerschiebung`,
`WittVector.iterate_modifiedVerschiebung_mul_iterate`,
`WittVector.iterate_modifiedVerschiebung_teichmuller_pow_add` and
`TruncatedWittVector.map_truncate_iterate_modifiedVerschiebung_eq_zero`, that is by

* `[π] ^ i T^t([π] ^ j) = T^t([π] ^ (p ^ t i + j))`,
* `T^s([π] ^ i) T^t([π] ^ j) = 0` for `s, t > 0`,
* `T^s([π] ^ (e + i)) = T^(s+1)([π] ^ (p i))`, and `T^n = 0` on `W_n(A) / p`.

Moreover `T(a) = θ([π]) V(a)`, where the coefficients of `θ` act through `ρ`
(`TruncatedWittVector.modifiedVerschiebung_aeval`). This is the definition of the modified
Verschiebung used by Hesselholt and Madsen.

## Main definitions

* `TruncatedWittVector.uniformizerBasis`: the basis `T^s([π] ^ i)` of `W_n(A) / p` over `k`.

## Main results

* `TruncatedWittVector.rank_modP_eq_mul_ramificationIdx`: `W_n(A) / p` has dimension `n e`.
* `WittVector.exists_minpoly_eq_X_pow_add_C_natCast_mul`: the polynomial `θ`, with `θ(π)` a unit and
  `π ^ e = -p θ(π)`.
* `TruncatedWittVector.modifiedVerschiebung_aeval`: `T(a) = θ([π]) V(a)`.
* `TruncatedWittVector.isUnit_eval₂_residueCoeffHom`: `θ([π])` is a unit when `θ(π)` is.

## References

* L. Hesselholt and I. Madsen, *On the K-theory of local fields*, Ann. of Math. 158 (2003),
  §3.1, Proposition 3.1.5.
-/

public section

noncomputable section

open IsLocalRing Module Polynomial
open scoped nonZeroDivisors

namespace WittVector

variable {p : ℕ} [Fact p.Prime]

section DiscreteValuationRing

variable {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Algebra (WittVector p k) A]

/-- Let `A` be a discrete valuation ring in which `p ≠ 0`, and let `W(k) → A` be a ring homomorphism
such that `W(k)` maps onto the residue field of `A`. Then `W(k) → A` is local and injective. -/
private theorem isLocalHom_and_faithfulSMul (hp : (p : A) ≠ 0)
    (hres : Function.Surjective ((residue A).comp (algebraMap (WittVector p k) A))) :
    IsLocalHom (algebraMap (WittVector p k) A) ∧ FaithfulSMul (WittVector p k) A := by
  have := IsLocalHom.of_surjective _ hres
  refine ⟨isLocalHom_of_comp (algebraMap (WittVector p k) A) (residue A),
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (RingHom.injective_of_not_isNilpotent_natCast _ ?_)⟩
  rwa [isNilpotent_iff_eq_zero]

private theorem surjective_algebraMap_residueField [IsLocalHom (algebraMap (WittVector p k) A)]
    (hres : Function.Surjective ((residue A).comp (algebraMap (WittVector p k) A))) :
    Function.Surjective (algebraMap (ResidueField (WittVector p k)) (ResidueField A)) := fun x ↦ by
  obtain ⟨z, rfl⟩ := hres x
  exact ⟨residue _ z, ResidueField.algebraMap_residue z⟩

variable (hp : (p : A) ≠ 0)
  (hres : Function.Surjective ((residue A).comp (algebraMap (WittVector p k) A)))
  {π : A} (hπ : Irreducible π)
include hp hres hπ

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
  obtain ⟨_, _⟩ := isLocalHom_and_faithfulSMul hp hres
  simpa using TauCeti.IsDiscreteValuationRing.exists_minpoly_eq_X_pow_add_C_mul
    (surjective_algebraMap_residueField hres) hπ (WittVector.irreducible p)

/-- The classes of `1, π, …, π ^ (e - 1)` form a basis of `A / p` over `k`. -/
private theorem exists_basis_modP :
    letI := residueAlgebra (p := p) A k
    ∃ b : Basis (Fin ((maximalIdeal A).ramificationIdx (WittVector p k))) k (ModP A p),
      ∀ i, b i = Ideal.Quotient.mk _ (π ^ (i : ℕ)) := by
  obtain ⟨_, _⟩ := isLocalHom_and_faithfulSMul hp hres
  have hres' := surjective_algebraMap_residueField hres
  exact ⟨residueBasis
    ((TauCeti.IsDiscreteValuationRing.powerBasisOfIrreducible hres' hπ).basis.reindex
      (finCongr (TauCeti.IsDiscreteValuationRing.powerBasisOfIrreducible_dim hres' hπ))),
    fun i ↦ by simp⟩

end DiscreteValuationRing

end WittVector

namespace TruncatedWittVector

variable {p : ℕ} [Fact p.Prime]

section EisensteinUnit

variable {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p]
variable {R : Type*} [CommRing R] [Algebra (WittVector p k) R]

attribute [local instance] WittVector.residueAlgebra

/-- The element `θ([π])` of `W_(n+1)(R) / p`, for a polynomial `θ` over `W(k)` whose coefficients
act through the residue coefficient map, has zeroth coordinate `θ(π)`. -/
theorem constantCoeffModP_eval₂_residueCoeffHom (n : ℕ) (θ : (WittVector p k)[X]) (π : R) :
    constantCoeffModP n (θ.eval₂ ((residueCoeffHom p R k (n + 1)).comp WittVector.constantCoeff)
      (Ideal.Quotient.mk _ (teichmuller p (n + 1) π))) = Ideal.Quotient.mk _ (aeval π θ) := by
  rw [hom_eval₂, aeval_def, hom_eval₂, constantCoeffModP_mk, teichmuller_coeff,
    ite_eq_left (Fin.val_zero _)]
  congr 1
  ext z
  simp [WittVector.constantCoeff_apply, WittVector.algebraMap_residueAlgebra_coeff_zero]

/-- **The modified Verschiebung of an Eisenstein polynomial**: for `v = θ(π)`, the modified
Verschiebung is `T(a) = θ([π]) V(a)`, where the coefficients of the polynomial `θ` over `W(k)` act
through the residue coefficient map. -/
theorem modifiedVerschiebung_aeval (n : ℕ) (θ : (WittVector p k)[X]) (π : R)
    (a : ModP (TruncatedWittVector p n R) p) :
    modifiedVerschiebung (aeval π θ) n a =
      θ.eval₂ ((residueCoeffHom p R k (n + 1)).comp WittVector.constantCoeff)
        (Ideal.Quotient.mk _ (teichmuller p (n + 1) π)) * verschiebungModP n a :=
  modifiedVerschiebung_eq_mul (constantCoeffModP_eval₂_residueCoeffHom n θ π) a

/-- If `θ(π)` is a unit of `R`, then `θ([π])` is a unit of `W_(n+1)(R) / p`. -/
theorem isUnit_eval₂_residueCoeffHom (n : ℕ) {θ : (WittVector p k)[X]} {π : R}
    (h : IsUnit (aeval π θ)) :
    IsUnit (θ.eval₂ ((residueCoeffHom p R k (n + 1)).comp WittVector.constantCoeff)
      (Ideal.Quotient.mk _ (teichmuller p (n + 1) π))) := by
  rw [isUnit_iff_isUnit_constantCoeffModP, constantCoeffModP_eval₂_residueCoeffHom]
  exact h.map _

end EisensteinUnit

section DiscreteValuationRing

variable {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Algebra (WittVector p k) A]

attribute [local instance] WittVector.residueAlgebra residueCoeffAlgebra

variable (hp : (p : A) ≠ 0)
  (hres : Function.Surjective ((residue A).comp (algebraMap (WittVector p k) A)))
  {π : A} (hπ : Irreducible π)

/-- **The basis of `W_n(A) / p` attached to a uniformizer.** Let `A` be a discrete valuation ring in
which `p ≠ 0`, let `W(k)` map onto its residue field, let `π` be a uniformizer and `e` the
ramification index of `A` over `W(k)`. For every unit `v` of `A`, the elements `T^s([π] ^ i)` for
`s < n` and `i < e`, where `T(a) = [v] V(a)`, form a basis of `W_n(A) / p` over `k`, which acts
through the residue coefficient map. -/
def uniformizerBasis {v : A} (hv : IsUnit v) (n : ℕ) :
    Basis (Fin n × Fin ((maximalIdeal A).ramificationIdx (WittVector p k))) k
      (ModP (TruncatedWittVector p n A) p) :=
  modPBasis (mem_nonZeroDivisors_of_ne_zero hp) hv
    (WittVector.exists_basis_modP hp hres hπ).choose
    (fun i ↦ ((WittVector.exists_basis_modP hp hres hπ).choose_spec i).symm) n

@[simp]
theorem uniformizerBasis_apply {v : A} (hv : IsUnit v) (n : ℕ) (s : Fin n)
    (i : Fin ((maximalIdeal A).ramificationIdx (WittVector p k))) :
    uniformizerBasis hp hres hπ hv n (s, i) = ModP.map p (WittVector.truncate n)
      ((WittVector.modifiedVerschiebung v)^[s]
        (Ideal.Quotient.mk _ (WittVector.teichmuller p π) ^ (i : ℕ))) := by
  rw [uniformizerBasis, modPBasis_apply, map_pow, map_pow]

include hp hres in
/-- **The dimension of `W_n(A) / p`** over `k` is `n e`, for a discrete valuation ring `A` in which
`p ≠ 0` and onto whose residue field `W(k)` maps, with ramification index `e` over `W(k)`. -/
theorem rank_modP_eq_mul_ramificationIdx (n : ℕ) :
    Module.rank k (ModP (TruncatedWittVector p n A) p) =
      (n * (maximalIdeal A).ramificationIdx (WittVector p k) : ℕ) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  rw [rank_eq_card_basis (uniformizerBasis hp hres hπ isUnit_one n), Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

end DiscreteValuationRing

end TruncatedWittVector
