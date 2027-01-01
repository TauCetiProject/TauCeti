/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DiscreteValuationRing.TotallyRamified
public import TauCeti.RingTheory.Prismatic.BreuilKisin.Prism
import TauCeti.FieldTheory.Minpoly.Dvd
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient
import TauCeti.RingTheory.Polynomial.Eisenstein.LocalRing
import TauCeti.RingTheory.Polynomial.Primitive
import TauCeti.RingTheory.WittVector.TotallyRamified

/-!
# The reduction of the Breuil–Kisin prism

Let `k` be a perfect field of characteristic `p`, and let `E ∈ W(k)[u]` be an Eisenstein polynomial
at `(p)` of positive degree. If a faithful `W(k)`-algebra `O` is generated over `W(k)` by a root
`π` of `E`, then the reduction `W(k)⟦u⟧ ⧸ (E)` of the Breuil–Kisin prism is `O`, the class of `u`
going to `π` (`TauCeti.Prism.breuilKisinReductionEquiv`).

Such a pair `(O, π)` comes from a totally ramified extension: let `O` be a discrete valuation ring
containing `W(k)`, local over it and with residue field `k`, for instance the ring of integers of a
finite totally ramified extension of `W(k)[1/p]`. For a uniformizer `π` of `O`, the minimal
polynomial `E` of `π` over `W(k)` is Eisenstein at `(p)`, and `π` generates `O`. So every choice of
a uniformizer `π` gives a Breuil–Kisin prism `(W(k)⟦u⟧, (E))` with reduction `O`, by `u ↦ π`
(`TauCeti.Prism.exists_breuilKisin_minpoly_reduction_algEquiv`). The degree of `E` is the
ramification index of `O` over `W(k)` (`TauCeti.IsDiscreteValuationRing.natDegree_minpoly`).

## Main definitions

* `TauCeti.Prism.breuilKisinReductionEquiv`: the isomorphism `W(k)⟦u⟧ ⧸ (E) ≃ O`, `u ↦ π`.

## Main results

* `TauCeti.Prism.exists_breuilKisin_minpoly_reduction_algEquiv`: for a uniformizer `π` of a totally
  ramified extension `O` of `W(k)`, the minimal polynomial of `π` defines a Breuil–Kisin prism with
  reduction `O`.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Example 2.20 (4) and Example 3.3.
-/

public section

noncomputable section

open IsLocalRing
open scoped PowerSeries

namespace TauCeti.Prism

variable {p : ℕ} [hp : Fact p.Prime] {k : Type*} [Field k] [CharP k p] [PerfectRing k p]

section Root

variable {E : Polynomial (WittVector p k)}
  (hE : E.IsEisensteinAt (Ideal.span {(p : WittVector p k)})) (hE₀ : 0 < E.natDegree)
  {O : Type*} [CommRing O] [Algebra (WittVector p k) O]
  [FaithfulSMul (WittVector p k) O] {π : O} (hπ : Polynomial.aeval π E = 0)
  (hadj : Algebra.adjoin (WittVector p k) {π} = ⊤)

/-- **The reduction of the Breuil–Kisin prism.** If a faithful `W(k)`-algebra `O` is generated over
`W(k)` by a root `π` of the Eisenstein polynomial `E`, then `W(k)⟦u⟧ ⧸ (E) ≃ O` by `u ↦ π` (Bhatt
and Scholze, Example 2.20 (4)). -/
def breuilKisinReductionEquiv :
    ((WittVector p k)⟦X⟧ ⧸ (breuilKisin hE hE₀).ideal) ≃ₐ[WittVector p k] O :=
  have hmax := (WittVector.irreducible p (k := k)).maximalIdeal_eq
  have hu : IsUnit E.leadingCoeff := Polynomial.IsEisensteinAt.isUnit_leadingCoeff (hmax ▸ hE)
  have : (Ideal.span {(p : WittVector p k)}).IsPrime := hmax ▸ inferInstance
  (Ideal.quotientEquivAlgOfEq _ (breuilKisin_ideal hE hE₀)).trans <|
    hE.isWeaklyEisensteinAt.quotientSpanCoeAlgEquiv hu <|
      (hE.irreducible this (Polynomial.isPrimitive_of_isUnit_leadingCoeff hu) hE₀).isAdjoinRoot
        hπ hadj

/-- The isomorphism `W(k)⟦u⟧ ⧸ (E) ≃ O` evaluates polynomials at `π`. -/
@[simp]
theorem breuilKisinReductionEquiv_mk_coe (r : Polynomial (WittVector p k)) :
    breuilKisinReductionEquiv hE hE₀ hπ hadj
      (Ideal.Quotient.mk (breuilKisin hE hE₀).ideal (r : (WittVector p k)⟦X⟧)) =
        Polynomial.aeval π r := by
  rw [breuilKisinReductionEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
    Polynomial.IsWeaklyEisensteinAt.quotientSpanCoeAlgEquiv_mk_coe, Irreducible.isAdjoinRoot_map]

/-- The isomorphism `W(k)⟦u⟧ ⧸ (E) ≃ O` sends the class of `u` to `π`. -/
@[simp]
theorem breuilKisinReductionEquiv_mk_X :
    breuilKisinReductionEquiv hE hE₀ hπ hadj
      (Ideal.Quotient.mk (breuilKisin hE hE₀).ideal PowerSeries.X) = π := by
  simpa using breuilKisinReductionEquiv_mk_coe hE hE₀ hπ hadj Polynomial.X

/-- The inverse isomorphism `O ≃ W(k)⟦u⟧ ⧸ (E)` sends `π` to the class of `u`. -/
@[simp]
theorem breuilKisinReductionEquiv_symm_self :
    (breuilKisinReductionEquiv hE hE₀ hπ hadj).symm π =
      Ideal.Quotient.mk (breuilKisin hE hE₀).ideal PowerSeries.X := by
  rw [AlgEquiv.symm_apply_eq, breuilKisinReductionEquiv_mk_X]

/-- The isomorphism `W(k)⟦u⟧ ⧸ (E) ≃ O` is evaluation of power series at `π`: it is induced by every
`W(k)`-algebra map `φ : W(k)⟦u⟧ → O` that sends `u` to `π`. -/
theorem breuilKisinReductionEquiv_mk {φ : (WittVector p k)⟦X⟧ →ₐ[WittVector p k] O}
    (hφ : φ PowerSeries.X = π) (r : (WittVector p k)⟦X⟧) :
    breuilKisinReductionEquiv hE hE₀ hπ hadj (Ideal.Quotient.mk (breuilKisin hE hE₀).ideal r) =
      φ r := by
  rw [breuilKisinReductionEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk]
  exact Polynomial.IsWeaklyEisensteinAt.quotientSpanCoeAlgEquiv_mk _ _ _ (by simpa using hφ) r

end Root

section DiscreteValuationRing

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra (WittVector p k) O] [IsLocalHom (algebraMap (WittVector p k) O)]
  [FaithfulSMul (WittVector p k) O]

/-- **The Breuil–Kisin prism of a uniformizer.** Let `O` be a discrete valuation ring containing
`W(k)`, local over it and with the residue field of `W(k)`, and let `π` be a uniformizer of `O`. The
minimal polynomial `E` of `π` over `W(k)` is Eisenstein at `(p)` and has positive degree, and the
Breuil–Kisin prism `(W(k)⟦u⟧, (E))` has reduction `O`, the class of `u` going to `π`. -/
theorem exists_breuilKisin_minpoly_reduction_algEquiv
    (hres : Function.Surjective
      (algebraMap (ResidueField (WittVector p k)) (ResidueField O)))
    {π : O} (hπ : Irreducible π) :
    ∃ (hE : (minpoly (WittVector p k) π).IsEisensteinAt (Ideal.span {(p : WittVector p k)}))
      (hE₀ : 0 < (minpoly (WittVector p k) π).natDegree)
      (e : ((WittVector p k)⟦X⟧ ⧸ (breuilKisin hE hE₀).ideal) ≃ₐ[WittVector p k] O),
      e (Ideal.Quotient.mk _ PowerSeries.X) = π := by
  have hmax := (WittVector.irreducible p (k := k)).maximalIdeal_eq
  have hp₀ : (p : O) ≠ 0 := by
    simpa using (FaithfulSMul.algebraMap_eq_zero_iff (WittVector p k) O).not.2
      (WittVector.irreducible p (k := k)).ne_zero
  have := WittVector.moduleFinite_of_surjective_algebraMap_residueField hp₀
    (surjective_algebraMap_residueField_iff.1 hres)
  have hE := IsDiscreteValuationRing.isEisensteinAt_minpoly hres hπ
  rw [hmax] at hE
  have hadj : Algebra.adjoin (WittVector p k) {π} = ⊤ := by
    simpa using (IsDiscreteValuationRing.powerBasisOfIrreducible hres hπ).adjoin_gen_eq_top
  have hE₀ := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := WittVector p k) π)
  exact ⟨hE, hE₀, breuilKisinReductionEquiv hE hE₀ (minpoly.aeval _ π) hadj,
    breuilKisinReductionEquiv_mk_X ..⟩

end DiscreteValuationRing

end TauCeti.Prism
