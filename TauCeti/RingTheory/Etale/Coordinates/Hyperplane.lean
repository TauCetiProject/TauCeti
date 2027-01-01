/-
Copyright (c) 2027 Tau Ceti Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.RingHom.Etale
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Polynomial.Quotient
import TauCeti.RingTheory.RingHom.Quotient

/-!
# The zero scheme of one étale coordinate

An étale algebra over a polynomial ring remains étale over the ring in the other variables
after setting a distinguished variable to zero.
-/

public section

namespace RingHom.Etale

universe u v

variable {k : Type u} {σ : Type v} {A : Type (max u v)} [CommRing k] [CommRing A] [Algebra k A]

/-- Setting the distinguished variable of an étale coordinate chart to zero gives an étale
chart in the remaining variables. -/
theorem exists_etale_quotient_span_C_X (φ : MvPolynomial σ (Polynomial k) →ₐ[k] A)
    (hφ : φ.toRingHom.Etale) :
    ∃ ψ : MvPolynomial σ k →ₐ[k] A ⧸ Ideal.span {φ (MvPolynomial.C Polynomial.X)},
      ψ.toRingHom.Etale ∧
        ∀ i, ψ (MvPolynomial.X i) = Ideal.Quotient.mk _ (φ (MvPolynomial.X i)) := by
  let T := MvPolynomial σ k
  let R := Polynomial T
  let e : R ≃ₐ[k] MvPolynomial σ (Polynomial k) :=
    (MvPolynomial.optionEquivLeft k σ).symm.trans (MvPolynomial.optionEquivRight k σ)
  let f := φ.comp e.toAlgHom
  have heX : e Polynomial.X = MvPolynomial.C Polynomial.X := by
    have he₀ : (MvPolynomial.optionEquivLeft k σ).symm Polynomial.X =
        MvPolynomial.X none := by
      apply (MvPolynomial.optionEquivLeft k σ).injective
      rw [AlgEquiv.apply_symm_apply, MvPolynomial.optionEquivLeft_X_none]
    exact (congrArg (MvPolynomial.optionEquivRight k σ) he₀).trans
      (MvPolynomial.optionEquivRight_X_none k σ)
  have hf : f.toRingHom.Etale := by
    -- Expose the ring map of the composite chart to use stability of étaleness.
    change (φ.toRingHom.comp e.toRingHom).Etale
    exact stableUnderComposition e.toRingHom φ.toRingHom (of_bijective e.bijective) hφ
  let : Algebra R A := f.toRingHom.toAlgebra
  let : Algebra T A := (f.toRingHom.comp Polynomial.C).toAlgebra
  have : IsScalarTower T R A := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k T A := .of_algebraMap_eq fun r ↦ by
    exact (f.commutes r).symm.trans (congrArg f (IsScalarTower.algebraMap_apply k T R r))
  have : Algebra.Etale R A := RingHom.etale_algebraMap.mp hf
  let J : Ideal R := Ideal.span {Polynomial.X}
  let Q := A ⧸ J.map (algebraMap R A)
  have he : (R ⧸ J) ≃ₐ[T] T := by
    have hZ : (Polynomial.X : Polynomial T) - Polynomial.C 0 = Polynomial.X := by
      rw [map_zero, sub_zero]
    rw [show J = Ideal.span {(Polynomial.X : Polynomial T) - Polynomial.C 0} by rw [hZ]]
    exact Polynomial.quotientSpanXSubCAlgEquiv (0 : T)
  have : Algebra.Etale T (R ⧸ J) := .of_equiv he.symm
  have : IsScalarTower T (R ⧸ J) Q := .of_algebraMap_eq (R := T) (S := R ⧸ J) fun t ↦ by
    rw [← Ideal.Quotient.mk_algebraMap, ← Ideal.Quotient.mk_algebraMap,
      IsScalarTower.algebraMap_apply T R A, Ideal.Quotient.algebraMap_quotient_map_quotient]
  have hQ : Algebra.Etale (R ⧸ J) (A ⧸ J.map (algebraMap R A)) := inferInstance
  have : Algebra.Etale (R ⧸ J) Q := hQ
  have : Algebra.Etale T Q := .comp T (R ⧸ J) Q
  have hJ : J.map (algebraMap R A) = Ideal.span {φ (MvPolynomial.C Polynomial.X)} := by
    simp only [J, Ideal.map_span, Set.image_singleton]
    exact congrArg (fun x : A ↦ Ideal.span {x}) (congrArg φ heX)
  let q := Ideal.quotientEquivAlgOfEq k hJ
  let ψ := q.toAlgHom.comp (IsScalarTower.toAlgHom k T Q)
  refine ⟨ψ, stableUnderComposition _ _ (RingHom.etale_algebraMap.mpr inferInstance)
    (of_bijective q.bijective), fun i ↦ ?_⟩
  have heXi : e (Polynomial.C (MvPolynomial.X i)) = MvPolynomial.X i := by
    have hh : (MvPolynomial.optionEquivLeft k σ).symm (Polynomial.C (MvPolynomial.X i)) =
        MvPolynomial.X (some i) := by
      apply (MvPolynomial.optionEquivLeft k σ).injective
      rw [AlgEquiv.apply_symm_apply, MvPolynomial.optionEquivLeft_X_some]
    exact (congrArg (MvPolynomial.optionEquivRight k σ) hh).trans
      (MvPolynomial.optionEquivRight_X_some k σ i)
  -- The scalar tower sends each variable to its image under the chart, then the quotient.
  change q (Ideal.Quotient.mk _ (f (Polynomial.C (MvPolynomial.X i)))) = _
  rw [Ideal.quotientEquivAlgOfEq_mk]
  exact congrArg (Ideal.Quotient.mk _) (congrArg φ heXi)

end RingHom.Etale
