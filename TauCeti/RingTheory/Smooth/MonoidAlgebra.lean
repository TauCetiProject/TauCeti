/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import TauCeti.Algebra.MonoidAlgebra.Localization

/-!
# Smoothness of mixed polynomial and Laurent monoid algebras

For types `α` and `β`, the monoid algebra `R[(α →₀ ℕ) × (β →₀ ℤ)]` is the mixed polynomial and
Laurent-polynomial algebra `R[x_a, y_b^{±1}]`. Inverting the product `∏ b, y_b` in the polynomial
algebra `R[x_a, y_b]` identifies `R[(α →₀ ℕ) × (β →₀ ℤ)]` as the localization away from that
monomial when `β` is finite. Consequently:

* the coordinate map `MvPolynomial (α ⊕ β) R →+* R[(α →₀ ℕ) × (β →₀ ℤ)]` is étale whenever `β` is
  finite (`TauCeti.AddMonoidAlgebra.etale_mvPolynomialToProdInt`);
* `R[(α →₀ ℕ) × (β →₀ ℤ)]` is standard smooth of relative dimension `Nat.card α + Nat.card β`
  over `R` whenever `α` and `β` are finite
  (`TauCeti.AddMonoidAlgebra.isStandardSmoothOfRelativeDimension_prod_nat_int`).

These are the algebraic coordinates of the affine chart of a regular toric cone.

## Main declarations

* `TauCeti.AddMonoidAlgebra.prodNatToInt`: the inclusion
  `(α →₀ ℕ) × (β →₀ ℕ) →+ (α →₀ ℕ) × (β →₀ ℤ)`.
* `TauCeti.AddMonoidAlgebra.mvPolynomialToProdInt`: the `R`-algebra map from
  `MvPolynomial (α ⊕ β) R` to `R[(α →₀ ℕ) × (β →₀ ℤ)]`.
* `TauCeti.AddMonoidAlgebra.isLocalization_away_mapDomainRingHom_prodNatToInt`:
  `R[(α →₀ ℕ) × (β →₀ ℤ)]` is the localization of `R[(α →₀ ℕ) × (β →₀ ℕ)]` away from `∏ b, y_b`.
* `TauCeti.AddMonoidAlgebra.etale_mvPolynomialToProdInt`: the coordinate map is étale when `β` is
  finite.
* `TauCeti.AddMonoidAlgebra.isStandardSmoothOfRelativeDimension_prod_nat_int`:
  `R[(α →₀ ℕ) × (β →₀ ℤ)]` is standard smooth of relative dimension `Nat.card α + Nat.card β` over
  `R` when `α` and `β` are finite.
-/

public section

namespace TauCeti

open _root_.AddMonoidAlgebra

open scoped BigOperators

section Maps

variable (α β : Type*)

/-- The canonical additive monoid embedding `(α →₀ ℕ) × (β →₀ ℕ) →+ (α →₀ ℕ) × (β →₀ ℤ)`. -/
noncomputable def AddMonoidAlgebra.prodNatToInt : (α →₀ ℕ) × (β →₀ ℕ) →+ (α →₀ ℕ) × (β →₀ ℤ) :=
  AddMonoidHom.prodMap (AddMonoidHom.id _)
    (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ))

@[simp]
theorem AddMonoidAlgebra.prodNatToInt_apply (p : (α →₀ ℕ) × (β →₀ ℕ)) :
    AddMonoidAlgebra.prodNatToInt α β p = (p.1, p.2.mapRange Nat.cast rfl) :=
  (rfl)

/-- The canonical embedding `(α →₀ ℕ) × (β →₀ ℕ) →+ (α →₀ ℕ) × (β →₀ ℤ)` is injective. -/
theorem AddMonoidAlgebra.prodNatToInt_injective :
    Function.Injective (AddMonoidAlgebra.prodNatToInt α β) :=
  Function.injective_id.prodMap (Finsupp.mapRange_injective _ Nat.cast_zero Nat.cast_injective)

variable (R : Type*) [CommSemiring R]

/-- The `R`-algebra map `MvPolynomial (α ⊕ β) R →ₐ[R] R[(α →₀ ℕ) × (β →₀ ℤ)]` sending
`Sum.inl a` to the polynomial variable `x_a` and `Sum.inr b` to the Laurent variable `y_b`. -/
noncomputable def AddMonoidAlgebra.mvPolynomialToProdInt :
    MvPolynomial (α ⊕ β) R →ₐ[R] _root_.AddMonoidAlgebra R ((α →₀ ℕ) × (β →₀ ℤ)) :=
  MvPolynomial.aeval (Sum.elim (fun a ↦ single (Finsupp.single a 1, 0) 1)
    (fun b ↦ single (0, Finsupp.single b 1) 1))

@[simp]
theorem AddMonoidAlgebra.mvPolynomialToProdInt_X_inl (a : α) :
    AddMonoidAlgebra.mvPolynomialToProdInt α β R (MvPolynomial.X (Sum.inl a)) =
      single (Finsupp.single a 1, 0) 1 := by
  simp [AddMonoidAlgebra.mvPolynomialToProdInt]

@[simp]
theorem AddMonoidAlgebra.mvPolynomialToProdInt_X_inr (b : β) :
    AddMonoidAlgebra.mvPolynomialToProdInt α β R (MvPolynomial.X (Sum.inr b)) =
      single (0, Finsupp.single b 1) 1 := by
  simp [AddMonoidAlgebra.mvPolynomialToProdInt]

/-- `mvPolynomialToProdInt` factors through `Finsupp.sumFinsuppAddEquivProdFinsupp` and
`mapDomainAlgHom` along `prodNatToInt`. -/
private theorem AddMonoidAlgebra.mvPolynomialToProdInt_eq_comp :
    AddMonoidAlgebra.mvPolynomialToProdInt α β R =
      (mapDomainAlgHom R R (AddMonoidAlgebra.prodNatToInt α β)).comp
        (domCongr R R (Finsupp.sumFinsuppAddEquivProdFinsupp (α := α) (β := β) (M := ℕ))) := by
  have hX (x : α ⊕ β) :
      (MvPolynomial.X x : MvPolynomial (α ⊕ β) R) = single (Finsupp.single x 1) 1 := by
    rw [← pow_one (MvPolynomial.X x), MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.single_eq_monomial]
  apply MvPolynomial.algHom_ext
  intro x
  conv_rhs =>
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hX, domCongr_single, mapDomainAlgHom_apply,
      mapDomain_single]
  rcases x with a | b
  · rw [AddMonoidAlgebra.mvPolynomialToProdInt_X_inl]
    congr 1
    ext z <;> simp [AddMonoidAlgebra.prodNatToInt_apply]
  · rw [AddMonoidAlgebra.mvPolynomialToProdInt_X_inr]
    congr 1
    ext z <;> simp [AddMonoidAlgebra.prodNatToInt_apply]

/-- When `β` is finite, `R[(α →₀ ℕ) × (β →₀ ℤ)]` is the localization of `R[(α →₀ ℕ) × (β →₀ ℕ)]`
away from the monomial `(0, ∑ b, single b 1)`. -/
theorem AddMonoidAlgebra.isLocalization_away_mapDomainRingHom_prodNatToInt [Fintype β] :
    letI := (mapDomainRingHom R (AddMonoidAlgebra.prodNatToInt α β)).toAlgebra
    IsLocalization.Away (single (0, ∑ b : β, Finsupp.single b 1) (1 : R) :
        _root_.AddMonoidAlgebra R ((α →₀ ℕ) × (β →₀ ℕ)))
      (_root_.AddMonoidAlgebra R ((α →₀ ℕ) × (β →₀ ℤ))) := by
  refine TauCeti.AddMonoidAlgebra.isLocalization_away_mapDomainRingHom R
    (AddMonoidAlgebra.prodNatToInt α β) (AddMonoidAlgebra.prodNatToInt_injective α β)
    (0, ∑ b : β, Finsupp.single b 1) ?_ fun y ↦ ?_
  · refine ⟨⟨(0, ∑ b : β, Finsupp.single b (1 : ℤ)), (0, -∑ b : β, Finsupp.single b 1),
        by simp, by simp⟩, ?_⟩
    exact Prod.ext rfl (Finsupp.ext fun b ↦ by simp)
  · let n : ℕ := Finset.univ.sup fun b : β ↦ (-y.2 b).toNat
    refine ⟨n, (y.1, Finsupp.equivFunOnFinite.symm fun b ↦ (y.2 b + (n : ℤ)).toNat), ?_⟩
    ext b
    · simp
    · have hn : -y.2 b ≤ n := Int.le_trans (Int.self_le_toNat _)
        (Int.ofNat_le.mpr (Finset.le_sup (f := fun b : β ↦ (-y.2 b).toNat) (Finset.mem_univ b)))
      simp only [AddMonoidAlgebra.prodNatToInt_apply, Finsupp.mapRange_apply,
        Finsupp.equivFunOnFinite_symm_apply_apply, Int.ofNat_toNat, Prod.smul_mk, nsmul_zero,
        Prod.snd_add, Finsupp.coe_add, Finsupp.coe_smul, nsmul_eq_mul, Pi.add_apply, Pi.mul_apply,
        Pi.natCast_apply, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.univ_sum_single_apply',
        Nat.cast_one, mul_one, sup_eq_left, ge_iff_le]
      omega

end Maps

section Smooth

variable (α β R : Type*) [CommRing R]

/-- When `β` is finite, `mvPolynomialToProdInt` is an étale ring homomorphism. -/
theorem AddMonoidAlgebra.etale_mvPolynomialToProdInt [Finite β] :
    (AddMonoidAlgebra.mvPolynomialToProdInt α β R).toRingHom.Etale := by
  have := Fintype.ofFinite β
  let := (mapDomainRingHom R (AddMonoidAlgebra.prodNatToInt α β)).toAlgebra
  have := AddMonoidAlgebra.isLocalization_away_mapDomainRingHom_prodNatToInt α β R
  have hloc : (mapDomainRingHom R (AddMonoidAlgebra.prodNatToInt α β)).Etale :=
    Algebra.Etale.of_isLocalizationAway (single (0, ∑ b : β, Finsupp.single b 1) (1 : R))
  have he : (domCongr R R (Finsupp.sumFinsuppAddEquivProdFinsupp (α := α) (β := β) (M := ℕ)) :
      MvPolynomial (α ⊕ β) R →+* _root_.AddMonoidAlgebra R ((α →₀ ℕ) × (β →₀ ℕ))).Etale :=
    RingHom.Etale.of_bijective (domCongr R R _).bijective
  rw [AddMonoidAlgebra.mvPolynomialToProdInt_eq_comp]
  exact RingHom.Etale.stableUnderComposition _ _ he hloc

/-- When `α` and `β` are finite, `R[(α →₀ ℕ) × (β →₀ ℤ)]` is standard smooth of relative dimension
`Nat.card α + Nat.card β` over `R`. -/
theorem AddMonoidAlgebra.isStandardSmoothOfRelativeDimension_prod_nat_int [Finite α] [Finite β] :
    Algebra.IsStandardSmoothOfRelativeDimension (Nat.card α + Nat.card β) R
      (_root_.AddMonoidAlgebra R ((α →₀ ℕ) × (β →₀ ℤ))) := by
  have := Fintype.ofFinite β
  let e : MvPolynomial (α ⊕ β) R ≃ₐ[R] _root_.AddMonoidAlgebra R ((α →₀ ℕ) × (β →₀ ℕ)) :=
    domCongr R R Finsupp.sumFinsuppAddEquivProdFinsupp
  have : Algebra.IsStandardSmoothOfRelativeDimension (Nat.card α + Nat.card β) R
      (MvPolynomial (α ⊕ β) R) := by
    rw [← Nat.card_sum]
    exact Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial R (α ⊕ β)
  have : Algebra.IsStandardSmoothOfRelativeDimension (Nat.card α + Nat.card β) R
      (_root_.AddMonoidAlgebra R ((α →₀ ℕ) × (β →₀ ℕ))) :=
    Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := Nat.card α + Nat.card β) e
  let := (mapDomainRingHom R (AddMonoidAlgebra.prodNatToInt α β)).toAlgebra
  have := AddMonoidAlgebra.isLocalization_away_mapDomainRingHom_prodNatToInt α β R
  have : Algebra.IsStandardSmoothOfRelativeDimension 0
      (_root_.AddMonoidAlgebra R ((α →₀ ℕ) × (β →₀ ℕ)))
      (_root_.AddMonoidAlgebra R ((α →₀ ℕ) × (β →₀ ℤ))) :=
    Algebra.IsStandardSmoothOfRelativeDimension.localization_away
      (single (0, ∑ b : β, Finsupp.single b 1) (1 : R))
  have : IsScalarTower R (_root_.AddMonoidAlgebra R ((α →₀ ℕ) × (β →₀ ℕ)))
      (_root_.AddMonoidAlgebra R ((α →₀ ℕ) × (β →₀ ℤ))) :=
    .of_algebraMap_eq' (RingHom.ext fun r ↦ by
      rw [RingHom.comp_apply, RingHom.algebraMap_toAlgebra]
      exact ((mapDomainAlgHom R R (AddMonoidAlgebra.prodNatToInt α β)).commutes r).symm)
  simpa using Algebra.IsStandardSmoothOfRelativeDimension.trans (n := Nat.card α + Nat.card β)
    (m := 0) R (_root_.AddMonoidAlgebra R ((α →₀ ℕ) × (β →₀ ℕ)))
    (_root_.AddMonoidAlgebra R ((α →₀ ℕ) × (β →₀ ℤ)))

end Smooth

end TauCeti
