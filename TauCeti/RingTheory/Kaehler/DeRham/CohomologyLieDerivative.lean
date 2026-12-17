/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Algebra.Cohomology
public import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative

/-!
# Lie derivatives on algebraic de Rham cohomology

Let `R` and `S` be commutative rings with `[Algebra R S]`, and let `δ : Derivation k S S` be a
`k`-derivation of `S` satisfying the Kähler lift condition
`∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0`. Since
`δ.deRhamLieDeriv hδ` commutes with `TauCeti.KaehlerDeRham.extDeriv R S`, it preserves cycles
and boundaries of `TauCeti.KaehlerDeRham.isDGAlgebra R S`, and therefore induces an additive
endomorphism `δ.deRhamCohomologyLieDeriv hδ` of the relative algebraic de Rham cohomology
`(TauCeti.KaehlerDeRham.isDGAlgebra R S).Cohomology`.

For a compatible derivation pair `P : Derivation.couple k R S` in a ring tower `k → R → S`, this
gives the single-chart affine Gauss–Manin action on relative de Rham cohomology along the lift
`P`, satisfying the connection Leibniz rule over `R`.

## Main definitions

* `Derivation.deRhamLieDerivCycle`: the restriction of `δ.deRhamLieDeriv hδ` to cycles of
  `TauCeti.KaehlerDeRham.isDGAlgebra R S`.
* `Derivation.deRhamCohomologyLieDeriv`: the induced additive endomorphism on
  `(TauCeti.KaehlerDeRham.isDGAlgebra R S).Cohomology`.

## Main results

* `Derivation.deRhamCohomologyLieDeriv_mk`: action on the cohomology class of a cycle.
* `Derivation.deRhamCohomologyLieDeriv_mem_cohomologyGrading`: `deRhamCohomologyLieDeriv` preserves
  each degree of de Rham cohomology.
* `Derivation.deRhamCohomologyLieDeriv_mul`: `deRhamCohomologyLieDeriv` is a derivation for the
  product on de Rham cohomology.
* `Derivation.deRhamCohomologyLieDeriv_add`, `Derivation.deRhamCohomologyLieDeriv_commutator`:
  additivity and Lie bracket compatibility in the derivation.
* `Derivation.deRhamLieDeriv_units_inv_smul_ι_D`: the Lie derivative of a logarithmic differential
  `u⁻¹ du` is exact, with primitive `u⁻¹ δ(u)`.
* `Derivation.deRhamCohomologyLieDeriv_units_inv_smul_ι_D`: every logarithmic class `[u⁻¹ du]` is
  annihilated in de Rham cohomology.
* `Derivation.Compatible.deRhamCohomologyLieDeriv_smul`: for `P : Derivation.couple k R S`,
  `L_P (r • x) = P.val.2 r • x + r • L_P x` on cohomology.

## References

* N. M. Katz and T. Oda, *On the differentiation of de Rham cohomology classes with respect to
  parameters*, §3.
* N. M. Katz, *Algebraic solutions of differential equations (p-curvature and the Hodge
  filtration)*, (3.4.1.2).
-/

public section

open TauCeti.KaehlerDeRham

namespace Derivation

noncomputable section

variable {k R S : Type*} [CommRing k] [CommRing R] [CommRing S] [Algebra k S] [Algebra R S]

/-- The Lie derivative along `δ` restricts to an additive endomorphism of the cycles of
`TauCeti.KaehlerDeRham.isDGAlgebra R S`. -/
def deRhamLieDerivCycle (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) :
    (isDGAlgebra R S).cycles →+ (isDGAlgebra R S).cycles where
  toFun ω :=
    ⟨δ.deRhamLieDeriv hδ ω.val, by
      rw [(isDGAlgebra R S).mem_cycles, extDeriv_deRhamLieDeriv,
        (isDGAlgebra R S).mem_cycles.mp ω.property, map_zero]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- The underlying form of `δ.deRhamLieDerivCycle hδ ω` is `δ.deRhamLieDeriv hδ ω.val`. -/
@[simp]
theorem coe_deRhamLieDerivCycle (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0)
    (ω : (isDGAlgebra R S).cycles) :
    (δ.deRhamLieDerivCycle hδ ω : ExteriorAlgebra S Ω[S⁄R]) = δ.deRhamLieDeriv hδ ω.val :=
  (rfl)

/-- The Lie derivative along `δ` descends to an additive endomorphism of relative algebraic
de Rham cohomology `(TauCeti.KaehlerDeRham.isDGAlgebra R S).Cohomology`. -/
def deRhamCohomologyLieDeriv (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) :
    (isDGAlgebra R S).Cohomology →+ (isDGAlgebra R S).Cohomology :=
  QuotientAddGroup.lift (isDGAlgebra R S).boundaries.asIdeal.toAddSubgroup
    ((Ideal.Quotient.mk (isDGAlgebra R S).boundaries.asIdeal).toAddMonoidHom.comp
      (δ.deRhamLieDerivCycle hδ))
    fun ω hω ↦ by
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe,
        AddMonoidHom.coe_ofClass, (isDGAlgebra R S).quotientMk_eq_zero_iff,
        (isDGAlgebra R S).mem_boundaries]
      obtain ⟨α, hα⟩ := (isDGAlgebra R S).mem_boundaries.mp
        (TwoSidedIdeal.mem_asIdeal.mp hω)
      exact ⟨δ.deRhamLieDeriv hδ α, by rw [extDeriv_deRhamLieDeriv, hα, coe_deRhamLieDerivCycle]⟩

/-- On the cohomology class of a cycle `ω`, `deRhamCohomologyLieDeriv` acts by applying
`deRhamLieDerivCycle` to `ω`. -/
@[simp]
theorem deRhamCohomologyLieDeriv_mk (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0)
    (ω : (isDGAlgebra R S).cycles) :
    δ.deRhamCohomologyLieDeriv hδ (Ideal.Quotient.mk (isDGAlgebra R S).boundaries.asIdeal ω) =
      Ideal.Quotient.mk (isDGAlgebra R S).boundaries.asIdeal (δ.deRhamLieDerivCycle hδ ω) :=
  (rfl)

/-- `deRhamCohomologyLieDeriv` depends only on the derivation, not on the lift-condition proof. -/
theorem deRhamCohomologyLieDeriv_congr {δ₁ δ₂ : Derivation k S S}
    (h₁ : ∀ r : R, KaehlerDifferential.D R S (δ₁ (algebraMap R S r)) = 0)
    (h₂ : ∀ r : R, KaehlerDifferential.D R S (δ₂ (algebraMap R S r)) = 0) (h : δ₁ = δ₂) :
    δ₁.deRhamCohomologyLieDeriv h₁ = δ₂.deRhamCohomologyLieDeriv h₂ := by
  subst h
  rfl

/-- `deRhamCohomologyLieDeriv` preserves each graded piece of relative de Rham cohomology. -/
theorem deRhamCohomologyLieDeriv_mem_cohomologyGrading (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) {n : ℤ}
    {x : (isDGAlgebra R S).Cohomology} (hx : x ∈ (isDGAlgebra R S).cohomologyGrading n) :
    δ.deRhamCohomologyLieDeriv hδ x ∈ (isDGAlgebra R S).cohomologyGrading n := by
  obtain ⟨ω, hω, rfl⟩ := (isDGAlgebra R S).mem_cohomologyGrading.mp hx
  exact (isDGAlgebra R S).mem_cohomologyGrading.mpr
    ⟨δ.deRhamLieDerivCycle hδ ω, δ.deRhamLieDeriv_mem_grading hδ hω,
      (deRhamCohomologyLieDeriv_mk δ hδ ω).symm⟩

/-- `deRhamCohomologyLieDeriv` is a derivation for the product on de Rham cohomology. -/
theorem deRhamCohomologyLieDeriv_mul (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0)
    (x y : (isDGAlgebra R S).Cohomology) :
    δ.deRhamCohomologyLieDeriv hδ (x * y) =
      δ.deRhamCohomologyLieDeriv hδ x * y + x * δ.deRhamCohomologyLieDeriv hδ y := by
  obtain ⟨ω, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨η, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, deRhamCohomologyLieDeriv_mk, deRhamCohomologyLieDeriv_mk,
    deRhamCohomologyLieDeriv_mk, ← map_mul, ← map_mul, ← map_add]
  exact congrArg (Ideal.Quotient.mk _) (Subtype.ext (δ.deRhamLieDeriv_mul hδ ω.val η.val))

/-- `deRhamCohomologyLieDeriv` is additive in the derivation. -/
theorem deRhamCohomologyLieDeriv_add {δ₁ δ₂ : Derivation k S S}
    (h₁ : ∀ r : R, KaehlerDifferential.D R S (δ₁ (algebraMap R S r)) = 0)
    (h₂ : ∀ r : R, KaehlerDifferential.D R S (δ₂ (algebraMap R S r)) = 0) :
    (δ₁ + δ₂).deRhamCohomologyLieDeriv (D_add_algebraMap_eq_zero h₁ h₂) =
      δ₁.deRhamCohomologyLieDeriv h₁ + δ₂.deRhamCohomologyLieDeriv h₂ := by
  ext x
  obtain ⟨ω, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [AddMonoidHom.add_apply, deRhamCohomologyLieDeriv_mk, ← map_add]
  exact congrArg (Ideal.Quotient.mk _)
    (Subtype.ext (LinearMap.congr_fun (deRhamLieDeriv_add h₁ h₂) ω.val))

/-- The Lie bracket of derivations maps to the commutator of their actions on de Rham
cohomology. -/
theorem deRhamCohomologyLieDeriv_commutator {δ₁ δ₂ : Derivation k S S}
    (h₁ : ∀ r : R, KaehlerDifferential.D R S (δ₁ (algebraMap R S r)) = 0)
    (h₂ : ∀ r : R, KaehlerDifferential.D R S (δ₂ (algebraMap R S r)) = 0)
    (x : (isDGAlgebra R S).Cohomology) :
    (⁅δ₁, δ₂⁆).deRhamCohomologyLieDeriv (D_commutator_algebraMap_eq_zero h₁ h₂) x =
      δ₁.deRhamCohomologyLieDeriv h₁ (δ₂.deRhamCohomologyLieDeriv h₂ x) -
        δ₂.deRhamCohomologyLieDeriv h₂ (δ₁.deRhamCohomologyLieDeriv h₁ x) := by
  obtain ⟨ω, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [deRhamCohomologyLieDeriv_mk, ← map_sub]
  exact congrArg (Ideal.Quotient.mk _)
    (Subtype.ext (LinearMap.congr_fun (deRhamLieDeriv_commutator h₁ h₂) ω.val))

/-- The Lie derivative of a logarithmic differential `u⁻¹ du` is exact, with primitive
`u⁻¹ δ(u)`. -/
theorem deRhamLieDeriv_units_inv_smul_ι_D (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) (u : Sˣ) :
    δ.deRhamLieDeriv hδ ((↑u⁻¹ : S) • ExteriorAlgebra.ι S (KaehlerDifferential.D R S u)) =
      extDeriv R S (algebraMap S (ExteriorAlgebra S Ω[S⁄R]) ((↑u⁻¹ : S) * δ u)) := by
  rw [deRhamLieDeriv_smul, deRhamLieDeriv_ι, kaehlerLieDeriv_D, extDeriv_algebraMap,
    Derivation.leibniz, map_add, LinearMap.map_smul, LinearMap.map_smul,
    δ.leibniz_of_mul_eq_one u.inv_mul,
    (KaehlerDifferential.D R S).leibniz_of_mul_eq_one u.inv_mul]
  simp only [map_neg, LinearMap.map_smul, neg_smul, smul_neg, smul_eq_mul, smul_smul,
    neg_mul, mul_comm, add_comm]

/-- Every logarithmic de Rham cohomology class `[u⁻¹ du]` is annihilated by
`deRhamCohomologyLieDeriv`. -/
theorem deRhamCohomologyLieDeriv_units_inv_smul_ι_D (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) (u : Sˣ) :
    δ.deRhamCohomologyLieDeriv hδ
      (Ideal.Quotient.mk (isDGAlgebra R S).boundaries.asIdeal
        ⟨_, (isDGAlgebra R S).mem_cycles.mpr (extDeriv_units_inv_smul_ι_D u)⟩) = 0 := by
  rw [deRhamCohomologyLieDeriv_mk, (isDGAlgebra R S).quotientMk_eq_zero_iff,
    (isDGAlgebra R S).mem_boundaries]
  exact ⟨_, (deRhamLieDeriv_units_inv_smul_ι_D δ hδ u).symm⟩

section Compatible

variable [Algebra k R] [IsScalarTower k R S]

/-- **Connection Leibniz rule over the base ring**: for a compatible derivation pair
`P : Derivation.couple k R S`, the induced operator on relative de Rham cohomology satisfies
`L_P (r • x) = P.val.2 r • x + r • L_P x`. -/
theorem Compatible.deRhamCohomologyLieDeriv_smul (P : Derivation.couple k R S) (r : R)
    (x : (isDGAlgebra R S).Cohomology) :
    P.val.1.deRhamCohomologyLieDeriv (Compatible.D_apply_algebraMap_eq_zero P) (r • x) =
      P.val.2 r • x +
        r • P.val.1.deRhamCohomologyLieDeriv (Compatible.D_apply_algebraMap_eq_zero P) x := by
  obtain ⟨ω, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← Ideal.Quotient.mkₐ_eq_mk R, ← _root_.map_smul, Ideal.Quotient.mkₐ_eq_mk,
    deRhamCohomologyLieDeriv_mk, deRhamCohomologyLieDeriv_mk,
    ← Ideal.Quotient.mkₐ_eq_mk R, ← _root_.map_smul, ← _root_.map_smul, ← map_add]
  apply congrArg (Ideal.Quotient.mkₐ R _)
  apply Subtype.ext
  have hP : P.val.1 (algebraMap R S r) = algebraMap R S (P.val.2 r) := Compatible.apply P r
  simp only [coe_deRhamLieDerivCycle, Subalgebra.coe_smul, Subalgebra.coe_add]
  rw [← algebraMap_smul S r, deRhamLieDeriv_smul, hP, algebraMap_smul, algebraMap_smul]

end Compatible

end

end Derivation
