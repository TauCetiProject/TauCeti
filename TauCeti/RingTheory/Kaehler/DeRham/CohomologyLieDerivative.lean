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
* `Derivation.deRhamCohomologyLieDeriv_zero`, `Derivation.deRhamCohomologyLieDeriv_add`,
  `Derivation.deRhamCohomologyLieDeriv_neg`, `Derivation.deRhamCohomologyLieDeriv_sub`,
  `Derivation.deRhamCohomologyLieDeriv_sum`, `Derivation.deRhamCohomologyLieDeriv_commutator`:
  additive and Lie bracket compatibility in the derivation.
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
  -- `Ideal.Quotient I` is definitionally `QuotientAddGroup.Quotient I.toAddSubgroup`,
  -- so `QuotientAddGroup.lift` descends an additive map on cycles to `Cohomology`.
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
  -- `Ideal.Quotient.mk I ω` is definitionally `QuotientAddGroup.mk ω`.
  QuotientAddGroup.lift_mk (N := (isDGAlgebra R S).boundaries.asIdeal.toAddSubgroup) _ ω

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
@[simp]
theorem deRhamCohomologyLieDeriv_mul (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0)
    (x y : (isDGAlgebra R S).Cohomology) :
    δ.deRhamCohomologyLieDeriv hδ (x * y) =
      δ.deRhamCohomologyLieDeriv hδ x * y + x * δ.deRhamCohomologyLieDeriv hδ y := by
  obtain ⟨ω, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨η, rfl⟩ := Ideal.Quotient.mk_surjective y
  simp only [← map_mul, deRhamCohomologyLieDeriv_mk, ← map_add]
  exact congrArg (Ideal.Quotient.mk _) (Subtype.ext (δ.deRhamLieDeriv_mul hδ ω.val η.val))

/-- `deRhamCohomologyLieDeriv` maps the zero derivation to zero. -/
@[simp]
theorem deRhamCohomologyLieDeriv_zero
    (h₀ : ∀ r : R, KaehlerDifferential.D R S ((0 : Derivation k S S) (algebraMap R S r)) = 0) :
    (0 : Derivation k S S).deRhamCohomologyLieDeriv h₀ = 0 := by
  ext x
  obtain ⟨ω, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [AddMonoidHom.zero_apply, deRhamCohomologyLieDeriv_mk, ← map_zero (Ideal.Quotient.mk _)]
  exact congrArg (Ideal.Quotient.mk _)
    (Subtype.ext (by simp [deRhamLieDeriv_zero h₀]))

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

/-- `deRhamCohomologyLieDeriv` respects negation of the derivation. -/
theorem deRhamCohomologyLieDeriv_neg {δ : Derivation k S S}
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) :
    (-δ).deRhamCohomologyLieDeriv (D_neg_algebraMap_eq_zero hδ) =
      -δ.deRhamCohomologyLieDeriv hδ := by
  ext x
  obtain ⟨ω, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [AddMonoidHom.neg_apply, deRhamCohomologyLieDeriv_mk, ← map_neg (Ideal.Quotient.mk _)]
  exact congrArg (Ideal.Quotient.mk _)
    (Subtype.ext (LinearMap.congr_fun (deRhamLieDeriv_neg hδ) ω.val))

/-- `deRhamCohomologyLieDeriv` respects subtraction of derivations. -/
theorem deRhamCohomologyLieDeriv_sub {δ₁ δ₂ : Derivation k S S}
    (h₁ : ∀ r : R, KaehlerDifferential.D R S (δ₁ (algebraMap R S r)) = 0)
    (h₂ : ∀ r : R, KaehlerDifferential.D R S (δ₂ (algebraMap R S r)) = 0) :
    (δ₁ - δ₂).deRhamCohomologyLieDeriv (D_sub_algebraMap_eq_zero h₁ h₂) =
      δ₁.deRhamCohomologyLieDeriv h₁ - δ₂.deRhamCohomologyLieDeriv h₂ := by
  rw [deRhamCohomologyLieDeriv_congr _ (D_add_algebraMap_eq_zero h₁ (D_neg_algebraMap_eq_zero h₂))
    (sub_eq_add_neg δ₁ δ₂), deRhamCohomologyLieDeriv_add h₁ (D_neg_algebraMap_eq_zero h₂),
    deRhamCohomologyLieDeriv_neg h₂, ← sub_eq_add_neg]

/-- `deRhamCohomologyLieDeriv` respects finite sums of derivations. -/
theorem deRhamCohomologyLieDeriv_sum {ι : Type*} (t : Finset ι) (δ : ι → Derivation k S S)
    (hδ : ∀ i ∈ t, ∀ r : R, KaehlerDifferential.D R S (δ i (algebraMap R S r)) = 0) :
    (∑ i ∈ t, δ i).deRhamCohomologyLieDeriv (D_sum_algebraMap_eq_zero t δ hδ) =
      ∑ i ∈ t.attach, (δ i.val).deRhamCohomologyLieDeriv (hδ i.val i.property) := by
  classical
  induction t using Finset.induction with
  | empty =>
    rw [deRhamCohomologyLieDeriv_congr _ (fun r ↦ by simp) Finset.sum_empty,
      deRhamCohomologyLieDeriv_zero, Finset.attach_empty, Finset.sum_empty]
  | insert a s ha ih =>
    have hδa := hδ a (Finset.mem_insert_self a s)
    have hδs : ∀ i ∈ s, ∀ r : R, KaehlerDifferential.D R S (δ i (algebraMap R S r)) = 0 :=
      fun i hi ↦ hδ i (Finset.mem_insert_of_mem hi)
    rw [deRhamCohomologyLieDeriv_congr _
      (D_add_algebraMap_eq_zero hδa (D_sum_algebraMap_eq_zero s δ hδs)) (Finset.sum_insert ha),
      deRhamCohomologyLieDeriv_add hδa (D_sum_algebraMap_eq_zero s δ hδs), ih hδs,
      Finset.attach_insert, Finset.sum_insert (by simp [ha]), Finset.sum_image]
    rintro ⟨x, _⟩ _ ⟨y, _⟩ _ h
    exact Subtype.ext (by simpa using h)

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
  have hmk : ∀ a : R, ∀ z : (isDGAlgebra R S).cycles,
      a • Ideal.Quotient.mk (isDGAlgebra R S).boundaries.asIdeal z =
        Ideal.Quotient.mk (isDGAlgebra R S).boundaries.asIdeal (a • z) := fun a z ↦ by
    rw [← Ideal.Quotient.mkₐ_eq_mk R, ← _root_.map_smul]
  simp only [hmk, deRhamCohomologyLieDeriv_mk, ← map_add]
  refine congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_)
  have hP : P.val.1 (algebraMap R S r) = algebraMap R S (P.val.2 r) := Compatible.apply P r
  simpa [hP, algebraMap_smul S] using
    P.val.1.deRhamLieDeriv_smul (Compatible.D_apply_algebraMap_eq_zero P) (algebraMap R S r) ω.val

end Compatible

end

end Derivation
