/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Algebra.Cohomology
public import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative.Basic

/-!
# Lie derivatives on algebraic de Rham cohomology

Let `R` and `S` be commutative rings with `[Algebra R S]`, and let `δ : Derivation k S S` be a
`k`-derivation of `S` satisfying the Kähler lift condition
`∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0`. Since
`δ.deRhamLieDeriv hδ` commutes with `TauCeti.KaehlerDeRham.extDeriv R S`, it descends via
`TauCeti.IsDGAlgebra.cohomologyMap` to an additive endomorphism `δ.deRhamCohomologyLieDeriv hδ`
of the relative algebraic de Rham cohomology `(TauCeti.KaehlerDeRham.isDGAlgebra R S).Cohomology`.

For a compatible derivation pair `P : Derivation.couple k R S` in a ring tower `k → R → S`, this
gives the single-chart affine Gauss–Manin action on relative de Rham cohomology along the lift
`P`, satisfying the connection Leibniz rule over `R`. It depends only on the derivation of `R`.

## Main definitions

* `Derivation.deRhamCohomologyLieDeriv`: the induced additive endomorphism on
  `(TauCeti.KaehlerDeRham.isDGAlgebra R S).Cohomology`.

## Main results

* `Derivation.deRhamCohomologyLieDeriv_mk`: action on the cohomology class of a cycle.
* `Derivation.deRhamCohomologyLieDeriv_eq_of_algebraMap_eq`,
  `Derivation.Compatible.deRhamCohomologyLieDeriv_eq_of_snd_eq`: the action depends only on the
  values of `δ` on `R`, so two lifts of the same derivation of `R` act in the same way.
* `Derivation.deRhamCohomologyLieDeriv_mem_cohomologyGrading`,
  `Derivation.deRhamCohomologyLieDeriv_iterate_mem_cohomologyGrading`: `deRhamCohomologyLieDeriv`
  and its iterates preserve each degree of de Rham cohomology.
* `Derivation.deRhamCohomologyLieDeriv_eq_zero_of_apply_algebraMap_eq_zero`: a derivation
  vanishing on `R` acts trivially on relative de Rham cohomology.
* `Derivation.algebraMap_smul_deRhamCohomologyLieDeriv`: `R`-linearity in the derivation,
  `L_{r • δ} = r • L_δ`.
* `Derivation.deRhamCohomologyLieDeriv_pPow`: `L_{δ ^ p} = (L_δ) ^ p` in exponential
  characteristic `p`.
* `Derivation.deRhamCohomologyLieDeriv_one`, `Derivation.deRhamCohomologyLieDeriv_mul`:
  `deRhamCohomologyLieDeriv` kills `1` and is a derivation for the product on de Rham cohomology.
* `Derivation.deRhamCohomologyLieDeriv_zero`, `Derivation.deRhamCohomologyLieDeriv_add`,
  `Derivation.deRhamCohomologyLieDeriv_neg`, `Derivation.deRhamCohomologyLieDeriv_sub`,
  `Derivation.deRhamCohomologyLieDeriv_sum`, `Derivation.smul_deRhamCohomologyLieDeriv`,
  `Derivation.deRhamCohomologyLieDeriv_commutator`:
  additive, `k`-linear, and Lie bracket compatibility in the derivation.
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

/-- The Lie derivative along `δ` descends to an additive endomorphism of relative algebraic
de Rham cohomology `(TauCeti.KaehlerDeRham.isDGAlgebra R S).Cohomology`. -/
def deRhamCohomologyLieDeriv (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) :
    (isDGAlgebra R S).Cohomology →+ (isDGAlgebra R S).Cohomology :=
  (isDGAlgebra R S).cohomologyMap (isDGAlgebra R S) (δ.deRhamLieDeriv hδ).toAddMonoidHom
    (fun a ↦ by simpa only [LinearMap.toAddMonoidHom_coe] using extDeriv_deRhamLieDeriv δ hδ a)

/-- `deRhamCohomologyLieDeriv` is the cohomology endomorphism induced by `deRhamLieDeriv`
via `IsDGAlgebra.cohomologyMap`. -/
theorem deRhamCohomologyLieDeriv_eq_cohomologyMap (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) :
    δ.deRhamCohomologyLieDeriv hδ =
      (isDGAlgebra R S).cohomologyMap (isDGAlgebra R S) (δ.deRhamLieDeriv hδ).toAddMonoidHom
        (fun a ↦ by
          simpa only [LinearMap.toAddMonoidHom_coe] using extDeriv_deRhamLieDeriv δ hδ a) :=
  (rfl)

/-- On the cohomology class of a cycle `ω`, `deRhamCohomologyLieDeriv` acts by applying
`IsDGAlgebra.cyclesMap` to `ω`. -/
@[simp]
theorem deRhamCohomologyLieDeriv_mk (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0)
    (ω : (isDGAlgebra R S).cycles) :
    δ.deRhamCohomologyLieDeriv hδ (Ideal.Quotient.mk (isDGAlgebra R S).boundaries.asIdeal ω) =
      Ideal.Quotient.mk (isDGAlgebra R S).boundaries.asIdeal
        ((isDGAlgebra R S).cyclesMap (isDGAlgebra R S) (δ.deRhamLieDeriv hδ).toAddMonoidHom
          (fun a ↦ by
            simpa only [LinearMap.toAddMonoidHom_coe] using extDeriv_deRhamLieDeriv δ hδ a) ω) :=
  (isDGAlgebra R S).cohomologyMap_mk (isDGAlgebra R S) _ _ ω

/-- **Independence of the lift**: two `k`-derivations of `S` that agree on the image of `R` act in
the same way on relative de Rham cohomology. -/
theorem deRhamCohomologyLieDeriv_eq_of_algebraMap_eq {δ₁ δ₂ : Derivation k S S}
    (h₁ : ∀ r : R, KaehlerDifferential.D R S (δ₁ (algebraMap R S r)) = 0)
    (h₂ : ∀ r : R, KaehlerDifferential.D R S (δ₂ (algebraMap R S r)) = 0)
    (h : ∀ r : R, δ₁ (algebraMap R S r) = δ₂ (algebraMap R S r)) :
    δ₁.deRhamCohomologyLieDeriv h₁ = δ₂.deRhamCohomologyLieDeriv h₂ := by
  rw [deRhamCohomologyLieDeriv_eq_cohomologyMap δ₁, deRhamCohomologyLieDeriv_eq_cohomologyMap δ₂,
    TauCeti.IsDGAlgebra.cohomologyMap_eq_iff]
  intro z hz
  simpa only [LinearMap.toAddMonoidHom_coe] using
    deRhamLieDeriv_sub_deRhamLieDeriv_mem_range_extDeriv (ε := subRelative δ₁ δ₂ h) h₁
      (fun s ↦ (subRelative_apply δ₁ δ₂ h s).symm) ((TauCeti.IsDGAlgebra.mem_cycles _).mp hz)

/-- `deRhamCohomologyLieDeriv` preserves each graded piece of relative de Rham cohomology. -/
theorem deRhamCohomologyLieDeriv_mem_cohomologyGrading (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) {n : ℤ}
    {x : (isDGAlgebra R S).Cohomology} (hx : x ∈ (isDGAlgebra R S).cohomologyGrading n) :
    δ.deRhamCohomologyLieDeriv hδ x ∈ (isDGAlgebra R S).cohomologyGrading n :=
  (isDGAlgebra R S).cohomologyMap_mem_cohomologyGrading (isDGAlgebra R S) _ _
    (fun _ ha ↦ δ.deRhamLieDeriv_mem_grading hδ ha) hx

/-- Every iterate of `deRhamCohomologyLieDeriv` preserves each degree of de Rham cohomology. -/
theorem deRhamCohomologyLieDeriv_iterate_mem_cohomologyGrading (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0)
    (n : ℕ) {m : ℤ} {x : (isDGAlgebra R S).Cohomology}
    (hx : x ∈ (isDGAlgebra R S).cohomologyGrading m) :
    (δ.deRhamCohomologyLieDeriv hδ)^[n] x ∈ (isDGAlgebra R S).cohomologyGrading m := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact δ.deRhamCohomologyLieDeriv_mem_cohomologyGrading hδ ih

/-- `deRhamCohomologyLieDeriv` annihilates the unit `1` of de Rham cohomology. -/
@[simp]
theorem deRhamCohomologyLieDeriv_one (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) :
    δ.deRhamCohomologyLieDeriv hδ 1 = 0 :=
  (isDGAlgebra R S).cohomologyMap_one (isDGAlgebra R S) _ _ (by simp)

/-- `deRhamCohomologyLieDeriv` annihilates natural-number scalars in de Rham cohomology. -/
@[simp]
theorem deRhamCohomologyLieDeriv_natCast (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) (n : ℕ) :
    δ.deRhamCohomologyLieDeriv hδ (n : (isDGAlgebra R S).Cohomology) = 0 := by
  rw [← nsmul_one, map_nsmul, deRhamCohomologyLieDeriv_one, smul_zero]

/-- `deRhamCohomologyLieDeriv` annihilates integer scalars in de Rham cohomology. -/
@[simp]
theorem deRhamCohomologyLieDeriv_intCast (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) (z : ℤ) :
    δ.deRhamCohomologyLieDeriv hδ (z : (isDGAlgebra R S).Cohomology) = 0 := by
  rw [← zsmul_one, map_zsmul, deRhamCohomologyLieDeriv_one, smul_zero]

/-- `deRhamCohomologyLieDeriv` is a derivation for the product on de Rham cohomology. -/
@[simp]
theorem deRhamCohomologyLieDeriv_mul (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0)
    (x y : (isDGAlgebra R S).Cohomology) :
    δ.deRhamCohomologyLieDeriv hδ (x * y) =
      δ.deRhamCohomologyLieDeriv hδ x * y + x * δ.deRhamCohomologyLieDeriv hδ y :=
  (isDGAlgebra R S).cohomologyMap_mul _ _ (fun a b ↦ δ.deRhamLieDeriv_mul hδ a b) x y

/-- `deRhamCohomologyLieDeriv` maps the zero derivation to zero. -/
@[simp]
theorem deRhamCohomologyLieDeriv_zero
    (h₀ : ∀ r : R, KaehlerDifferential.D R S ((0 : Derivation k S S) (algebraMap R S r)) = 0) :
    (0 : Derivation k S S).deRhamCohomologyLieDeriv h₀ = 0 :=
  ((isDGAlgebra R S).cohomologyMap_congr (isDGAlgebra R S) _ _
    (AddMonoidHom.ext fun _ ↦ by simp [deRhamLieDeriv_zero h₀])).trans
    ((isDGAlgebra R S).cohomologyMap_zero (isDGAlgebra R S))

/-- A derivation vanishing on `R` acts trivially on relative de Rham cohomology. -/
theorem deRhamCohomologyLieDeriv_eq_zero_of_apply_algebraMap_eq_zero {δ : Derivation k S S}
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0)
    (h0 : ∀ r : R, δ (algebraMap R S r) = 0) :
    δ.deRhamCohomologyLieDeriv hδ = 0 :=
  (deRhamCohomologyLieDeriv_eq_of_algebraMap_eq hδ (fun _ ↦ by simp)
    (fun r ↦ by simpa using h0 r)).trans (deRhamCohomologyLieDeriv_zero _)

/-- `deRhamCohomologyLieDeriv` is additive in the derivation. -/
theorem deRhamCohomologyLieDeriv_add {δ₁ δ₂ : Derivation k S S}
    (h₁ : ∀ r : R, KaehlerDifferential.D R S (δ₁ (algebraMap R S r)) = 0)
    (h₂ : ∀ r : R, KaehlerDifferential.D R S (δ₂ (algebraMap R S r)) = 0) :
    (δ₁ + δ₂).deRhamCohomologyLieDeriv (D_add_algebraMap_eq_zero h₁ h₂) =
      δ₁.deRhamCohomologyLieDeriv h₁ + δ₂.deRhamCohomologyLieDeriv h₂ :=
  ((isDGAlgebra R S).cohomologyMap_congr (isDGAlgebra R S) _ _
    (AddMonoidHom.ext fun _ ↦ by simp [deRhamLieDeriv_add h₁ h₂])).trans
    ((isDGAlgebra R S).cohomologyMap_add (isDGAlgebra R S) _ _ _ _)

/-- `deRhamCohomologyLieDeriv` respects negation of the derivation. -/
theorem deRhamCohomologyLieDeriv_neg {δ : Derivation k S S}
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) :
    (-δ).deRhamCohomologyLieDeriv (D_neg_algebraMap_eq_zero hδ) =
      -δ.deRhamCohomologyLieDeriv hδ :=
  ((isDGAlgebra R S).cohomologyMap_congr (isDGAlgebra R S) _ _
    (AddMonoidHom.ext fun _ ↦ by simp [deRhamLieDeriv_neg hδ])).trans
    ((isDGAlgebra R S).cohomologyMap_neg (isDGAlgebra R S) _ _)

/-- `deRhamCohomologyLieDeriv` respects subtraction of derivations. -/
theorem deRhamCohomologyLieDeriv_sub {δ₁ δ₂ : Derivation k S S}
    (h₁ : ∀ r : R, KaehlerDifferential.D R S (δ₁ (algebraMap R S r)) = 0)
    (h₂ : ∀ r : R, KaehlerDifferential.D R S (δ₂ (algebraMap R S r)) = 0) :
    (δ₁ - δ₂).deRhamCohomologyLieDeriv (D_sub_algebraMap_eq_zero h₁ h₂) =
      δ₁.deRhamCohomologyLieDeriv h₁ - δ₂.deRhamCohomologyLieDeriv h₂ :=
  ((isDGAlgebra R S).cohomologyMap_congr (isDGAlgebra R S) _ _
    (AddMonoidHom.ext fun _ ↦ by simp [deRhamLieDeriv_sub h₁ h₂])).trans
    ((isDGAlgebra R S).cohomologyMap_sub (isDGAlgebra R S) _ _ _ _)

/-- `deRhamCohomologyLieDeriv` respects finite sums of derivations. -/
theorem deRhamCohomologyLieDeriv_sum {ι : Type*} (t : Finset ι) (δ : ι → Derivation k S S)
    (hδ : ∀ i ∈ t, ∀ r : R, KaehlerDifferential.D R S (δ i (algebraMap R S r)) = 0) :
    (∑ i ∈ t, δ i).deRhamCohomologyLieDeriv (D_sum_algebraMap_eq_zero t δ hδ) =
      ∑ i ∈ t.attach, (δ i.val).deRhamCohomologyLieDeriv (hδ i.val i.property) :=
  ((isDGAlgebra R S).cohomologyMap_congr (isDGAlgebra R S) _ _
    (AddMonoidHom.ext fun _ ↦ by simp [deRhamLieDeriv_sum t δ hδ])).trans
    ((isDGAlgebra R S).cohomologyMap_sum (isDGAlgebra R S) t.attach
      (fun i ↦ ((δ i.val).deRhamLieDeriv (hδ i.val i.property)).toAddMonoidHom)
      (fun i ↦ extDeriv_deRhamLieDeriv (δ i.val) (hδ i.val i.property)))

/-- The Lie bracket of derivations maps to the commutator of their actions on de Rham
cohomology. -/
theorem deRhamCohomologyLieDeriv_commutator {δ₁ δ₂ : Derivation k S S}
    (h₁ : ∀ r : R, KaehlerDifferential.D R S (δ₁ (algebraMap R S r)) = 0)
    (h₂ : ∀ r : R, KaehlerDifferential.D R S (δ₂ (algebraMap R S r)) = 0)
    (x : (isDGAlgebra R S).Cohomology) :
    (⁅δ₁, δ₂⁆).deRhamCohomologyLieDeriv (D_commutator_algebraMap_eq_zero h₁ h₂) x =
      δ₁.deRhamCohomologyLieDeriv h₁ (δ₂.deRhamCohomologyLieDeriv h₂ x) -
        δ₂.deRhamCohomologyLieDeriv h₂ (δ₁.deRhamCohomologyLieDeriv h₁ x) := by
  have hcomp : ((⁅δ₁, δ₂⁆).deRhamLieDeriv (D_commutator_algebraMap_eq_zero h₁ h₂)).toAddMonoidHom =
      (δ₁.deRhamLieDeriv h₁).toAddMonoidHom.comp (δ₂.deRhamLieDeriv h₂).toAddMonoidHom -
        (δ₂.deRhamLieDeriv h₂).toAddMonoidHom.comp (δ₁.deRhamLieDeriv h₁).toAddMonoidHom :=
    AddMonoidHom.ext fun _ ↦ by simp [deRhamLieDeriv_commutator h₁ h₂]
  have heq :=
    ((isDGAlgebra R S).cohomologyMap_congr (isDGAlgebra R S)
      (extDeriv_deRhamLieDeriv ⁅δ₁, δ₂⁆ (D_commutator_algebraMap_eq_zero h₁ h₂)) _ hcomp).trans
    (((isDGAlgebra R S).cohomologyMap_sub (isDGAlgebra R S) _ _ _ _).trans
      (by
        rw [(isDGAlgebra R S).cohomologyMap_comp (isDGAlgebra R S) (isDGAlgebra R S)
          _ _ (extDeriv_deRhamLieDeriv δ₁ h₁)
            (extDeriv_deRhamLieDeriv δ₂ h₂),
          (isDGAlgebra R S).cohomologyMap_comp (isDGAlgebra R S) (isDGAlgebra R S)
            _ _ (extDeriv_deRhamLieDeriv δ₂ h₂)
            (extDeriv_deRhamLieDeriv δ₁ h₁)]))
  exact DFunLike.congr_fun heq x

/-- **`R`-linearity in the derivation**: `L_{r • δ} = r • L_δ` on relative de Rham cohomology, for
`r : R`. -/
theorem algebraMap_smul_deRhamCohomologyLieDeriv (r : R) {δ : Derivation k S S}
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0)
    (x : (isDGAlgebra R S).Cohomology) :
    (algebraMap R S r • δ).deRhamCohomologyLieDeriv (D_algebraMap_smul_algebraMap_eq_zero r hδ) x =
      r • δ.deRhamCohomologyLieDeriv hδ x :=
  DFunLike.congr_fun
    (((isDGAlgebra R S).cohomologyMap_congr (isDGAlgebra R S)
      (extDeriv_deRhamLieDeriv _ (D_algebraMap_smul_algebraMap_eq_zero r hδ)) _
      (AddMonoidHom.ext fun a ↦ by
        simpa only [LinearMap.toAddMonoidHom_coe, AddMonoidHom.smul_apply] using
          algebraMap_smul_deRhamLieDeriv r hδ a)).trans
    ((isDGAlgebra R S).cohomologyMap_smul (isDGAlgebra R S) r _ (extDeriv_deRhamLieDeriv δ hδ))) x

/-- **`p`-th powers**: in exponential characteristic `p`, the action of `δ.pPow p` on relative
de Rham cohomology is the `p`-fold iterate of the action of `δ`. -/
theorem deRhamCohomologyLieDeriv_pPow (p : ℕ) [ExpChar S p] {δ : Derivation k S S}
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0)
    (x : (isDGAlgebra R S).Cohomology) :
    (δ.pPow p).deRhamCohomologyLieDeriv (D_pPow_algebraMap_eq_zero p hδ) x =
      (δ.deRhamCohomologyLieDeriv hδ)^[p] x :=
  congrFun ((isDGAlgebra R S).cohomologyMap_iterate _ (extDeriv_deRhamLieDeriv δ hδ) p
    (extDeriv_deRhamLieDeriv _ (D_pPow_algebraMap_eq_zero p hδ)) (funext fun a ↦ by
      simpa using (LinearMap.congr_fun (deRhamLieDeriv_pPow p δ hδ) a).trans
        (pow_apply_eq_iterate _ _ _))) x

section Compatible

variable [Algebra k R] [IsScalarTower k R S]

/-- In a scalar tower `k → R → S`, `deRhamCohomologyLieDeriv` is `k`-linear in the derivation. -/
theorem smul_deRhamCohomologyLieDeriv (c : k) {δ : Derivation k S S}
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0)
    (x : (isDGAlgebra R S).Cohomology) :
    (c • δ).deRhamCohomologyLieDeriv (D_smul_algebraMap_eq_zero c hδ) x =
      (algebraMap k R c) • δ.deRhamCohomologyLieDeriv hδ x := by
  rw [deRhamCohomologyLieDeriv_eq_of_algebraMap_eq _
    (D_algebraMap_smul_algebraMap_eq_zero (algebraMap k R c) hδ)
    (fun r ↦ by simp [← IsScalarTower.algebraMap_apply k R S, algebraMap_smul S])]
  exact algebraMap_smul_deRhamCohomologyLieDeriv (algebraMap k R c) hδ x

/-- **Independence of the lift for compatible pairs**: if `P` and `Q` lift the same derivation of
`R`, then they act in the same way on relative de Rham cohomology. -/
theorem Compatible.deRhamCohomologyLieDeriv_eq_of_snd_eq (P Q : Derivation.couple k R S)
    (h : P.val.2 = Q.val.2) :
    P.val.1.deRhamCohomologyLieDeriv (Compatible.D_apply_algebraMap_eq_zero P) =
      Q.val.1.deRhamCohomologyLieDeriv (Compatible.D_apply_algebraMap_eq_zero Q) :=
  deRhamCohomologyLieDeriv_eq_of_algebraMap_eq _ _ (Compatible.apply_algebraMap_eq P Q h)

-- The high priority makes `simp` try this rule before the generic `map_smul`, whose search for a
-- semilinear structure on this additive map runs out of heartbeats.
/-- **Connection Leibniz rule over the base ring**: for a compatible derivation pair
`P : Derivation.couple k R S`, the induced operator on relative de Rham cohomology satisfies
`L_P (r • x) = P.val.2 r • x + r • L_P x`. -/
@[simp high]
theorem Compatible.deRhamCohomologyLieDeriv_smul (P : Derivation.couple k R S) (r : R)
    (x : (isDGAlgebra R S).Cohomology) :
    P.val.1.deRhamCohomologyLieDeriv (Compatible.D_apply_algebraMap_eq_zero P) (r • x) =
      P.val.2 r • x +
        r • P.val.1.deRhamCohomologyLieDeriv (Compatible.D_apply_algebraMap_eq_zero P) x := by
  obtain ⟨ω, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [← Ideal.Quotient.mk_smul, deRhamCohomologyLieDeriv_mk, ← map_add]
  refine congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_)
  have hP : P.val.1 (algebraMap R S r) = algebraMap R S (P.val.2 r) := Compatible.apply P r
  simpa [hP, algebraMap_smul S] using
    P.val.1.deRhamLieDeriv_smul (Compatible.D_apply_algebraMap_eq_zero P) (algebraMap R S r) ω.val

end Compatible

end

end Derivation
