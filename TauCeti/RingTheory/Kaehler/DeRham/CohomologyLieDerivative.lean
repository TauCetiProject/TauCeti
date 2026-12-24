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
`δ.deRhamLieDeriv hδ` commutes with `TauCeti.KaehlerDeRham.extDeriv R S`, it descends via
`TauCeti.IsDGAlgebra.cohomologyEnd` to an additive endomorphism `δ.deRhamCohomologyLieDeriv hδ`
of the relative algebraic de Rham cohomology `(TauCeti.KaehlerDeRham.isDGAlgebra R S).Cohomology`.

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

/-- The Lie derivative along `δ` restricts to an additive endomorphism of the cycles of
`TauCeti.KaehlerDeRham.isDGAlgebra R S`. -/
def deRhamLieDerivCycle (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) :
    (isDGAlgebra R S).cycles →+ (isDGAlgebra R S).cycles :=
  (isDGAlgebra R S).cyclesEnd (δ.deRhamLieDeriv hδ).toAddMonoidHom (extDeriv_deRhamLieDeriv δ hδ)

/-- `deRhamLieDerivCycle` is the restriction of `deRhamLieDeriv` via `IsDGAlgebra.cyclesEnd`. -/
theorem deRhamLieDerivCycle_eq_cyclesEnd (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) :
    δ.deRhamLieDerivCycle hδ =
      (isDGAlgebra R S).cyclesEnd (δ.deRhamLieDeriv hδ).toAddMonoidHom
        (extDeriv_deRhamLieDeriv δ hδ) :=
  (rfl)

/-- The underlying form of `δ.deRhamLieDerivCycle hδ ω` is `δ.deRhamLieDeriv hδ ω.val`. -/
@[simp]
theorem coe_deRhamLieDerivCycle (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0)
    (ω : (isDGAlgebra R S).cycles) :
    (δ.deRhamLieDerivCycle hδ ω : ExteriorAlgebra S Ω[S⁄R]) = δ.deRhamLieDeriv hδ ω.val :=
  (isDGAlgebra R S).coe_cyclesEnd _ _ ω

/-- The Lie derivative along `δ` descends to an additive endomorphism of relative algebraic
de Rham cohomology `(TauCeti.KaehlerDeRham.isDGAlgebra R S).Cohomology`. -/
def deRhamCohomologyLieDeriv (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) :
    (isDGAlgebra R S).Cohomology →+ (isDGAlgebra R S).Cohomology :=
  (isDGAlgebra R S).cohomologyEnd (δ.deRhamLieDeriv hδ).toAddMonoidHom
    (extDeriv_deRhamLieDeriv δ hδ)

/-- `deRhamCohomologyLieDeriv` is the cohomology endomorphism induced by `deRhamLieDeriv`
via `IsDGAlgebra.cohomologyEnd`. -/
theorem deRhamCohomologyLieDeriv_eq_cohomologyEnd (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) :
    δ.deRhamCohomologyLieDeriv hδ =
      (isDGAlgebra R S).cohomologyEnd (δ.deRhamLieDeriv hδ).toAddMonoidHom
        (extDeriv_deRhamLieDeriv δ hδ) :=
  (rfl)

/-- On the cohomology class of a cycle `ω`, `deRhamCohomologyLieDeriv` acts by applying
`deRhamLieDerivCycle` to `ω`. -/
@[simp]
theorem deRhamCohomologyLieDeriv_mk (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0)
    (ω : (isDGAlgebra R S).cycles) :
    δ.deRhamCohomologyLieDeriv hδ (Ideal.Quotient.mk (isDGAlgebra R S).boundaries.asIdeal ω) =
      Ideal.Quotient.mk (isDGAlgebra R S).boundaries.asIdeal (δ.deRhamLieDerivCycle hδ ω) :=
  (isDGAlgebra R S).cohomologyEnd_mk _ _ ω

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
    δ.deRhamCohomologyLieDeriv hδ x ∈ (isDGAlgebra R S).cohomologyGrading n :=
  (isDGAlgebra R S).cohomologyEnd_mem_cohomologyGrading _ _
    (fun _ ha ↦ δ.deRhamLieDeriv_mem_grading hδ ha) hx

/-- `deRhamCohomologyLieDeriv` annihilates the unit `1` of de Rham cohomology. -/
@[simp]
theorem deRhamCohomologyLieDeriv_one (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) :
    δ.deRhamCohomologyLieDeriv hδ 1 = 0 :=
  (isDGAlgebra R S).cohomologyEnd_one _ _ (by simp)

/-- `deRhamCohomologyLieDeriv` is a derivation for the product on de Rham cohomology. -/
@[simp]
theorem deRhamCohomologyLieDeriv_mul (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0)
    (x y : (isDGAlgebra R S).Cohomology) :
    δ.deRhamCohomologyLieDeriv hδ (x * y) =
      δ.deRhamCohomologyLieDeriv hδ x * y + x * δ.deRhamCohomologyLieDeriv hδ y :=
  (isDGAlgebra R S).cohomologyEnd_mul _ _ (fun a b ↦ δ.deRhamLieDeriv_mul hδ a b) x y

/-- `deRhamCohomologyLieDeriv` maps the zero derivation to zero. -/
@[simp]
theorem deRhamCohomologyLieDeriv_zero
    (h₀ : ∀ r : R, KaehlerDifferential.D R S ((0 : Derivation k S S) (algebraMap R S r)) = 0) :
    (0 : Derivation k S S).deRhamCohomologyLieDeriv h₀ = 0 :=
  ((isDGAlgebra R S).cohomologyEnd_congr _ _
    (AddMonoidHom.ext fun _ ↦ by simp [deRhamLieDeriv_zero h₀])).trans
    (isDGAlgebra R S).cohomologyEnd_zero

/-- `deRhamCohomologyLieDeriv` is additive in the derivation. -/
theorem deRhamCohomologyLieDeriv_add {δ₁ δ₂ : Derivation k S S}
    (h₁ : ∀ r : R, KaehlerDifferential.D R S (δ₁ (algebraMap R S r)) = 0)
    (h₂ : ∀ r : R, KaehlerDifferential.D R S (δ₂ (algebraMap R S r)) = 0) :
    (δ₁ + δ₂).deRhamCohomologyLieDeriv (D_add_algebraMap_eq_zero h₁ h₂) =
      δ₁.deRhamCohomologyLieDeriv h₁ + δ₂.deRhamCohomologyLieDeriv h₂ :=
  ((isDGAlgebra R S).cohomologyEnd_congr _ _
    (AddMonoidHom.ext fun _ ↦ by simp [deRhamLieDeriv_add h₁ h₂])).trans
    ((isDGAlgebra R S).cohomologyEnd_add _ _ _ _)

/-- `deRhamCohomologyLieDeriv` respects negation of the derivation. -/
theorem deRhamCohomologyLieDeriv_neg {δ : Derivation k S S}
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) :
    (-δ).deRhamCohomologyLieDeriv (D_neg_algebraMap_eq_zero hδ) =
      -δ.deRhamCohomologyLieDeriv hδ :=
  ((isDGAlgebra R S).cohomologyEnd_congr _ _
    (AddMonoidHom.ext fun _ ↦ by simp [deRhamLieDeriv_neg hδ])).trans
    ((isDGAlgebra R S).cohomologyEnd_neg _ _)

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
  have hcomp : ((⁅δ₁, δ₂⁆).deRhamLieDeriv (D_commutator_algebraMap_eq_zero h₁ h₂)).toAddMonoidHom =
      (δ₁.deRhamLieDeriv h₁).toAddMonoidHom.comp (δ₂.deRhamLieDeriv h₂).toAddMonoidHom -
        (δ₂.deRhamLieDeriv h₂).toAddMonoidHom.comp (δ₁.deRhamLieDeriv h₁).toAddMonoidHom :=
    AddMonoidHom.ext fun a ↦ LinearMap.congr_fun (deRhamLieDeriv_commutator h₁ h₂) a
  have heq :=
    ((isDGAlgebra R S).cohomologyEnd_congr
      (extDeriv_deRhamLieDeriv ⁅δ₁, δ₂⁆ (D_commutator_algebraMap_eq_zero h₁ h₂)) _ hcomp).trans
    (((isDGAlgebra R S).cohomologyEnd_sub _ _ _ _).trans
      (by
        rw [(isDGAlgebra R S).cohomologyEnd_comp _ _ (extDeriv_deRhamLieDeriv δ₁ h₁)
            (extDeriv_deRhamLieDeriv δ₂ h₂),
          (isDGAlgebra R S).cohomologyEnd_comp _ _ (extDeriv_deRhamLieDeriv δ₂ h₂)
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
    (((isDGAlgebra R S).cohomologyEnd_congr
      (extDeriv_deRhamLieDeriv _ (D_algebraMap_smul_algebraMap_eq_zero r hδ)) _
      (AddMonoidHom.ext fun a ↦ algebraMap_smul_deRhamLieDeriv r hδ a)).trans
    ((isDGAlgebra R S).cohomologyEnd_smul r _ (extDeriv_deRhamLieDeriv δ hδ))) x

/-- **`p`-th powers**: in exponential characteristic `p`, the action of `δ.pPow p` on relative
de Rham cohomology is the `p`-fold iterate of the action of `δ`. -/
theorem deRhamCohomologyLieDeriv_pPow (p : ℕ) [ExpChar S p] {δ : Derivation k S S}
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0)
    (x : (isDGAlgebra R S).Cohomology) :
    (δ.pPow p).deRhamCohomologyLieDeriv (D_pPow_algebraMap_eq_zero p hδ) x =
      (δ.deRhamCohomologyLieDeriv hδ)^[p] x :=
  congrFun ((isDGAlgebra R S).cohomologyEnd_iterate _ (extDeriv_deRhamLieDeriv δ hδ) p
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
  have hsmul : ((c • δ).deRhamLieDeriv (D_smul_algebraMap_eq_zero c hδ)).toAddMonoidHom =
      algebraMap k R c • (δ.deRhamLieDeriv hδ).toAddMonoidHom :=
    AddMonoidHom.ext fun a ↦ by
      simpa [algebraMap_smul R] using LinearMap.congr_fun (smul_deRhamLieDeriv c hδ) a
  have heq :=
    ((isDGAlgebra R S).cohomologyEnd_congr
      (extDeriv_deRhamLieDeriv (c • δ) (D_smul_algebraMap_eq_zero c hδ)) _ hsmul).trans
    ((isDGAlgebra R S).cohomologyEnd_smul (algebraMap k R c) _ (extDeriv_deRhamLieDeriv δ hδ))
  exact DFunLike.congr_fun heq x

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
