/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.Lie.Basic
import TauCeti.RingTheory.MvPowerSeries.ImplicitFunction
import TauCeti.RingTheory.MvPowerSeries.Order

/-!
# The formal inverse of a formal Lie group

Let `F(X, Y)` be a commutative formal Lie group of dimension `n` over a commutative ring `R`. Its
**formal inverse** is the unique tuple `ι(X)` of `n` power series in `n` variables with zero
constant coefficients such that

  `F(X, ι(X)) = 0 = F(ι(X), X)`.

No inverse needs to be part of the data of a formal Lie group: it exists over every commutative
ring because the law is `X + Y` modulo terms of degree at least two, so the equation
`F(X, ι(X)) = 0` can be solved degree by degree. The solution is the coordinate implicit function
`MvPowerSeries.existsUnique_subst_sumElim_X_eq_zero_of_killCompl_eq_X`, applied to the left unit
law `FormalLieGroup.killCompl_inr_law`.

From the group laws, substituting a family `f` of series into `ι` gives the unique inverse of `f`
on either side, `ι` is an involution, and `ι` is additive: `ι(F(X, Y)) = F(ι(X), ι(Y))`. The last
identity makes negation of formal Lie group homomorphisms well defined.

## Main definitions

* `FormalLieGroup.addInvX`: the formal inverse `ι(X)` of a formal Lie group.

## Main results

* `FormalLieGroup.subst_X_addInvX_eq_zero`, `FormalLieGroup.subst_addInvX_X_eq_zero`:
  `F(X, ι(X)) = 0 = F(ι(X), X)`.
* `FormalLieGroup.coeff_single_addInvX`: `ι(X) = -X + (terms of degree at least two)`.
* `FormalLieGroup.eq_subst_addInvX_iff_subst_left_eq_zero`,
  `FormalLieGroup.eq_subst_addInvX_iff_subst_right_eq_zero`: uniqueness of inverses on either
  side, for every substitutable family.
* `FormalLieGroup.subst_addInvX_addInvX`: `ι(ι(X)) = X`.
* `FormalLieGroup.subst_addInvX_law_subst`: `ι(F(f, g)) = F(ι(f), ι(g))`.

## References

* J. Stix, *A course on finite flat group schemes and p-divisible groups* (2012), §10.2.2, p. 59.
-/

public section

open MvPowerSeries

namespace TauCeti.FormalLieGroup

variable {R : Type*} [CommRing R] (F : FormalLieGroup R) {σ : Type*}

/-- The **formal inverse** `ι(X)` of a formal Lie group `F`: the unique tuple of series with zero
constant coefficients such that `F(X, ι(X)) = 0` (`FormalLieGroup.subst_X_addInvX_eq_zero`). -/
noncomputable def addInvX : Fin F.dimension → MvPowerSeries (Fin F.dimension) R :=
  (existsUnique_subst_sumElim_X_eq_zero_of_killCompl_eq_X F.law
    F.killCompl_inr_law).exists.choose.val

/-- Each coordinate of the formal inverse has zero constant coefficient. -/
@[simp]
theorem constantCoeff_addInvX (i : Fin F.dimension) : constantCoeff (F.addInvX i) = 0 :=
  (existsUnique_subst_sumElim_X_eq_zero_of_killCompl_eq_X F.law
    F.killCompl_inr_law).exists.choose.prop i

/-- The formal inverse can be substituted into power series. -/
theorem hasSubst_addInvX : HasSubst F.addInvX :=
  hasSubst_of_constantCoeff_zero F.constantCoeff_addInvX

/-- **The formal inverse is a right inverse**: `F(X, ι(X)) = 0`. -/
@[simp]
theorem subst_X_addInvX_eq_zero (i : Fin F.dimension) :
    (F.law i).subst (Sum.elim X F.addInvX) = 0 := by
  have h := (existsUnique_subst_sumElim_X_eq_zero_of_killCompl_eq_X
    F.law F.killCompl_inr_law).exists.choose_spec i
  rw [substAlgHom_apply] at h
  exact h

/-- The linear part of the formal inverse is `-X`: `ι(X) = -X + (terms of degree at least two)`.
This is the multivariate form of `FormalGroup.coeff_one_addInvX`. -/
@[simp]
theorem coeff_single_addInvX (i j : Fin F.dimension) :
    coeff (Finsupp.single j 1) (F.addInvX i) = if i = j then -1 else 0 := by
  -- Compare `F(X, ι(X)) = 0` with `F(X, 0) = X` in degree one.
  have h := (F.law i).coeff_subst_sub_subst_of_degree_le (n := 1)
    (a := Sum.elim X F.addInvX) (b := Sum.elim X fun _ ↦ 0)
    (by rintro (_ | _) <;> simp) (by rintro (_ | _) <;> simp)
    (by rintro (_ | _) <;> simp [one_le_order_iff_constCoeff_eq_zero])
    (e := Finsupp.single j 1) (by simp)
  rw [F.subst_X_addInvX_eq_zero, F.law_zero_right, Fintype.sum_sum_type] at h
  have h' : -(if j = i then (1 : R) else 0) = coeff (Finsupp.single j 1) (F.addInvX i) := by
    simpa [coeff_index_single_X] using h
  rw [← h', apply_ite Neg.neg, neg_zero]
  exact if_congr eq_comm rfl rfl

/-- Substituting a substitutable family `f` into the formal inverse gives a substitutable
family. -/
theorem hasSubst_subst_addInvX {f : Fin F.dimension → MvPowerSeries σ R} (hf : HasSubst f) :
    HasSubst fun j ↦ (F.addInvX j).subst f := by
  simpa only [substAlgHom_apply] using F.hasSubst_addInvX.comp hf

/-- Substituting a family `f` into the formal inverse gives a right inverse of `f`:
`F(f, ι(f)) = 0`. -/
@[simp]
theorem subst_self_addInvX_eq_zero {f : Fin F.dimension → MvPowerSeries σ R} (hf : HasSubst f)
    (i : Fin F.dimension) :
    (F.law i).subst (Sum.elim f fun j ↦ (F.addInvX j).subst f) = 0 := by
  have hfamily : (fun k ↦ subst f (Sum.elim X F.addInvX k)) =
      Sum.elim f fun j ↦ (F.addInvX j).subst f := by
    rw [← Function.comp_def (subst f), Sum.comp_elim]
    simp only [Function.comp_def, subst_X hf]
  have hzero : subst f (0 : MvPowerSeries (Fin F.dimension) R) = 0 := by
    rw [← coe_substAlgHom hf, map_zero]
  have h := congrArg (subst f) (F.subst_X_addInvX_eq_zero i)
  rwa [subst_comp_subst_apply (HasSubst.X.sumElim F.hasSubst_addInvX) hf, hfamily, hzero] at h

/-- Substituting a family `f` into the formal inverse gives a left inverse of `f`:
`F(ι(f), f) = 0`. -/
@[simp]
theorem subst_addInvX_self_eq_zero {f : Fin F.dimension → MvPowerSeries σ R} (hf : HasSubst f)
    (i : Fin F.dimension) :
    (F.law i).subst (Sum.elim (fun j ↦ (F.addInvX j).subst f) f) = 0 :=
  (F.law_comm' hf (F.hasSubst_subst_addInvX hf) i).trans (F.subst_self_addInvX_eq_zero hf i)

/-- **The formal inverse is a left inverse**: `F(ι(X), X) = 0`. -/
@[simp]
theorem subst_addInvX_X_eq_zero (i : Fin F.dimension) :
    (F.law i).subst (Sum.elim F.addInvX X) = 0 := by
  simpa only [subst_self, id_eq] using F.subst_addInvX_self_eq_zero HasSubst.X i

/-- A right inverse of a substitutable family `f` is the substitution of `f` into the formal
inverse: `g = ι(f)` exactly when `F(f, g) = 0`. -/
theorem eq_subst_addInvX_iff_subst_right_eq_zero {f g : Fin F.dimension → MvPowerSeries σ R}
    (hf : HasSubst f) (hg : HasSubst g) :
    g = (fun j ↦ (F.addInvX j).subst f) ↔ ∀ i, (F.law i).subst (Sum.elim f g) = 0 := by
  refine ⟨fun h ↦ h ▸ F.subst_self_addInvX_eq_zero hf, fun h ↦ funext fun i ↦ ?_⟩
  -- `g = F(0, g) = F(F(ι(f), f), g) = F(ι(f), F(f, g)) = F(ι(f), 0) = ι(f)`.
  have hι := F.hasSubst_subst_addInvX hf
  calc g i = (F.law i).subst (Sum.elim (fun _ ↦ 0) g) := (F.law_zero_left' hg i).symm
    _ = (F.law i).subst (Sum.elim (fun j ↦ (F.law j).subst
          (Sum.elim (fun j ↦ (F.addInvX j).subst f) f)) g) := by
      simp only [F.subst_addInvX_self_eq_zero hf]
    _ = (F.law i).subst (Sum.elim (fun j ↦ (F.addInvX j).subst f)
          (fun j ↦ (F.law j).subst (Sum.elim f g))) := F.law_assoc' hι hf hg i
    _ = (F.law i).subst (Sum.elim (fun j ↦ (F.addInvX j).subst f) fun _ ↦ 0) := by
      simp only [h]
    _ = (F.addInvX i).subst f := F.law_zero_right' hι i

/-- A left inverse of a substitutable family `f` is the substitution of `f` into the formal
inverse: `g = ι(f)` exactly when `F(g, f) = 0`. -/
theorem eq_subst_addInvX_iff_subst_left_eq_zero {f g : Fin F.dimension → MvPowerSeries σ R}
    (hf : HasSubst f) (hg : HasSubst g) :
    g = (fun j ↦ (F.addInvX j).subst f) ↔ ∀ i, (F.law i).subst (Sum.elim g f) = 0 := by
  simp only [F.eq_subst_addInvX_iff_subst_right_eq_zero hf hg, F.law_comm' hf hg]

/-- The formal inverse is the only right inverse of `X`: a substitutable tuple `g` satisfies
`F(X, g(X)) = 0` exactly when `g = ι`. -/
theorem eq_addInvX_iff_subst_right_eq_zero
    {g : Fin F.dimension → MvPowerSeries (Fin F.dimension) R} (hg : HasSubst g) :
    g = F.addInvX ↔ ∀ i, (F.law i).subst (Sum.elim X g) = 0 := by
  simpa only [subst_self, id_eq] using F.eq_subst_addInvX_iff_subst_right_eq_zero HasSubst.X hg

/-- The formal inverse is the only left inverse of `X`: a substitutable tuple `g` satisfies
`F(g(X), X) = 0` exactly when `g = ι`. -/
theorem eq_addInvX_iff_subst_left_eq_zero
    {g : Fin F.dimension → MvPowerSeries (Fin F.dimension) R} (hg : HasSubst g) :
    g = F.addInvX ↔ ∀ i, (F.law i).subst (Sum.elim g X) = 0 := by
  simpa only [subst_self, id_eq] using F.eq_subst_addInvX_iff_subst_left_eq_zero HasSubst.X hg

/-- The formal inverse is an involution: `ι(ι(X)) = X`. -/
@[simp]
theorem subst_addInvX_addInvX (i : Fin F.dimension) :
    (F.addInvX i).subst F.addInvX = X i :=
  (congrFun ((F.eq_subst_addInvX_iff_subst_left_eq_zero F.hasSubst_addInvX HasSubst.X).mpr
    F.subst_X_addInvX_eq_zero) i).symm

/-- **The formal inverse is additive**: `ι(F(f, g)) = F(ι(f), ι(g))` for substitutable
families `f` and `g`. This uses the commutativity of the law. -/
theorem subst_addInvX_law_subst {f g : Fin F.dimension → MvPowerSeries σ R}
    (hf : HasSubst f) (hg : HasSubst g) (i : Fin F.dimension) :
    (F.addInvX i).subst (fun j ↦ (F.law j).subst (Sum.elim f g)) =
      (F.law i).subst (Sum.elim (fun j ↦ (F.addInvX j).subst f)
        fun j ↦ (F.addInvX j).subst g) := by
  have hfg := F.hasSubst_law_subst hf hg
  have hιf := F.hasSubst_subst_addInvX hf
  have hιg := F.hasSubst_subst_addInvX hg
  refine (congrFun ((F.eq_subst_addInvX_iff_subst_right_eq_zero hfg
    (F.hasSubst_law_subst hιf hιg)).mpr fun k ↦ ?_) i).symm
  -- `F(F(f, g), F(ι(f), ι(g))) = F(F(f, ι(f)), F(g, ι(g))) = F(0, 0) = 0`.
  rw [F.law_law_law_comm' hf hg hιf hιg k]
  simp only [F.subst_self_addInvX_eq_zero hf, F.subst_self_addInvX_eq_zero hg]
  exact F.law_zero_left' (f := fun _ ↦ (0 : MvPowerSeries σ R)) HasSubst.zero k

end TauCeti.FormalLieGroup
