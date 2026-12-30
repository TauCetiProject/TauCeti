/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.DeRham.Pullback
import TauCeti.Algebra.BigOperators.Associated
import TauCeti.LinearAlgebra.ExteriorPower.RestrictScalars
import TauCeti.RingTheory.Derivation.Basic
import TauCeti.RingTheory.DeRham.FormallyEtale.Basic

/-!
# Logarithmic differential forms along a normal crossings divisor

Let `R` be a commutative `A`-algebra, `f : R`, and `T = R[1/f]` the localization away from `f`.
A form `η ∈ Ωᵖ_(T/A)` has *at most a simple pole along `f = 0`* when `f • η` extends to a regular
`p`-form on `R` (`simplePoleForms`), and is *logarithmic along `f = 0`* when both `f • η` and
`f • dη` extend to regular forms on `R` (`logForms`, Deligne, Prop. (3.1.3)(i)). These form a
cochain subcomplex `TauCeti.DeRham.logComplex A R T f`. Every unit `u : Tˣ` has a closed ordinary
`1`-form `TauCeti.DeRham.dlogForm A T u = u⁻¹ du`, which lies in `logForms A R T f 1` when
`(u : T) = algebraMap R T g` for a divisor `g ∣ f` (`TauCeti.DeRham.dlogForm_mem_logForms`).

For normal crossings coordinates `x : ι → R` and a finite subset `s : Finset ι` with
`f = ∏ i ∈ s, x i`, assume:
1. the differentials `D A R (x i)` form an `R`-basis `b : Module.Basis ι R Ω[R⁄A]`,
2. each `x i` for `i ∈ s` is a non-zero-divisor in `R` (`∀ i ∈ s, x i ∈ nonZeroDivisors R`), and
3. each `x i` for `i ∈ s` cancels products of the other divisor factors:
   `∀ i ∈ s, ∀ t ⊆ s, i ∉ t → ∀ y, x i ∣ (∏ j ∈ t, x j) * y → x i ∣ y`.

Under these hypotheses, logarithmic `n`-forms admit an explicit `R`-basis
`TauCeti.DeRham.logFormsBasis` indexed by `Set.powersetCard ι n`, are free over `R`
(`TauCeti.DeRham.free_logForms`), and—when `ι` is finite and `R` satisfies
`StrongRankCondition R`—have `R`-rank `(Fintype.card ι).choose n`
(`TauCeti.DeRham.finrank_logForms`). In degree one they have basis `dx i / x i` (`i ∈ s`) and
`dx j` (`j ∉ s`) (`TauCeti.DeRham.logFormsBasisOne`), and exterior multiplication gives
`⋀[R]^n Ω¹(log D) ≃ₗ[R] Ωⁿ(log D)` (`TauCeti.DeRham.exteriorPowerLogFormsEquiv`) as well as
wedge closure across degrees (`TauCeti.DeRham.wedge_mem_logForms`,
`TauCeti.DeRham.logFormsWedge`).

## Main definitions

* `pullbackLogForms` pulls regular forms back to logarithmic forms in the localization.
* `logBasisFactor` is the coordinate factor for a logarithmic basis one-form.
* `logFormsWedgeLeft` wedges on the left with a fixed logarithmic one-form.

* `TauCeti.DeRham.simplePoleForms`, `TauCeti.DeRham.logForms`: simple-pole and logarithmic forms.
* `TauCeti.DeRham.logD`, `TauCeti.DeRham.logComplex`, `TauCeti.DeRham.logComplexInclusion`:
  logarithmic de Rham differential, complex, and inclusion into `complex A T`.
* `TauCeti.DeRham.logFormsBasis`, `TauCeti.DeRham.logFormsBasisOne`,
  `TauCeti.DeRham.exteriorPowerLogFormsEquiv`, `TauCeti.DeRham.logFormsWedge`:
  bases, `⋀ⁿ Ω¹(log D) ≃ₗ Ωⁿ(log D)`, and wedge multiplication in normal crossings coordinates.

## References

* P. Deligne, *Théorie de Hodge II*, Publ. Math. IHÉS 40 (1971), (3.1.2) and Prop. (3.1.3)(i).
* K. Saito, *Theory of logarithmic differential forms and logarithmic vector fields*,
  J. Fac. Sci. Univ. Tokyo Sect. IA Math. 27 (1980), §1.
-/

universe u

public section

namespace TauCeti.DeRham

open CategoryTheory _root_.KaehlerDifferential _root_.exteriorPower

section General

variable {A R T : Type*} [CommRing A] [CommRing R] [CommRing T] [Algebra A R] [Algebra A T]
  [Algebra R T] [IsScalarTower A R T]

variable (A R T)

/-- `n`-forms on `T` over `A` with at most a simple pole along `f : R`: those `η` for which
`f • η` lies in the image of `Ωⁿ_(R/A) → Ωⁿ_(T/A)`. -/
noncomputable def simplePoleForms (f : R) (n : ℕ) : Submodule R (Forms A T n) :=
  ((LinearMap.range (pullbackTowerLinear A R T n)).comap (LinearMap.lsmul R (Forms A T n) f)).copy
    {η | f • η ∈ Set.range (pullback (IsScalarTower.toAlgHom A R T) n)} (by
      ext η
      simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_comap, LinearMap.lsmul_apply,
        LinearMap.mem_range, Set.mem_range, pullbackTowerLinear_apply])

variable {A R T}

/-- Membership in `simplePoleForms A R T f n`. -/
theorem mem_simplePoleForms_iff (f : R) (n : ℕ) (η : Forms A T n) :
    η ∈ simplePoleForms A R T f n ↔ f • η ∈ Set.range (pullback (IsScalarTower.toAlgHom A R T) n) :=
  Iff.rfl

/-- Every regular form on `R` pulls back to a form with at most a simple pole along `f`. -/
theorem pullback_mem_simplePoleForms (f : R) (n : ℕ) (ω : Forms A R n) :
    pullback (IsScalarTower.toAlgHom A R T) n ω ∈ simplePoleForms A R T f n := by
  rw [mem_simplePoleForms_iff]
  exact ⟨f • ω, pullback_toAlgHom_smul f ω⟩

/-- On the localization `T = R[1/f]`, `(1 / f) • f* ω` has at most a simple pole along `f`. -/
theorem invSelf_smul_pullback_mem_simplePoleForms (f : R) [IsLocalization.Away f T]
    (n : ℕ) (ω : Forms A R n) :
    IsLocalization.Away.invSelf (S := T) f • pullback (IsScalarTower.toAlgHom A R T) n ω ∈
      simplePoleForms A R T f n := by
  rw [mem_simplePoleForms_iff]
  exact ⟨ω, by
    rw [← IsScalarTower.algebraMap_smul (R := R) (A := T), smul_smul,
      IsLocalization.Away.mul_invSelf, one_smul]⟩

/-- Multiplying `f` on the left by a unit of `R` does not change `simplePoleForms`. -/
theorem simplePoleForms_unit_mul (u : Rˣ) (f : R) (n : ℕ) :
    simplePoleForms A R T ((u : R) * f) n = simplePoleForms A R T f n := by
  ext η
  simp only [simplePoleForms, Submodule.copy_eq, Submodule.mem_comap,
    LinearMap.lsmul_apply, mul_smul]
  exact Submodule.smul_mem_iff_of_isUnit _ u.isUnit

/-- Multiplying `f` on the right by a unit of `R` does not change `simplePoleForms`. -/
theorem simplePoleForms_mul_unit (f : R) (u : Rˣ) (n : ℕ) :
    simplePoleForms A R T (f * (u : R)) n = simplePoleForms A R T f n := by
  rw [mul_comm, simplePoleForms_unit_mul]

/-- Along `1`, a form has at most a simple pole iff it is regular. -/
@[simp]
theorem mem_simplePoleForms_one_iff (n : ℕ) (η : Forms A T n) :
    η ∈ simplePoleForms A R T 1 n ↔
      η ∈ Set.range (pullback (IsScalarTower.toAlgHom A R T) n) := by
  rw [mem_simplePoleForms_iff, one_smul]

private theorem smul_d_smul_mem_range {f : R} {n : ℕ} {η : Forms A T n} (r : R)
    (hη : f • η ∈ Set.range (pullback (IsScalarTower.toAlgHom A R T) n))
    (hd : f • d A T n η ∈ Set.range (pullback (IsScalarTower.toAlgHom A R T) (n + 1))) :
    f • d A T n (r • η) ∈ Set.range (pullback (IsScalarTower.toAlgHom A R T) (n + 1)) := by
  obtain ⟨ω, hω⟩ := hη
  obtain ⟨τ, hτ⟩ := hd
  refine ⟨TauCeti.ExteriorAlgebra.wedgeLeft (D A R r) n ω + r • τ, ?_⟩
  rw [map_add, pullback_wedgeLeft, mapSemilinear_D, IsScalarTower.coe_toAlgHom',
    pullback_toAlgHom_smul, hω, hτ, ← IsScalarTower.algebraMap_smul (R := R) (A := T) r η, d_smul]
  simp only [IsScalarTower.algebraMap_smul (R := R) (A := T), smul_add, smul_comm r f]
  congr 1
  apply Subtype.ext
  simp [TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply, Algebra.smul_def]

variable (A R T)

/-- **Logarithmic differential forms** along `f : R`: the `R`-submodule of `Forms A T n`
consisting of forms `η` such that both `f • η` and `f • d η` come from regular forms on `R`. -/
noncomputable def logForms (f : R) (n : ℕ) : Submodule R (Forms A T n) where
  carrier := {η | f • η ∈ Set.range (pullback (IsScalarTower.toAlgHom A R T) n) ∧
    f • d A T n η ∈ Set.range (pullback (IsScalarTower.toAlgHom A R T) (n + 1))}
  add_mem' := fun hη hξ ↦
    ⟨(simplePoleForms A R T f n).add_mem hη.1 hξ.1,
      by rw [map_add]; exact (simplePoleForms A R T f (n + 1)).add_mem hη.2 hξ.2⟩
  zero_mem' := ⟨(simplePoleForms A R T f n).zero_mem,
    by rw [map_zero]; exact (simplePoleForms A R T f (n + 1)).zero_mem⟩
  smul_mem' r _ h := ⟨(simplePoleForms A R T f n).smul_mem r h.1, smul_d_smul_mem_range r h.1 h.2⟩

variable {A R T}

/-- Membership in `logForms A R T f n`. -/
theorem mem_logForms_iff (f : R) (n : ℕ) (η : Forms A T n) :
    η ∈ logForms A R T f n ↔ f • η ∈ Set.range (pullback (IsScalarTower.toAlgHom A R T) n) ∧
      f • d A T n η ∈ Set.range (pullback (IsScalarTower.toAlgHom A R T) (n + 1)) := Iff.rfl

/-- Every logarithmic form has at most a simple pole along `f`. -/
theorem logForms_le_simplePoleForms (f : R) (n : ℕ) :
    logForms A R T f n ≤ simplePoleForms A R T f n := fun _ h ↦ h.1

/-- Every regular form on `R` pulls back to a logarithmic form along `f`. -/
theorem pullback_mem_logForms (f : R) (n : ℕ) (ω : Forms A R n) :
    pullback (IsScalarTower.toAlgHom A R T) n ω ∈ logForms A R T f n :=
  ⟨pullback_mem_simplePoleForms f n ω,
    by rw [← pullback_d]; exact pullback_mem_simplePoleForms f (n + 1) (d A R n ω)⟩

variable (T) in
/-- Pull back a regular form on `R` to a logarithmic form along `f`. -/
noncomputable def pullbackLogForms (f : R) (n : ℕ) : Forms A R n →ₗ[R] logForms A R T f n :=
  (pullbackTowerLinear A R T n).codRestrict _ fun ω ↦ by
    rw [pullbackTowerLinear_apply]
    exact pullback_mem_logForms f n ω

variable (T) in
/-- The underlying form of `pullbackLogForms` is the pullback along the scalar tower. -/
@[simp] theorem coe_pullbackLogForms (f : R) {n : ℕ} (ω : Forms A R n) :
    (pullbackLogForms T f n ω : Forms A T n) =
      pullback (IsScalarTower.toAlgHom A R T) n ω := by
  rw [pullbackLogForms, LinearMap.codRestrict_apply, pullbackTowerLinear_apply]

/-- The de Rham differential maps logarithmic `n`-forms to logarithmic `(n + 1)`-forms. -/
theorem d_mem_logForms {f : R} {n : ℕ} {η : Forms A T n} (hη : η ∈ logForms A R T f n) :
    d A T n η ∈ logForms A R T f (n + 1) := ⟨hη.2, ⟨0, by simp⟩⟩

/-- Multiplying `f` on the left by a unit of `R` does not change `logForms`. -/
theorem logForms_unit_mul (u : Rˣ) (f : R) (n : ℕ) :
    logForms A R T ((u : R) * f) n = logForms A R T f n := by
  ext η
  exact and_congr (SetLike.ext_iff.mp (simplePoleForms_unit_mul (A := A) (T := T) u f n) η)
    (SetLike.ext_iff.mp (simplePoleForms_unit_mul (A := A) (T := T) u f (n + 1)) (d A T n η))

/-- Multiplying `f` on the right by a unit of `R` does not change `logForms`. -/
theorem logForms_mul_unit (f : R) (u : Rˣ) (n : ℕ) :
    logForms A R T (f * (u : R)) n = logForms A R T f n := by rw [mul_comm, logForms_unit_mul]

/-- Along `1` (empty divisor), a form is logarithmic iff it is regular. -/
@[simp]
theorem mem_logForms_one_iff (n : ℕ) (η : Forms A T n) :
    η ∈ logForms A R T 1 n ↔ η ∈ Set.range (pullback (IsScalarTower.toAlgHom A R T) n) :=
  ⟨fun h ↦ (mem_simplePoleForms_one_iff n η).mp h.1,
    fun ⟨ω, hω⟩ ↦ hω ▸ pullback_mem_logForms 1 n ω⟩

/-- In top degree (where `(n + 1)`-forms vanish), every form with at most a simple pole is
logarithmic. -/
theorem logForms_eq_simplePoleForms_of_subsingleton (f : R) (n : ℕ)
    [Subsingleton (Forms A T (n + 1))] :
    logForms A R T f n = simplePoleForms A R T f n := by
  refine le_antisymm (logForms_le_simplePoleForms f n) fun η hη ↦ ⟨hη, ⟨0, ?_⟩⟩
  rw [Subsingleton.elim (d A T n η) 0, smul_zero, map_zero]

/-- If `u : Tˣ` has underlying element `algebraMap R T g` with `g ∣ f`, then `du / u` is
logarithmic along `f`. -/
theorem dlogForm_mem_logForms {f g : R} (hdvd : g ∣ f) (u : Tˣ)
    (hu : (u : T) = algebraMap R T g) : dlogForm A T u ∈ logForms A R T f 1 := by
  obtain ⟨c, rfl⟩ := hdvd
  refine ⟨⟨c • exteriorPower.ιMulti R 1 ![D A R g], ?_⟩, ⟨0, by simp⟩⟩
  have h1 : exteriorPower.ιMulti T 1
      (mapSemilinear (IsScalarTower.toAlgHom A R T) ∘ ![D A R g]) = (u : T) • dlogForm A T u := by
    rw [unit_smul_dlogForm]
    congr 1; funext i
    simp only [Function.comp_apply, Fin.eq_zero i, Matrix.cons_val_zero]
    rw [mapSemilinear_D, IsScalarTower.coe_toAlgHom', hu]
  rw [pullback_toAlgHom_smul, pullback_ιMulti, h1,
    ← IsScalarTower.algebraMap_smul (R := R) (A := T) c, smul_smul,
    mul_comm ((algebraMap R T) c) (u : T), hu, ← map_mul,
    IsScalarTower.algebraMap_smul (R := R) (A := T)]

section Differential

variable (A R T)

/-- The de Rham differential restricted to logarithmic forms `logForms A R T f`. -/
noncomputable def logD (f : R) (n : ℕ) :
    logForms A R T f n →ₗ[A] logForms A R T f (n + 1) :=
  (d A T n).restrict (p := (logForms A R T f n).restrictScalars A)
    (q := (logForms A R T f (n + 1)).restrictScalars A) (fun _ h ↦ d_mem_logForms h)

variable {A R T}

/-- The underlying form of `logD f n η` is `d A T n η`. -/
@[simp]
theorem coe_logD (f : R) (n : ℕ) (η : logForms A R T f n) :
    (logD A R T f n η : Forms A T (n + 1)) = d A T n η.val :=
  congrArg Subtype.val
    (LinearMap.restrict_apply (f := d A T n) (p := (logForms A R T f n).restrictScalars A)
      (q := (logForms A R T f (n + 1)).restrictScalars A) (fun _ h ↦ d_mem_logForms h) η)

variable (T) in
/-- The logarithmic differential commutes with pulling back a regular form. -/
@[simp]
theorem logD_pullbackLogForms (f : R) (n : ℕ) (ω : Forms A R n) :
    logD A R T f n (pullbackLogForms T f n ω) = pullbackLogForms T f (n + 1) (d A R n ω) :=
  Subtype.ext (by rw [coe_logD, coe_pullbackLogForms, coe_pullbackLogForms, pullback_d])

/-- `logD f (n + 1) (logD f n η) = 0`. -/
@[simp]
theorem logD_logD (f : R) (n : ℕ) (η : logForms A R T f n) :
    logD A R T f (n + 1) (logD A R T f n η) = 0 :=
  Subtype.ext (by rw [coe_logD, coe_logD, d_d, ZeroMemClass.coe_zero])

/-- The logarithmic de Rham differential squares to zero. -/
@[simp]
theorem logD_comp_logD (f : R) (n : ℕ) : logD A R T f (n + 1) ∘ₗ logD A R T f n = 0 :=
  LinearMap.ext (logD_logD f n)

end Differential

section Complex

variable (A : Type u) (R : Type*) (T : Type u) [CommRing A] [CommRing R] [CommRing T]
  [Algebra A R] [Algebra A T] [Algebra R T] [IsScalarTower A R T]

/-- **The logarithmic de Rham complex** of `R` along `f`, a cochain complex of `A`-modules. -/
@[expose]
noncomputable def logComplex (f : R) : CochainComplex (ModuleCat.{u} A) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of A (logForms A R T f n))
    (fun n ↦ ModuleCat.ofHom (logD A R T f n)) fun n ↦ by ext η; simp

/-- The degree-`n` object of `logComplex A R T f` is `logForms A R T f n`. -/
theorem logComplex_X (f : R) (n : ℕ) :
    (logComplex A R T f).X n = ModuleCat.of A (logForms A R T f n) := by
  simp only [logComplex, CochainComplex.of_X]

/-- The differential of `logComplex A R T f` from degree `n` to degree `n + 1`
is `logD A R T f n`. -/
@[simp]
theorem logComplex_d (f : R) (n : ℕ) :
    (logComplex A R T f).d n (n + 1) = ModuleCat.ofHom (logD A R T f n) := by
  simp only [logComplex, CochainComplex.of_d]

/-- The canonical inclusion of the logarithmic de Rham complex into the de Rham complex of `T`. -/
noncomputable def logComplexInclusion (f : R) : logComplex A R T f ⟶ complex A T :=
  CochainComplex.ofHom (fun n ↦ ModuleCat.ofHom ((logForms A R T f n).subtype.restrictScalars A))
    fun n ↦ by
      rw [logComplex_d, complex_d]
      ext η
      exact coe_logD f n η

/-- In degree `n`, `logComplexInclusion` is the subtype inclusion into `Forms A T n`. -/
theorem logComplexInclusion_f (f : R) (n : ℕ) :
    (logComplexInclusion A R T f).f n =
      ModuleCat.ofHom ((logForms A R T f n).subtype.restrictScalars A) := by
  -- `CochainComplex.ofHom` stores the supplied morphisms as its components.
  rfl

/-- Pointwise evaluation of `logComplexInclusion` in degree `n` is the subtype coercion. -/
@[simp]
theorem logComplexInclusion_f_apply (f : R) (n : ℕ) (η : (logComplex A R T f).X n) :
    ((logComplexInclusion A R T f).f n).hom η = (η : logForms A R T f n).val := by
  rw [logComplexInclusion_f]
  exact Submodule.subtype_apply _

end Complex

/-- **Pullback of logarithmic forms.** A commutative square of `A`-algebras carrying `f` to a
divisor of `f'` pulls back logarithmic forms along `f` to logarithmic forms along `f'`. -/
theorem pullback_mem_logForms_of_dvd {R' T' : Type*} [CommRing R'] [CommRing T'] [Algebra A R']
    [Algebra A T'] [Algebra R' T'] [IsScalarTower A R' T'] (g : R →ₐ[A] R') (gT : T →ₐ[A] T')
    (hcomm : gT.comp (IsScalarTower.toAlgHom A R T) = (IsScalarTower.toAlgHom A R' T').comp g)
    {f : R} {f' : R'} (hdvd : g f ∣ f') {n : ℕ} {η : Forms A T n}
    (hη : η ∈ logForms A R T f n) : pullback gT n η ∈ logForms A R' T' f' n := by
  obtain ⟨c, rfl⟩ := hdvd
  obtain ⟨⟨ω, hω⟩, ⟨τ, hτ⟩⟩ := hη
  exact ⟨⟨c • pullback g n ω, pullback_smul_of_comm g gT hcomm c η ω hω⟩,
    ⟨c • pullback g (n + 1) τ, by
      rw [← pullback_d]
      exact pullback_smul_of_comm g gT hcomm c (d A T n η) τ hτ⟩⟩

end General

section BasisFactors

variable {R T : Type*} [CommSemiring R] [CommSemiring T] [Algebra R T]
  {ι : Type*} (x : ι → R) (s : Finset ι)

variable (T) in
/-- This factor is `1` outside `s`. On `s` it is the ring inverse of the image of `x i`
in `T`, hence zero if that image is not a unit. -/
noncomputable def logBasisFactor (i : ι) : T := by
  classical
  exact if i ∈ s then Ring.inverse (algebraMap R T (x i)) else 1

/-- On a divisor coordinate, the logarithmic basis factor is the ring inverse of its image. -/
@[simp] theorem logBasisFactor_of_mem {i : ι} (hi : i ∈ s) :
    logBasisFactor T x s i = Ring.inverse (algebraMap R T (x i)) := by
  classical
  exact ite_eq_left hi

/-- Off the divisor, the logarithmic basis factor is one. -/
@[simp] theorem logBasisFactor_of_notMem {i : ι} (hi : i ∉ s) :
    logBasisFactor T x s i = 1 := by
  classical
  exact ite_eq_right hi

/-- When a divisor coordinate maps to a unit, each divisor coordinate cancels its basis factor. -/
theorem mul_logBasisFactor
    {i : ι} (hu : IsUnit (algebraMap R T (x i))) (hi : i ∈ s) :
    algebraMap R T (x i) * logBasisFactor T x s i = 1 := by
  rw [logBasisFactor_of_mem x s hi]
  exact Ring.mul_inverse_cancel _ hu

/-- A logarithmic basis factor is a unit if its coordinate is a unit on the divisor index. -/
theorem isUnit_logBasisFactor (i : ι) (hu : i ∈ s → IsUnit (algebraMap R T (x i))) :
    IsUnit (logBasisFactor T x s i) := by
  classical
  by_cases hi : i ∈ s
  · rw [logBasisFactor_of_mem x s hi, Ring.inverse_of_isUnit (hu hi)]
    exact Units.isUnit _
  · rw [logBasisFactor_of_notMem x s hi]
    exact isUnit_one

variable [DecidableEq ι]

/-- The coordinate product cancels the logarithmic factors on the intersection. -/
theorem prod_inter_mul_prod_logBasisFactor
    (I : Finset ι) (hu : ∀ i ∈ I ∩ s, IsUnit (algebraMap R T (x i))) :
    algebraMap R T (∏ i ∈ I ∩ s, x i) * ∏ i ∈ I, logBasisFactor T x s i = 1 := by
  have hprod : ∏ i ∈ I ∩ s, logBasisFactor T x s i = ∏ i ∈ I, logBasisFactor T x s i :=
    Finset.prod_subset Finset.inter_subset_left fun i hi hni ↦
      logBasisFactor_of_notMem x s (fun h ↦ hni (Finset.mem_inter.mpr ⟨hi, h⟩))
  rw [← hprod, map_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i hi ↦ mul_logBasisFactor x s (hu i hi) (Finset.mem_inter.mp hi).2

/-- Multiplying the logarithmic basis factors by the full divisor equation leaves the
product of the divisor coordinates omitted from the index. -/
theorem prod_mul_prod_logBasisFactor_eq_prod_sdiff
    (I : Finset ι) (hu : ∀ i ∈ I ∩ s, IsUnit (algebraMap R T (x i))) :
    algebraMap R T (∏ i ∈ s, x i) * (∏ i ∈ I, logBasisFactor T x s i) =
      algebraMap R T (∏ i ∈ s \ I, x i) := by
  classical
  have hsplit : ∏ i ∈ s, x i = (∏ i ∈ I ∩ s, x i) * ∏ i ∈ s \ I, x i := by
    rw [Finset.inter_comm]
    exact (Finset.prod_inter_mul_prod_sdiff s I x).symm
  rw [hsplit, map_mul, mul_assoc, mul_comm (algebraMap R T (∏ i ∈ s \ I, x i)), ← mul_assoc,
    prod_inter_mul_prod_logBasisFactor x s I hu, one_mul]

end BasisFactors

/-- A coordinate differential scaled by its logarithmic basis factor is closed. -/
theorem extDeriv_ι_logBasisFactor_smul_D {A R T : Type*}
    [CommRing A] [CommSemiring R] [CommRing T] [Algebra A T] [Algebra R T]
    {ι : Type*} (x : ι → R) (s : Finset ι)
    (i : ι) :
    TauCeti.KaehlerDeRham.extDeriv A T
      (ExteriorAlgebra.ι T (logBasisFactor T x s i • D A T (algebraMap R T (x i)))) = 0 := by
  by_cases hi : i ∈ s
  · rw [logBasisFactor_of_mem x s hi]
    by_cases h : IsUnit (algebraMap R T (x i))
    · simpa only [Ring.inverse_of_isUnit h, h.unit_spec, map_smul] using
        TauCeti.KaehlerDeRham.extDeriv_units_inv_smul_ι_D (R := A) h.unit
    · rw [Ring.inverse_non_unit _ h, zero_smul, map_zero, map_zero]
  · rw [logBasisFactor_of_notMem x s hi, one_smul]
    exact TauCeti.KaehlerDeRham.extDeriv_ι_D _

section CoordinateWedges

variable {A R T : Type*} [CommRing A] [CommSemiring R] [CommRing T] [Algebra A T] [Algebra R T]
  {ι : Type*} [LinearOrder ι] (x : ι → R) (s : Finset ι)
  {n : ℕ}

/-- A wedge of coordinate differentials scaled by their logarithmic basis factors is closed. -/
theorem d_prod_logBasisFactor_smul_ιMulti_family_D
    (J : Set.powersetCard ι n) :
    d A T n ((∏ i ∈ J.val, logBasisFactor T x s i) •
      exteriorPower.ιMulti_family T n (fun i ↦ D A T (algebraMap R T (x i))) J) = 0 := by
  rw [← exteriorPower.ιMulti_family_smul]
  apply Subtype.ext
  rw [coe_d, ZeroMemClass.coe_zero, exteriorPower.ιMulti_family_apply_coe,
    ExteriorAlgebra.ιMulti_family]
  apply KaehlerDeRham.extDeriv_ιMulti_eq_zero
  intro i
  exact extDeriv_ι_logBasisFactor_smul_D (A := A) (T := T) x s _

end CoordinateWedges

section CoordinatePullback

variable {A R T : Type*} [CommRing A] [CommRing R] [CommRing T] [Algebra A T] [Algebra R T]
  {ι : Type*} [LinearOrder ι] (x : ι → R) (s : Finset ι)
  {n : ℕ}

variable [Algebra A R] [IsScalarTower A R T]

private theorem prod_smul_logBasisFactor_smul_pullback
    (J : Finset ι) (hu : ∀ i ∈ J ∩ s, IsUnit (algebraMap R T (x i))) (ω : Forms A R n) :
    (∏ i ∈ s, x i) • ((∏ i ∈ J, logBasisFactor T x s i) •
      pullback (IsScalarTower.toAlgHom A R T) n ω) =
        pullback (IsScalarTower.toAlgHom A R T) n ((∏ i ∈ s \ J, x i) • ω) := by
  rw [← IsScalarTower.algebraMap_smul (R := R) (A := T), smul_smul,
    prod_mul_prod_logBasisFactor_eq_prod_sdiff x s J hu,
    IsScalarTower.algebraMap_smul (R := R) (A := T), pullback_toAlgHom_smul]

/-- A wedge of coordinate differentials scaled by their logarithmic basis factors is logarithmic
along the product of the selected divisor coordinates. -/
theorem prod_logBasisFactor_smul_ιMulti_family_D_mem_logForms
    (J : Set.powersetCard ι n) :
    (∏ i ∈ J.val, logBasisFactor T x s i) •
      exteriorPower.ιMulti_family T n (fun i ↦ D A T (algebraMap R T (x i))) J ∈
      logForms A R T (∏ i ∈ s, x i) n := by
  by_cases hu : ∀ i ∈ J.val ∩ s, IsUnit (algebraMap R T (x i))
  swap
  · push Not at hu
    obtain ⟨i, hi, hnu⟩ := hu
    have hz : logBasisFactor T x s i = 0 := by
      rw [logBasisFactor_of_mem x s (Finset.mem_inter.mp hi).2, Ring.inverse_non_unit _ hnu]
    rw [Finset.prod_eq_zero (Finset.mem_inter.mp hi).1 hz, zero_smul]
    exact Submodule.zero_mem _
  let ω := exteriorPower.ιMulti_family R n (D A R ∘ x) J
  have h := prod_smul_logBasisFactor_smul_pullback (T := T) x s J.val hu ω
  refine ⟨⟨(∏ i ∈ s \ J.val, x i) • ω, ?_⟩, ⟨0, ?_⟩⟩
  · simpa only [ω, pullback_ιMulti_family, Function.comp_def,
      mapSemilinear_D, IsScalarTower.coe_toAlgHom'] using h.symm
  · rw [d_prod_logBasisFactor_smul_ιMulti_family_D x s J, smul_zero, map_zero]

end CoordinatePullback

section NormalCrossings

variable {A R T : Type*} [CommRing A] [CommRing R] [CommRing T] [Algebra A R] [Algebra A T]
  [Algebra R T] [IsScalarTower A R T]

variable {ι : Type*}

/-- The unit of `T = R[1 / ∏ j ∈ s, x j]` corresponding to the branch equation `x i`, `i ∈ s`. -/
noncomputable def branchUnit (T : Type*) [CommRing T] [Algebra R T] (x : ι → R) (s : Finset ι)
    [IsLocalization.Away (∏ i ∈ s, x i) T] {i : ι} (hi : i ∈ s) : Tˣ :=
  (IsLocalization.Away.isUnit_of_dvd (S := T) (∏ j ∈ s, x j) (Finset.dvd_prod_of_mem x hi)).unit

/-- The underlying element of `branchUnit` in `T` is `algebraMap R T (x i)`. -/
@[simp] theorem coe_branchUnit (T : Type*) [CommRing T] [Algebra R T] (x : ι → R) (s : Finset ι)
    [IsLocalization.Away (∏ i ∈ s, x i) T] {i : ι} (hi : i ∈ s) :
    (branchUnit T x s hi : T) = algebraMap R T (x i) :=
  (IsLocalization.Away.isUnit_of_dvd (S := T) (∏ j ∈ s, x j)
    (Finset.dvd_prod_of_mem x hi)).unit_spec

section Basis

variable (b : Module.Basis ι R Ω[R⁄A]) (x : ι → R) (s : Finset ι)
  [IsLocalization.Away (∏ i ∈ s, x i) T]

variable (T) in
private noncomputable abbrev localizedKaehlerBasis : Module.Basis ι T Ω[T⁄A] :=
  letI : Algebra.FormallyEtale R T :=
    .of_isLocalization (Submonoid.powers (∏ i ∈ s, x i))
  TauCeti.kaehlerBasisOfFormallyEtale A R T b

private theorem localizedKaehlerBasis_apply (hs : ∀ i, D A R (x i) = b i) (i : ι) :
    localizedKaehlerBasis T b x s i = D A T (algebraMap R T (x i)) := by
  let : Algebra.FormallyEtale R T :=
    .of_isLocalization (Submonoid.powers (∏ i ∈ s, x i))
  rw [localizedKaehlerBasis, TauCeti.kaehlerBasisOfFormallyEtale_apply, ← hs i,
    KaehlerDifferential.map_D]

section OrderedBasis

variable [LinearOrder ι]

private theorem prod_smul_logBasisVec {n : ℕ} (I : Set.powersetCard ι n) :
    (∏ i ∈ s, x i) •
        ((∏ i ∈ I.val, logBasisFactor T x s i) •
          (localizedKaehlerBasis T b x s).exteriorPower n I) =
      pullback (IsScalarTower.toAlgHom A R T) n
        ((∏ i ∈ s \ I.val, x i) • b.exteriorPower n I) := by
  let : Algebra.FormallyEtale R T :=
    .of_isLocalization (Submonoid.powers (∏ i ∈ s, x i))
  rw [← pullback_exteriorPower_basis b]
  exact prod_smul_logBasisFactor_smul_pullback x s I.val
    (fun _ hi ↦ IsLocalization.Away.isUnit_of_dvd (S := T) (∏ j ∈ s, x j)
        (Finset.dvd_prod_of_mem x (Finset.mem_inter.mp hi).2)) _

private theorem d_logBasisVec (hs : ∀ i, D A R (x i) = b i) {n : ℕ}
    (I : Set.powersetCard ι n) :
    d A T n ((∏ i ∈ I.val, logBasisFactor T x s i) •
      (localizedKaehlerBasis T b x s).exteriorPower n I) = 0 := by
  simpa only [exteriorPower.basis_apply,
    funext (localizedKaehlerBasis_apply b x s hs)] using
    d_prod_logBasisFactor_smul_ιMulti_family_D (A := A) (T := T) x s I

private theorem logBasisVec_mem_logForms (hs : ∀ i, D A R (x i) = b i) {n : ℕ}
    (I : Set.powersetCard ι n) :
    (∏ i ∈ I.val, logBasisFactor T x s i) • (localizedKaehlerBasis T b x s).exteriorPower n I ∈
      logForms A R T (∏ i ∈ s, x i) n := by
  simpa only [exteriorPower.basis_apply,
    funext (localizedKaehlerBasis_apply b x s hs)] using
    prod_logBasisFactor_smul_ιMulti_family_D_mem_logForms (A := A) (T := T)
      x s I

private theorem pullback_d_sub_eq_sum (hs : ∀ i, D A R (x i) = b i) {n : ℕ}
    {ω : Forms A R n} {θ : Forms A R (n + 1)} {η : Forms A T n}
    (hω : pullback (IsScalarTower.toAlgHom A R T) n ω = (∏ i ∈ s, x i) • η)
    (hθ : pullback (IsScalarTower.toAlgHom A R T) (n + 1) θ = (∏ i ∈ s, x i) • d A T n η) :
    pullback (IsScalarTower.toAlgHom A R T) (n + 1) ((∏ i ∈ s, x i) • (d A R n ω - θ)) =
      ∑ k ∈ s, (∏ j ∈ s.erase k, x j) •
        TauCeti.ExteriorAlgebra.wedgeLeft (localizedKaehlerBasis T b x s k) n
          (pullback (IsScalarTower.toAlgHom A R T) n ω) := by
  have h1 : pullback (IsScalarTower.toAlgHom A R T) (n + 1) (d A R n ω - θ) =
      TauCeti.ExteriorAlgebra.wedgeLeft (D A T (algebraMap R T (∏ i ∈ s, x i))) n η := by
    rw [map_sub, pullback_d, hω, hθ,
      ← IsScalarTower.algebraMap_smul (R := R) (A := T) (∏ i ∈ s, x i) η, d_smul,
      ← IsScalarTower.algebraMap_smul (R := R) (A := T) (∏ i ∈ s, x i) (d A T n η)]
    abel
  rw [pullback_toAlgHom_smul, h1, ← IsScalarTower.algebraMap_smul (R := R) (A := T),
    ← map_smul, IsScalarTower.algebraMap_smul (R := R) (A := T), hω, map_prod,
    (D A T).leibniz_prod]
  refine Subtype.ext ?_
  simp only [TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply, Submodule.coe_sum,
    Submodule.coe_smul_of_tower, map_sum, Finset.sum_mul, ← map_prod,
    ← localizedKaehlerBasis_apply b x s hs, IsScalarTower.algebraMap_smul (R := R) (A := T),
    LinearMap.map_smul_of_tower, smul_mul_assoc, Finset.smul_sum, smul_comm (∏ i ∈ s, x i)]

private theorem dvd_repr_of_mem_logForms (hs : ∀ i, D A R (x i) = b i)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R)
    (hx : ∀ i ∈ s, ∀ t ⊆ s, i ∉ t → ∀ y, x i ∣ (∏ j ∈ t, x j) * y → x i ∣ y) {n : ℕ}
    {ω : Forms A R n} {θ : Forms A R (n + 1)} {η : Forms A T n}
    (hω : pullback (IsScalarTower.toAlgHom A R T) n ω = (∏ i ∈ s, x i) • η)
    (hθ : pullback (IsScalarTower.toAlgHom A R T) (n + 1) θ = (∏ i ∈ s, x i) • d A T n η)
    (I : Set.powersetCard ι n) :
    (∏ i ∈ s \ I.val, x i) ∣ (b.exteriorPower n).repr ω I := by
  refine Finset.prod_dvd_of_dvd_cancel_of_forall_dvd (fun i hi y hy ↦ ?_) fun k₀ hk₀ ↦ ?_
  · exact hx i (Finset.sdiff_subset hi) _
      ((Finset.erase_subset _ _).trans Finset.sdiff_subset) (Finset.notMem_erase _ _) y hy
  obtain ⟨hk₀s, hk₀I⟩ := Finset.mem_sdiff.mp hk₀
  -- Compare the coordinate at `J = insert k₀ I` after pullback, then descend to `R`.
  let J : Set.powersetCard ι (n + 1) := Set.powersetCard.ofCard (s := insert k₀ I.val)
    (by rw [Finset.card_insert_of_notMem hk₀I, Set.powersetCard.card_eq])
  let coeff (k : ι) : R :=
    if hk : k ∈ J.val then ((TauCeti.ExteriorAlgebra.basisEraseSign k J.val : ℤ) : R) *
      (b.exteriorPower n).repr ω (Set.powersetCard.eraseOfMem J hk) else 0
  have heq := congr_arg
    (fun z ↦ ((localizedKaehlerBasis T b x s).exteriorPower (n + 1)).repr z J)
    (pullback_d_sub_eq_sum b x s hs hω hθ)
  let : Algebra.FormallyEtale R T :=
    .of_isLocalization (Submonoid.powers (∏ i ∈ s, x i))
  rw [pullback_toAlgHom_smul, ← IsScalarTower.algebraMap_smul (R := R) (A := T), map_smul,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, repr_pullback_exteriorPower,
    map_sum, _root_.sum_apply] at heq
  simp only [← IsScalarTower.algebraMap_smul (R := R) (A := T), map_smul,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, repr_wedgeLeft_pullback] at heq
  have hR : (∏ i ∈ s, x i) * (b.exteriorPower (n + 1)).repr (d A R n ω - θ) J =
      ∑ k ∈ s, (∏ j ∈ s.erase k, x j) * coeff k :=
    IsLocalization.injective T (Submonoid.powers_le.mpr (Submonoid.prod_mem _ hreg)) <| by
      simpa only [coeff, map_mul, map_sum, apply_dite (algebraMap R T), map_intCast, map_zero]
        using heq
  -- Every summand other than `k₀` still has a factor `x k₀`.
  have hd₁ : x k₀ ∣ (∏ i ∈ s, x i) * (b.exteriorPower (n + 1)).repr (d A R n ω - θ) J :=
    dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem x hk₀s) _
  have hd₂ : x k₀ ∣ ∑ k ∈ s.erase k₀, (∏ j ∈ s.erase k, x j) * coeff k :=
    Finset.dvd_sum fun k hk ↦ dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem x
      (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hk).symm, hk₀s⟩)) _
  have hdiff := dvd_sub hd₁ hd₂
  rw [hR, ← Finset.add_sum_erase s _ hk₀s, add_sub_cancel_right] at hdiff
  -- Erasing `k₀` recovers `I`, and the shuffle sign is a unit.
  have hk₀J : k₀ ∈ J.val := by simp [J, Set.powersetCard.val_ofCard]
  have hJI : Set.powersetCard.eraseOfMem J hk₀J = I :=
    Subtype.ext (by simp [J, Set.powersetCard.val_ofCard, Finset.erase_insert hk₀I])
  have hsign : IsUnit ((TauCeti.ExteriorAlgebra.basisEraseSign k₀ J.val : ℤ) : R) :=
    (TauCeti.ExteriorAlgebra.basisEraseSign k₀ J.val).isUnit.map (Int.castRingHom R)
  simp only [coeff, dite_eq_left hk₀J, hJI] at hdiff
  rw [mul_left_comm, hsign.dvd_mul_left] at hdiff
  exact hx k₀ hk₀s _ (Finset.erase_subset _ _) (Finset.notMem_erase _ _) _ hdiff

private theorem linearIndependent_logBasisVec (hs : ∀ i, D A R (x i) = b i)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R) (n : ℕ) :
    LinearIndependent R (fun I : Set.powersetCard ι n ↦
      (⟨(∏ i ∈ I.val, logBasisFactor T x s i) • (localizedKaehlerBasis T b x s).exteriorPower n I,
        logBasisVec_mem_logForms b x s hs I⟩ : logForms A R T (∏ i ∈ s, x i) n)) := by
  have hinj : Function.Injective (fun r : R ↦ r • (1 : T)) := by
    simpa only [Algebra.smul_def, mul_one] using
      IsLocalization.injective T
        (Submonoid.powers_le.mpr (Submonoid.prod_mem (nonZeroDivisors R) hreg))
  have hunit (I : Set.powersetCard ι n) : IsUnit ((∏ i ∈ I.val, logBasisFactor T x s i)) :=
    IsUnit.prod_iff.mpr fun i _ ↦ isUnit_logBasisFactor x s i fun hi ↦
      IsLocalization.Away.isUnit_of_dvd (S := T) (∏ j ∈ s, x j) (Finset.dvd_prod_of_mem x hi)
  have hli := ((localizedKaehlerBasis T b x s).exteriorPower n).linearIndependent
  exact LinearIndependent.codRestrict
    ((hli.smul_of_isRightRegular (fun I ↦ (hunit I).isRegular.right)).restrict_scalars hinj)
    _ (logBasisVec_mem_logForms b x s hs)

private theorem top_le_span_logBasisVec (hs : ∀ i, D A R (x i) = b i)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R)
    (hx : ∀ i ∈ s, ∀ t ⊆ s, i ∉ t → ∀ y, x i ∣ (∏ j ∈ t, x j) * y → x i ∣ y) (n : ℕ) :
    ⊤ ≤ Submodule.span R (Set.range fun I : Set.powersetCard ι n ↦
      (⟨(∏ i ∈ I.val, logBasisFactor T x s i) • (localizedKaehlerBasis T b x s).exteriorPower n I,
        logBasisVec_mem_logForms b x s hs I⟩ : logForms A R T (∏ i ∈ s, x i) n)) := by
  rintro ⟨η, ⟨ω, hω⟩, ⟨θ, hθ⟩⟩ _
  choose c hc using fun I : Set.powersetCard ι n ↦
    dvd_repr_of_mem_logForms b x s hs hreg hx hω hθ I
  have hsum_pull : (∑ I ∈ ((b.exteriorPower n).repr ω).support,
      (∏ i ∈ s, x i) • (c I • ((∏ i ∈ I.val, logBasisFactor T x s i) •
        (localizedKaehlerBasis T b x s).exteriorPower n I))) =
      pullback (IsScalarTower.toAlgHom A R T) n ω := by
    have hterm : ∀ I, (∏ i ∈ s, x i) • (c I • ((∏ i ∈ I.val, logBasisFactor T x s i) •
        (localizedKaehlerBasis T b x s).exteriorPower n I)) =
        pullback (IsScalarTower.toAlgHom A R T) n
          (((b.exteriorPower n).repr ω I) • b.exteriorPower n I) := fun I ↦ by
      rw [smul_comm, prod_smul_logBasisVec b x s I, ← pullback_toAlgHom_smul, smul_smul,
        mul_comm, ← hc I]
    simp_rw [hterm, ← map_sum]
    exact congr_arg _ ((b.exteriorPower n).linearCombination_repr ω)
  have hsum : ∑ I ∈ ((b.exteriorPower n).repr ω).support,
      c I • (⟨(∏ i ∈ I.val, logBasisFactor T x s i) •
        (localizedKaehlerBasis T b x s).exteriorPower n I,
        logBasisVec_mem_logForms b x s hs I⟩ : logForms A R T (∏ i ∈ s, x i) n) =
      ⟨η, ⟨ω, hω⟩, ⟨θ, hθ⟩⟩ := by
    apply Subtype.ext
    refine (IsLocalization.Away.algebraMap_isUnit (S := T) (∏ i ∈ s, x i)).smul_left_cancel.mp ?_
    simp_rw [IsScalarTower.algebraMap_smul (R := R) (A := T)]
    rw [← hω, Submodule.coe_sum, Finset.smul_sum]
    exact (Finset.sum_congr rfl fun I _ ↦ by rw [Submodule.coe_smul_of_tower]).trans hsum_pull
  rw [← hsum]
  exact Submodule.sum_mem _ fun I _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨I, rfl⟩)

variable (T) in
/-- **Logarithmic differential forms in normal crossings coordinates** admit an explicit `R`-basis
indexed by `n`-subsets of `ι`. -/
noncomputable def logFormsBasis (hs : ∀ i, D A R (x i) = b i)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R)
    (hx : ∀ i ∈ s, ∀ t ⊆ s, i ∉ t → ∀ y, x i ∣ (∏ j ∈ t, x j) * y → x i ∣ y) (n : ℕ) :
    Module.Basis (Set.powersetCard ι n) R (logForms A R T (∏ i ∈ s, x i) n) :=
  Module.Basis.mk (linearIndependent_logBasisVec b x s hs hreg n)
    (top_le_span_logBasisVec b x s hs hreg hx n)

/-- Multiplying the `I`-th basis vector of `logFormsBasis` by `∏ i ∈ s, x i` clears the poles
along `s ∩ I` and equals the pullback of `(∏ i ∈ s \ I, x i) • b.exteriorPower n I`. -/
theorem prod_smul_coe_logFormsBasis (hs : ∀ i, D A R (x i) = b i)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R)
    (hx : ∀ i ∈ s, ∀ t ⊆ s, i ∉ t → ∀ y, x i ∣ (∏ j ∈ t, x j) * y → x i ∣ y)
    {n : ℕ} (I : Set.powersetCard ι n) :
    (∏ i ∈ s, x i) • (logFormsBasis T b x s hs hreg hx n I : Forms A T n) =
      pullback (IsScalarTower.toAlgHom A R T) n
        ((∏ i ∈ s \ I.val, x i) • b.exteriorPower n I) := by
  simp only [logFormsBasis, Module.Basis.coe_mk]
  exact prod_smul_logBasisVec b x s I

/-- Clearing the poles of a logarithmic form pulls back its basis expansion with each
exterior basis vector multiplied by the factors outside its index set. -/
theorem prod_smul_coe_logForms_eq_pullback_repr_sum (hs : ∀ i, D A R (x i) = b i)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R)
    (hx : ∀ i ∈ s, ∀ t ⊆ s, i ∉ t → ∀ y, x i ∣ (∏ j ∈ t, x j) * y → x i ∣ y)
    {n : ℕ} (η : logForms A R T (∏ i ∈ s, x i) n) :
    (∏ i ∈ s, x i) • (η : Forms A T n) =
      pullback (IsScalarTower.toAlgHom A R T) n
        (((logFormsBasis T b x s hs hreg hx n).repr η).sum fun I r ↦
          r • ((∏ i ∈ s \ I.val, x i) • b.exteriorPower n I)) := by
  have hrep := congrArg (fun z : logForms A R T (∏ i ∈ s, x i) n ↦
      (∏ i ∈ s, x i) • z.val)
    (((logFormsBasis T b x s hs hreg hx n).linearCombination_repr η).symm)
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum,
    Submodule.coe_smul_of_tower, Finset.smul_sum, map_sum, pullback_toAlgHom_smul] at hrep ⊢
  refine hrep.trans (Finset.sum_congr rfl fun I _ ↦ ?_)
  rw [smul_comm, prod_smul_coe_logFormsBasis, pullback_toAlgHom_smul]

/-- Each basis vector of logarithmic forms is closed under the de Rham differential. -/
@[simp]
theorem logD_logFormsBasis (hs : ∀ i, D A R (x i) = b i)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R)
    (hx : ∀ i ∈ s, ∀ t ⊆ s, i ∉ t → ∀ y, x i ∣ (∏ j ∈ t, x j) * y → x i ∣ y)
    {n : ℕ} (I : Set.powersetCard ι n) :
    logD A R T (∏ i ∈ s, x i) n (logFormsBasis T b x s hs hreg hx n I) = 0 := by
  apply Subtype.ext
  simpa only [coe_logD, logFormsBasis, Module.Basis.coe_mk, ZeroMemClass.coe_zero] using
    d_logBasisVec b x s hs I

private theorem coe_logFormsBasis_singleton (hs : ∀ i, D A R (x i) = b i)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R)
    (hx : ∀ i ∈ s, ∀ t ⊆ s, i ∉ t → ∀ y, x i ∣ (∏ j ∈ t, x j) * y → x i ∣ y) (i : ι) :
    ((logFormsBasis T b x s hs hreg hx 1 (Set.powersetCard.ofSingleton i) : Forms A T 1) :
      ExteriorAlgebra T Ω[T⁄A]) =
      logBasisFactor T x s i • ExteriorAlgebra.ι T (localizedKaehlerBasis T b x s i) := by
  simp only [logFormsBasis, Module.Basis.coe_mk, Submodule.coe_smul_of_tower,
    Set.powersetCard.coe_ofSingleton, Finset.prod_singleton]
  rw [← exteriorPower.ι_oneEquiv, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    exteriorPower.oneEquiv_ιMulti, Function.comp_apply,
    Set.powersetCard.ofFinEmbEquiv_symm_ofSingleton]

end OrderedBasis

/-- A fixed order for enumerating finite sets of coordinates when no order is supplied. -/
private noncomputable abbrev coordinateOrder (ι : Type*) : LinearOrder ι :=
  IsWellOrder.linearOrder WellOrderingRel

/-- The basis of logarithmic forms indexed by coordinate subsets, using `coordinateOrder`
when no order is supplied. -/
private noncomputable def logFormsBasisUnordered (hs : ∀ i, D A R (x i) = b i)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R)
    (hx : ∀ i ∈ s, ∀ t ⊆ s, i ∉ t → ∀ y, x i ∣ (∏ j ∈ t, x j) * y → x i ∣ y) (n : ℕ) :
    Module.Basis (Set.powersetCard ι n) R (logForms A R T (∏ i ∈ s, x i) n) :=
  letI : LinearOrder ι := coordinateOrder ι
  logFormsBasis T b x s hs hreg hx n

variable (T) in
/-- **Basis of logarithmic `1`-forms** in normal crossings coordinates, indexed by `ι`, given by
`d(x i) / x i` for `i ∈ s` and `d(x i)` for `i ∉ s`. -/
noncomputable def logFormsBasisOne (hs : ∀ i, D A R (x i) = b i)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R)
    (hx : ∀ i ∈ s, ∀ t ⊆ s, i ∉ t → ∀ y, x i ∣ (∏ j ∈ t, x j) * y → x i ∣ y) :
    Module.Basis ι R (logForms A R T (∏ i ∈ s, x i) 1) :=
  (logFormsBasisUnordered b x s hs hreg hx 1).reindex Set.powersetCard.ofSingleton.symm

private theorem coe_logFormsBasisOne_eq (hs : ∀ i, D A R (x i) = b i)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R)
    (hx : ∀ i ∈ s, ∀ t ⊆ s, i ∉ t → ∀ y, x i ∣ (∏ j ∈ t, x j) * y → x i ∣ y) (i : ι) :
    ((logFormsBasisOne T b x s hs hreg hx i : Forms A T 1) : ExteriorAlgebra T Ω[T⁄A]) =
      logBasisFactor T x s i • ExteriorAlgebra.ι T (localizedKaehlerBasis T b x s i) := by
  let : LinearOrder ι := coordinateOrder ι
  simp only [logFormsBasisOne, Module.Basis.reindex_apply, Equiv.symm_symm,
    logFormsBasisUnordered, coe_logFormsBasis_singleton]

/-- For `i ∈ s`, the `i`-th basis vector of `logFormsBasisOne` is `dlogForm (x i)`. -/
theorem coe_logFormsBasisOne_of_mem (hs : ∀ i, D A R (x i) = b i)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R)
    (hx : ∀ i ∈ s, ∀ t ⊆ s, i ∉ t → ∀ y, x i ∣ (∏ j ∈ t, x j) * y → x i ∣ y) {i : ι} (hi : i ∈ s) :
    (logFormsBasisOne T b x s hs hreg hx i : Forms A T 1) = dlogForm A T (branchUnit T x s hi) := by
  apply Subtype.ext
  rw [coe_logFormsBasisOne_eq, logBasisFactor_of_mem x s hi, ← coe_branchUnit T x s hi,
    Ring.inverse_unit, coe_dlogForm, localizedKaehlerBasis_apply b x s hs, coe_branchUnit]

/-- For `i ∉ s`, the `i`-th basis vector of `logFormsBasisOne` is the pullback of `dx_i`. -/
theorem coe_logFormsBasisOne_of_notMem (hs : ∀ i, D A R (x i) = b i)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R)
    (hx : ∀ i ∈ s, ∀ t ⊆ s, i ∉ t → ∀ y, x i ∣ (∏ j ∈ t, x j) * y → x i ∣ y) {i : ι} (hi : i ∉ s) :
    (logFormsBasisOne T b x s hs hreg hx i : Forms A T 1) =
      pullback (IsScalarTower.toAlgHom A R T) 1 (exteriorPower.ιMulti R 1 fun _ ↦ b i) := by
  let : Algebra.FormallyEtale R T :=
    .of_isLocalization (Submonoid.powers (∏ i ∈ s, x i))
  apply Subtype.ext
  rw [coe_logFormsBasisOne_eq, logBasisFactor_of_notMem x s hi, one_smul,
    ← exteriorPower.ι_oneEquiv, oneEquiv_pullback, exteriorPower.oneEquiv_ιMulti,
    mapSemilinear_toAlgHom_apply, localizedKaehlerBasis, kaehlerBasisOfFormallyEtale_apply]

variable (T) in
/-- **Exterior power isomorphism for logarithmic differential forms** (Deligne (3.1.2)):
`⋀[R]^n Ω¹(log D) ≃ₗ[R] Ωⁿ(log D)` in normal crossings coordinates. -/
noncomputable def exteriorPowerLogFormsEquiv (hs : ∀ i, D A R (x i) = b i)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R)
    (hx : ∀ i ∈ s, ∀ t ⊆ s, i ∉ t → ∀ y, x i ∣ (∏ j ∈ t, x j) * y → x i ∣ y) (n : ℕ) :
    (⋀[R]^n (logForms A R T (∏ i ∈ s, x i) 1)) ≃ₗ[R]
      logForms A R T (∏ i ∈ s, x i) n :=
  letI : LinearOrder ι := coordinateOrder ι
  ((logFormsBasisOne T b x s hs hreg hx).exteriorPower n).equiv
    (logFormsBasisUnordered b x s hs hreg hx n) (Equiv.refl _)

section OrderedComparison

variable [LinearOrder ι]

/-- In the exterior algebra, a logarithmic basis vector is the ordered product of its degree-one
logarithmic basis vectors. -/
theorem coe_logFormsBasis_eq_prod (hs : ∀ i, D A R (x i) = b i)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R)
    (hx : ∀ i ∈ s, ∀ t ⊆ s, i ∉ t → ∀ y, x i ∣ (∏ j ∈ t, x j) * y → x i ∣ y)
    {n : ℕ} (I : Set.powersetCard ι n) :
    ((logFormsBasis T b x s hs hreg hx n I : Forms A T n) : ExteriorAlgebra T Ω[T⁄A]) =
      (List.ofFn fun k ↦
        ((logFormsBasisOne T b x s hs hreg hx (Set.powersetCard.ofFinEmbEquiv.symm I k) :
          Forms A T 1) : ExteriorAlgebra T Ω[T⁄A])).prod := by
  simp only [logFormsBasis, Module.Basis.coe_mk, coe_logFormsBasisOne_eq]
  rw [exteriorPower.basis_apply,
    ← exteriorPower.ιMulti_family_smul, exteriorPower.ιMulti_family,
    exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]
  simp only [Function.comp_apply, map_smul]

end OrderedComparison

/-- `exteriorPowerLogFormsEquiv` sends a decomposable wedge `ιMulti R n v` to the product of the
underlying `1`-forms `v k` inside `ExteriorAlgebra T Ω[T⁄A]`. -/
@[simp]
theorem coe_exteriorPowerLogFormsEquiv_ιMulti (hs : ∀ i, D A R (x i) = b i)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R)
    (hx : ∀ i ∈ s, ∀ t ⊆ s, i ∉ t → ∀ y, x i ∣ (∏ j ∈ t, x j) * y → x i ∣ y) {n : ℕ}
    (v : Fin n → logForms A R T (∏ i ∈ s, x i) 1) :
    ((exteriorPowerLogFormsEquiv T b x s hs hreg hx n (exteriorPower.ιMulti R n v) :
        Forms A T n) : ExteriorAlgebra T Ω[T⁄A]) =
      (List.ofFn fun k ↦ ((v k : Forms A T 1) : ExteriorAlgebra T Ω[T⁄A])).prod := by
  let g : logForms A R T (∏ i ∈ s, x i) 1 →ₗ[R] Ω[T⁄A] :=
    ((exteriorPower.oneEquiv T Ω[T⁄A]).toLinearMap.restrictScalars R).comp
      ((logForms A R T (∏ i ∈ s, x i) 1).subtype.restrictScalars R)
  let L₁ : (⋀[R]^n (logForms A R T (∏ i ∈ s, x i) 1)) →ₗ[R] ExteriorAlgebra T Ω[T⁄A] :=
    ((Submodule.subtype (⋀[T]^n Ω[T⁄A])).restrictScalars R).comp
      (((Submodule.subtype _).restrictScalars R).comp
        (exteriorPowerLogFormsEquiv T b x s hs hreg hx n).toLinearMap)
  let L₂ : (⋀[R]^n (logForms A R T (∏ i ∈ s, x i) 1)) →ₗ[R] ExteriorAlgebra T Ω[T⁄A] :=
    ((Submodule.subtype (⋀[T]^n Ω[T⁄A])).restrictScalars R).comp
      ((exteriorPower.restrictScalars R T Ω[T⁄A] n).comp (exteriorPower.map n g))
  let : LinearOrder ι := coordinateOrder ι
  have hL : L₁ = L₂ := ((logFormsBasisOne T b x s hs hreg hx).exteriorPower n).ext fun I ↦ by
    simp only [L₁, L₂, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      Submodule.subtype_apply, LinearEquiv.coe_toLinearMap, exteriorPowerLogFormsEquiv,
      logFormsBasisUnordered, Module.Basis.equiv_apply, Equiv.refl_apply]
    rw [coe_logFormsBasis_eq_prod, exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    simp only [exteriorPower.map_apply_ιMulti, exteriorPower.restrictScalars_ιMulti,
      exteriorPower.ιMulti_apply_coe, _root_.ExteriorAlgebra.ιMulti_apply, g,
      LinearMap.comp_apply, LinearMap.restrictScalars_apply, Submodule.subtype_apply,
      LinearEquiv.coe_toLinearMap, Function.comp_apply, exteriorPower.ι_oneEquiv]
  simpa only [L₁, L₂, g, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    Submodule.subtype_apply, LinearEquiv.coe_toLinearMap, exteriorPower.map_apply_ιMulti,
    exteriorPower.restrictScalars_ιMulti, exteriorPower.ιMulti_apply_coe,
    _root_.ExteriorAlgebra.ιMulti_apply, Function.comp_apply, exteriorPower.ι_oneEquiv] using
    LinearMap.congr_fun hL (exteriorPower.ιMulti R n v)

/-- `exteriorPowerLogFormsEquiv` sends wedge products in `⋀[R]^* Ω¹(log D)` to products inside
`ExteriorAlgebra T Ω[T⁄A]`. -/
theorem coe_exteriorPowerLogFormsEquiv_wedge (hs : ∀ i, D A R (x i) = b i)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R)
    (hx : ∀ i ∈ s, ∀ t ⊆ s, i ∉ t → ∀ y, x i ∣ (∏ j ∈ t, x j) * y → x i ∣ y) {p q : ℕ}
    (α : ⋀[R]^p (logForms A R T (∏ i ∈ s, x i) 1))
    (β : ⋀[R]^q (logForms A R T (∏ i ∈ s, x i) 1)) :
    ((exteriorPowerLogFormsEquiv T b x s hs hreg hx (p + q)
        (exteriorPower.wedge R _ p q α β) : Forms A T (p + q)) :
      ExteriorAlgebra T Ω[T⁄A]) =
      ((exteriorPowerLogFormsEquiv T b x s hs hreg hx p α : Forms A T p) :
        ExteriorAlgebra T Ω[T⁄A]) *
      ((exteriorPowerLogFormsEquiv T b x s hs hreg hx q β : Forms A T q) :
        ExteriorAlgebra T Ω[T⁄A]) := by
  induction exteriorPower.mem_span_ιMulti α, exteriorPower.mem_span_ιMulti β using
      Submodule.span_induction₂ with
  | mem_mem x₁ y₁ hx₁ hy₁ =>
    obtain ⟨v, rfl⟩ := hx₁
    obtain ⟨w, rfl⟩ := hy₁
    simp only [exteriorPower.wedge_ιMulti, coe_exteriorPowerLogFormsEquiv_ιMulti,
      ← List.prod_append, ← List.ofFn_fin_append]
    congr 2
    exact funext (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp))
  | zero_left => simp [LinearMap.map_zero]
  | zero_right => simp [LinearMap.map_zero]
  | add_left _ _ _ _ _ _ h₁ h₂ =>
    simp only [map_add, LinearMap.add_apply, Submodule.coe_add, h₁, h₂, add_mul]
  | add_right _ _ _ _ _ _ h₁ h₂ =>
    simp only [map_add, Submodule.coe_add, h₁, h₂, mul_add]
  | smul_left r _ _ _ _ h =>
    simp only [map_smul, LinearMap.smul_apply, Submodule.coe_smul_of_tower,
      ← IsScalarTower.algebraMap_smul (R := R) (A := T), h, smul_mul_assoc]
  | smul_right r _ _ _ _ h =>
    simp only [map_smul, Submodule.coe_smul_of_tower,
      ← IsScalarTower.algebraMap_smul (R := R) (A := T), h, mul_smul_comm]

/-- The exterior-power isomorphism sends the exterior basis of the logarithmic one-forms to
the logarithmic basis in degree `n`. -/
@[simp]
theorem exteriorPowerLogFormsEquiv_ιMulti_family [LinearOrder ι]
    (hs : ∀ i, D A R (x i) = b i) (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R)
    (hx : ∀ i ∈ s, ∀ t ⊆ s, i ∉ t → ∀ y, x i ∣ (∏ j ∈ t, x j) * y → x i ∣ y)
    {n : ℕ} (I : Set.powersetCard ι n) :
    exteriorPowerLogFormsEquiv T b x s hs hreg hx n
        (exteriorPower.ιMulti_family R n (logFormsBasisOne T b x s hs hreg hx) I) =
      logFormsBasis T b x s hs hreg hx n I := by
  apply Subtype.ext
  apply Subtype.ext
  rw [exteriorPower.ιMulti_family,
    coe_exteriorPowerLogFormsEquiv_ιMulti, coe_logFormsBasis_eq_prod]
  simp only [Function.comp_apply]

section BasisComputations

variable (hs : ∀ i, D A R (x i) = b i) (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R)
  (hx : ∀ i ∈ s, ∀ t ⊆ s, i ∉ t → ∀ y, x i ∣ (∏ j ∈ t, x j) * y → x i ∣ y)

variable (T) in
/-- The inverse exterior-power equivalence sends a logarithmic basis vector to
the exterior basis vector with the same index. -/
@[simp]
theorem exteriorPowerLogFormsEquiv_symm_logFormsBasis [LinearOrder ι] {m : ℕ}
    (I : Set.powersetCard ι m) :
    (exteriorPowerLogFormsEquiv T b x s hs hreg hx m).symm
        (logFormsBasis T b x s hs hreg hx m I) =
      exteriorPower.ιMulti_family R m (logFormsBasisOne T b x s hs hreg hx) I := by
  rw [← exteriorPowerLogFormsEquiv_ιMulti_family, LinearEquiv.symm_apply_apply]

variable (T) in
/-- In degree one the inverse exterior-power equivalence recovers the original logarithmic
one-form under `exteriorPower.oneEquiv`. -/
@[simp]
theorem oneEquiv_exteriorPowerLogFormsEquiv_symm
    (α : logForms A R T (∏ i ∈ s, x i) 1) :
    exteriorPower.oneEquiv R _ ((exteriorPowerLogFormsEquiv T b x s hs hreg hx 1).symm α) = α := by
  have h : (exteriorPowerLogFormsEquiv T b x s hs hreg hx 1).symm α =
      exteriorPower.ιMulti R 1 (fun _ ↦ α) :=
    (exteriorPowerLogFormsEquiv T b x s hs hreg hx 1).injective <| Subtype.ext <| Subtype.ext <| by
      rw [LinearEquiv.apply_symm_apply, coe_exteriorPowerLogFormsEquiv_ιMulti]
      simp
  rw [h, exteriorPower.oneEquiv_ιMulti]

variable (T) in
/-- The inverse exterior-power equivalence sends a logarithmic one-form
to its exterior algebra generator. -/
theorem coe_exteriorPowerLogFormsEquiv_symm_one
    (α : logForms A R T (∏ i ∈ s, x i) 1) :
    ((exteriorPowerLogFormsEquiv T b x s hs hreg hx 1).symm α).val =
      ExteriorAlgebra.ι R α := by
  simpa only [oneEquiv_exteriorPowerLogFormsEquiv_symm] using
    (exteriorPower.ι_oneEquiv ((exteriorPowerLogFormsEquiv T b x s hs hreg hx 1).symm α)).symm

variable (T) in
/-- Pullback of a regular exterior basis vector is the logarithmic basis vector scaled
by the product of the divisor coordinates in its index. -/
theorem pullbackLogForms_exteriorPower_basis_eq_smul_logFormsBasis [LinearOrder ι]
    {n : ℕ} (I : Set.powersetCard ι n) :
    pullbackLogForms T (∏ i ∈ s, x i) n (b.exteriorPower n I) =
      (∏ i ∈ I.val ∩ s, x i) • logFormsBasis T b x s hs hreg hx n I := by
  apply Subtype.ext
  let : Algebra.FormallyEtale R T :=
    .of_isLocalization (Submonoid.powers (∏ i ∈ s, x i))
  rw [coe_pullbackLogForms, Submodule.coe_smul_of_tower, pullback_exteriorPower_basis]
  simp only [logFormsBasis, Module.Basis.coe_mk]
  rw [← IsScalarTower.algebraMap_smul (R := R) (A := T), smul_smul,
    prod_inter_mul_prod_logBasisFactor x s I.val
      (fun _ hi ↦ IsLocalization.Away.isUnit_of_dvd (S := T) (∏ j ∈ s, x j)
        (Finset.dvd_prod_of_mem x (Finset.mem_inter.mp hi).2)), one_smul]

end BasisComputations

/-- In degree `0`, every logarithmic form on `T` along a normal crossings divisor `∏ i ∈ s, x i`
is already regular on `R`. -/
theorem mem_logForms_zero_iff (hs : ∀ i, D A R (x i) = b i)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R)
    (hx : ∀ i ∈ s, ∀ t ⊆ s, i ∉ t → ∀ y, x i ∣ (∏ j ∈ t, x j) * y → x i ∣ y) (η : Forms A T 0) :
    η ∈ logForms A R T (∏ i ∈ s, x i) 0 ↔
      η ∈ Set.range (pullback (IsScalarTower.toAlgHom A R T) 0) := by
  refine ⟨fun hη ↦ ?_, fun ⟨ω, hω⟩ ↦ hω ▸ pullback_mem_logForms (∏ i ∈ s, x i) 0 ω⟩
  obtain ⟨ω, hω⟩ := hη.1
  obtain ⟨θ, hθ⟩ := hη.2
  let : LinearOrder ι := coordinateOrder ι
  have hdvd : (∏ i ∈ s, x i) ∣ (b.exteriorPower 0).repr ω default := by
    simpa only [Set.powersetCard.coe_eq_empty, Finset.sdiff_empty] using
      dvd_repr_of_mem_logForms b x s hs hreg hx hω hθ default
  obtain ⟨c, hc⟩ := hdvd
  refine ⟨c • b.exteriorPower 0 default,
    (IsLocalization.Away.algebraMap_isUnit (S := T) (∏ i ∈ s, x i)).smul_left_cancel.mp ?_⟩
  simp_rw [IsScalarTower.algebraMap_smul (R := R) (A := T)]
  rw [← hω, pullback_toAlgHom_smul, smul_smul, ← hc]
  conv_rhs => rw [← (b.exteriorPower 0).sum_repr ω, Fintype.sum_unique]
  rw [pullback_toAlgHom_smul]

end Basis

section RankAndTop

variable {ι : Type*}

/-- In top degree `Fintype.card ι`, every form with at most a simple pole is logarithmic along any
principal divisor `f : R`. -/
theorem logForms_top_eq_simplePoleForms [Fintype ι] (b : Module.Basis ι R Ω[R⁄A])
    (f : R) [IsLocalization.Away f T] :
    logForms A R T f (Fintype.card ι) = simplePoleForms A R T f (Fintype.card ι) := by
  let _ : Algebra.FormallyEtale R T := .of_isLocalization (Submonoid.powers f)
  let bT := TauCeti.kaehlerBasisOfFormallyEtale A R T b
  have _ : Subsingleton (Forms A T (Fintype.card ι + 1)) :=
    exteriorPower.subsingleton_of_span_eq_top_of_card_lt bT bT.span_eq (Fintype.card ι + 1)
      (by rw [Nat.card_eq_fintype_card]; exact Nat.lt_succ_self _)
  exact logForms_eq_simplePoleForms_of_subsingleton f (Fintype.card ι)

/-- In normal crossings coordinates, the wedge product of two logarithmic forms is logarithmic. -/
theorem wedge_mem_logForms (b : Module.Basis ι R Ω[R⁄A]) (x : ι → R)
    (s : Finset ι) [IsLocalization.Away (∏ i ∈ s, x i) T] (hs : ∀ i, D A R (x i) = b i)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R)
    (hx : ∀ i ∈ s, ∀ t ⊆ s, i ∉ t → ∀ y, x i ∣ (∏ j ∈ t, x j) * y → x i ∣ y) {p q : ℕ}
    {η : Forms A T p} {ξ : Forms A T q}
    (hη : η ∈ logForms A R T (∏ i ∈ s, x i) p) (hξ : ξ ∈ logForms A R T (∏ i ∈ s, x i) q) :
    exteriorPower.wedge T Ω[T⁄A] p q η ξ ∈ logForms A R T (∏ i ∈ s, x i) (p + q) := by
  let e := exteriorPowerLogFormsEquiv T b x s hs hreg hx
  obtain ⟨α, hα⟩ := (e p).surjective ⟨η, hη⟩
  obtain ⟨β, hβ⟩ := (e q).surjective ⟨ξ, hξ⟩
  have hη' : η = (e p α : Forms A T p) := congr_arg Subtype.val hα.symm
  have hξ' : ξ = (e q β : Forms A T q) := congr_arg Subtype.val hβ.symm
  have heq : exteriorPower.wedge T Ω[T⁄A] p q η ξ =
      (e (p + q) (exteriorPower.wedge R _ p q α β) : Forms A T (p + q)) := by
    apply Subtype.ext
    rw [exteriorPower.coe_wedge, hη', hξ', coe_exteriorPowerLogFormsEquiv_wedge]
  rw [heq]
  exact (e (p + q) (exteriorPower.wedge R _ p q α β)).property

variable (T) in
/-- **Wedge product of logarithmic differential forms** in normal crossings coordinates, an
`R`-bilinear map `logForms ... p →ₗ[R] logForms ... q →ₗ[R] logForms ... (p + q)`. -/
noncomputable def logFormsWedge (b : Module.Basis ι R Ω[R⁄A]) (x : ι → R)
    (s : Finset ι) [IsLocalization.Away (∏ i ∈ s, x i) T] (hs : ∀ i, D A R (x i) = b i)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R)
    (hx : ∀ i ∈ s, ∀ t ⊆ s, i ∉ t → ∀ y, x i ∣ (∏ j ∈ t, x j) * y → x i ∣ y) (p q : ℕ) :
    logForms A R T (∏ i ∈ s, x i) p →ₗ[R]
      logForms A R T (∏ i ∈ s, x i) q →ₗ[R]
        logForms A R T (∏ i ∈ s, x i) (p + q) :=
  (((exteriorPower.wedge T Ω[T⁄A] p q).restrictScalars₁₂ R R).domRestrict₁₂
    (logForms A R T (∏ i ∈ s, x i) p) (logForms A R T (∏ i ∈ s, x i) q)).codRestrict₂
      (logForms A R T (∏ i ∈ s, x i) (p + q)).subtype
      (logForms A R T (∏ i ∈ s, x i) (p + q)).subtype_injective
      (fun η ξ ↦ by
        rw [Submodule.range_subtype]
        exact wedge_mem_logForms b x s hs hreg hx η.property ξ.property)

/-- Inside `ExteriorAlgebra T Ω[T⁄A]`, `logFormsWedge` is the exterior algebra product. -/
@[simp]
theorem coe_logFormsWedge (b : Module.Basis ι R Ω[R⁄A]) (x : ι → R)
    (s : Finset ι) [IsLocalization.Away (∏ i ∈ s, x i) T] (hs : ∀ i, D A R (x i) = b i)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R)
    (hx : ∀ i ∈ s, ∀ t ⊆ s, i ∉ t → ∀ y, x i ∣ (∏ j ∈ t, x j) * y → x i ∣ y) (p q : ℕ)
    (η : logForms A R T (∏ i ∈ s, x i) p) (ξ : logForms A R T (∏ i ∈ s, x i) q) :
    ((logFormsWedge T b x s hs hreg hx p q η ξ : Forms A T (p + q)) :
        ExteriorAlgebra T Ω[T⁄A]) =
      ((η : Forms A T p) : ExteriorAlgebra T Ω[T⁄A]) *
        ((ξ : Forms A T q) : ExteriorAlgebra T Ω[T⁄A]) := by
  -- Express the coercion via the subtype map to use the bilinear restriction formula.
  change ((logForms A R T (∏ i ∈ s, x i) (p + q)).subtype
    (logFormsWedge T b x s hs hreg hx p q η ξ) : ExteriorAlgebra T Ω[T⁄A]) = _
  rw [logFormsWedge, LinearMap.codRestrict₂_apply, LinearMap.domRestrict₁₂_apply,
    LinearMap.restrictScalars₁₂_apply_apply, exteriorPower.coe_wedge]

section WedgeComputations

variable (b : Module.Basis ι R Ω[R⁄A]) (x : ι → R) (s : Finset ι)
  [IsLocalization.Away (∏ i ∈ s, x i) T]
variable (hs : ∀ i, D A R (x i) = b i) (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R)
  (hx : ∀ i ∈ s, ∀ t ⊆ s, i ∉ t → ∀ y, x i ∣ (∏ j ∈ t, x j) * y → x i ∣ y)

variable (T) in
/-- Pulling a regular wedge into logarithmic forms preserves its product. -/
theorem pullbackLogForms_wedge {p q : ℕ} (η : Forms A R p) (ξ : Forms A R q) :
    pullbackLogForms T (∏ i ∈ s, x i) (p + q)
        (GradedMonoid.GMul.mul (A := fun n ↦ Forms A R n) η ξ) =
      logFormsWedge T b x s hs hreg hx p q (pullbackLogForms T _ p η)
        (pullbackLogForms T _ q ξ) := by
  apply Subtype.ext
  apply Subtype.ext
  rw [coe_logFormsWedge, coe_pullbackLogForms, coe_pullbackLogForms,
    coe_pullbackLogForms, pullback_wedge, SetLike.coe_gMul]

/-- The inverse exterior-power equivalence preserves wedge products. -/
@[simp]
theorem exteriorPowerLogFormsEquiv_symm_logFormsWedge {p q : ℕ}
    (α : logForms A R T (∏ i ∈ s, x i) p) (β : logForms A R T (∏ i ∈ s, x i) q) :
    (exteriorPowerLogFormsEquiv T b x s hs hreg hx (p + q)).symm
        (logFormsWedge T b x s hs hreg hx p q α β) =
      exteriorPower.wedge R _ p q
        ((exteriorPowerLogFormsEquiv T b x s hs hreg hx p).symm α)
        ((exteriorPowerLogFormsEquiv T b x s hs hreg hx q).symm β) := by
  apply (exteriorPowerLogFormsEquiv T b x s hs hreg hx (p + q)).injective
  apply Subtype.ext
  apply Subtype.ext
  rw [LinearEquiv.apply_symm_apply, coe_logFormsWedge,
    coe_exteriorPowerLogFormsEquiv_wedge, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

variable (T) in
/-- Left multiplication by a logarithmic one-form, with target degree written as `n + 1`. -/
noncomputable def logFormsWedgeLeft (α : logForms A R T (∏ i ∈ s, x i) 1) (n : ℕ) :
    logForms A R T (∏ i ∈ s, x i) n →ₗ[R] logForms A R T (∏ i ∈ s, x i) (n + 1) :=
  let e := exteriorPowerLogFormsEquiv T b x s hs hreg hx
  LinearEquiv.arrowCongr (e n) (e (n + 1)) (TauCeti.ExteriorAlgebra.wedgeLeft α n)

/-- The inverse exterior-power equivalence preserves left wedge by a logarithmic one-form. -/
@[simp]
theorem exteriorPowerLogFormsEquiv_symm_logFormsWedgeLeft {n : ℕ}
    (α : logForms A R T (∏ i ∈ s, x i) 1) (β : logForms A R T (∏ i ∈ s, x i) n) :
    (exteriorPowerLogFormsEquiv T b x s hs hreg hx (n + 1)).symm
        (logFormsWedgeLeft T b x s hs hreg hx α n β) =
      TauCeti.ExteriorAlgebra.wedgeLeft α n
        ((exteriorPowerLogFormsEquiv T b x s hs hreg hx n).symm β) := by
  simp only [logFormsWedgeLeft, LinearEquiv.arrowCongr_apply, LinearEquiv.symm_apply_apply]

/-- Under the exterior-power comparison, left wedge becomes multiplication. -/
theorem coe_exteriorPowerLogFormsEquiv_symm_logFormsWedgeLeft {n : ℕ}
    (α : logForms A R T (∏ i ∈ s, x i) 1) (β : logForms A R T (∏ i ∈ s, x i) n) :
    ((exteriorPowerLogFormsEquiv T b x s hs hreg hx (n + 1)).symm
      (logFormsWedgeLeft T b x s hs hreg hx α n β)).val =
      ((exteriorPowerLogFormsEquiv T b x s hs hreg hx 1).symm α).val *
        ((exteriorPowerLogFormsEquiv T b x s hs hreg hx n).symm β).val := by
  rw [exteriorPowerLogFormsEquiv_symm_logFormsWedgeLeft,
    TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply, coe_exteriorPowerLogFormsEquiv_symm_one T]

/-- Inside the localized exterior algebra, left wedge is multiplication by the one-form. -/
@[simp]
theorem coe_logFormsWedgeLeft {n : ℕ}
    (α : logForms A R T (∏ i ∈ s, x i) 1) (β : logForms A R T (∏ i ∈ s, x i) n) :
    ((logFormsWedgeLeft T b x s hs hreg hx α n β : Forms A T (n + 1)) :
        ExteriorAlgebra T Ω[T⁄A]) =
      ((α : Forms A T 1) : ExteriorAlgebra T Ω[T⁄A]) *
        ((β : Forms A T n) : ExteriorAlgebra T Ω[T⁄A]) := by
  let e := exteriorPowerLogFormsEquiv T b x s hs hreg hx
  suffices ∀ ξ : logForms A R T (∏ i ∈ s, x i) (n + 1),
      ((e (n + 1)).symm ξ).val = ((e 1).symm α).val * ((e n).symm β).val →
      ((ξ : Forms A T (n + 1)) : ExteriorAlgebra T Ω[T⁄A]) =
        ((α : Forms A T 1) : ExteriorAlgebra T Ω[T⁄A]) *
          ((β : Forms A T n) : ExteriorAlgebra T Ω[T⁄A]) from
    this _ (coe_exteriorPowerLogFormsEquiv_symm_logFormsWedgeLeft b x s hs hreg hx α β)
  -- Generalizing the form lets us rewrite its degree from n + 1 to 1 + n for logFormsWedge.
  rw [← Nat.add_comm 1 n]
  intro ξ hξ
  have he : ξ = logFormsWedge T b x s hs hreg hx 1 n α β := by
    apply (e (1 + n)).symm.injective
    apply Subtype.ext
    dsimp only [e]
    rw [exteriorPowerLogFormsEquiv_symm_logFormsWedge, exteriorPower.coe_wedge]
    exact hξ
  rw [he, coe_logFormsWedge]

end WedgeComputations

/-- In normal crossings coordinates, `logForms A R T (∏ i ∈ s, x i) n` is a free `R`-module. -/
theorem free_logForms (b : Module.Basis ι R Ω[R⁄A]) (x : ι → R) (s : Finset ι)
    [IsLocalization.Away (∏ i ∈ s, x i) T] (hs : ∀ i, D A R (x i) = b i)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R)
    (hx : ∀ i ∈ s, ∀ t ⊆ s, i ∉ t → ∀ y, x i ∣ (∏ j ∈ t, x j) * y → x i ∣ y) (n : ℕ) :
    Module.Free R (logForms A R T (∏ i ∈ s, x i) n) :=
  Module.Free.of_basis (logFormsBasisUnordered b x s hs hreg hx n)

/-- In normal crossings coordinates over a finite index type `ι`, the `R`-rank of
`logForms A R T (∏ i ∈ s, x i) n` is `(Fintype.card ι).choose n`. -/
theorem finrank_logForms [Fintype ι] [StrongRankCondition R]
    (b : Module.Basis ι R Ω[R⁄A]) (x : ι → R) (s : Finset ι)
    [IsLocalization.Away (∏ i ∈ s, x i) T] (hs : ∀ i, D A R (x i) = b i)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R)
    (hx : ∀ i ∈ s, ∀ t ⊆ s, i ∉ t → ∀ y, x i ∣ (∏ j ∈ t, x j) * y → x i ∣ y) (n : ℕ) :
    Module.finrank R (logForms A R T (∏ i ∈ s, x i) n) = (Fintype.card ι).choose n := by
  rw [Module.finrank_eq_card_basis (logFormsBasisUnordered b x s hs hreg hx n),
    ← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_eq_fintype_card]

/-- In normal crossings coordinates over a finite index type `ι`, there are no nonzero logarithmic
`n`-forms in degrees `n > Fintype.card ι`. -/
theorem subsingleton_logForms_of_lt [Fintype ι] (b : Module.Basis ι R Ω[R⁄A]) (x : ι → R)
    (s : Finset ι) [IsLocalization.Away (∏ i ∈ s, x i) T] (hs : ∀ i, D A R (x i) = b i)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R)
    (hx : ∀ i ∈ s, ∀ t ⊆ s, i ∉ t → ∀ y, x i ∣ (∏ j ∈ t, x j) * y → x i ∣ y) {n : ℕ}
    (hn : Fintype.card ι < n) :
    Subsingleton (logForms A R T (∏ i ∈ s, x i) n) := by
  have hempty : IsEmpty (Set.powersetCard ι n) :=
    ⟨fun I ↦ (hn.trans_le I.property.symm.le).not_ge (Finset.card_le_univ I.val)⟩
  exact (logFormsBasisUnordered b x s hs hreg hx n).repr.subsingleton

/-- In normal crossings coordinates over a finite index type `ι`, the top-degree module of
logarithmic forms has `R`-rank `1`. -/
theorem finrank_logForms_top [Fintype ι] [StrongRankCondition R]
    (b : Module.Basis ι R Ω[R⁄A]) (x : ι → R) (s : Finset ι)
    [IsLocalization.Away (∏ i ∈ s, x i) T] (hs : ∀ i, D A R (x i) = b i)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R)
    (hx : ∀ i ∈ s, ∀ t ⊆ s, i ∉ t → ∀ y, x i ∣ (∏ j ∈ t, x j) * y → x i ∣ y) :
    Module.finrank R (logForms A R T (∏ i ∈ s, x i) (Fintype.card ι)) = 1 := by
  rw [finrank_logForms b x s hs hreg hx, Nat.choose_self]

end RankAndTop

end NormalCrossings

end TauCeti.DeRham
