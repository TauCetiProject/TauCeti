/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.DeRham.Pullback
import TauCeti.Algebra.BigOperators.Associated
import TauCeti.Algebra.Homology.DG.Algebra.Cohomology
import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.LinearAlgebra.ExteriorAlgebra.Coordinates
import TauCeti.LinearAlgebra.ExteriorPower.RestrictScalars
import TauCeti.RingTheory.Derivation.Basic
import TauCeti.RingTheory.Kaehler.FormallyEtale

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
3. each `x i` for `i ∈ s` cancels the product of the remaining coordinates:
   `∀ i ∈ s, ∀ y, x i ∣ (∏ j ∈ s.erase i, x j) * y → x i ∣ y`.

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

variable (A R T) in
private noncomputable def pullbackTowerLinear (n : ℕ) : Forms A R n →ₗ[R] Forms A T n where
  toFun := pullback (IsScalarTower.toAlgHom A R T) n
  map_add' := map_add _
  map_smul' r ω := pullback_toAlgHom_smul r ω

variable (A R T)

/-- `n`-forms on `T` over `A` with at most a simple pole along `f : R`: those `η` for which
`f • η` lies in the image of `Ωⁿ_(R/A) → Ωⁿ_(T/A)`. -/
noncomputable def simplePoleForms (f : R) (n : ℕ) : Submodule R (Forms A T n) :=
  (LinearMap.range (pullbackTowerLinear A R T n)).comap (LinearMap.lsmul R (Forms A T n) f)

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
  simp only [mem_simplePoleForms_iff, mul_smul]
  refine ⟨fun ⟨ω, hω⟩ ↦ ⟨((u⁻¹ : Rˣ) : R) • ω, ?_⟩, fun ⟨ω, hω⟩ ↦ ⟨(u : R) • ω, ?_⟩⟩
  · rw [pullback_toAlgHom_smul, hω, smul_smul, Units.inv_mul, one_smul]
  · rw [pullback_toAlgHom_smul, hω]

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
  add_mem' := fun ⟨⟨ω₁, hω₁⟩, ⟨τ₁, hτ₁⟩⟩ ⟨⟨ω₂, hω₂⟩, ⟨τ₂, hτ₂⟩⟩ ↦
    ⟨⟨ω₁ + ω₂, by rw [map_add, hω₁, hω₂, smul_add]⟩,
      ⟨τ₁ + τ₂, by rw [map_add, hτ₁, hτ₂, map_add, smul_add]⟩⟩
  zero_mem' := ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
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
  ((Submodule.restrictScalarsEquiv A R _ (logForms A R T f (n + 1))).toLinearMap.restrictScalars
      A) ∘ₗ
    ((d A T n).restrict (p := (logForms A R T f n).restrictScalars A)
      (q := (logForms A R T f (n + 1)).restrictScalars A) (fun _ h ↦ d_mem_logForms h)) ∘ₗ
    ((Submodule.restrictScalarsEquiv A R _ (logForms A R T f n)).symm.toLinearMap.restrictScalars
      A)

variable {A R T}

/-- The underlying form of `logD f n η` is `d A T n η`. -/
@[simp]
theorem coe_logD (f : R) (n : ℕ) (η : logForms A R T f n) :
    (logD A R T f n η : Forms A T (n + 1)) = d A T n η.val := by
  unfold logD
  rfl

/-- The logarithmic de Rham differential squares to zero. -/
@[simp]
theorem logD_comp_logD (f : R) (n : ℕ) : logD A R T f (n + 1) ∘ₗ logD A R T f n = 0 :=
  LinearMap.ext fun η ↦ Subtype.ext (by rw [LinearMap.comp_apply, coe_logD, coe_logD, d_d]; rfl)

/-- `logD f (n + 1) (logD f n η) = 0`. -/
@[simp]
theorem logD_logD (f : R) (n : ℕ) (η : logForms A R T f n) :
    logD A R T f (n + 1) (logD A R T f n η) = 0 :=
  Subtype.ext (by rw [coe_logD, coe_logD, d_d]; rfl)

end Differential

section Complex

variable (A : Type u) (R : Type*) (T : Type u) [CommRing A] [CommRing R] [CommRing T]
  [Algebra A R] [Algebra A T] [Algebra R T] [IsScalarTower A R T]

/-- **The logarithmic de Rham complex** of `R` along `f`, a cochain complex of `A`-modules. -/
noncomputable def logComplex (f : R) : CochainComplex (ModuleCat.{u} A) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of A (logForms A R T f n))
    (fun n ↦ ModuleCat.ofHom (logD A R T f n)) fun n ↦ by ext η; simp

/-- The degree-`n` object of `logComplex A R T f` is `logForms A R T f n`. -/
theorem logComplex_X (f : R) (n : ℕ) :
    (logComplex A R T f).X n = ModuleCat.of A (logForms A R T f n) := by
  unfold logComplex
  rfl

/-- The differential of `logComplex A R T f` from degree `n` to `n + 1` is `logD A R T f n`,
transported along `logComplex_X`. -/
@[simp]
theorem logComplex_d (f : R) (n : ℕ) :
    (logComplex A R T f).d n (n + 1) =
      eqToHom (logComplex_X A R T f n) ≫ ModuleCat.ofHom (logD A R T f n) ≫
        eqToHom (logComplex_X A R T f (n + 1)).symm := by
  have h₁ : eqToHom (logComplex_X A R T f n) = 𝟙 (ModuleCat.of A (logForms A R T f n)) :=
    eqToHom_refl _ _
  have h₂ : eqToHom (logComplex_X A R T f (n + 1)).symm =
      𝟙 (ModuleCat.of A (logForms A R T f (n + 1))) :=
    eqToHom_refl _ _
  rw [h₁, h₂]
  unfold logComplex
  simp

/-- The canonical inclusion of the logarithmic de Rham complex into the de Rham complex of `T`. -/
noncomputable def logComplexInclusion (f : R) : logComplex A R T f ⟶ complex A T :=
  CochainComplex.ofHom (fun n ↦ ModuleCat.ofHom ((logForms A R T f n).subtype.restrictScalars A))
    fun n ↦ by
      unfold logComplex complex
      dsimp only [CochainComplex.of_X]
      simp only [CochainComplex.of_d]
      ext η
      simp

/-- In degree `n`, `logComplexInclusion` is the subtype inclusion into `Forms A T n`, transported
along `logComplex_X` and `complex_X`. -/
@[simp]
theorem logComplexInclusion_f (f : R) (n : ℕ) :
    (logComplexInclusion A R T f).f n =
      eqToHom (logComplex_X A R T f n) ≫
        ModuleCat.ofHom ((logForms A R T f n).subtype.restrictScalars A) ≫
        eqToHom (complex_X A T n).symm := by
  have h₁ : eqToHom (logComplex_X A R T f n) = 𝟙 (ModuleCat.of A (logForms A R T f n)) :=
    eqToHom_refl _ _
  have h₂ : eqToHom (complex_X A T n).symm = 𝟙 (ModuleCat.of A (Forms A T n)) :=
    eqToHom_refl _ _
  rw [h₁, h₂]
  unfold logComplexInclusion logComplex complex
  simp

/-- Pointwise evaluation of `logComplexInclusion` in degree `n` is the subtype coercion. -/
theorem logComplexInclusion_f_apply (f : R) (n : ℕ) (η : logForms A R T f n) :
    (eqToHom (complex_X A T n)).hom
        (((logComplexInclusion A R T f).f n).hom
          ((eqToHom (logComplex_X A R T f n).symm).hom η)) = η.val := by
  have hcomp :
      eqToHom (logComplex_X A R T f n).symm ≫ (logComplexInclusion A R T f).f n ≫
        eqToHom (complex_X A T n) =
        ModuleCat.ofHom ((logForms A R T f n).subtype.restrictScalars A) := by
    rw [logComplexInclusion_f, ← Category.assoc, ← Category.assoc, eqToHom_trans,
      eqToHom_refl, Category.id_comp, Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id]
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    LinearMap.coe_restrictScalars, Submodule.coe_subtype] using
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hcomp) η

end Complex

/-- Scalar transport of a pullback equality across a commutative square of `A`-algebras. -/
private theorem pullback_smul_of_comm {R' T' : Type*} [CommRing R'] [CommRing T']
    [Algebra A R'] [Algebra A T'] [Algebra R' T'] [IsScalarTower A R' T']
    (g : R →ₐ[A] R') (gT : T →ₐ[A] T')
    (hcomm : gT.comp (IsScalarTower.toAlgHom A R T) = (IsScalarTower.toAlgHom A R' T').comp g)
    {f : R} (c : R') {m : ℕ} (α : Forms A T m) (ω : Forms A R m)
    (hω : pullback (IsScalarTower.toAlgHom A R T) m ω = f • α) :
    pullback (IsScalarTower.toAlgHom A R' T') m (c • pullback g m ω) =
      (g f * c) • pullback gT m α := by
  have hgf : gT (algebraMap R T f) = algebraMap R' T' (g f) := AlgHom.congr_fun hcomm f
  rw [pullback_toAlgHom_smul, ← pullback_comp_apply, ← hcomm, pullback_comp_apply, hω,
    ← IsScalarTower.algebraMap_smul (R := R) (A := T), map_smulₛₗ, RingHom.coe_coe, hgf,
    IsScalarTower.algebraMap_smul (R := R') (A := T'), smul_smul, mul_comm c (g f)]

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

section NormalCrossings

variable {A R T : Type*} [CommRing A] [CommRing R] [CommRing T] [Algebra A R] [Algebra A T]
  [Algebra R T] [IsScalarTower A R T]

private theorem algebraMap_injective_of_hreg {ι : Type*} (x : ι → R) (s : Finset ι)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R) [IsLocalization.Away (∏ i ∈ s, x i) T] :
    Function.Injective (algebraMap R T) :=
  IsLocalization.injective T (Submonoid.powers_le.mpr (Submonoid.prod_mem (nonZeroDivisors R) hreg))

private noncomputable def unitOfMem {ι : Type*} (x : ι → R) (s : Finset ι)
    [IsLocalization.Away (∏ i ∈ s, x i) T] {i : ι} (hi : i ∈ s) : Tˣ :=
  (IsLocalization.Away.isUnit_of_dvd (∏ j ∈ s, x j) (Finset.dvd_prod_of_mem x hi)).unit

private theorem unitOfMem_coe {ι : Type*} (x : ι → R) (s : Finset ι)
    [IsLocalization.Away (∏ i ∈ s, x i) T] {i : ι} (hi : i ∈ s) :
    ((unitOfMem x s hi : Tˣ) : T) = algebraMap R T (x i) :=
  (IsLocalization.Away.isUnit_of_dvd (∏ j ∈ s, x j) (Finset.dvd_prod_of_mem x hi)).unit_spec

section Basis

variable {ι : Type*}
  (b : Module.Basis ι R Ω[R⁄A]) (x : ι → R) (s : Finset ι)
  [IsLocalization.Away (∏ i ∈ s, x i) T]

variable (T) in
private noncomputable def localizedKaehlerBasis : Module.Basis ι T Ω[T⁄A] :=
  letI : Algebra.FormallyEtale R T := .of_isLocalization (Submonoid.powers (∏ i ∈ s, x i))
  TauCeti.kaehlerBasisOfFormallyEtale A R T b

private theorem localizedKaehlerBasis_apply (hs : ∀ i, D A R (x i) = b i) (i : ι) :
    localizedKaehlerBasis T b x s i = D A T (algebraMap R T (x i)) := by
  let _ : Algebra.FormallyEtale R T := .of_isLocalization (Submonoid.powers (∏ i ∈ s, x i))
  rw [localizedKaehlerBasis, TauCeti.kaehlerBasisOfFormallyEtale_apply, ← hs i,
    KaehlerDifferential.map_D]

variable [LinearOrder ι]

private theorem pullback_exteriorPower_basis {n : ℕ} (I : Set.powersetCard ι n) :
    pullback (IsScalarTower.toAlgHom A R T) n (b.exteriorPower n I) =
      (localizedKaehlerBasis T b x s).exteriorPower n I := by
  let _ : Algebra.FormallyEtale R T := .of_isLocalization (Submonoid.powers (∏ i ∈ s, x i))
  rw [exteriorPower.basis_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    exteriorPower.ιMulti_family, pullback_ιMulti]
  congr 1
  ext k
  simp only [Function.comp_apply, localizedKaehlerBasis, TauCeti.kaehlerBasisOfFormallyEtale_apply]
  exact KaehlerDifferential.mapSemilinear_toAlgHom_apply (b _)

private theorem repr_pullback_exteriorPower {n : ℕ} (ω : Forms A R n)
    (I : Set.powersetCard ι n) :
    ((localizedKaehlerBasis T b x s).exteriorPower n).repr
        (pullback (IsScalarTower.toAlgHom A R T) n ω) I =
      algebraMap R T ((b.exteriorPower n).repr ω I) := by
  have h : pullback (IsScalarTower.toAlgHom A R T) n =
      (b.exteriorPower n).semilinearMap (IsScalarTower.toAlgHom A R T : R →+* T)
        ((localizedKaehlerBasis T b x s).exteriorPower n) :=
    (b.exteriorPower n).ext fun J ↦ by
      simp only [pullback_exteriorPower_basis b x s, Module.Basis.semilinearMap_apply_self]
  rw [h, Module.Basis.repr_semilinearMap_apply, RingHom.coe_coe, IsScalarTower.coe_toAlgHom']

private theorem wedgeLeft_basis_repr {n : ℕ} (ω : Forms A R n) (k : ι)
    (J : Set.powersetCard ι (n + 1)) :
    ((localizedKaehlerBasis T b x s).exteriorPower (n + 1)).repr
        (TauCeti.ExteriorAlgebra.wedgeLeft (localizedKaehlerBasis T b x s k) n
          (pullback (IsScalarTower.toAlgHom A R T) n ω)) J =
      if hk : k ∈ J.val then
        ((TauCeti.ExteriorAlgebra.basisEraseSign k J.val : ℤ) : T) *
          algebraMap R T ((b.exteriorPower n).repr ω (Set.powersetCard.ofCard (s := J.val.erase k)
            (by simp [Finset.card_erase_of_mem hk, Set.powersetCard.card_eq])))
      else 0 := by
  rw [← Module.Basis.exteriorAlgebra_repr_coe (localizedKaehlerBasis T b x s) _ J,
    TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply,
    (localizedKaehlerBasis T b x s).exteriorAlgebra_repr_ι_mul]
  split_ifs with hk
  · let I₀ : Set.powersetCard ι n := Set.powersetCard.ofCard (s := J.val.erase k)
      (by simp [Finset.card_erase_of_mem hk, Set.powersetCard.card_eq])
    have hval : J.val.erase k = I₀.val := rfl
    conv_lhs =>
      rw [hval, Module.Basis.exteriorAlgebra_repr_coe, repr_pullback_exteriorPower b x s,
        Units.smul_def, zsmul_eq_mul]
  · rfl

variable (T) in
private noncomputable def logBasisCoeff (I : Finset ι) : T :=
  ∏ i ∈ I ∩ s, if hi : i ∈ s then (((unitOfMem x s hi : Tˣ)⁻¹ : Tˣ) : T) else 1

private theorem prod_smul_logBasisCoeff (I : Finset ι) :
    algebraMap R T (∏ i ∈ s, x i) * logBasisCoeff T x s I =
      algebraMap R T (∏ i ∈ s \ I, x i) := by
  classical
  have hsplit : ∏ i ∈ s, x i = (∏ i ∈ I ∩ s, x i) * ∏ i ∈ s \ I, x i := by
    rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, ← Finset.filter_notMem_eq_sdiff]
    exact (Finset.prod_filter_mul_prod_filter_not s (· ∈ I) x).symm
  rw [hsplit, map_mul, mul_assoc, mul_comm (algebraMap R T (∏ i ∈ s \ I, x i)), ← mul_assoc,
    logBasisCoeff, map_prod, ← Finset.prod_mul_distrib]
  have hid : (∏ i ∈ I ∩ s, algebraMap R T (x i) *
      if hi : i ∈ s then (((unitOfMem x s hi : Tˣ)⁻¹ : Tˣ) : T) else 1) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by
      have his := (Finset.mem_inter.mp hi).2
      simp only [his, ↓reduceDIte, ← unitOfMem_coe x s his, Units.mul_inv]
  rw [hid, one_mul]

private theorem prod_smul_logBasisVec {n : ℕ} (I : Set.powersetCard ι n) :
    (∏ i ∈ s, x i) •
        (logBasisCoeff T x s I.val • (localizedKaehlerBasis T b x s).exteriorPower n I) =
      pullback (IsScalarTower.toAlgHom A R T) n
        ((∏ i ∈ s \ I.val, x i) • b.exteriorPower n I) := by
  rw [← IsScalarTower.algebraMap_smul (R := R) (A := T), smul_smul, prod_smul_logBasisCoeff,
    pullback_toAlgHom_smul, pullback_exteriorPower_basis b x s,
    ← IsScalarTower.algebraMap_smul (R := R) (A := T)]

private theorem prod_logFactor_eq_logBasisCoeff {n : ℕ} (I : Set.powersetCard ι n) :
    ∏ k : Fin n, (if hk : Set.powersetCard.ofFinEmbEquiv.symm I k ∈ s then
        (((unitOfMem x s hk : Tˣ)⁻¹ : Tˣ) : T) else 1) = logBasisCoeff T x s I.val := by
  let w : ι → T := fun i ↦ if hi : i ∈ s then (((unitOfMem x s hi : Tˣ)⁻¹ : Tˣ) : T) else 1
  rw [Set.powersetCard.prod_comp_ofFinEmbEquiv_symm I w, logBasisCoeff]
  refine (Finset.prod_subset Finset.inter_subset_left fun i hi hni ↦ ?_).symm
  have hns : i ∉ s := fun his ↦ hni (Finset.mem_inter.mpr ⟨hi, his⟩)
  simp [w, hns]

private theorem d_logBasisVec (hs : ∀ i, D A R (x i) = b i) {n : ℕ}
    (I : Set.powersetCard ι n) :
    d A T n (logBasisCoeff T x s I.val • (localizedKaehlerBasis T b x s).exteriorPower n I) =
      0 := by
  apply Subtype.ext
  rw [coe_d, ZeroMemClass.coe_zero, Submodule.coe_smul_of_tower]
  let f := Set.powersetCard.ofFinEmbEquiv.symm I
  rw [← prod_logFactor_eq_logBasisCoeff (T := T) x s I, exteriorPower.basis_apply,
    exteriorPower.ιMulti_family, exteriorPower.ιMulti_apply_coe,
    ← (_root_.ExteriorAlgebra.ιMulti T n).map_smul_univ, _root_.ExteriorAlgebra.ιMulti_apply]
  simp only [Function.comp_apply, map_smul, localizedKaehlerBasis_apply b x s hs]
  refine (TauCeti.KaehlerDeRham.isDGAlgebra A T).mem_cycles.mp
    (Subalgebra.list_prod_mem _ fun v hv ↦ ?_)
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hv
  rw [IsDGAlgebra.mem_cycles]
  by_cases hk : f k ∈ s
  · simp only [f, hk, ↓reduceDIte]
    rw [← unitOfMem_coe x s hk]
    exact TauCeti.KaehlerDeRham.extDeriv_units_inv_smul_ι_D (unitOfMem x s hk)
  · simp only [f, hk, ↓reduceDIte, one_smul]
    exact TauCeti.KaehlerDeRham.extDeriv_ι_D _

private theorem logBasisVec_mem_logForms (hs : ∀ i, D A R (x i) = b i) {n : ℕ}
    (I : Set.powersetCard ι n) :
    logBasisCoeff T x s I.val • (localizedKaehlerBasis T b x s).exteriorPower n I ∈
      logForms A R T (∏ i ∈ s, x i) n :=
  ⟨⟨(∏ i ∈ s \ I.val, x i) • b.exteriorPower n I, (prod_smul_logBasisVec b x s I).symm⟩,
    ⟨0, by rw [d_logBasisVec b x s hs I, smul_zero, map_zero]⟩⟩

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
    (hx : ∀ i ∈ s, ∀ y, x i ∣ (∏ j ∈ s.erase i, x j) * y → x i ∣ y) {n : ℕ}
    {ω : Forms A R n} {θ : Forms A R (n + 1)} {η : Forms A T n}
    (hω : pullback (IsScalarTower.toAlgHom A R T) n ω = (∏ i ∈ s, x i) • η)
    (hθ : pullback (IsScalarTower.toAlgHom A R T) (n + 1) θ = (∏ i ∈ s, x i) • d A T n η)
    (I : Set.powersetCard ι n) :
    (∏ i ∈ s \ I.val, x i) ∣ (b.exteriorPower n).repr ω I := by
  refine Finset.prod_dvd_of_forall_dvd (fun i hi y hy ↦ ?_) fun k₀ hk₀ ↦ ?_
  · have his : i ∈ s := Finset.sdiff_subset hi
    have hprod_dvd : (∏ j ∈ (s \ I.val).erase i, x j) ∣ ∏ j ∈ s.erase i, x j :=
      Finset.prod_dvd_prod_of_subset _ _ x (Finset.erase_subset_erase i Finset.sdiff_subset)
    exact hx i his y (hy.trans (mul_dvd_mul_right hprod_dvd y))
  obtain ⟨hk₀s, hk₀I⟩ := Finset.mem_sdiff.mp hk₀
  let J : Set.powersetCard ι (n + 1) := Set.powersetCard.ofCard (s := insert k₀ I.val)
    (by rw [Finset.card_insert_of_notMem hk₀I, Set.powersetCard.card_eq])
  have heq := congr_arg
    (fun z ↦ ((localizedKaehlerBasis T b x s).exteriorPower (n + 1)).repr z J)
    (pullback_d_sub_eq_sum b x s hs hω hθ)
  rw [pullback_toAlgHom_smul, ← IsScalarTower.algebraMap_smul (R := R) (A := T), map_smul,
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, repr_pullback_exteriorPower,
    map_sum, Finset.sum_apply'] at heq
  simp only [← IsScalarTower.algebraMap_smul (R := R) (A := T), map_smul,
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, wedgeLeft_basis_repr] at heq
  have hR : (∏ i ∈ s, x i) * ((b.exteriorPower (n + 1)).repr (d A R n ω - θ) J) =
      ∑ k ∈ s, (∏ j ∈ s.erase k, x j) *
        if hk : k ∈ J.val then ((TauCeti.ExteriorAlgebra.basisEraseSign k J.val : ℤ) : R) *
          (b.exteriorPower n).repr ω (Set.powersetCard.ofCard (s := J.val.erase k)
            (by simp [Finset.card_erase_of_mem hk, Set.powersetCard.card_eq]))
        else 0 := algebraMap_injective_of_hreg (T := T) x s hreg <| by
    simpa only [map_mul, map_sum, apply_dite (algebraMap R T), map_intCast, map_zero] using heq
  rw [← Finset.add_sum_erase s _ hk₀s] at hR
  have hdvd_term : x k₀ ∣ (∏ j ∈ s.erase k₀, x j) *
      (((TauCeti.ExteriorAlgebra.basisEraseSign k₀ J.val : ℤ) : R) *
        (b.exteriorPower n).repr ω I) := by
    have hk₀J : k₀ ∈ J.val := by simp [J]
    have hJI : Set.powersetCard.ofCard (s := J.val.erase k₀)
        (by simp [Finset.card_erase_of_mem hk₀J, Set.powersetCard.card_eq]) = I :=
      Subtype.ext (by simp [J, Finset.erase_insert hk₀I])
    have hd₁ : x k₀ ∣ (∏ i ∈ s, x i) * ((b.exteriorPower (n + 1)).repr (d A R n ω - θ) J) :=
      dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem x hk₀s) _
    have hd₂ : x k₀ ∣ ∑ k ∈ s.erase k₀, (∏ j ∈ s.erase k, x j) *
        if hk : k ∈ J.val then ((TauCeti.ExteriorAlgebra.basisEraseSign k J.val : ℤ) : R) *
          (b.exteriorPower n).repr ω (Set.powersetCard.ofCard (s := J.val.erase k)
            (by simp [Finset.card_erase_of_mem hk, Set.powersetCard.card_eq])) else 0 :=
      Finset.dvd_sum fun k hk ↦ dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem x
        (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hk).symm, hk₀s⟩)) _
    have hdiff := dvd_sub hd₁ hd₂
    rw [hR, add_sub_cancel_right] at hdiff
    simpa only [hk₀J, ↓reduceDIte, hJI] using hdiff
  refine hx k₀ hk₀s _ ?_
  rcases Int.units_eq_one_or (TauCeti.ExteriorAlgebra.basisEraseSign k₀ J.val) with hsgn | hsgn <;>
    simp only [hsgn, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul,
      neg_mul, mul_neg, dvd_neg] at hdvd_term ⊢ <;> exact hdvd_term

private theorem linearIndependent_logBasisVec (hs : ∀ i, D A R (x i) = b i)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R) (n : ℕ) :
    LinearIndependent R (fun I : Set.powersetCard ι n ↦
      (⟨logBasisCoeff T x s I.val • (localizedKaehlerBasis T b x s).exteriorPower n I,
        logBasisVec_mem_logForms b x s hs I⟩ : logForms A R T (∏ i ∈ s, x i) n)) := by
  let w : Set.powersetCard ι n → Tˣ := fun I ↦
    ∏ i ∈ I.val ∩ s, if hi : i ∈ s then (unitOfMem x s hi)⁻¹ else 1
  have hw : ∀ I, ((w I : Tˣ) : T) = logBasisCoeff T x s I.val := fun I ↦ by
    rw [← Units.coeHom_apply]
    simp only [w, logBasisCoeff, map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  have hinj : Function.Injective (fun r : R ↦ r • (1 : T)) := fun r₁ r₂ h ↦
    algebraMap_injective_of_hreg x s hreg (by simpa [Algebra.smul_def] using h)
  have hli := (((localizedKaehlerBasis T b x s).exteriorPower n).linearIndependent.units_smul
    w).restrict_scalars hinj
  have hfun : (logForms A R T (∏ i ∈ s, x i) n).subtype ∘ (fun I : Set.powersetCard ι n ↦
      (⟨logBasisCoeff T x s I.val • (localizedKaehlerBasis T b x s).exteriorPower n I,
        logBasisVec_mem_logForms b x s hs I⟩ : logForms A R T (∏ i ∈ s, x i) n)) =
      w • ⇑((localizedKaehlerBasis T b x s).exteriorPower n) :=
    funext fun I ↦ by simp [Units.smul_def, hw I]
  exact LinearIndependent.of_comp (logForms A R T (∏ i ∈ s, x i) n).subtype (hfun ▸ hli)

private theorem top_le_span_logBasisVec (hs : ∀ i, D A R (x i) = b i)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R)
    (hx : ∀ i ∈ s, ∀ y, x i ∣ (∏ j ∈ s.erase i, x j) * y → x i ∣ y) (n : ℕ) :
    ⊤ ≤ Submodule.span R (Set.range fun I : Set.powersetCard ι n ↦
      (⟨logBasisCoeff T x s I.val • (localizedKaehlerBasis T b x s).exteriorPower n I,
        logBasisVec_mem_logForms b x s hs I⟩ : logForms A R T (∏ i ∈ s, x i) n)) := by
  rintro ⟨η, ⟨ω, hω⟩, ⟨θ, hθ⟩⟩ _
  choose c hc using fun I : Set.powersetCard ι n ↦
    dvd_repr_of_mem_logForms b x s hs hreg hx hω hθ I
  have hsum_pull : (∑ I ∈ ((b.exteriorPower n).repr ω).support,
      (∏ i ∈ s, x i) • (c I • (logBasisCoeff T x s I.val •
        (localizedKaehlerBasis T b x s).exteriorPower n I))) =
      pullback (IsScalarTower.toAlgHom A R T) n ω := by
    have hterm : ∀ I, (∏ i ∈ s, x i) • (c I • (logBasisCoeff T x s I.val •
        (localizedKaehlerBasis T b x s).exteriorPower n I)) =
        pullback (IsScalarTower.toAlgHom A R T) n
          (((b.exteriorPower n).repr ω I) • b.exteriorPower n I) := fun I ↦ by
      rw [smul_comm, prod_smul_logBasisVec b x s I, ← pullback_toAlgHom_smul, smul_smul,
        mul_comm, ← hc I]
    simp_rw [hterm, ← map_sum]
    exact congr_arg _ ((b.exteriorPower n).linearCombination_repr ω)
  have hsum : ∑ I ∈ ((b.exteriorPower n).repr ω).support,
      c I • (⟨logBasisCoeff T x s I.val • (localizedKaehlerBasis T b x s).exteriorPower n I,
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
    (hx : ∀ i ∈ s, ∀ y, x i ∣ (∏ j ∈ s.erase i, x j) * y → x i ∣ y) (n : ℕ) :
    Module.Basis (Set.powersetCard ι n) R (logForms A R T (∏ i ∈ s, x i) n) :=
  Module.Basis.mk (linearIndependent_logBasisVec b x s hs hreg n)
    (top_le_span_logBasisVec b x s hs hreg hx n)

/-- Multiplying the `I`-th basis vector of `logFormsBasis` by `∏ i ∈ s, x i` clears the poles
along `s ∩ I` and equals the pullback of `(∏ i ∈ s \ I, x i) • b.exteriorPower n I`. -/
theorem prod_smul_coe_logFormsBasis (hs : ∀ i, D A R (x i) = b i)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R)
    (hx : ∀ i ∈ s, ∀ y, x i ∣ (∏ j ∈ s.erase i, x j) * y → x i ∣ y)
    {n : ℕ} (I : Set.powersetCard ι n) :
    (∏ i ∈ s, x i) • (logFormsBasis T b x s hs hreg hx n I : Forms A T n) =
      pullback (IsScalarTower.toAlgHom A R T) n
        ((∏ i ∈ s \ I.val, x i) • b.exteriorPower n I) := by
  simp only [logFormsBasis, Module.Basis.coe_mk]
  exact prod_smul_logBasisVec b x s I

variable (T) in
/-- **Basis of logarithmic `1`-forms** in normal crossings coordinates, indexed by `ι`, given by
`d(x i) / x i` for `i ∈ s` and `d(x i)` for `i ∉ s`. -/
noncomputable def logFormsBasisOne (hs : ∀ i, D A R (x i) = b i)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R)
    (hx : ∀ i ∈ s, ∀ y, x i ∣ (∏ j ∈ s.erase i, x j) * y → x i ∣ y) :
    Module.Basis ι R (logForms A R T (∏ i ∈ s, x i) 1) :=
  (logFormsBasis T b x s hs hreg hx 1).reindex Set.powersetCard.ofSingleton.symm

/-- For `i ∈ s`, the `i`-th basis vector of `logFormsBasisOne` is `dlogForm (x i)`. -/
theorem coe_logFormsBasisOne_of_mem (hs : ∀ i, D A R (x i) = b i)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R)
    (hx : ∀ i ∈ s, ∀ y, x i ∣ (∏ j ∈ s.erase i, x j) * y → x i ∣ y) {i : ι} (hi : i ∈ s) :
    (logFormsBasisOne T b x s hs hreg hx i : Forms A T 1) = dlogForm A T
      (IsLocalization.Away.isUnit_of_dvd (∏ j ∈ s, x j) (Finset.dvd_prod_of_mem x hi)).unit := by
  simp only [logFormsBasisOne, Module.Basis.reindex_apply, Equiv.symm_symm,
    logFormsBasis, Module.Basis.coe_mk]
  refine Subtype.ext ?_
  rw [Submodule.coe_smul_of_tower, coe_dlogForm, logBasisCoeff, Set.powersetCard.coe_ofSingleton,
    Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hi), Finset.prod_singleton]
  simp only [hi, ↓reduceDIte, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    exteriorPower.ιMulti_apply_coe, _root_.ExteriorAlgebra.ιMulti_apply, Function.comp_apply,
    Set.powersetCard.ofFinEmbEquiv_symm_ofSingleton, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, mul_one, localizedKaehlerBasis_apply b x s hs i]
  unfold unitOfMem
  rfl

/-- For `i ∉ s`, the `i`-th basis vector of `logFormsBasisOne` is the pullback of `dx_i`. -/
theorem coe_logFormsBasisOne_of_notMem (hs : ∀ i, D A R (x i) = b i)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R)
    (hx : ∀ i ∈ s, ∀ y, x i ∣ (∏ j ∈ s.erase i, x j) * y → x i ∣ y) {i : ι} (hi : i ∉ s) :
    (logFormsBasisOne T b x s hs hreg hx i : Forms A T 1) =
      pullback (IsScalarTower.toAlgHom A R T) 1 (exteriorPower.ιMulti R 1 fun _ ↦ b i) := by
  simp only [logFormsBasisOne, Module.Basis.reindex_apply, Equiv.symm_symm,
    logFormsBasis, Module.Basis.coe_mk]
  refine Subtype.ext ?_
  rw [Submodule.coe_smul_of_tower, coe_pullback, logBasisCoeff, Set.powersetCard.coe_ofSingleton,
    Finset.singleton_inter_of_notMem hi, Finset.prod_empty, one_smul, exteriorPower.basis_apply,
    exteriorPower.ιMulti_family, exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe,
    _root_.ExteriorAlgebra.ιMulti_apply, _root_.ExteriorAlgebra.ιMulti_apply, map_list_prod]
  simp only [Function.comp_apply, Set.powersetCard.ofFinEmbEquiv_symm_ofSingleton,
    localizedKaehlerBasis_apply b x s hs i, List.ofFn_succ, List.ofFn_zero, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, TauCeti.KaehlerDeRham.map_ι,
    mapSemilinear_D, IsScalarTower.coe_toAlgHom', ← hs i]

variable (T) in
/-- **Exterior power isomorphism for logarithmic differential forms** (Deligne (3.1.2)):
`⋀[R]^n Ω¹(log D) ≃ₗ[R] Ωⁿ(log D)` in normal crossings coordinates. -/
noncomputable def exteriorPowerLogFormsEquiv (hs : ∀ i, D A R (x i) = b i)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R)
    (hx : ∀ i ∈ s, ∀ y, x i ∣ (∏ j ∈ s.erase i, x j) * y → x i ∣ y) (n : ℕ) :
    (⋀[R]^n (logForms A R T (∏ i ∈ s, x i) 1)) ≃ₗ[R]
      logForms A R T (∏ i ∈ s, x i) n :=
  ((logFormsBasisOne T b x s hs hreg hx).exteriorPower n).equiv
    (logFormsBasis T b x s hs hreg hx n) (Equiv.refl _)

private theorem coe_logFormsBasisOne_eq (hs : ∀ i, D A R (x i) = b i)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R)
    (hx : ∀ i ∈ s, ∀ y, x i ∣ (∏ j ∈ s.erase i, x j) * y → x i ∣ y) (i : ι) :
    ((logFormsBasisOne T b x s hs hreg hx i : Forms A T 1) : ExteriorAlgebra T Ω[T⁄A]) =
      (if hi : i ∈ s then (((unitOfMem x s hi : Tˣ)⁻¹ : Tˣ) : T) else 1) •
        ExteriorAlgebra.ι T (localizedKaehlerBasis T b x s i) := by
  by_cases hi : i ∈ s
  · rw [coe_logFormsBasisOne_of_mem b x s hs hreg hx hi, coe_dlogForm,
      localizedKaehlerBasis_apply b x s hs]
    simp only [hi, ↓reduceDIte]
    unfold unitOfMem
    rfl
  · rw [coe_logFormsBasisOne_of_notMem b x s hs hreg hx hi, coe_pullback,
      exteriorPower.ιMulti_apply_coe, _root_.ExteriorAlgebra.ιMulti_apply, map_list_prod]
    simp only [hi, ↓reduceDIte, one_smul, List.ofFn_succ, List.ofFn_zero, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, TauCeti.KaehlerDeRham.map_ι,
      mapSemilinear_D, IsScalarTower.coe_toAlgHom', ← hs _,
      localizedKaehlerBasis_apply b x s hs]

/-- `exteriorPowerLogFormsEquiv` sends a decomposable wedge `ιMulti R n v` to the product of the
underlying `1`-forms `v k` inside `ExteriorAlgebra T Ω[T⁄A]`. -/
@[simp]
theorem coe_exteriorPowerLogFormsEquiv_ιMulti (hs : ∀ i, D A R (x i) = b i)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R)
    (hx : ∀ i ∈ s, ∀ y, x i ∣ (∏ j ∈ s.erase i, x j) * y → x i ∣ y) {n : ℕ}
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
  have hL : L₁ = L₂ := ((logFormsBasisOne T b x s hs hreg hx).exteriorPower n).ext fun I ↦ by
    simp only [L₁, L₂, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      Submodule.subtype_apply, LinearEquiv.coe_toLinearMap, exteriorPowerLogFormsEquiv,
      Module.Basis.equiv_apply, Equiv.refl_apply, logFormsBasis, Module.Basis.coe_mk,
      Submodule.coe_smul_of_tower]
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, exteriorPower.basis_apply,
      exteriorPower.ιMulti_family]
    simp only [exteriorPower.map_apply_ιMulti, exteriorPower.restrictScalars_ιMulti,
      exteriorPower.ιMulti_apply_coe]
    rw [← prod_logFactor_eq_logBasisCoeff (T := T) x s I,
      ← (_root_.ExteriorAlgebra.ιMulti T n).map_smul_univ, _root_.ExteriorAlgebra.ιMulti_apply,
      _root_.ExteriorAlgebra.ιMulti_apply]
    simp only [g, LinearMap.comp_apply, LinearMap.restrictScalars_apply, Submodule.subtype_apply,
      LinearEquiv.coe_toLinearMap, Function.comp_apply, map_smul, exteriorPower.ι_oneEquiv,
      coe_logFormsBasisOne_eq]
  simpa only [L₁, L₂, g, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    Submodule.subtype_apply, LinearEquiv.coe_toLinearMap, exteriorPower.map_apply_ιMulti,
    exteriorPower.restrictScalars_ιMulti, exteriorPower.ιMulti_apply_coe,
    _root_.ExteriorAlgebra.ιMulti_apply, Function.comp_apply, exteriorPower.ι_oneEquiv] using
    LinearMap.congr_fun hL (exteriorPower.ιMulti R n v)

/-- `exteriorPowerLogFormsEquiv` sends wedge products in `⋀[R]^* Ω¹(log D)` to products inside
`ExteriorAlgebra T Ω[T⁄A]`. -/
theorem coe_exteriorPowerLogFormsEquiv_wedge (hs : ∀ i, D A R (x i) = b i)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R)
    (hx : ∀ i ∈ s, ∀ y, x i ∣ (∏ j ∈ s.erase i, x j) * y → x i ∣ y) {p q : ℕ}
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

/-- In degree `0`, every logarithmic form on `T` along a normal crossings divisor `∏ i ∈ s, x i`
is already regular on `R`. -/
theorem mem_logForms_zero_iff (hs : ∀ i, D A R (x i) = b i)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R)
    (hx : ∀ i ∈ s, ∀ y, x i ∣ (∏ j ∈ s.erase i, x j) * y → x i ∣ y) (η : Forms A T 0) :
    η ∈ logForms A R T (∏ i ∈ s, x i) 0 ↔
      η ∈ Set.range (pullback (IsScalarTower.toAlgHom A R T) 0) := by
  refine ⟨fun hη ↦ ?_, fun ⟨ω, hω⟩ ↦ hω ▸ pullback_mem_logForms (∏ i ∈ s, x i) 0 ω⟩
  obtain ⟨ω, hω⟩ := hη.1
  obtain ⟨θ, hθ⟩ := hη.2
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
theorem wedge_mem_logForms [DecidableEq ι] (b : Module.Basis ι R Ω[R⁄A]) (x : ι → R)
    (s : Finset ι) [IsLocalization.Away (∏ i ∈ s, x i) T] (hs : ∀ i, D A R (x i) = b i)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R)
    (hx : ∀ i ∈ s, ∀ y, x i ∣ (∏ j ∈ s.erase i, x j) * y → x i ∣ y) {p q : ℕ}
    {η : Forms A T p} {ξ : Forms A T q}
    (hη : η ∈ logForms A R T (∏ i ∈ s, x i) p) (hξ : ξ ∈ logForms A R T (∏ i ∈ s, x i) q) :
    exteriorPower.wedge T Ω[T⁄A] p q η ξ ∈ logForms A R T (∏ i ∈ s, x i) (p + q) := by
  classical
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  obtain ⟨α, hα⟩ := (exteriorPowerLogFormsEquiv T b x s hs hreg
    (fun i hi y hy ↦ hx i hi y (by convert hy)) p).surjective ⟨η, hη⟩
  obtain ⟨β, hβ⟩ := (exteriorPowerLogFormsEquiv T b x s hs hreg
    (fun i hi y hy ↦ hx i hi y (by convert hy)) q).surjective ⟨ξ, hξ⟩
  have hη' : η = (exteriorPowerLogFormsEquiv T b x s hs hreg
      (fun i hi y hy ↦ hx i hi y (by convert hy)) p α : Forms A T p) :=
    congr_arg Subtype.val hα.symm
  have hξ' : ξ = (exteriorPowerLogFormsEquiv T b x s hs hreg
      (fun i hi y hy ↦ hx i hi y (by convert hy)) q β : Forms A T q) :=
    congr_arg Subtype.val hβ.symm
  have heq : exteriorPower.wedge T Ω[T⁄A] p q η ξ =
      (exteriorPowerLogFormsEquiv T b x s hs hreg (fun i hi y hy ↦ hx i hi y (by convert hy))
        (p + q) (exteriorPower.wedge R _ p q α β) : Forms A T (p + q)) := by
    apply Subtype.ext
    rw [exteriorPower.coe_wedge, hη', hξ', coe_exteriorPowerLogFormsEquiv_wedge]
  rw [heq]
  exact (exteriorPowerLogFormsEquiv T b x s hs hreg (fun i hi y hy ↦ hx i hi y (by convert hy))
    (p + q) (exteriorPower.wedge R _ p q α β)).property

variable (T) in
/-- **Wedge product of logarithmic differential forms** in normal crossings coordinates, an
`R`-bilinear map `logForms ... p →ₗ[R] logForms ... q →ₗ[R] logForms ... (p + q)`. -/
noncomputable def logFormsWedge [DecidableEq ι] (b : Module.Basis ι R Ω[R⁄A]) (x : ι → R)
    (s : Finset ι) [IsLocalization.Away (∏ i ∈ s, x i) T] (hs : ∀ i, D A R (x i) = b i)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R)
    (hx : ∀ i ∈ s, ∀ y, x i ∣ (∏ j ∈ s.erase i, x j) * y → x i ∣ y) (p q : ℕ) :
    logForms A R T (∏ i ∈ s, x i) p →ₗ[R]
      logForms A R T (∏ i ∈ s, x i) q →ₗ[R]
        logForms A R T (∏ i ∈ s, x i) (p + q) :=
  LinearMap.mk₂ R
    (fun η ξ ↦ ⟨exteriorPower.wedge T Ω[T⁄A] p q η.val ξ.val,
      wedge_mem_logForms b x s hs hreg hx η.property ξ.property⟩)
    (fun _ _ _ ↦ Subtype.ext (LinearMap.map_add ((exteriorPower.wedge T Ω[T⁄A] p q).flip _) _ _))
    (fun r _ _ ↦ Subtype.ext (by
      simp only [Submodule.coe_smul_of_tower,
        ← IsScalarTower.algebraMap_smul (R := R) (A := T), LinearMap.map_smul,
        LinearMap.smul_apply]))
    (fun _ _ _ ↦ Subtype.ext (LinearMap.map_add (exteriorPower.wedge T Ω[T⁄A] p q _) _ _))
    (fun r _ _ ↦ Subtype.ext (by
      simp only [Submodule.coe_smul_of_tower,
        ← IsScalarTower.algebraMap_smul (R := R) (A := T), LinearMap.map_smul]))

/-- Inside `ExteriorAlgebra T Ω[T⁄A]`, `logFormsWedge` is the exterior algebra product. -/
@[simp]
theorem coe_logFormsWedge [DecidableEq ι] (b : Module.Basis ι R Ω[R⁄A]) (x : ι → R)
    (s : Finset ι) [IsLocalization.Away (∏ i ∈ s, x i) T] (hs : ∀ i, D A R (x i) = b i)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R)
    (hx : ∀ i ∈ s, ∀ y, x i ∣ (∏ j ∈ s.erase i, x j) * y → x i ∣ y) (p q : ℕ)
    (η : logForms A R T (∏ i ∈ s, x i) p) (ξ : logForms A R T (∏ i ∈ s, x i) q) :
    ((logFormsWedge T b x s hs hreg hx p q η ξ : Forms A T (p + q)) :
        ExteriorAlgebra T Ω[T⁄A]) =
      ((η : Forms A T p) : ExteriorAlgebra T Ω[T⁄A]) *
        ((ξ : Forms A T q) : ExteriorAlgebra T Ω[T⁄A]) := by
  simp [logFormsWedge]

/-- In normal crossings coordinates, `logForms A R T (∏ i ∈ s, x i) n` is a free `R`-module. -/
theorem free_logForms [DecidableEq ι] (b : Module.Basis ι R Ω[R⁄A]) (x : ι → R) (s : Finset ι)
    [IsLocalization.Away (∏ i ∈ s, x i) T] (hs : ∀ i, D A R (x i) = b i)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R)
    (hx : ∀ i ∈ s, ∀ y, x i ∣ (∏ j ∈ s.erase i, x j) * y → x i ∣ y) (n : ℕ) :
    Module.Free R (logForms A R T (∏ i ∈ s, x i) n) := by
  classical
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  exact Module.Free.of_basis
    (logFormsBasis T b x s hs hreg (fun i hi y hy ↦ hx i hi y (by convert hy)) n)

/-- In normal crossings coordinates over a finite index type `ι`, the `R`-rank of
`logForms A R T (∏ i ∈ s, x i) n` is `(Fintype.card ι).choose n`. -/
theorem finrank_logForms [Fintype ι] [DecidableEq ι] [StrongRankCondition R]
    (b : Module.Basis ι R Ω[R⁄A]) (x : ι → R) (s : Finset ι)
    [IsLocalization.Away (∏ i ∈ s, x i) T] (hs : ∀ i, D A R (x i) = b i)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R)
    (hx : ∀ i ∈ s, ∀ y, x i ∣ (∏ j ∈ s.erase i, x j) * y → x i ∣ y) (n : ℕ) :
    Module.finrank R (logForms A R T (∏ i ∈ s, x i) n) = (Fintype.card ι).choose n := by
  classical
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  rw [Module.finrank_eq_card_basis
    (logFormsBasis T b x s hs hreg (fun i hi y hy ↦ hx i hi y (by convert hy)) n),
    ← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_eq_fintype_card]

end RankAndTop

end NormalCrossings

end TauCeti.DeRham
