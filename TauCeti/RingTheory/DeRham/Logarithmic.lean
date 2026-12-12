/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.DeRham.Complex
public import TauCeti.RingTheory.DeRham.Pullback
import Mathlib.RingTheory.Etale.Basic
import TauCeti.Algebra.MvPolynomial.Division
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.RingTheory.Derivation.Basic
import TauCeti.RingTheory.Kaehler.FormallyEtale
import TauCeti.RingTheory.Kaehler.MvPolynomial

/-!
# Logarithmic differential forms along a normal crossings divisor

Let `R` be a commutative `A`-algebra, `f : R`, and `T = R[1/f]` the localization away from `f`.
A form `η ∈ Ωᵖ_(T/A)` has *at most a simple pole along `f = 0`* when `f • η` extends to a regular
`p`-form on `R` (`simplePoleForms`), and is *logarithmic along `f = 0`* when both `f • η` and
`f • dη` extend to regular forms on `R` (`logForms`, Deligne, Prop. (3.1.3)(i)). These form a
cochain subcomplex `TauCeti.DeRham.logComplex A R T f`. When `f = ∏ i ∈ s, x i` is a product of
normal crossings coordinates, logarithmic forms form a free `R`-module of rank
`(Fintype.card ι).choose p` (`TauCeti.DeRham.logFormsBasis`), isomorphic to `⋀[R]^p Ω¹(log D)`
(`TauCeti.DeRham.exteriorPowerLogFormsEquiv`), generated in degree one by `dx i / x i` (`i ∈ s`)
and `dx j` (`j ∉ s`).

## Main definitions

* `TauCeti.DeRham.simplePoleForms`, `TauCeti.DeRham.logForms`: simple-pole and logarithmic forms.
* `TauCeti.DeRham.dlogForm`: the closed logarithmic `1`-form `du / u` of a unit `u : Tˣ`.
* `TauCeti.DeRham.logD`, `TauCeti.DeRham.logComplex`: logarithmic de Rham differential and complex.
* `TauCeti.DeRham.logFormsBasis`, `TauCeti.DeRham.logFormsBasisOne`,
  `TauCeti.DeRham.exteriorPowerLogFormsEquiv`: bases and `⋀ⁿ Ω¹(log D) ≃ₗ Ωⁿ(log D)`.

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

private theorem pullback_toAlgHom_smul {n : ℕ} (r : R) (ω : Forms A R n) :
    pullback (IsScalarTower.toAlgHom A R T) n (r • ω) =
      r • pullback (IsScalarTower.toAlgHom A R T) n ω := by
  rw [map_smulₛₗ, RingHom.coe_coe, IsScalarTower.coe_toAlgHom',
    ← IsScalarTower.algebraMap_smul (R := R) (A := T)]

variable (A R T)

/-- `n`-forms on `T` over `A` with at most a simple pole along `f : R`: those `η` for which
`f • η` lies in the image of `Ωⁿ_(R/A) → Ωⁿ_(T/A)`. -/
noncomputable def simplePoleForms (f : R) (n : ℕ) : Submodule R (Forms A T n) where
  carrier := {η | f • η ∈ Set.range (pullback (IsScalarTower.toAlgHom A R T) n)}
  add_mem' := fun ⟨ω₁, h₁⟩ ⟨ω₂, h₂⟩ ↦ ⟨ω₁ + ω₂, by rw [map_add, h₁, h₂, smul_add]⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' r _ := fun ⟨ω, h⟩ ↦ ⟨r • ω, by rw [pullback_toAlgHom_smul, h, smul_comm]⟩

variable {A R T}

/-- Membership in `simplePoleForms A R T f n`. -/
theorem mem_simplePoleForms_iff (f : R) (n : ℕ) (η : Forms A T n) :
    η ∈ simplePoleForms A R T f n ↔ f • η ∈ Set.range (pullback (IsScalarTower.toAlgHom A R T) n) :=
  Iff.rfl

/-- Every regular form on `R` pulls back to a form with at most a simple pole along `f`. -/
theorem pullback_mem_simplePoleForms (f : R) (n : ℕ) (ω : Forms A R n) :
    pullback (IsScalarTower.toAlgHom A R T) n ω ∈ simplePoleForms A R T f n :=
  ⟨f • ω, pullback_toAlgHom_smul f ω⟩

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

private theorem wedgeLeft_D_pullback {n : ℕ} (r : R) (ω : Forms A R n) :
    TauCeti.ExteriorAlgebra.wedgeLeft (D A T (algebraMap R T r)) n
        (pullback (IsScalarTower.toAlgHom A R T) n ω) =
      pullback (IsScalarTower.toAlgHom A R T) (n + 1)
        (TauCeti.ExteriorAlgebra.wedgeLeft (D A R r) n ω) := by
  apply Subtype.ext
  simp only [TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply, coe_pullback, map_mul,
    TauCeti.KaehlerDeRham.map_ι]
  rw [mapSemilinear_D, IsScalarTower.coe_toAlgHom']

private theorem smul_d_smul_mem_range {f : R} {n : ℕ} {η : Forms A T n} (r : R)
    (hη : f • η ∈ Set.range (pullback (IsScalarTower.toAlgHom A R T) n))
    (hd : f • d A T n η ∈ Set.range (pullback (IsScalarTower.toAlgHom A R T) (n + 1))) :
    f • d A T n (r • η) ∈ Set.range (pullback (IsScalarTower.toAlgHom A R T) (n + 1)) := by
  obtain ⟨ω, hω⟩ := hη
  obtain ⟨τ, hτ⟩ := hd
  refine ⟨TauCeti.ExteriorAlgebra.wedgeLeft (D A R r) n ω + r • τ, ?_⟩
  rw [map_add, map_smulₛₗ, RingHom.coe_coe, IsScalarTower.coe_toAlgHom',
    ← IsScalarTower.algebraMap_smul (R := R) (A := T), hτ, ← wedgeLeft_D_pullback, hω,
    ← IsScalarTower.algebraMap_smul (R := R) (A := T) r η, d_smul]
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

section Dlog

variable (A T)

/-- The **logarithmic differential `du / u`** of a unit `u : Tˣ`, as a `1`-form in
`Forms A T 1`. -/
noncomputable def dlogForm (u : Tˣ) : Forms A T 1 :=
  ((u⁻¹ : Tˣ) : T) • exteriorPower.ιMulti T 1 ![D A T (u : T)]

variable {A T}

/-- The defining formula of `dlogForm`. -/
theorem dlogForm_def (u : Tˣ) :
    dlogForm A T u = ((u⁻¹ : Tˣ) : T) • exteriorPower.ιMulti T 1 ![D A T (u : T)] := (rfl)

/-- In `ExteriorAlgebra T Ω[T⁄A]`, `dlogForm A T u` is `(u⁻¹ : T) • ι (D A T u)`. -/
@[simp]
theorem coe_dlogForm (u : Tˣ) :
    (dlogForm A T u : ExteriorAlgebra T Ω[T⁄A]) =
      ((u⁻¹ : Tˣ) : T) • ExteriorAlgebra.ι T (D A T (u : T)) := by
  simp [dlogForm_def, ExteriorAlgebra.ιMulti_apply]

/-- Multiplying `dlogForm A T u` by `(u : T)` yields `du`. -/
@[simp]
theorem unit_smul_dlogForm (u : Tˣ) :
    (u : T) • dlogForm A T u = exteriorPower.ιMulti T 1 ![D A T (u : T)] := by
  rw [dlogForm_def, smul_smul, Units.mul_inv, one_smul]

/-- Every `dlogForm A T u` is closed: `d (du / u) = 0`. -/
@[simp]
theorem d_dlogForm (u : Tˣ) : d A T 1 (dlogForm A T u) = 0 := Subtype.ext <| by
  rw [coe_d, coe_dlogForm, TauCeti.KaehlerDeRham.extDeriv_units_inv_smul_ι_D, ZeroMemClass.coe_zero]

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

end Dlog

section Complex

variable (A R T : Type u) [CommRing A] [CommRing R] [CommRing T] [Algebra A R] [Algebra A T]
  [Algebra R T] [IsScalarTower A R T]

/-- The de Rham differential restricted to logarithmic forms `logForms A R T f`. -/
noncomputable def logD (f : R) (n : ℕ) :
    logForms A R T f n →ₗ[A] logForms A R T f (n + 1) where
  toFun η := ⟨d A T n η.val, d_mem_logForms η.property⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

variable {A R T}

/-- The underlying form of `logD f n η` is `d A T n η`. -/
@[simp]
theorem coe_logD (f : R) (n : ℕ) (η : logForms A R T f n) :
    (logD A R T f n η : Forms A T (n + 1)) = d A T n η.val := (rfl)

/-- The logarithmic de Rham differential squares to zero. -/
@[simp]
theorem logD_comp_logD (f : R) (n : ℕ) : logD A R T f (n + 1) ∘ₗ logD A R T f n = 0 :=
  LinearMap.ext fun η ↦ Subtype.ext (d_d η.val)

/-- `logD f (n + 1) (logD f n η) = 0`. -/
@[simp]
theorem logD_logD (f : R) (n : ℕ) (η : logForms A R T f n) :
    logD A R T f (n + 1) (logD A R T f n η) = 0 := Subtype.ext (d_d η.val)

variable (A R T)

/-- **The logarithmic de Rham complex** of `R` along `f`, a cochain complex of `A`-modules. -/
@[expose]
noncomputable def logComplex (f : R) : CochainComplex (ModuleCat.{u} A) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of A (logForms A R T f n))
    (fun n ↦ ModuleCat.ofHom (logD A R T f n)) fun n ↦ by ext η; simp

/-- The degree-`n` object of `logComplex A R T f` is `logForms A R T f n`. -/
theorem logComplex_X (f : R) (n : ℕ) :
    (logComplex A R T f).X n = ModuleCat.of A (logForms A R T f n) := rfl

/-- The differential of `logComplex A R T f` from degree `n` to `n + 1` is `logD A R T f n`. -/
@[simp]
theorem logComplex_d (f : R) (n : ℕ) :
    (logComplex A R T f).d n (n + 1) = ModuleCat.ofHom (logD A R T f n) := by simp [logComplex]

/-- The canonical inclusion of the logarithmic de Rham complex into the de Rham complex of `T`. -/
noncomputable def logComplexInclusion (f : R) : logComplex A R T f ⟶ complex A T :=
  CochainComplex.ofHom (fun n ↦ ModuleCat.ofHom ((logForms A R T f n).subtype.restrictScalars A))
    fun n ↦ by rw [logComplex_d, complex_d]; ext η; rfl

/-- In degree `n`, `logComplexInclusion` is the subtype inclusion into `Forms A T n`. -/
@[simp]
theorem logComplexInclusion_f_apply (f : R) (n : ℕ) (η : (logComplex A R T f).X n) :
    ((logComplexInclusion A R T f).f n).hom η = η.val := (rfl)

end Complex

/-- **Pullback of logarithmic forms.** A commutative square of `A`-algebras carrying `f` to a
divisor of `f'` pulls back logarithmic forms along `f` to logarithmic forms along `f'`. -/
theorem pullback_mem_logForms_of_dvd {R' T' : Type*} [CommRing R'] [CommRing T'] [Algebra A R']
    [Algebra A T'] [Algebra R' T'] [IsScalarTower A R' T'] (g : R →ₐ[A] R') (gT : T →ₐ[A] T')
    (hcomm : gT.comp (IsScalarTower.toAlgHom A R T) = (IsScalarTower.toAlgHom A R' T').comp g)
    {f : R} {f' : R'} (hdvd : g f ∣ f') {n : ℕ} {η : Forms A T n}
    (hη : η ∈ logForms A R T f n) : pullback gT n η ∈ logForms A R' T' f' n := by
  obtain ⟨c, rfl⟩ := hdvd
  have hgf : gT (algebraMap R T f) = algebraMap R' T' (g f) := AlgHom.congr_fun hcomm f
  have hpush : ∀ {m : ℕ} (α : Forms A T m) (ω : Forms A R m),
      pullback (IsScalarTower.toAlgHom A R T) m ω = f • α →
        pullback (IsScalarTower.toAlgHom A R' T') m (c • pullback g m ω) =
          (g f * c) • pullback gT m α := fun {m} α ω hω ↦ by
    rw [map_smulₛₗ, RingHom.coe_coe, IsScalarTower.coe_toAlgHom', ← pullback_comp_apply,
      ← hcomm, pullback_comp_apply, hω, ← IsScalarTower.algebraMap_smul (R := R) (A := T),
      map_smulₛₗ, RingHom.coe_coe, hgf, smul_smul, ← map_mul, mul_comm c (g f),
      IsScalarTower.algebraMap_smul (R := R') (A := T')]
  obtain ⟨⟨ω, hω⟩, ⟨τ, hτ⟩⟩ := hη
  exact ⟨⟨c • pullback g n ω, hpush η ω hω⟩,
    ⟨c • pullback g (n + 1) τ, by rw [← pullback_d]; exact hpush (d A T n η) τ hτ⟩⟩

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
    ((unitOfMem x s hi : Tˣ) : T) = algebraMap R T (x i) := (rfl)

private theorem prod_dvd_of_forall_dvd {ι : Type*} [DecidableEq ι] (x : ι → R) (s : Finset ι)
    (hx : ∀ i ∈ s, ∀ y, x i ∣ (∏ j ∈ s.erase i, x j) * y → x i ∣ y)
    {t : Finset ι} (ht : t ⊆ s) {c : R} (hc : ∀ i ∈ t, x i ∣ c) : (∏ i ∈ t, x i) ∣ c := by
  induction t using Finset.induction_on generalizing c with
  | empty => simp
  | @insert a t ha ih =>
    have hts : t ⊆ s := Finset.Subset.trans (Finset.subset_insert a t) ht
    obtain ⟨c', rfl⟩ := hc a (Finset.mem_insert_self a t)
    rw [Finset.prod_insert ha]
    refine mul_dvd_mul_left (x a) (ih hts fun i hit ↦ hx i (hts hit) c' ?_)
    have haer : a ∈ s.erase i :=
      Finset.mem_erase.mpr ⟨(ne_of_mem_of_not_mem hit ha).symm, ht (Finset.mem_insert_self a t)⟩
    rw [← Finset.mul_prod_erase (s.erase i) x haer, mul_right_comm]
    exact dvd_mul_of_dvd_left (hc i (Finset.mem_insert_of_mem hit)) _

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
  let lhs : Forms A R n →ₗ[R] T :=
    { toFun := fun ω ↦ ((localizedKaehlerBasis T b x s).exteriorPower n).repr
        (pullback (IsScalarTower.toAlgHom A R T) n ω) I
      map_add' := fun ω₁ ω₂ ↦ by simp
      map_smul' := fun r ω ↦ by
        simp only [pullback_toAlgHom_smul, RingHom.id_apply]
        rw [← IsScalarTower.algebraMap_smul (R := R) (A := T), map_smul, Finsupp.smul_apply,
          smul_eq_mul, ← IsScalarTower.algebraMap_smul (R := R) (A := T)]
        rfl }
  let rhs : Forms A R n →ₗ[R] T :=
    (Algebra.linearMap R T).comp ((b.exteriorPower n).coord I)
  suffices h : lhs = rhs from LinearMap.congr_fun h ω
  refine (b.exteriorPower n).ext fun J ↦ ?_
  dsimp only [lhs, rhs, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
    Algebra.linearMap_apply, Module.Basis.coord_apply]
  rw [pullback_exteriorPower_basis b x s, Module.Basis.repr_self, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> simp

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
  classical
  rw [← Module.Basis.exteriorAlgebra_repr_coe (localizedKaehlerBasis T b x s) _ J,
    ← Module.Basis.coord_apply, TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply]
  conv_lhs =>
    rw [← (b.exteriorPower n).linearCombination_repr ω, Finsupp.linearCombination_apply,
      Finsupp.sum, map_sum]
  simp_rw [pullback_toAlgHom_smul, pullback_exteriorPower_basis b x s,
    ← IsScalarTower.algebraMap_smul (R := R) (A := T),
    Submodule.coe_sum, Submodule.coe_smul_of_tower, ← _root_.ExteriorAlgebra.basis_eq_coe_basis,
    Finset.mul_sum, Algebra.mul_smul_comm, TauCeti.ExteriorAlgebra.ι_mul_basis,
    map_sum, map_smul, Module.Basis.coord_apply, smul_eq_mul]
  split_ifs with hk
  · let I₀ : Set.powersetCard ι n := Set.powersetCard.ofCard (s := J.val.erase k)
      (by simp [Finset.card_erase_of_mem hk, Set.powersetCard.card_eq])
    refine (Finset.sum_eq_single I₀ (fun I _ hI ↦ ?_) (fun hmem ↦ by
      simp [Finsupp.notMem_support_iff.mp hmem])).trans ?_
    · split_ifs with hkI
      · simp
      · have hne : insert k I.val ≠ J.val := fun heq ↦
          hI (Subtype.ext (by simp [I₀, ← heq, Finset.erase_insert hkI]))
        simp [hne.symm]
    · have hkI₀ : k ∉ I₀.val := by simp [I₀]
      have hins : insert k I₀.val = J.val := by simp [I₀, Finset.insert_erase hk]
      simp only [hkI₀, hins, ↓reduceIte]
      rw [Units.smul_def, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, Module.Basis.repr_self,
        Finsupp.single_eq_same, zsmul_eq_mul, mul_one, mul_comm]
  · refine Finset.sum_eq_zero fun I _ ↦ ?_
    split_ifs with hkI
    · simp
    · have hne : insert k I.val ≠ J.val := fun heq ↦
        hk (heq ▸ Finset.mem_insert_self k I.val)
      simp [hne.symm]

variable (T) in
private noncomputable def logBasisCoeff (I : Finset ι) : T :=
  ∏ i ∈ I ∩ s, if hi : i ∈ s then (((unitOfMem x s hi : Tˣ)⁻¹ : Tˣ) : T) else 1

private theorem prod_smul_logBasisCoeff (I : Finset ι) :
    algebraMap R T (∏ i ∈ s, x i) * logBasisCoeff T x s I =
      algebraMap R T (∏ i ∈ s \ I, x i) := by
  have hunion : s = (I ∩ s) ∪ (s \ I) := by
    ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hdisj : Disjoint (I ∩ s) (s \ I) := Finset.disjoint_left.mpr fun i h₁ h₂ ↦
    (Finset.mem_sdiff.mp h₂).2 (Finset.mem_inter.mp h₁).1
  rw [show algebraMap R T (∏ i ∈ s, x i) =
      algebraMap R T (∏ i ∈ I ∩ s, x i) * algebraMap R T (∏ i ∈ s \ I, x i) from by
    rw [← map_mul, ← Finset.prod_union hdisj, ← hunion]]
  rw [mul_assoc, mul_comm (algebraMap R T (∏ i ∈ s \ I, x i)), ← mul_assoc, logBasisCoeff,
    map_prod, ← Finset.prod_mul_distrib]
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

private theorem extDeriv_list_prod_eq_zero (l : List (ExteriorAlgebra T Ω[T⁄A]))
    (hd : ∀ v ∈ l, TauCeti.KaehlerDeRham.extDeriv A T v = 0) :
    TauCeti.KaehlerDeRham.extDeriv A T l.prod = 0 := by
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [List.prod_cons, TauCeti.KaehlerDeRham.extDeriv_mul, hd v List.mem_cons_self, zero_mul,
      zero_add, ih (fun u hu ↦ hd u (List.mem_cons_of_mem v hu)), mul_zero]

private theorem prod_smul_list_ofFn {m : ℕ} (a : Fin m → T)
    (v : Fin m → ExteriorAlgebra T Ω[T⁄A]) :
    (∏ k : Fin m, a k) • (List.ofFn v).prod = (List.ofFn fun k ↦ a k • v k).prod := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      mul_smul, smul_mul_assoc, ← mul_smul_comm, ih (fun k ↦ a k.succ) (fun k ↦ v k.succ)]

private theorem prod_logFactor_eq_logBasisCoeff {n : ℕ} (I : Set.powersetCard ι n) :
    ∏ k : Fin n, (if hk : Set.powersetCard.ofFinEmbEquiv.symm I k ∈ s then
        (((unitOfMem x s hk : Tˣ)⁻¹ : Tˣ) : T) else 1) = logBasisCoeff T x s I.val := by
  have himg : Finset.image (Set.powersetCard.ofFinEmbEquiv.symm I) Finset.univ = I.val := by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and,
      Set.powersetCard.ofFinEmbEquiv_symm_apply]
    exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ Finset.orderEmbOfFin_mem _ _ k,
      fun hi ↦ (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem I i).mpr hi⟩
  rw [logBasisCoeff, (Finset.prod_subset Finset.inter_subset_left fun i hi hni ↦ by
      simp [show i ∉ s from fun his ↦ hni (Finset.mem_inter.mpr ⟨hi, his⟩)]), ← himg,
    Finset.prod_image fun _ _ _ _ hk ↦ (Set.powersetCard.ofFinEmbEquiv.symm I).injective hk]

private theorem d_logBasisVec (hs : ∀ i, D A R (x i) = b i) {n : ℕ}
    (I : Set.powersetCard ι n) :
    d A T n (logBasisCoeff T x s I.val • (localizedKaehlerBasis T b x s).exteriorPower n I) =
      0 := by
  apply Subtype.ext
  rw [coe_d, ZeroMemClass.coe_zero, Submodule.coe_smul_of_tower]
  let f := Set.powersetCard.ofFinEmbEquiv.symm I
  let w : ι → T := fun i ↦ if hi : i ∈ s then (((unitOfMem x s hi : Tˣ)⁻¹ : Tˣ) : T) else 1
  rw [← prod_logFactor_eq_logBasisCoeff (T := T) x s I, exteriorPower.basis_apply,
    exteriorPower.ιMulti_family, exteriorPower.ιMulti_apply_coe,
    _root_.ExteriorAlgebra.ιMulti_apply]
  simp only [Function.comp_apply, localizedKaehlerBasis_apply b x s hs]
  rw [prod_smul_list_ofFn (fun k ↦ w (f k))]
  refine extDeriv_list_prod_eq_zero _ fun v hv ↦ ?_
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hv
  by_cases hk : f k ∈ s
  · simp only [w, hk, ↓reduceDIte]; rw [← unitOfMem_coe x s hk]
    exact TauCeti.KaehlerDeRham.extDeriv_units_inv_smul_ι_D (unitOfMem x s hk)
  · simp only [w, hk, ↓reduceDIte, one_smul]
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
  refine prod_dvd_of_forall_dvd x s hx Finset.sdiff_subset fun k₀ hk₀ ↦ ?_
  obtain ⟨hk₀s, hk₀I⟩ := Finset.mem_sdiff.mp hk₀
  let J : Set.powersetCard ι (n + 1) := Set.powersetCard.ofCard (s := insert k₀ I.val)
    (by rw [Finset.card_insert_of_notMem hk₀I, Set.powersetCard.card_eq])
  have heq := congr_arg
    (fun z ↦ ((localizedKaehlerBasis T b x s).exteriorPower (n + 1)).repr z J)
    (pullback_d_sub_eq_sum b x s hs hω hθ)
  have hev : ∀ (g : ι → Set.powersetCard ι (n + 1) →₀ T), (∑ k ∈ s, g k) J = ∑ k ∈ s, g k J :=
    fun g ↦ map_sum (Finsupp.applyAddHom J) g s
  rw [pullback_toAlgHom_smul, ← IsScalarTower.algebraMap_smul (R := R) (A := T), map_smul,
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, repr_pullback_exteriorPower,
    map_sum, hev] at heq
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
    change (Units.coeHom T) (w I) = _
    simp only [w, logBasisCoeff, map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    split_ifs <;> rfl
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

private noncomputable def powersetCardOneEquiv : ι ≃ Set.powersetCard ι 1 where
  toFun i := ⟨{i}, Finset.card_singleton i⟩
  invFun I := (Finset.card_eq_one.mp I.prop).choose
  left_inv i := Finset.singleton_injective
    (Finset.card_eq_one.mp (Finset.card_singleton i)).choose_spec.symm
  right_inv I := Subtype.ext (Finset.card_eq_one.mp I.prop).choose_spec.symm

private theorem ofFinEmbEquiv_symm_singleton (i : ι) (k : Fin 1) :
    Set.powersetCard.ofFinEmbEquiv.symm ⟨{i}, Finset.card_singleton i⟩ k = i := by
  fin_cases k; simp [Set.powersetCard.ofFinEmbEquiv_symm_apply]

variable (T) in
/-- **Basis of logarithmic `1`-forms** in normal crossings coordinates, indexed by `ι`, given by
`d(x i) / x i` for `i ∈ s` and `d(x i)` for `i ∉ s`. -/
noncomputable def logFormsBasisOne (hs : ∀ i, D A R (x i) = b i)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R)
    (hx : ∀ i ∈ s, ∀ y, x i ∣ (∏ j ∈ s.erase i, x j) * y → x i ∣ y) :
    Module.Basis ι R (logForms A R T (∏ i ∈ s, x i) 1) :=
  (logFormsBasis T b x s hs hreg hx 1).reindex powersetCardOneEquiv.symm

/-- For `i ∈ s`, the `i`-th basis vector of `logFormsBasisOne` is `dlogForm (x i)`. -/
theorem coe_logFormsBasisOne_of_mem (hs : ∀ i, D A R (x i) = b i)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R)
    (hx : ∀ i ∈ s, ∀ y, x i ∣ (∏ j ∈ s.erase i, x j) * y → x i ∣ y) {i : ι} (hi : i ∈ s) :
    (logFormsBasisOne T b x s hs hreg hx i : Forms A T 1) = dlogForm A T
      (IsLocalization.Away.isUnit_of_dvd (∏ j ∈ s, x j) (Finset.dvd_prod_of_mem x hi)).unit := by
  simp only [logFormsBasisOne, Module.Basis.reindex_apply, Equiv.symm_symm, powersetCardOneEquiv,
    Equiv.coe_fn_mk, logFormsBasis, Module.Basis.coe_mk]
  refine Subtype.ext ?_
  rw [Submodule.coe_smul_of_tower, coe_dlogForm, logBasisCoeff,
    Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hi), Finset.prod_singleton]
  simp only [hi, ↓reduceDIte, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    exteriorPower.ιMulti_apply_coe, _root_.ExteriorAlgebra.ιMulti_apply, Function.comp_apply,
    ofFinEmbEquiv_symm_singleton, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    mul_one, localizedKaehlerBasis_apply b x s hs i]
  rfl

/-- For `i ∉ s`, the `i`-th basis vector of `logFormsBasisOne` is the pullback of `dx_i`. -/
theorem coe_logFormsBasisOne_of_notMem (hs : ∀ i, D A R (x i) = b i)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R)
    (hx : ∀ i ∈ s, ∀ y, x i ∣ (∏ j ∈ s.erase i, x j) * y → x i ∣ y) {i : ι} (hi : i ∉ s) :
    (logFormsBasisOne T b x s hs hreg hx i : Forms A T 1) =
      pullback (IsScalarTower.toAlgHom A R T) 1 (exteriorPower.ιMulti R 1 fun _ ↦ b i) := by
  simp only [logFormsBasisOne, Module.Basis.reindex_apply, Equiv.symm_symm, powersetCardOneEquiv,
    Equiv.coe_fn_mk, logFormsBasis, Module.Basis.coe_mk]
  refine Subtype.ext ?_
  rw [Submodule.coe_smul_of_tower, coe_pullback, logBasisCoeff,
    show ({i} : Finset ι) ∩ s = ∅ from Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦
      hi (Finset.mem_singleton.mp (Finset.mem_inter.mp hj).1 ▸ (Finset.mem_inter.mp hj).2),
    Finset.prod_empty, one_smul, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe,
    _root_.ExteriorAlgebra.ιMulti_apply, _root_.ExteriorAlgebra.ιMulti_apply, map_list_prod]
  simp only [Function.comp_apply, ofFinEmbEquiv_symm_singleton,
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

private theorem oneEquiv_ι_eq_coe (η : Forms A T 1) :
    ExteriorAlgebra.ι T (exteriorPower.oneEquiv T Ω[T⁄A] η) = (η : ExteriorAlgebra T Ω[T⁄A]) :=
  LinearMap.congr_fun (_root_.exteriorPower.linearMap_ext
    (f := (ExteriorAlgebra.ι T).comp (exteriorPower.oneEquiv T Ω[T⁄A]).toLinearMap)
    (g := Submodule.subtype _) (by ext w; simp [ExteriorAlgebra.ιMulti_apply])) η

private noncomputable def logFormsAltMap (n : ℕ) :
    logForms A R T (∏ i ∈ s, x i) 1 [⋀^Fin n]→ₗ[R] ExteriorAlgebra T Ω[T⁄A] where
  toFun w := ((exteriorPower.ιMulti T n
    (fun k ↦ exteriorPower.oneEquiv T Ω[T⁄A] (w k).val) : Forms A T n) :
      ExteriorAlgebra T Ω[T⁄A])
  map_update_add' w k y z := by
    have hupd : ∀ u, (fun j ↦ exteriorPower.oneEquiv T Ω[T⁄A] (Function.update w k u j).val) =
        Function.update (fun j ↦ exteriorPower.oneEquiv T Ω[T⁄A] (w j).val) k
          (exteriorPower.oneEquiv T Ω[T⁄A] u.val) := fun u ↦ funext fun j ↦ by
      by_cases hj : j = k <;> simp [hj]
    rw [hupd (y + z), hupd y, hupd z, Submodule.coe_add, map_add,
      AlternatingMap.map_update_add, Submodule.coe_add]
  map_update_smul' w k r y := by
    have hupd : ∀ u, (fun j ↦ exteriorPower.oneEquiv T Ω[T⁄A] (Function.update w k u j).val) =
        Function.update (fun j ↦ exteriorPower.oneEquiv T Ω[T⁄A] (w j).val) k
          (exteriorPower.oneEquiv T Ω[T⁄A] u.val) := fun u ↦ funext fun j ↦ by
      by_cases hj : j = k <;> simp [hj]
    rw [hupd (r • y), hupd y, Submodule.coe_smul_of_tower,
      ← IsScalarTower.algebraMap_smul (R := R) (A := T), map_smul,
      AlternatingMap.map_update_smul, Submodule.coe_smul_of_tower,
      IsScalarTower.algebraMap_smul (R := R) (A := T), RingHom.id_apply]
  map_eq_zero_of_eq' w {j₁ j₂} hw hj := by
    rw [AlternatingMap.map_eq_zero_of_eq _ _ (by rw [hw]) hj, ZeroMemClass.coe_zero]

/-- `exteriorPowerLogFormsEquiv` sends a decomposable wedge `ιMulti R n v` to the product of the
underlying `1`-forms `v k` inside `ExteriorAlgebra T Ω[T⁄A]`. -/
theorem coe_exteriorPowerLogFormsEquiv_ιMulti (hs : ∀ i, D A R (x i) = b i)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R)
    (hx : ∀ i ∈ s, ∀ y, x i ∣ (∏ j ∈ s.erase i, x j) * y → x i ∣ y) {n : ℕ}
    (v : Fin n → logForms A R T (∏ i ∈ s, x i) 1) :
    ((exteriorPowerLogFormsEquiv T b x s hs hreg hx n (exteriorPower.ιMulti R n v) :
        Forms A T n) : ExteriorAlgebra T Ω[T⁄A]) =
      (List.ofFn fun k ↦ ((v k : Forms A T 1) : ExteriorAlgebra T Ω[T⁄A])).prod := by
  let L₁ : (⋀[R]^n (logForms A R T (∏ i ∈ s, x i) 1)) →ₗ[R] ExteriorAlgebra T Ω[T⁄A] :=
    ((Submodule.subtype (⋀[T]^n Ω[T⁄A])).restrictScalars R).comp
      (((Submodule.subtype _).restrictScalars R).comp
        (exteriorPowerLogFormsEquiv T b x s hs hreg hx n).toLinearMap)
  have halt : ∀ w : Fin n → logForms A R T (∏ i ∈ s, x i) 1,
      logFormsAltMap (A := A) (R := R) (T := T) x s n w =
      ((exteriorPower.ιMulti T n (fun k ↦ exteriorPower.oneEquiv T Ω[T⁄A] (w k).val) :
        Forms A T n) : ExteriorAlgebra T Ω[T⁄A]) := fun _ ↦ rfl
  have hL : L₁ = exteriorPower.alternatingMapLinearEquiv
      (logFormsAltMap (A := A) (R := R) (T := T) x s n) := by
    refine ((logFormsBasisOne T b x s hs hreg hx).exteriorPower n).ext fun I ↦ ?_
    simp only [L₁, LinearMap.comp_apply, LinearMap.coe_restrictScalars, Submodule.coe_subtype,
      LinearEquiv.coe_toLinearMap, exteriorPowerLogFormsEquiv, Module.Basis.equiv_apply,
      Equiv.refl_apply, logFormsBasis, Module.Basis.coe_mk, Submodule.coe_smul_of_tower]
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, exteriorPower.ιMulti_apply_coe,
      _root_.ExteriorAlgebra.ιMulti_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
      exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, halt,
      exteriorPower.ιMulti_apply_coe, _root_.ExteriorAlgebra.ιMulti_apply]
    simp_rw [Function.comp_apply, oneEquiv_ι_eq_coe]
    have hw : ∀ k : Fin n,
        ((logFormsBasisOne T b x s hs hreg hx (Set.powersetCard.ofFinEmbEquiv.symm I k) :
            Forms A T 1) : ExteriorAlgebra T Ω[T⁄A]) =
          (if hk : Set.powersetCard.ofFinEmbEquiv.symm I k ∈ s then
              (((unitOfMem x s hk : Tˣ)⁻¹ : Tˣ) : T) else 1) •
            ExteriorAlgebra.ι T (localizedKaehlerBasis T b x s
              (Set.powersetCard.ofFinEmbEquiv.symm I k)) := fun k ↦ by
      by_cases hk : Set.powersetCard.ofFinEmbEquiv.symm I k ∈ s
      · rw [coe_logFormsBasisOne_of_mem b x s hs hreg hx hk, coe_dlogForm,
          localizedKaehlerBasis_apply b x s hs]; simp only [hk, ↓reduceDIte]; rfl
      · rw [coe_logFormsBasisOne_of_notMem b x s hs hreg hx hk, coe_pullback,
          exteriorPower.ιMulti_apply_coe, _root_.ExteriorAlgebra.ιMulti_apply, map_list_prod]
        simp only [hk, ↓reduceDIte, one_smul, List.ofFn_succ, List.ofFn_zero, List.map_cons,
          List.map_nil, List.prod_cons, List.prod_nil, mul_one, TauCeti.KaehlerDeRham.map_ι,
          mapSemilinear_D, IsScalarTower.coe_toAlgHom', ← hs _,
          localizedKaehlerBasis_apply b x s hs]
    simp_rw [hw, ← prod_smul_list_ofFn, prod_logFactor_eq_logBasisCoeff (T := T) x s I]
  simpa only [L₁, LinearMap.comp_apply, LinearMap.coe_restrictScalars, Submodule.coe_subtype,
    LinearEquiv.coe_toLinearMap, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, halt,
    exteriorPower.ιMulti_apply_coe, _root_.ExteriorAlgebra.ιMulti_apply,
    oneEquiv_ι_eq_coe] using LinearMap.congr_fun hL (exteriorPower.ιMulti R n v)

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
  let I₀ : Set.powersetCard ι 0 := ⟨∅, Finset.card_empty⟩
  obtain ⟨c, hc⟩ := show (∏ i ∈ s, x i) ∣ (b.exteriorPower 0).repr ω I₀ by
    simpa only [I₀, Finset.sdiff_empty] using dvd_repr_of_mem_logForms b x s hs hreg hx hω hθ I₀
  refine ⟨c • b.exteriorPower 0 I₀,
    (IsLocalization.Away.algebraMap_isUnit (S := T) (∏ i ∈ s, x i)).smul_left_cancel.mp ?_⟩
  simp_rw [IsScalarTower.algebraMap_smul (R := R) (A := T)]
  rw [← hω, pullback_toAlgHom_smul, smul_smul, ← hc]
  have hsub : Subsingleton (Set.powersetCard ι 0) := ⟨fun J₁ J₂ ↦ Subtype.ext
    (by rw [Finset.card_eq_zero.mp J₁.prop, Finset.card_eq_zero.mp J₂.prop])⟩
  conv_rhs => rw [← (b.exteriorPower 0).linearCombination_repr ω, Finsupp.linearCombination_apply,
    Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fintype.sum_subsingleton _ I₀]
  rw [pullback_toAlgHom_smul]

end Basis

section RankAndTop

variable {ι : Type*}

/-- In top degree `Fintype.card ι`, every form with at most a simple pole is logarithmic. -/
theorem logForms_top_eq_simplePoleForms [Fintype ι] (b : Module.Basis ι R Ω[R⁄A])
    (x : ι → R) (s : Finset ι) [IsLocalization.Away (∏ i ∈ s, x i) T] :
    logForms A R T (∏ i ∈ s, x i) (Fintype.card ι) =
      simplePoleForms A R T (∏ i ∈ s, x i) (Fintype.card ι) := by
  classical
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  have _ : IsEmpty (Set.powersetCard ι (Fintype.card ι + 1)) :=
    ⟨fun ⟨t, ht⟩ ↦ absurd ht (ne_of_lt (Nat.lt_succ_of_le (Finset.card_le_univ t)))⟩
  have _ : Subsingleton (Forms A T (Fintype.card ι + 1)) :=
    ((localizedKaehlerBasis T b x s).exteriorPower (Fintype.card ι + 1)).repr.toEquiv.subsingleton
  exact logForms_eq_simplePoleForms_of_subsingleton (∏ i ∈ s, x i) (Fintype.card ι)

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
    Fintype.card_congr (⟨fun I ↦ ⟨I.val, Finset.mem_powersetCard_univ.mpr I.prop⟩,
      fun I ↦ ⟨I.val, Finset.mem_powersetCard_univ.mp I.prop⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
      Set.powersetCard ι n ≃ (Finset.univ.powersetCard n : Finset (Finset ι))),
    Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]

end RankAndTop

end NormalCrossings

section MvPolynomial

private theorem mvPolynomial_X_mem_nonZeroDivisors {A ι : Type*} [CommRing A] (i : ι) :
    (MvPolynomial.X i : MvPolynomial ι A) ∈ nonZeroDivisors (MvPolynomial ι A) :=
  mem_nonZeroDivisors_iff_right.mpr fun p hp ↦ MvPolynomial.ext p 0 fun m ↦ by
    simp [← MvPolynomial.coeff_mul_X m i p, hp]

/-- The canonical `MvPolynomial ι A`-basis of logarithmic `n`-forms along a monomial divisor
`∏ i ∈ s, X i`. -/
noncomputable def mvPolynomialLogFormsBasis {A T ι : Type*} [CommRing A] [CommRing T] [Algebra A T]
    [Algebra (MvPolynomial ι A) T] [IsScalarTower A (MvPolynomial ι A) T]
    (s : Finset ι) [LinearOrder ι]
    [IsLocalization.Away (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial ι A)) T] (n : ℕ) :
    Module.Basis (Set.powersetCard ι n) (MvPolynomial ι A)
      (logForms A (MvPolynomial ι A) T (∏ i ∈ s, MvPolynomial.X i) n) :=
  logFormsBasis T (KaehlerDifferential.mvPolynomialBasis A ι) MvPolynomial.X s
    (fun i ↦ by rw [KaehlerDifferential.mvPolynomialBasis_apply])
    (fun i _ ↦ mvPolynomial_X_mem_nonZeroDivisors i)
    (fun i _ p hp ↦ (MvPolynomial.X_dvd_prod_X_mul_iff (Finset.notMem_erase i s)).mp hp) n

/-- On `𝔸¹`, the rational function `1 / X` has at most a simple pole at `0`. -/
theorem inv_X_mem_simplePoleForms_zero {A T : Type*} [CommRing A] [CommRing T] [Algebra A T]
    [Algebra (MvPolynomial Unit A) T] [IsScalarTower A (MvPolynomial Unit A) T]
    [IsLocalization.Away (MvPolynomial.X () : MvPolynomial Unit A) T] :
    ((IsLocalization.Away.invSelf (S := T) (MvPolynomial.X () : MvPolynomial Unit A)) •
        exteriorPower.ιMulti T 0 Fin.elim0 : Forms A T 0) ∈
      simplePoleForms A (MvPolynomial Unit A) T (MvPolynomial.X ()) 0 :=
  ⟨exteriorPower.ιMulti (MvPolynomial Unit A) 0 Fin.elim0, by
    rw [pullback_ιMulti, ← IsScalarTower.algebraMap_smul (R := MvPolynomial Unit A) (A := T),
      smul_smul, IsLocalization.Away.mul_invSelf, one_smul]
    exact congr_arg _ (Subsingleton.elim _ _)⟩

/-- On `𝔸¹` over a nontrivial base ring `A`, `1 / X` is not a logarithmic `0`-form along `X`. -/
theorem inv_X_notMem_logForms_zero {A T : Type*} [CommRing A] [Nontrivial A] [CommRing T]
    [Algebra A T] [Algebra (MvPolynomial Unit A) T] [IsScalarTower A (MvPolynomial Unit A) T]
    [hloc : IsLocalization.Away (MvPolynomial.X () : MvPolynomial Unit A) T] :
    ((IsLocalization.Away.invSelf (S := T) (MvPolynomial.X () : MvPolynomial Unit A)) •
        exteriorPower.ιMulti T 0 Fin.elim0 : Forms A T 0) ∉
      logForms A (MvPolynomial Unit A) T (MvPolynomial.X ()) 0 := by
  intro hmem
  have hloc' : IsLocalization.Away (∏ i : Unit, (MvPolynomial.X i : MvPolynomial Unit A)) T := by
    simpa only [Finset.univ_unique, Finset.prod_singleton] using hloc
  obtain ⟨ω₀, hω₀⟩ := (mem_logForms_zero_iff (KaehlerDifferential.mvPolynomialBasis A Unit)
    MvPolynomial.X Finset.univ (fun i ↦ by rw [KaehlerDifferential.mvPolynomialBasis_apply])
    (fun i _ ↦ mvPolynomial_X_mem_nonZeroDivisors i) (fun i _ p hp ↦
      (MvPolynomial.X_dvd_prod_X_mul_iff (Finset.notMem_erase i Finset.univ)).mp hp) _).mp
    (by simpa only [Finset.univ_unique, Finset.prod_singleton] using hmem)
  have heq := congr_arg (exteriorPower.zeroEquiv T Ω[T⁄A]) hω₀
  let r := exteriorPower.zeroEquiv (MvPolynomial Unit A) Ω[(MvPolynomial Unit A)⁄A] ω₀
  have hω : ω₀ = r • exteriorPower.ιMulti (MvPolynomial Unit A) 0 Fin.elim0 :=
    (exteriorPower.zeroEquiv (MvPolynomial Unit A) _).injective (by simp [r])
  rw [hω, pullback_toAlgHom_smul, pullback_ιMulti,
    ← IsScalarTower.algebraMap_smul (R := MvPolynomial Unit A) (A := T), map_smul,
    show exteriorPower.ιMulti T 0 _ = exteriorPower.ιMulti T 0 Fin.elim0 from
      congr_arg _ (Subsingleton.elim _ _),
    exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one, map_smul,
    exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one] at heq
  have h0 : r * MvPolynomial.X () = 1 := IsLocalization.injective T
    (Submonoid.powers_le.mpr (mvPolynomial_X_mem_nonZeroDivisors ())) <| by
    rw [map_mul, map_one, heq, mul_comm, IsLocalization.Away.mul_invSelf]
  simpa using congr_arg MvPolynomial.constantCoeff h0

end MvPolynomial

end TauCeti.DeRham
