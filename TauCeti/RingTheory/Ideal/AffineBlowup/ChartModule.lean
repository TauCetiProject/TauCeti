/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.RingTheory.Localization.Module
public import TauCeti.RingTheory.Ideal.AffineBlowup.Basic
import TauCeti.Algebra.Module.LocalizedModule.Kernel

/-!
# Chart modules of the blowing-up of a module

Let `I` be an ideal of a commutative semiring `R`, `a ∈ R`, and `S` a localization of `R` away
from `a`, so that the affine blowup algebra `R[I/a] = I.affineBlowup a S` is an `R`-subalgebra of
`S`. For an `R`-module `M` with a localization `f : M → M'` away from `a` (so `M' = M[1/a]` is an
`S`-module), the *chart module* `M_(a) = I.chartModule a S f` is the `R[I/a]`-submodule of `M'`
spanned by the image of `M`.

When `a ∈ I` and `R` is a ring, `R[I/a]` is the ring of the chart `D₊(a t)` of the blowing-up
`Bl_I(Spec R) = Proj ⊕ₙ Iⁿ`, and `M_(a)` is the module on this chart of the blowing-up of `M`
along `I`, the sheaf of the graded Rees module `⊕ₙ IⁿM`. It is the image of `R[I/a] ⊗_R M` in
`M[1/a]`, not that tensor product: passing to the image removes the sections supported on the
exceptional divisor `a = 0`, which is what makes the blowing-up of `M` the strict transform of
`M`. For example, for `R = ℤ`, `I = (2)`, `a = 2` and `M = ℤ/2`, the localization `M[1/2]` is zero,
so `M_(2) = 0`, whereas `ℤ[(2)/2] ⊗ ℤ/2 = ℤ/2`.

This file develops the basic theory of chart modules:

* for `a ∈ I`, the elements of `M_(a)` are the fractions `x/aᵏ` with `x ∈ IᵏM`;
* `a` acts injectively on `M_(a)`, so the blowing-up of `M` has no nonzero sections supported on
  the exceptional divisor;
* an element of `R[I/a]` kills `M_(a)` exactly when it kills the image of `M`;
* the multiplication map `R[I/a] ⊗_R M → M_(a)` is surjective, and `M[1/a]` is the localization of
  `R[I/a] ⊗_R M` away from `a`, so the kernel of the multiplication map is the `a`-power torsion
  of the tensor product;
* chart modules are functorial in `M`;
* if `I ⊆ (a)`, then `R[I/a]` is the image of `R` in `S` and `M_(a)` is the image `M/M⟨a^∞⟩` of
  `M` in `M[1/a]`; in particular, for a principal ideal `I = (r)` and `a = r`, the chart module is
  `M/M⟨r^∞⟩`, on which `r` is regular even when it is a zero divisor on `M`, and for a unit `a` it
  is `M` itself;
* for `M = R` the chart module is `R[I/a]`, the zero module has zero chart module, and the chart
  module of a finite module is a finite `R[I/a]`-module.

## Main definitions

* `Ideal.chartModule I a S f`: the chart module `M_(a)`, the `R[I/a]`-span of the image of `f`.
* `Ideal.toChartModule I a S f`: the `R`-linear map `M → M_(a)`, `m ↦ f m`.
* `Ideal.chartModuleTensorMap I a S f`: the multiplication map `R[I/a] ⊗_R M → M_(a)`.
* `Ideal.chartModuleMap I a S f g φ`: the `R[I/a]`-linear map `M_(a) → N_(a)` induced by an
  `R`-linear map `φ : M → N`.
* `Ideal.chartModuleEquivRange I a S f`: for `I ⊆ (a)`, the `R`-linear equivalence of `M_(a)` with
  the image of `M` in `M[1/a]`.
* `Ideal.chartModuleEquivQuotTorsion I a S f`: for `I ⊆ (a)` over a ring, the `R`-linear
  equivalence `M_(a) ≃ M/M⟨a^∞⟩`.
* `Ideal.chartModuleEquivOfIsUnit I a S f`: for a unit `a`, the `R`-linear equivalence
  `M_(a) ≃ M`.

## Main results

* `Ideal.mem_chartModule_iff`: for `a ∈ I`, `y ∈ M_(a)` if and only if `aᵏ y = f x` for some `k`
  and some `x ∈ IᵏM`.
* `Ideal.isSMulRegular_chartModule`: `a` is a nonzerodivisor on `M_(a)`.
* `Ideal.mem_annihilator_chartModule_iff`: the annihilator criterion.
* `Ideal.surjective_chartModuleTensorMap`, `Ideal.isLocalizedModule_liftBaseChange_affineBlowup`
  and `Ideal.mem_ker_chartModuleTensorMap_iff`: the comparison with `R[I/a] ⊗_R M`.
* `Ideal.chartModule_linearMap_ext`: linear maps out of `M_(a)` are determined on the image of
  `M`.
* `Ideal.chartModuleMap_toChartModule`, `Ideal.chartModuleMap_id` and
  `Ideal.chartModuleMap_comp`: functoriality.
* `Ideal.restrictScalars_chartModule_of_le_span_singleton`: if `I ⊆ (a)`, the chart module is the
  image of `M` (by `Ideal.affineBlowup_eq_bot_of_le_span_singleton`, `R[I/a]` is then the image of
  `R`).
* `Ideal.coe_chartModule_algebraLinearMap`: the chart module of `R` is `R[I/a]`.
* `Ideal.chartModule_eq_bot_of_subsingleton` and the `Module.Finite` instance on chart modules.

## References

* K. Česnavičius, *Macaulayfication of Noetherian schemes*, Duke Math. J. 170 (2021),
  arXiv:1810.04493v2, §3.13.
* [The Stacks Project, Section *Blow up algebras*](https://stacks.math.columbia.edu/tag/052P)
-/

public section

open TensorProduct TauCeti.Localization

namespace Ideal

variable {R : Type*} [CommSemiring R] (I : Ideal R) (a : R) (S : Type*) [CommSemiring S]
  [Algebra R S] [IsLocalization.Away a S]
  {M M' : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M'] [Module S M']
  (f : M →ₗ[R] M')

/-- The **chart module** `M_(a)`: the `R[I/a]`-submodule of the localization `M' = M[1/a]` spanned
by the image of `M`. For `a ∈ I` it is the module of the blowing-up of `M` along `I` on the chart
`D₊(a t)`; it is the image of `R[I/a] ⊗_R M` in `M[1/a]`, not that tensor product. -/
noncomputable def chartModule : Submodule (I.affineBlowup a S) M' :=
  Submodule.span (I.affineBlowup a S) (Set.range f)

theorem chartModule_def :
    I.chartModule a S f = Submodule.span (I.affineBlowup a S) (Set.range f) :=
  (rfl)

variable {I a S f}

/-- The image of every element of `M` lies in the chart module. -/
@[simp]
theorem apply_mem_chartModule (m : M) : f m ∈ I.chartModule a S f :=
  Submodule.subset_span ⟨m, rfl⟩

/-- An `R[I/a]`-submodule of `M[1/a]` contains the chart module exactly when it contains the image
of `M`. -/
theorem chartModule_le_iff {N : Submodule (I.affineBlowup a S) M'} :
    I.chartModule a S f ≤ N ↔ ∀ m, f m ∈ N := by
  rw [chartModule_def, Submodule.span_le, Set.range_subset_iff]
  rfl

/-- Induction principle for the chart module: a property of elements of `M[1/a]` that holds on the
image of `M` and is preserved by sums and by the action of `R[I/a]` holds on all of `M_(a)`. -/
@[elab_as_elim]
theorem chartModule_induction {p : (y : M') → y ∈ I.chartModule a S f → Prop}
    (mem : ∀ m, p (f m) (apply_mem_chartModule m)) (zero : p 0 (zero_mem _))
    (add : ∀ y z hy hz, p y hy → p z hz → p (y + z) (add_mem hy hz))
    (smul : ∀ (c : I.affineBlowup a S) (y) (hy), p y hy → p (c • y) (Submodule.smul_mem _ c hy))
    {y : M'} (hy : y ∈ I.chartModule a S f) : p y hy := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨m, rfl⟩ := hy
    exact mem m
  | zero => exact zero
  | add y z hy hz hpy hpz => exact add y z hy hz hpy hpz
  | smul c y hy hpy => exact smul c y hy hpy

/-- An element `c` of `R[I/a]` kills the chart module exactly when it kills the image of `M`. -/
theorem mem_annihilator_chartModule_iff {c : I.affineBlowup a S} :
    c ∈ Module.annihilator (I.affineBlowup a S) (I.chartModule a S f) ↔ ∀ m, c • f m = 0 := by
  rw [← Submodule.annihilator, chartModule_def, Submodule.mem_annihilator_span]
  exact ⟨fun h m ↦ h ⟨f m, m, rfl⟩, fun h ⟨_, m, hm⟩ ↦ hm ▸ h m⟩

/-- The chart module of the zero module is zero. -/
@[simp]
theorem chartModule_eq_bot_of_subsingleton [Subsingleton M] : I.chartModule a S f = ⊥ := by
  rw [eq_bot_iff, chartModule_le_iff]
  intro m
  rw [Subsingleton.elim m 0, map_zero]
  exact zero_mem _

variable (I a S f)

/-- The chart module of a finite module is a finite module over `R[I/a]`. -/
instance [IsScalarTower R S M'] [Module.Finite R M] :
    Module.Finite (I.affineBlowup a S) (I.chartModule a S f) := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
  refine Module.Finite.iff_fg.2 ⟨s.image f, ?_⟩
  rw [Finset.coe_image, chartModule_def, ← Submodule.span_span_of_tower R, ← Submodule.map_span,
    hs, Submodule.map_top, LinearMap.coe_range]

section ScalarTower

variable [IsScalarTower R S M']

/-- The `R`-linear map `M → M_(a)` induced by `f`. -/
noncomputable def toChartModule : M →ₗ[R] I.chartModule a S f :=
  f.codRestrict ((I.chartModule a S f).restrictScalars R) apply_mem_chartModule

variable {I a S f}

@[simp]
theorem coe_toChartModule (m : M) : (I.toChartModule a S f m : M') = f m :=
  (rfl)

variable (I a S f) in
/-- The chart module is spanned over `R[I/a]` by the image of `M`. -/
theorem span_range_toChartModule :
    Submodule.span (I.affineBlowup a S) (Set.range (I.toChartModule a S f)) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨y, hy⟩ -
  induction hy using chartModule_induction with
  | mem m => exact Submodule.subset_span ⟨m, rfl⟩
  | zero => exact zero_mem _
  | add y z _ _ hpy hpz => exact add_mem hpy hpz
  | smul c y _ hpy => exact Submodule.smul_mem _ c hpy

/-- Two `R[I/a]`-linear maps out of the chart module agree when they agree on the image of `M`. -/
@[ext]
theorem chartModule_linearMap_ext {Q : Type*} [AddCommMonoid Q] [Module (I.affineBlowup a S) Q]
    {u v : I.chartModule a S f →ₗ[I.affineBlowup a S] Q}
    (h : ∀ m, u (I.toChartModule a S f m) = v (I.toChartModule a S f m)) : u = v :=
  LinearMap.ext_on_range (span_range_toChartModule I a S f) h

/-- **`a` is a nonzerodivisor on the chart module.** It acts invertibly on `M[1/a]`, which
contains `M_(a)`. Hence the blowing-up of a module has no nonzero sections supported on the
exceptional divisor. -/
theorem isSMulRegular_chartModule : IsSMulRegular (I.chartModule a S f) a := by
  intro y z h
  have hu : IsUnit (algebraMap R S a) := IsLocalization.Away.algebraMap_isUnit a
  refine Subtype.ext (hu.smul_left_cancel.1 ?_)
  rw [algebraMap_smul, algebraMap_smul]
  exact congr_arg Subtype.val h

/-- **Elements of the chart module.** For `a ∈ I`, an element `y` of `M[1/a]` lies in the chart
module `M_(a)` exactly when `aᵏ y` is the image of an element of `IᵏM` for some `k`, that is, when
`y` is a fraction `x/aᵏ` with `x ∈ IᵏM`. -/
theorem mem_chartModule_iff (ha : a ∈ I) {y : M'} :
    y ∈ I.chartModule a S f ↔ ∃ k : ℕ, ∃ x ∈ I ^ k • (⊤ : Submodule R M), a ^ k • y = f x := by
  refine ⟨fun hy ↦ ?_, fun ⟨k, x, hx, hxy⟩ ↦ ?_⟩
  · induction hy using chartModule_induction with
    | mem m => exact ⟨0, m, by simp, by simp⟩
    | zero => exact ⟨0, 0, zero_mem _, by simp⟩
    | add y z _ _ hpy hpz =>
      obtain ⟨k, x, hx, hxy⟩ := hpy
      obtain ⟨l, x', hx', hxz⟩ := hpz
      refine ⟨k + l, a ^ l • x + a ^ k • x', add_mem ?_ ?_, ?_⟩
      · rw [pow_add, mul_comm, mul_smul]
        exact Submodule.smul_mem_smul (pow_mem_pow ha l) hx
      · rw [pow_add, mul_smul]
        exact Submodule.smul_mem_smul (pow_mem_pow ha k) hx'
      · rw [smul_add, map_add, map_smul, map_smul, ← hxy, ← hxz, smul_smul, smul_smul, ← pow_add,
          ← pow_add, add_comm l k]
    | smul c y _ hpy =>
      obtain ⟨k, x, hx, hxy⟩ := hpy
      obtain ⟨l, i, hi, hci⟩ := (mem_affineBlowup_iff ha).1 c.property
      refine ⟨l + k, i • x, ?_, ?_⟩
      · rw [pow_add, Submodule.mul_smul]
        exact Submodule.smul_mem_smul hi hx
      rw [map_smul, ← hxy, Subalgebra.smul_def, ← algebraMap_smul S i, ← hci, pow_add, mul_smul,
        smul_comm (a ^ k), ← algebraMap_smul S (a ^ l), smul_smul, map_pow]
  · -- Divide `aᵏ y = f x` by `aᵏ`, writing `x` as a sum of terms `i • m` with `i ∈ Iᵏ`.
    have hy : y = (IsLocalization.Away.invSelf a : S) ^ k • f x := by
      rw [← hxy, ← algebraMap_smul S (a ^ k), smul_smul, map_pow, ← mul_pow, mul_comm,
        IsLocalization.Away.mul_invSelf, one_pow, one_smul]
    rw [hy]
    clear hy hxy
    induction hx using Submodule.smul_induction_on' with
    | smul i hi m _ =>
      have hmem : (IsLocalization.Away.invSelf a : S) ^ k * algebraMap R S i ∈
          I.affineBlowup a S :=
        (mem_affineBlowup_iff ha).2 ⟨k, i, hi, by
          rw [← mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, one_mul]⟩
      have := Submodule.smul_mem (I.chartModule a S f) (⟨_, hmem⟩ : I.affineBlowup a S)
        (apply_mem_chartModule m)
      rwa [Subalgebra.smul_def, mul_smul, algebraMap_smul, ← map_smul] at this
    | add x _ x' _ hx hx' =>
      rw [map_add, smul_add]
      exact add_mem hx hx'

end ScalarTower

section TensorProduct

variable [IsScalarTower R S M']

/-- The multiplication map `R[I/a] ⊗_R M → M_(a)`, `c ⊗ m ↦ c • f m`. It is surjective
(`Ideal.surjective_chartModuleTensorMap`), and when `f` is a localization away from `a` its kernel
is the `a`-power torsion of `R[I/a] ⊗_R M` (`Ideal.mem_ker_chartModuleTensorMap_iff`). -/
noncomputable def chartModuleTensorMap :
    I.affineBlowup a S ⊗[R] M →ₗ[I.affineBlowup a S] I.chartModule a S f :=
  (f.liftBaseChange (I.affineBlowup a S)).codRestrict (I.chartModule a S f) fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul c m =>
      rw [LinearMap.liftBaseChange_tmul]
      exact Submodule.smul_mem _ c (apply_mem_chartModule m)
    | add x y hx hy =>
      rw [map_add]
      exact add_mem hx hy

variable {I a S f}

@[simp]
theorem coe_chartModuleTensorMap (x : I.affineBlowup a S ⊗[R] M) :
    (I.chartModuleTensorMap a S f x : M') = f.liftBaseChange (I.affineBlowup a S) x :=
  (rfl)

@[simp]
theorem chartModuleTensorMap_tmul (c : I.affineBlowup a S) (m : M) :
    I.chartModuleTensorMap a S f (c ⊗ₜ m) = c • I.toChartModule a S f m :=
  (rfl)

/-- The chart module is the image of `R[I/a] ⊗_R M`. -/
theorem surjective_chartModuleTensorMap : Function.Surjective (I.chartModuleTensorMap a S f) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← span_range_toChartModule I a S f, Submodule.span_le]
  rintro _ ⟨m, rfl⟩
  exact ⟨1 ⊗ₜ m, by rw [chartModuleTensorMap_tmul, one_smul]⟩

/-- Every element of `R[I/a] ⊗_R M` becomes a pure tensor `1 ⊗ y` after multiplication by a power
of `a`. -/
private theorem exists_pow_smul_eq_one_tmul (x : I.affineBlowup a S ⊗[R] M) :
    ∃ (k : ℕ) (y : M), a ^ k • x = 1 ⊗ₜ y := by
  induction x using TensorProduct.inductionOn with
  | tmul c m =>
    -- In the localization `S`, the element `aᵏ c` lies in the image of `R` for some `k`.
    obtain ⟨k, r, h⟩ := IsLocalization.Away.surj a (c : S)
    have hc : algebraMap R _ a ^ k * c = algebraMap R (I.affineBlowup a S) r :=
      Subtype.ext (by simpa [mul_comm] using h)
    refine ⟨k, r • m, ?_⟩
    rw [smul_tmul', Algebra.smul_def, map_pow, hc, Algebra.algebraMap_eq_smul_one, smul_tmul]
  | add x x' hx hx' =>
    obtain ⟨k, y, hy⟩ := hx
    obtain ⟨l, y', hy'⟩ := hx'
    refine ⟨k + l, a ^ l • y + a ^ k • y', ?_⟩
    rw [smul_add, pow_add, mul_comm, mul_smul, hy, mul_comm, mul_smul, hy', tmul_add, tmul_smul,
      tmul_smul]

/-- **`M[1/a]` is the localization of `R[I/a] ⊗_R M` away from `a`.** The multiplication map
`R[I/a] ⊗_R M → M[1/a]` becomes an isomorphism after inverting `a`. -/
theorem isLocalizedModule_liftBaseChange_affineBlowup
    [IsLocalizedModule (Submonoid.powers a) f] :
    IsLocalizedModule (Submonoid.powers a)
      ((f.liftBaseChange (I.affineBlowup a S)).restrictScalars R) where
  map_units := IsLocalizedModule.map_units f
  surj y := by
    obtain ⟨⟨m, s⟩, h⟩ := IsLocalizedModule.surj (Submonoid.powers a) f y
    exact ⟨⟨1 ⊗ₜ m, s⟩, by simp [h]⟩
  exists_of_eq {x x'} h := by
    obtain ⟨k, y, hy⟩ := exists_pow_smul_eq_one_tmul x
    obtain ⟨l, y', hy'⟩ := exists_pow_smul_eq_one_tmul x'
    -- Clear denominators: `aᵏ⁺ˡ x = 1 ⊗ aˡ y` and `aᵏ⁺ˡ x' = 1 ⊗ aᵏ y'` have equal images.
    have hk : a ^ (k + l) • x = 1 ⊗ₜ (a ^ l • y) := by
      rw [pow_add, mul_comm, mul_smul, hy, tmul_smul]
    have hl : a ^ (k + l) • x' = 1 ⊗ₜ (a ^ k • y') := by
      rw [pow_add, mul_smul, hy', tmul_smul]
    have himage : f (a ^ l • y) = f (a ^ k • y') := by
      have := congr_arg (a ^ (k + l) • ·) h
      simp only [← map_smul, hk, hl] at this
      simpa using this
    obtain ⟨⟨_, n, rfl⟩, hc⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers a) himage
    simp only [Submonoid.smul_def] at hc
    refine ⟨⟨a ^ (n + (k + l)), n + (k + l), rfl⟩, ?_⟩
    simp only [Submonoid.mk_smul, pow_add a n, mul_smul, hk, hl, ← tmul_smul, hc]

/-- **The kernel of the multiplication map.** An element of `R[I/a] ⊗_R M` maps to zero in the
chart module exactly when a power of `a` kills it. -/
theorem mem_ker_chartModuleTensorMap_iff [IsLocalizedModule (Submonoid.powers a) f]
    {x : I.affineBlowup a S ⊗[R] M} :
    x ∈ LinearMap.ker (I.chartModuleTensorMap a S f) ↔ ∃ k : ℕ, a ^ k • x = 0 := by
  have := isLocalizedModule_liftBaseChange_affineBlowup (I := I) (a := a) (S := S) (f := f)
  rw [LinearMap.mem_ker, ← Submodule.coe_eq_zero, coe_chartModuleTensorMap,
    ← LinearMap.restrictScalars_apply R, ← LinearMap.mem_ker,
    IsLocalizedModule.mem_ker_iff (Submonoid.powers a)]
  simp [Submonoid.mem_powers_iff]

end TensorProduct

section Functoriality

variable [IsScalarTower R S M'] [IsLocalizedModule (Submonoid.powers a) f]
  {N N' : Type*} [AddCommMonoid N] [Module R N] [AddCommMonoid N'] [Module R N'] [Module S N']
  [IsScalarTower R S N'] (g : N →ₗ[R] N') [IsLocalizedModule (Submonoid.powers a) g]

/-- The `R[I/a]`-linear map `M_(a) → N_(a)` induced by an `R`-linear map `φ : M → N`: the
restriction of the localization `M[1/a] → N[1/a]` of `φ`. It sends the image of `m` to the image
of `φ m` (`Ideal.chartModuleMap_toChartModule`). -/
noncomputable def chartModuleMap (φ : M →ₗ[R] N) :
    I.chartModule a S f →ₗ[I.affineBlowup a S] I.chartModule a S g :=
  let ψ := (IsLocalizedModule.mapExtendScalars (Submonoid.powers a) f g S φ).restrictScalars
    (I.affineBlowup a S)
  ψ.restrict fun _ hy ↦ (chartModule_le_iff (N := (I.chartModule a S g).comap ψ)).2
    (fun m ↦ by simp [ψ, IsLocalizedModule.map_apply]) hy

variable {I a S f g}

@[simp]
theorem coe_chartModuleMap_apply (φ : M →ₗ[R] N) (y : I.chartModule a S f) :
    (I.chartModuleMap a S f g φ y : N') = IsLocalizedModule.map (Submonoid.powers a) f g φ y :=
  (rfl)

@[simp]
theorem chartModuleMap_toChartModule (φ : M →ₗ[R] N) (m : M) :
    I.chartModuleMap a S f g φ (I.toChartModule a S f m) = I.toChartModule a S g (φ m) :=
  Subtype.ext (IsLocalizedModule.map_apply _ f g φ m)

/-- Chart modules respect identity maps. -/
@[simp]
theorem chartModuleMap_id : I.chartModuleMap a S f f LinearMap.id = LinearMap.id := by
  ext m
  simp

/-- Chart modules respect composition. -/
theorem chartModuleMap_comp {P P' : Type*} [AddCommMonoid P] [Module R P] [AddCommMonoid P']
    [Module R P'] [Module S P'] [IsScalarTower R S P'] (h : P →ₗ[R] P')
    [IsLocalizedModule (Submonoid.powers a) h] (φ : M →ₗ[R] N) (ψ : N →ₗ[R] P) :
    I.chartModuleMap a S f h (ψ ∘ₗ φ) =
      I.chartModuleMap a S g h ψ ∘ₗ I.chartModuleMap a S f g φ := by
  ext m
  simp

end Functoriality

section PrincipalCase

variable [IsScalarTower R S M']

variable {I a S f} in
/-- If `I ⊆ (a)`, the chart module is the image of `M` in `M[1/a]`. -/
theorem restrictScalars_chartModule_of_le_span_singleton (h : I ≤ span {a}) :
    (I.chartModule a S f).restrictScalars R = LinearMap.range f := by
  refine le_antisymm (fun y hy ↦ ?_) fun _ ⟨m, hm⟩ ↦ hm ▸ apply_mem_chartModule m
  induction hy using chartModule_induction with
  | mem m => exact ⟨m, rfl⟩
  | zero => exact zero_mem _
  | add y z _ _ hy hz => exact add_mem hy hz
  | smul c y _ hy =>
    -- Every element of `R[I/a]` is the image of an element of `R`.
    obtain ⟨r, hr⟩ :=
      Algebra.mem_bot.1 ((affineBlowup_eq_bot_of_le_span_singleton (S := S) h).le c.property)
    rw [Subalgebra.smul_def, ← hr, algebraMap_smul]
    exact Submodule.smul_mem _ r hy

/-- **The chart module of `R` is `R[I/a]`.** For `M = R`, with its localization `S`, the chart
module is the affine blowup algebra `R[I/a]` itself. -/
theorem coe_chartModule_algebraLinearMap :
    (I.chartModule a S (Algebra.linearMap R S) : Set S) = I.affineBlowup a S := by
  ext y
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · induction hy using chartModule_induction with
    | mem r => exact Subalgebra.algebraMap_mem _ r
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
    | smul c y _ hy => exact mul_mem c.property hy
  · have := Submodule.smul_mem (I.chartModule a S (Algebra.linearMap R S)) (⟨y, hy⟩ : _)
      (apply_mem_chartModule 1)
    simpa [Subalgebra.smul_def] using this

/-- If `I ⊆ (a)`, the chart module is the image of `M` in `M[1/a]`, as an `R`-module. -/
noncomputable def chartModuleEquivRange (h : I ≤ span {a}) :
    I.chartModule a S f ≃ₗ[R] LinearMap.range f :=
  ((Submodule.restrictScalarsEquiv R (I.affineBlowup a S) M'
    (I.chartModule a S f)).restrictScalars R).symm ≪≫ₗ
    LinearEquiv.ofEq _ _ (restrictScalars_chartModule_of_le_span_singleton h)

variable {I a S f} in
@[simp]
theorem chartModuleEquivRange_toChartModule (h : I ≤ span {a}) (m : M) :
    I.chartModuleEquivRange a S f h (I.toChartModule a S f m) = ⟨f m, m, rfl⟩ :=
  (rfl)

/-- **The chart module at a unit.** If `a` is a unit and `f` is a localization away from `a`, then
the chart module `M_(a)` is `M` itself, for every ideal `I`; for instance `M_(1) = M` for
`I = R`. -/
noncomputable def chartModuleEquivOfIsUnit [IsLocalizedModule (Submonoid.powers a) f]
    (ha : IsUnit a) : I.chartModule a S f ≃ₗ[R] M :=
  I.chartModuleEquivRange a S f (by simp [span_singleton_eq_top.2 ha]) ≪≫ₗ
    (LinearEquiv.ofInjective f fun m m' hm ↦ by
      -- A localization map away from a unit is injective.
      obtain ⟨⟨_, k, rfl⟩, h⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers a) hm
      exact (ha.pow k).smul_left_cancel.1 h).symm

variable {I a S f} in
@[simp]
theorem chartModuleEquivOfIsUnit_toChartModule [IsLocalizedModule (Submonoid.powers a) f]
    (ha : IsUnit a) (m : M) :
    I.chartModuleEquivOfIsUnit a S f ha (I.toChartModule a S f m) = m := by
  rw [chartModuleEquivOfIsUnit, LinearEquiv.trans_apply, chartModuleEquivRange_toChartModule,
    LinearEquiv.symm_apply_eq]
  exact Subtype.ext (LinearEquiv.ofInjective_apply f m).symm

end PrincipalCase

end Ideal

namespace Ideal

variable {R : Type*} [CommRing R] (I : Ideal R) (a : R) (S : Type*) [CommRing S]
  [Algebra R S] [IsLocalization.Away a S]
  {M M' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [Module S M']
  [IsScalarTower R S M'] (f : M →ₗ[R] M') [IsLocalizedModule (Submonoid.powers a) f]

/-- **The chart module of a principal centre.** If `I ⊆ (a)`, for instance for `I = (r)` and
`a = r`, then the chart module `M_(a)` is the quotient `M/M⟨a^∞⟩` of `M` by its `a`-power torsion.
In particular `a` is regular on `M/M⟨a^∞⟩` (`Ideal.isSMulRegular_chartModule`), even when it is a
zero divisor on `M`. -/
noncomputable def chartModuleEquivQuotTorsion (h : I ≤ span {a}) :
    I.chartModule a S f ≃ₗ[R] M ⧸ Submodule.torsion' R M (Submonoid.powers a) :=
  I.chartModuleEquivRange a S f h ≪≫ₗ f.quotKerEquivRange.symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (IsLocalizedModule.ker_eq_torsion' (Submonoid.powers a) f)

variable {I a S f} in
@[simp]
theorem chartModuleEquivQuotTorsion_toChartModule (h : I ≤ span {a}) (m : M) :
    I.chartModuleEquivQuotTorsion a S f h (I.toChartModule a S f m) =
      Submodule.Quotient.mk m :=
  congr_arg (Submodule.quotEquivOfEq _ _ (IsLocalizedModule.ker_eq_torsion' _ f))
    (LinearMap.quotKerEquivRange_symm_apply_image f m (LinearMap.mem_range_self f m))

end Ideal
