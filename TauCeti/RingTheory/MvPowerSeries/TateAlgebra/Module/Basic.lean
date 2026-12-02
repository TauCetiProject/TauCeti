/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Option
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import TauCeti.RingTheory.MvPowerSeries.Convolution
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Basic
import Mathlib.Algebra.Order.Antidiag.Tendsto
import TauCeti.Data.Finsupp.Sum
import TauCeti.Data.Finsupp.Weight

/-!
# Restricted series with coefficients in a normed module

Let `E` be a seminormed additive group and `c : σ → ℝ` a polyradius. A family of coefficients
`a : (σ →₀ ℕ) → E` is *restricted* at `c` when its weighted norms tend to zero,

```text
‖a t‖ * ∏ i ∈ t.support, c i ^ t i → 0   along the cofinite filter on σ →₀ ℕ.
```

This is Mathlib's condition `MvPowerSeries.IsRestricted` with coefficients in a group rather than
a ring, and for `E = R` the two agree (`MvPowerSeries.isRestrictedFamily_coeff_iff`).
Restricted families are the coefficients of the module-valued restricted series `∑ₜ a t Xᵗ`,
such as analytic functions on a closed polydisc with values in a Banach module.

The restricted families form an additive subgroup of the coefficient families, and an
`R`-submodule when `E` is a module over a seminormed ring `R` with `‖r • e‖ ≤ ‖r‖ * ‖e‖`. This file
gives their coefficient maps and extensionality, the inclusion of finitely supported families,
the slices obtained by fixing exponents in one variable or a set of variables
(`TauCeti.MvPowerSeries.IsRestrictedFamily.comp_optionElim` and
`TauCeti.MvPowerSeries.IsRestrictedFamily.comp_sumElim`), and the maps induced
coefficientwise by bounded linear maps `‖φ e‖ ≤ C * ‖e‖`. When `E` is
ultrametric, restricted series over `R` act on restricted families by convolution,

```text
(f • a) t = ∑_{p + q = t} f_p • a_q,
```

making the restricted families a module over the ring of restricted series, so a bounded `R`-linear
functional `φ : E →ₗ[R] R` induces a restricted-series-linear functional on restricted families
(`TauCeti.MvPowerSeries.IsRestrictedFamily.toSubringDualOfBound`). The convolution
`MvPowerSeries.convSMul` and its module laws, which need no norm, are in
`TauCeti.RingTheory.MvPowerSeries.Convolution`.

The variables may be arbitrary, the coefficient ring need not be commutative, and no
completeness is assumed. Without variables, the restricted families are the module `E` itself
(`TauCeti.MvPowerSeries.IsRestrictedFamily.isEmptyLinearEquiv`); with `E = R`, they are the ring
of restricted series as a module over itself
(`TauCeti.MvPowerSeries.IsRestrictedFamily.subringLinearEquiv`).

## Implementation notes

The predicate and its closure properties adapt Mathlib's ring-valued
`MvPowerSeries.IsRestricted` to group-valued coefficients: the proofs of
`TauCeti.MvPowerSeries.IsRestrictedFamily.of_norm_le` and
`TauCeti.MvPowerSeries.IsRestrictedFamily.add` follow those of Mathlib's
`MvPowerSeries.isRestricted_map` and `MvPowerSeries.IsRestricted.add`. The proof that convolution
preserves restrictedness, `TauCeti.MvPowerSeries.IsRestrictedFamily.convSMul`, adapts Mathlib's
`MvPowerSeries.tendsto_antidiagonal`.
-/

public section

open Finset

namespace TauCeti.MvPowerSeries

open Filter Finset _root_.MvPowerSeries
open scoped Topology

variable {σ R E F G : Type*}

section Predicate

variable [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] {c : σ → ℝ}

/-- A family of coefficients `a : (σ →₀ ℕ) → E` in a seminormed group is restricted at the
polyradius `c` if `‖a t‖ * ∏ i ∈ t.support, c i ^ t i → 0` along the cofinite filter. These are
the coefficient families of restricted power series with coefficients in `E`. -/
def IsRestrictedFamily (c : σ → ℝ) (a : (σ →₀ ℕ) → E) : Prop :=
  Tendsto (fun t : σ →₀ ℕ ↦ ‖a t‖ * t.prod (c · ^ ·)) cofinite (𝓝 0)

/-- Restrictedness is decay of the weighted coefficient norms along the cofinite filter. -/
theorem isRestrictedFamily_iff {a : (σ →₀ ℕ) → E} :
    IsRestrictedFamily c a ↔
      Tendsto (fun t : σ →₀ ℕ ↦ ‖a t‖ * t.prod (c · ^ ·)) cofinite (𝓝 0) :=
  Iff.rfl

/-- At unit polyradius, restricted families are exactly the null coefficient families. -/
theorem isRestrictedFamily_one_iff {a : (σ →₀ ℕ) → E} :
    IsRestrictedFamily (fun _ ↦ 1) a ↔ Tendsto a cofinite (𝓝 0) := by
  simpa [isRestrictedFamily_iff] using
    (tendsto_zero_iff_norm_tendsto_zero (f := a) (a := cofinite)).symm

/-- For coefficients in a normed ring, a family is restricted exactly when the power series with
these coefficients is restricted in Mathlib's sense. -/
theorem _root_.MvPowerSeries.isRestrictedFamily_coeff_iff [NormedRing R]
    (f : MvPowerSeries σ R) : IsRestrictedFamily c (fun t ↦ coeff t f) ↔ IsRestricted c f :=
  Iff.rfl

/-- Restrictedness only depends on the absolute values of the radii. -/
@[simp]
theorem isRestrictedFamily_abs_iff (c : σ → ℝ) (a : (σ →₀ ℕ) → E) :
    IsRestrictedFamily |c| a ↔ IsRestrictedFamily c a := by
  simp [IsRestrictedFamily, NormedAddGroup.tendsto_nhds_zero, Finsupp.prod]

/-- A family whose coefficient norms are bounded by a constant multiple of those of a restricted
family is restricted. -/
theorem IsRestrictedFamily.of_norm_le {a : (σ →₀ ℕ) → E} (ha : IsRestrictedFamily c a)
    {b : (σ →₀ ℕ) → F} {C : ℝ} (hb : ∀ t, ‖b t‖ ≤ C * ‖a t‖) : IsRestrictedFamily c b := by
  rw [← isRestrictedFamily_abs_iff, IsRestrictedFamily] at *
  refine tendsto_const_nhds.squeeze (mul_zero C ▸ ha.const_mul C)
    (fun t ↦ mul_nonneg (norm_nonneg _) (prod_abs_pow_nonneg t)) fun t ↦ ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb t) (prod_abs_pow_nonneg t)

/-- Mapping the coefficients of a restricted family by a function bounded by a constant multiple
of the norm gives a restricted family. -/
theorem IsRestrictedFamily.map {a : (σ →₀ ℕ) → E} (ha : IsRestrictedFamily c a) (φ : E → F)
    {C : ℝ} (hφ : ∀ e, ‖φ e‖ ≤ C * ‖e‖) : IsRestrictedFamily c (φ ∘ a) :=
  ha.of_norm_le fun t ↦ hφ (a t)

theorem isRestrictedFamily_zero (c : σ → ℝ) : IsRestrictedFamily c (0 : (σ →₀ ℕ) → E) := by
  simpa [IsRestrictedFamily] using tendsto_const_nhds

/-- A family with finitely many nonzero coefficients is restricted at every polyradius. -/
theorem isRestrictedFamily_of_finite_support (c : σ → ℝ) {a : (σ →₀ ℕ) → E}
    (ha : (Function.support a).Finite) : IsRestrictedFamily c a :=
  tendsto_nhds_of_eventually_eq <| eventually_cofinite.mpr <| ha.subset fun t ht ↦
    Function.mem_support.mpr fun h0 ↦ ht (by simp [h0])

/-- A family with a single nonzero coefficient is restricted at every polyradius. -/
theorem isRestrictedFamily_single [DecidableEq σ] (c : σ → ℝ) (t : σ →₀ ℕ) (e : E) :
    IsRestrictedFamily c (Pi.single t e) :=
  isRestrictedFamily_of_finite_support c <| (Set.finite_singleton t).subset
    Pi.support_single_subset

theorem IsRestrictedFamily.add {a b : (σ →₀ ℕ) → E} (ha : IsRestrictedFamily c a)
    (hb : IsRestrictedFamily c b) : IsRestrictedFamily c (a + b) := by
  rw [← isRestrictedFamily_abs_iff, IsRestrictedFamily] at *
  refine tendsto_const_nhds.squeeze (add_zero (0 : ℝ) ▸ ha.add hb)
    (fun t ↦ mul_nonneg (norm_nonneg _) (prod_abs_pow_nonneg t)) fun t ↦ ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (prod_abs_pow_nonneg t)

theorem IsRestrictedFamily.neg {a : (σ →₀ ℕ) → E} (ha : IsRestrictedFamily c a) :
    IsRestrictedFamily c (-a) :=
  ha.of_norm_le (C := 1) fun t ↦ by simp

/-- Scalar multiples of restricted families are restricted. -/
theorem IsRestrictedFamily.smul [SeminormedRing R] [Module R E] [IsBoundedSMul R E] (r : R)
    {a : (σ →₀ ℕ) → E} (ha : IsRestrictedFamily c a) : IsRestrictedFamily c (r • a) :=
  ha.of_norm_le fun t ↦ norm_smul_le r (a t)

/-- Fixing the exponent `k` of the variable `none`, the slice `t ↦ a (t.optionElim k)` of a
restricted family is restricted in the remaining variables. Only the radius of `none` needs to be
positive. -/
theorem IsRestrictedFamily.comp_optionElim {c : Option σ → ℝ} (hc : 0 < c none)
    {a : (Option σ →₀ ℕ) → E} (ha : IsRestrictedFamily c a) (k : ℕ) :
    IsRestrictedFamily (fun i ↦ c (some i)) (fun t ↦ a (t.optionElim k)) := by
  have hi : Function.Injective (fun t : σ →₀ ℕ ↦ t.optionElim k) := fun t u h ↦ by
    simpa using congrArg Finsupp.some h
  have h := ((isRestrictedFamily_iff.mp ha).comp hi.tendsto_cofinite).const_mul (c none ^ k)⁻¹
  rw [mul_zero] at h
  refine isRestrictedFamily_iff.mpr (h.congr fun t ↦ ?_)
  rw [Function.comp_apply, Finsupp.prod_pow_optionElim]
  field_simp [(pow_pos hc k).ne']

/-- Fixing the exponents in one set of variables preserves restrictedness in the others.
Only the radii of the fixed variables need to be positive. -/
theorem IsRestrictedFamily.comp_sumElim {τ : Type*} {d : τ → ℝ} [∀ i, Fact (0 < c i)]
    {a : ((σ ⊕ τ) →₀ ℕ) → E}
    (ha : IsRestrictedFamily (Sum.elim c d) a) (s : σ →₀ ℕ) :
    IsRestrictedFamily d (fun t ↦ a (s.sumElim t)) := by
  have hi : Function.Injective (s.sumElim : (τ →₀ ℕ) → (σ ⊕ τ) →₀ ℕ) := fun _ _ h ↦
    (Finsupp.sumElim_inj.mp h).2
  have h := ((isRestrictedFamily_iff.mp ha).comp hi.tendsto_cofinite).const_mul
    (s.prod (c · ^ ·))⁻¹
  rw [mul_zero] at h
  refine isRestrictedFamily_iff.mpr (h.congr fun t ↦ ?_)
  rw [Function.comp_apply, Finsupp.prod_pow_sumElim]
  field_simp [(prod_pow_pos (c := c) s).ne']

end Predicate

section Pi

variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
  {c : σ → ℝ}

/-- At any polyradius, a family with coefficients in a finite product is restricted exactly
when each coordinate family is restricted. The product has its maximum seminorm. -/
@[simp]
theorem isRestrictedFamily_pi_iff {a : (σ →₀ ℕ) → ∀ i, E i} :
    IsRestrictedFamily c a ↔ ∀ i, IsRestrictedFamily c (fun t ↦ a t i) := by
  constructor
  · intro ha i
    exact ha.of_norm_le (C := 1) fun t ↦ by simpa using norm_le_pi_norm (a t) i
  · intro ha
    have hi (i : ι) := (isRestrictedFamily_abs_iff c (fun t ↦ a t i)).mpr (ha i)
    unfold IsRestrictedFamily at hi
    have hsum := tendsto_finsetSum Finset.univ (fun i _ ↦ hi i)
    simp only [Finset.sum_const_zero] at hsum
    rw [← isRestrictedFamily_abs_iff, IsRestrictedFamily]
    refine tendsto_const_nhds.squeeze hsum
      (fun t ↦ mul_nonneg (norm_nonneg _) (prod_abs_pow_nonneg t)) fun t ↦ ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right
      ((pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg (a t i))).mpr
        fun i ↦ Finset.single_le_sum (fun j _ ↦ norm_nonneg (a t j)) (Finset.mem_univ i))
      (prod_abs_pow_nonneg t)

end Pi

section Submodule

variable [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [SeminormedAddCommGroup G]
  {c : σ → ℝ}

namespace IsRestrictedFamily

variable (E) in
/-- The restricted families at the polyradius `c`, as an additive subgroup of all coefficient
families. -/
protected def addSubgroup (c : σ → ℝ) : AddSubgroup ((σ →₀ ℕ) → E) where
  carrier := {a | IsRestrictedFamily c a}
  zero_mem' := isRestrictedFamily_zero c
  add_mem' := IsRestrictedFamily.add
  neg_mem' := IsRestrictedFamily.neg

@[simp]
theorem mem_addSubgroup {a : (σ →₀ ℕ) → E} :
    a ∈ IsRestrictedFamily.addSubgroup E c ↔ IsRestrictedFamily c a :=
  Iff.rfl

/-- Two restricted families with the same coefficients are equal. -/
@[ext]
theorem ext {a b : IsRestrictedFamily.addSubgroup E c}
    (h : ∀ t, (a : (σ →₀ ℕ) → E) t = (b : (σ →₀ ℕ) → E) t) : a = b :=
  Subtype.ext (funext h)

variable [SeminormedRing R] [Module R E] [IsBoundedSMul R E] [Module R F] [IsBoundedSMul R F]
  [Module R G] [IsBoundedSMul R G]

variable (R E) in
/-- The restricted families at the polyradius `c`, as an `R`-submodule of all coefficient
families. Its underlying additive subgroup is
`TauCeti.MvPowerSeries.IsRestrictedFamily.addSubgroup`, which carries the resulting module
structure. -/
protected def submodule (c : σ → ℝ) : Submodule R ((σ →₀ ℕ) → E) :=
  { IsRestrictedFamily.addSubgroup E c with smul_mem' := fun r _ ha ↦ ha.smul r }

@[simp]
theorem mem_submodule {a : (σ →₀ ℕ) → E} :
    a ∈ IsRestrictedFamily.submodule R E c ↔ IsRestrictedFamily c a :=
  Iff.rfl

@[simp]
theorem toAddSubgroup_submodule :
    (IsRestrictedFamily.submodule R E c).toAddSubgroup = IsRestrictedFamily.addSubgroup E c :=
  (rfl)

instance : Module R (IsRestrictedFamily.addSubgroup E c) :=
  inferInstanceAs <| Module R (IsRestrictedFamily.submodule R E c)

@[simp]
theorem coe_smul (r : R) (a : IsRestrictedFamily.addSubgroup E c) :
    ((r • a : IsRestrictedFamily.addSubgroup E c) : (σ →₀ ℕ) → E) = r • (a : (σ →₀ ℕ) → E) :=
  (rfl)

variable (R) in
/-- The coefficient of a restricted family at the exponent `t`, as an `R`-linear map. -/
def coeff (t : σ →₀ ℕ) : IsRestrictedFamily.addSubgroup E c →ₗ[R] E where
  toFun a := (a : (σ →₀ ℕ) → E) t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem coeff_apply (t : σ →₀ ℕ) (a : IsRestrictedFamily.addSubgroup E c) :
    coeff R t a = (a : (σ →₀ ℕ) → E) t :=
  (rfl)

variable (R c) in
/-- The inclusion of the finitely supported coefficient families into the restricted families. -/
noncomputable def ofFinsupp : ((σ →₀ ℕ) →₀ E) →ₗ[R] IsRestrictedFamily.addSubgroup E c :=
  LinearMap.codRestrict (IsRestrictedFamily.submodule R E c) (Finsupp.lcoeFun)
    fun a ↦ isRestrictedFamily_of_finite_support c a.hasFiniteSupport

@[simp]
theorem coe_ofFinsupp (a : (σ →₀ ℕ) →₀ E) :
    (ofFinsupp R c a : (σ →₀ ℕ) → E) = a :=
  (rfl)

theorem ofFinsupp_injective : Function.Injective (ofFinsupp (σ := σ) (E := E) R c) :=
  fun _ _ h ↦ DFunLike.coe_injective (congrArg Subtype.val h)

/-- The family with the single coefficient `e` at `t` is the image of `Finsupp.single t e`. -/
theorem coe_ofFinsupp_single [DecidableEq σ] (t : σ →₀ ℕ) (e : E) :
    (ofFinsupp R c (Finsupp.single t e) : (σ →₀ ℕ) → E) = Pi.single t e := by
  simp [Finsupp.single_eq_pi_single]

/-- A bounded `R`-linear map `φ : E → F`, `‖φ e‖ ≤ C * ‖e‖`, maps restricted families to
restricted families coefficientwise. -/
def mapLinearMap (φ : E →ₗ[R] F) {C : ℝ} (hφ : ∀ e, ‖φ e‖ ≤ C * ‖e‖) :
    IsRestrictedFamily.addSubgroup E c →ₗ[R] IsRestrictedFamily.addSubgroup F c :=
  LinearMap.codRestrict (IsRestrictedFamily.submodule R F c)
    ((LinearMap.compLeft φ (σ →₀ ℕ)).comp (IsRestrictedFamily.submodule R E c).subtype)
    fun a ↦ a.property.map φ hφ

@[simp]
theorem coe_mapLinearMap (φ : E →ₗ[R] F) {C : ℝ} (hφ : ∀ e, ‖φ e‖ ≤ C * ‖e‖)
    (a : IsRestrictedFamily.addSubgroup E c) :
    (mapLinearMap φ hφ a : (σ →₀ ℕ) → F) = φ ∘ (a : (σ →₀ ℕ) → E) :=
  (rfl)

theorem coeff_mapLinearMap (φ : E →ₗ[R] F) {C : ℝ} (hφ : ∀ e, ‖φ e‖ ≤ C * ‖e‖) (t : σ →₀ ℕ)
    (a : IsRestrictedFamily.addSubgroup E c) :
    coeff R t (mapLinearMap φ hφ a) = φ (coeff R t a) :=
  (rfl)

@[simp]
theorem mapLinearMap_id {C : ℝ} (h : ∀ e : E, ‖LinearMap.id (R := R) e‖ ≤ C * ‖e‖) :
    mapLinearMap (c := c) LinearMap.id h = LinearMap.id :=
  (rfl)

theorem mapLinearMap_comp (ψ : F →ₗ[R] G) (φ : E →ₗ[R] F) {C₁ C₂ C₃ : ℝ}
    (hψ : ∀ e, ‖ψ e‖ ≤ C₁ * ‖e‖) (hφ : ∀ e, ‖φ e‖ ≤ C₂ * ‖e‖)
    (hψφ : ∀ e, ‖(ψ ∘ₗ φ) e‖ ≤ C₃ * ‖e‖) :
    mapLinearMap (c := c) (ψ ∘ₗ φ) hψφ = (mapLinearMap ψ hψ).comp (mapLinearMap φ hφ) :=
  (rfl)

theorem mapLinearMap_injective (φ : E →ₗ[R] F) {C : ℝ} (hφ : ∀ e, ‖φ e‖ ≤ C * ‖e‖)
    (hinj : Function.Injective φ) :
    Function.Injective (mapLinearMap (c := c) φ hφ) := fun _ _ h ↦
  ext fun t ↦ hinj (congrFun (congrArg Subtype.val h) t)

section Lifts

variable (φ : E →ₗ[R] F) {C : ℝ} (hφ : ∀ e, ‖φ e‖ ≤ C * ‖e‖)

/-- A restricted family is killed by the induced map exactly when each coefficient is killed. -/
@[simp]
theorem mapLinearMap_eq_zero_iff (a : IsRestrictedFamily.addSubgroup E c) :
    mapLinearMap φ hφ a = 0 ↔ ∀ t, φ (a.val t) = 0 := by
  constructor
  · intro h t
    simpa only [coe_mapLinearMap, Function.comp_apply, AddSubgroup.coe_zero, Pi.zero_apply]
      using congrFun (congrArg Subtype.val h) t
  · intro h
    apply ext
    simpa only [coe_mapLinearMap, Function.comp_apply, AddSubgroup.coe_zero, Pi.zero_apply]
      using h

/-- Uniformly bounded coefficient lifts give restricted lifts with the same coefficient bound.
The polyradius can be arbitrary and the lift need not be linear. -/
theorem exists_mapLinearMap_eq_and_norm_coeff_le {L : ℝ}
    (hlift : ∀ y, ∃ x, φ x = y ∧ ‖x‖ ≤ L * ‖y‖)
    (b : IsRestrictedFamily.addSubgroup F c) :
    ∃ a, mapLinearMap φ hφ a = b ∧ ∀ t, ‖a.val t‖ ≤ L * ‖b.val t‖ := by
  choose f hf hnorm using hlift
  refine ⟨⟨f ∘ b.val, mem_addSubgroup.mpr ((mem_addSubgroup.mp b.property).map f hnorm)⟩,
    ?_, fun t ↦ hnorm _⟩
  apply ext
  simpa only [coe_mapLinearMap, Function.comp_apply] using fun t ↦ hf (b.val t)

/-- Bounded lifts, rather than algebraic surjectivity alone, guarantee surjectivity on
restricted families. -/
theorem mapLinearMap_surjective {L : ℝ}
    (hlift : ∀ y, ∃ x, φ x = y ∧ ‖x‖ ≤ L * ‖y‖) :
    Function.Surjective (mapLinearMap (c := c) φ hφ) := by
  intro b
  obtain ⟨a, ha, -⟩ := exists_mapLinearMap_eq_and_norm_coeff_le φ hφ hlift b
  exact ⟨a, ha⟩

end Lifts

theorem mapLinearMap_ofFinsupp (φ : E →ₗ[R] F) {C : ℝ} (hφ : ∀ e, ‖φ e‖ ≤ C * ‖e‖)
    (a : (σ →₀ ℕ) →₀ E) :
    mapLinearMap φ hφ (ofFinsupp R c a) = ofFinsupp R c (Finsupp.mapRange.linearMap φ a) :=
  ext fun _ ↦ rfl

variable (R E c) in
/-- Without variables, a restricted family is determined by its constant coefficient, which can
be arbitrary: the restricted families are the coefficient module itself. -/
def isEmptyLinearEquiv [IsEmpty σ] : IsRestrictedFamily.addSubgroup E c ≃ₗ[R] E where
  toLinearMap := coeff R 0
  invFun e := ⟨fun _ ↦ e, isRestrictedFamily_of_finite_support c (Set.toFinite _)⟩
  left_inv a := ext fun t ↦ by rw [Subsingleton.elim t 0]; rfl
  right_inv _ := rfl

@[simp]
theorem isEmptyLinearEquiv_apply [IsEmpty σ] (a : IsRestrictedFamily.addSubgroup E c) :
    isEmptyLinearEquiv R E c a = (a : (σ →₀ ℕ) → E) 0 :=
  (rfl)

@[simp]
theorem coe_isEmptyLinearEquiv_symm_apply [IsEmpty σ] (e : E) :
    ((isEmptyLinearEquiv R E c).symm e : (σ →₀ ℕ) → E) = fun _ ↦ e :=
  (rfl)

end IsRestrictedFamily

end Submodule

section RestrictedConvolution

variable [NormedRing R] [SeminormedAddCommGroup E] [IsUltrametricDist E] [Module R E]
  [IsBoundedSMul R E] {c : σ → ℝ}

/-- Over an ultrametric coefficient module, the convolution of a restricted series with a
restricted family is restricted. -/
theorem IsRestrictedFamily.convSMul {f : MvPowerSeries σ R} (hf : IsRestricted c f)
    {a : (σ →₀ ℕ) → E} (ha : IsRestrictedFamily c a) :
    IsRestrictedFamily c (MvPowerSeries.convSMul f a) := by
  classical
  rw [← isRestrictedFamily_abs_iff, IsRestrictedFamily] at *
  rw [← isRestricted_abs_iff, IsRestricted] at hf
  refine .squeeze tendsto_const_nhds (HasAntidiagonal.tendsto_sup'_antidiagonal_cofinite
    (tendsto_mul_cofinite_nhds_zero hf ha))
    (fun t ↦ mul_nonneg (norm_nonneg _) (prod_abs_pow_nonneg t)) fun t ↦ ?_
  have ht : 0 ≤ t.prod (|c| · ^ ·) := prod_abs_pow_nonneg t
  rw [convSMul_apply]
  grw [(HasAntidiagonal.nonempty_antidiagonal t).norm_sum_le_sup'_norm, Finset.sup'_mul₀ ht]
  refine Finset.sup'_mono_fun fun p hp ↦ ?_
  rw [← mem_antidiagonal.mp hp, prod_pow_add, mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_smul_le _ _)
    (mul_nonneg (prod_abs_pow_nonneg _) (prod_abs_pow_nonneg _))

namespace IsRestrictedFamily

variable [IsUltrametricDist R]

/-- Restricted series act on restricted families by convolution. -/
noncomputable instance : SMul (IsRestricted.subring (R := R) c)
    (IsRestrictedFamily.addSubgroup E c) where
  smul f a := ⟨MvPowerSeries.convSMul (f : MvPowerSeries σ R) a,
    mem_addSubgroup.mpr (IsRestrictedFamily.convSMul f.property (mem_addSubgroup.mp a.property))⟩

@[simp]
theorem coe_isRestrictedSubring_smul (f : IsRestricted.subring (R := R) c)
    (a : IsRestrictedFamily.addSubgroup E c) :
    ((f • a : IsRestrictedFamily.addSubgroup E c) : (σ →₀ ℕ) → E) =
      MvPowerSeries.convSMul (f : MvPowerSeries σ R) a :=
  (rfl)

/-- The restricted families form a module over the ring of restricted series. -/
noncomputable instance : Module (IsRestricted.subring (R := R) c)
    (IsRestrictedFamily.addSubgroup E c) where
  one_smul _ := Subtype.ext (one_convSMul _ (zero_smul R) (one_smul R))
  mul_smul _ _ _ := Subtype.ext (mul_convSMul _ _ _ add_smul smul_add mul_smul)
  smul_zero _ := Subtype.ext (convSMul_zero _)
  smul_add _ _ _ := Subtype.ext (convSMul_add _ _ _ smul_add)
  add_smul _ _ _ := Subtype.ext (add_convSMul _ _ _ add_smul)
  zero_smul _ := Subtype.ext (zero_convSMul _ (zero_smul R))

/-- For coefficients in the ring itself, the restricted families are the ring of restricted
series, regarded as a module over itself. -/
noncomputable def subringLinearEquiv :
    IsRestricted.subring (R := R) c ≃ₗ[IsRestricted.subring (R := R) c]
      IsRestrictedFamily.addSubgroup R c where
  toFun f := ⟨fun t ↦ MvPowerSeries.coeff t (f : MvPowerSeries σ R),
    (isRestrictedFamily_coeff_iff _).mpr f.property⟩
  -- `MvPowerSeries σ R` is by definition `(σ →₀ ℕ) → R`, so a family is a series as is;
  -- `MvPowerSeries.coeff_apply` identifies its coefficients with the family's values.
  invFun a :=
    let g : MvPowerSeries σ R := (a : (σ →₀ ℕ) → R)
    ⟨g, (isRestrictedFamily_coeff_iff g).mp <| by
      simpa only [_root_.MvPowerSeries.coeff_apply] using mem_addSubgroup.mp a.property⟩
  map_add' _ _ := rfl
  map_smul' f g := ext fun t ↦ congrFun (convSMul_coeff (f : MvPowerSeries σ R) g).symm t
  left_inv f := Subtype.ext <| MvPowerSeries.ext fun t ↦ _root_.MvPowerSeries.coeff_apply _ t
  right_inv a := ext fun t ↦ _root_.MvPowerSeries.coeff_apply _ t

@[simp]
theorem coe_subringLinearEquiv (f : IsRestricted.subring (R := R) c) :
    (subringLinearEquiv f : (σ →₀ ℕ) → R) =
      fun t ↦ MvPowerSeries.coeff t (f : MvPowerSeries σ R) :=
  (rfl)

@[simp]
theorem coeff_coe_subringLinearEquiv_symm_apply (a : IsRestrictedFamily.addSubgroup R c)
    (t : σ →₀ ℕ) :
    MvPowerSeries.coeff t ((subringLinearEquiv.symm a : IsRestricted.subring (R := R) c) :
      MvPowerSeries σ R) = (a : (σ →₀ ℕ) → R) t :=
  _root_.MvPowerSeries.coeff_apply _ t

/-- The maps induced by bounded linear maps commute with the action of restricted series. -/
theorem mapLinearMap_isRestrictedSubring_smul {F : Type*} [SeminormedAddCommGroup F]
    [IsUltrametricDist F] [Module R F] [IsBoundedSMul R F] (φ : E →ₗ[R] F) {C : ℝ}
    (hφ : ∀ e, ‖φ e‖ ≤ C * ‖e‖) (f : IsRestricted.subring (R := R) c)
    (a : IsRestrictedFamily.addSubgroup E c) :
    mapLinearMap φ hφ (f • a) = f • mapLinearMap φ hφ a :=
  Subtype.ext (convSMul_comp φ (f : MvPowerSeries σ R) (a : (σ →₀ ℕ) → E)).symm

/-- Applying a bounded `R`-linear functional `φ : E →ₗ[R] R` (`‖φ e‖ ≤ C * ‖e‖`) coefficientwise
to an `E`-valued restricted family produces a restricted-series-linear functional on
`IsRestrictedFamily.addSubgroup E c`. -/
noncomputable def toSubringDualOfBound (φ : E →ₗ[R] R) {C : ℝ} (hφ : ∀ e, ‖φ e‖ ≤ C * ‖e‖) :
    Module.Dual (IsRestricted.subring (R := R) c) (IsRestrictedFamily.addSubgroup E c) :=
  subringLinearEquiv.symm.toLinearMap.comp
    { toFun := mapLinearMap φ hφ
      map_add' := map_add _
      map_smul' t v := by
        rw [RingHom.id_apply]
        exact mapLinearMap_isRestrictedSubring_smul φ hφ t v }

/-- Evaluating `toSubringDualOfBound φ hφ` applies `φ` coefficientwise and identifies the resulting
restricted family with a restricted power series. -/
theorem toSubringDualOfBound_apply (φ : E →ₗ[R] R) {C : ℝ} (hφ : ∀ e, ‖φ e‖ ≤ C * ‖e‖)
    (v : IsRestrictedFamily.addSubgroup E c) :
    toSubringDualOfBound φ hφ v = subringLinearEquiv.symm (mapLinearMap φ hφ v) :=
  (rfl)

@[simp]
theorem coeff_coe_toSubringDualOfBound (φ : E →ₗ[R] R) {C : ℝ} (hφ : ∀ e, ‖φ e‖ ≤ C * ‖e‖)
    (v : IsRestrictedFamily.addSubgroup E c) (α : σ →₀ ℕ) :
    MvPowerSeries.coeff α (toSubringDualOfBound φ hφ v : MvPowerSeries σ R) =
      φ ((v : (σ →₀ ℕ) → E) α) := by
  simp [toSubringDualOfBound_apply]

/-- A restricted family is killed by `toSubringDualOfBound φ hφ` if and only if `φ` kills every
coefficient. -/
@[simp]
theorem toSubringDualOfBound_eq_zero_iff (φ : E →ₗ[R] R) {C : ℝ} (hφ : ∀ e, ‖φ e‖ ≤ C * ‖e‖)
    (v : IsRestrictedFamily.addSubgroup E c) :
    toSubringDualOfBound φ hφ v = 0 ↔ ∀ α, φ ((v : (σ →₀ ℕ) → E) α) = 0 := by
  rw [toSubringDualOfBound_apply, LinearEquiv.map_eq_zero_iff, mapLinearMap_eq_zero_iff]

end IsRestrictedFamily

end RestrictedConvolution

section CommRing

variable [NormedCommRing R] [IsUltrametricDist R] [SeminormedAddCommGroup E] [IsUltrametricDist E]
  [Module R E] [IsBoundedSMul R E] {c : σ → ℝ}

/-- Over a commutative coefficient ring, the action of a constant series is scalar
multiplication by its constant. -/
instance :
    IsScalarTower R (IsRestricted.subring (R := R) c) (IsRestrictedFamily.addSubgroup E c) where
  smul_assoc r f a := Subtype.ext <| by
    simp [Algebra.smul_def, mul_smul, coe_algebraMap_isRestrictedSubring]

end CommRing

end TauCeti.MvPowerSeries
