/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Module.Basic
import TauCeti.Analysis.Normed.Group.OpenMapping
import TauCeti.Topology.Order.OrderClosed

/-!
# Gauss norms on module-valued restricted series

The wrapper `IsRestrictedFamily.Gauss c E` equips the existing restricted families with the
weighted supremum seminorm at every positive real polyradius.
The Gauss seminorm is attained by `IsRestrictedFamily.Gauss.exists_norm_coeff_mul_prod_eq_norm`.
For a nonzero Gauss seminorm, the set of attaining indices is finite by
`IsRestrictedFamily.Gauss.finite_setOf_norm_coeff_mul_prod_eq_norm`. Coefficient projections are
bounded, bounded maps of coefficient modules induce bounded maps of restricted families, and
convolution by a scalar restricted series satisfies the Gauss norm inequality. These estimates
equip module-valued series with the norm needed for bounded analytic operations and
presentations of coefficient modules. Bounded coefficient lifts give Gauss lifts with the same
norm bound, so the induced map is open and is a quotient map. This extends the
coefficient-lifting argument of
`TauCeti.MvPowerSeries.exists_restrictedMap_eq_and_norm_coeff_le` to module coefficients.

The construction `Gauss.mapLinearMap` acts coefficientwise and inherits the identity,
composition, and injectivity laws of bounded coefficient maps.

Complete coefficient groups give complete restricted families. Every restricted family is the
unconditional sum of its single coefficients, so its finite-support truncations converge to it
and finite-support families are dense. The construction allows arbitrary
variable sets and seminormed additive coefficient groups. It is a norm for normed coefficients.
Neither completeness nor an ultrametric norm is needed for the additive norm; the latter is
required for the convolution estimate. For ring-valued coefficients, the existing comparison
with scalar restricted series preserves the Gauss norm, so over a commutative ultrametric ring it
is a linear isometric equivalence
(`TauCeti.MvPowerSeries.IsRestrictedFamily.Gauss.subringLinearIsometryEquiv`). Over an
ultrametric ring, bounded coefficient maps induce continuous linear maps over the scalar
restricted series, and coefficient equivalences bounded in both directions induce topological
isomorphisms.

## References

* S. Bosch, U. Güntzer, R. Remmert, *Non-Archimedean Analysis*, §5.1.1.
-/

public section

noncomputable section

namespace TauCeti.MvPowerSeries.IsRestrictedFamily

open Filter Finset _root_.MvPowerSeries

variable {σ E F R : Type*} [SeminormedAddCommGroup E] {c : σ → ℝ}

/-- Restricted coefficient families with their Gauss topology at polyradius `c`. The wrapper keeps
this topology separate from the pointwise topology inherited by the algebraic subgroup. -/
structure Gauss (c : σ → ℝ) (E : Type*) [SeminormedAddCommGroup E] where
  /-- Regard an algebraic restricted family as a Gauss-topological family. -/
  ofAddSubgroup ::
  /-- The underlying algebraic restricted family. -/
  toAddSubgroup : IsRestrictedFamily.addSubgroup E c

namespace Gauss

instance : CoeFun (Gauss c E) (fun _ ↦ (σ →₀ ℕ) → E) :=
  ⟨fun a ↦ a.toAddSubgroup⟩

/-- Gauss families are determined by their coefficients. -/
@[ext]
theorem ext {a b : Gauss c E} (h : ∀ t, a t = b t) : a = b := by
  cases a
  cases b
  congr 1
  exact IsRestrictedFamily.ext h

@[simp]
theorem toAddSubgroup_ofAddSubgroup (a : IsRestrictedFamily.addSubgroup E c) :
    (ofAddSubgroup a).toAddSubgroup = a := (rfl)

@[simp]
theorem ofAddSubgroup_toAddSubgroup (a : Gauss c E) :
    ofAddSubgroup a.toAddSubgroup = a := (rfl)

@[simp]
theorem ofAddSubgroup_apply (a : IsRestrictedFamily.addSubgroup E c)
    (t : σ →₀ ℕ) : ofAddSubgroup a t = a.val t := (rfl)

instance : AddCommGroup (Gauss c E) :=
  Equiv.addCommGroup
    { toFun := toAddSubgroup
      invFun := ofAddSubgroup
      left_inv := ofAddSubgroup_toAddSubgroup
      right_inv := toAddSubgroup_ofAddSubgroup }

@[simp]
theorem toAddSubgroup_add (a b : Gauss c E) :
    (a + b).toAddSubgroup = a.toAddSubgroup + b.toAddSubgroup := (rfl)

@[simp]
theorem zero_apply (t : σ →₀ ℕ) : (0 : Gauss c E) t = 0 := (rfl)

@[simp]
theorem neg_apply (a : Gauss c E) (t : σ →₀ ℕ) : (-a) t = -a t := (rfl)

@[simp]
theorem sub_apply (a b : Gauss c E) (t : σ →₀ ℕ) : (a - b) t = a t - b t := (rfl)

theorem add_apply (a b : Gauss c E) (t : σ →₀ ℕ) : (a + b) t = a t + b t := by
  simpa only [AddSubgroup.coe_add, Pi.add_apply] using
    congrArg (fun f : IsRestrictedFamily.addSubgroup E c ↦
      (f : (σ →₀ ℕ) → E) t) (toAddSubgroup_add a b)

/-- The Gauss-topological family and the existing algebraic subgroup have the same addition. -/
def toAddSubgroupAddEquiv :
    Gauss c E ≃+ IsRestrictedFamily.addSubgroup E c where
  toFun := toAddSubgroup
  invFun := ofAddSubgroup
  left_inv := ofAddSubgroup_toAddSubgroup
  right_inv := toAddSubgroup_ofAddSubgroup
  map_add' := toAddSubgroup_add

@[simp]
theorem toAddSubgroupAddEquiv_apply (a : Gauss c E) :
    toAddSubgroupAddEquiv a = a.toAddSubgroup := (rfl)

@[simp]
theorem toAddSubgroupAddEquiv_symm_apply
    (a : IsRestrictedFamily.addSubgroup E c) :
    toAddSubgroupAddEquiv.symm a = ofAddSubgroup a := (rfl)

section Module

variable (R : Type*) [SeminormedRing R] [Module R E] [IsBoundedSMul R E]

instance : Module R (Gauss c E) :=
  (toAddSubgroupAddEquiv (σ := σ) (E := E)).module R

/-- Forgetting the Gauss topology preserves the coefficient-module action. -/
def toAddSubgroupLinearEquiv :
    Gauss c E ≃ₗ[R] IsRestrictedFamily.addSubgroup E c :=
  (toAddSubgroupAddEquiv (σ := σ) (E := E)).linearEquiv R

@[simp]
theorem toAddSubgroupLinearEquiv_apply (a : Gauss c E) :
    toAddSubgroupLinearEquiv R a = a.toAddSubgroup := (rfl)

@[simp]
theorem toAddSubgroupLinearEquiv_symm_apply
    (a : IsRestrictedFamily.addSubgroup E c) :
    (toAddSubgroupLinearEquiv (σ := σ) R).symm a = ofAddSubgroup a := (rfl)

@[simp]
theorem smul_apply (r : R) (a : Gauss c E) (t : σ →₀ ℕ) :
    (r • a) t = r • a t := by
  simpa only [toAddSubgroupLinearEquiv_apply, coe_smul, Pi.smul_apply] using
    congrArg (fun b : IsRestrictedFamily.addSubgroup E c ↦ b.val t)
      ((toAddSubgroupLinearEquiv R).map_smul r a)

/-- Include finite-support coefficient families in the Gauss-topological carrier. -/
noncomputable def ofFinsupp (c : σ → ℝ) : ((σ →₀ ℕ) →₀ E) →ₗ[R] Gauss c E :=
  (toAddSubgroupLinearEquiv R).symm.toLinearMap.comp
    (IsRestrictedFamily.ofFinsupp R c)

@[simp]
theorem ofFinsupp_apply (a : (σ →₀ ℕ) →₀ E) (t : σ →₀ ℕ) :
    ofFinsupp R c a t = a t := by
  simp only [ofFinsupp, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    toAddSubgroupLinearEquiv_symm_apply, coe_ofFinsupp]

variable {R}

/-- A bounded coefficient map induces a linear map of Gauss families. -/
def mapLinearMap {F : Type*} [SeminormedAddCommGroup F] [Module R F]
    [IsBoundedSMul R F] (φ : E →ₗ[R] F) {C : ℝ} (hφ : ∀ e, ‖φ e‖ ≤ C * ‖e‖) :
    Gauss c E →ₗ[R] Gauss c F :=
  (toAddSubgroupLinearEquiv R).symm.toLinearMap.comp
    ((IsRestrictedFamily.mapLinearMap φ hφ).comp (toAddSubgroupLinearEquiv R).toLinearMap)

@[simp]
theorem mapLinearMap_apply {F : Type*} [SeminormedAddCommGroup F] [Module R F]
    [IsBoundedSMul R F] (φ : E →ₗ[R] F) {C : ℝ} (hφ : ∀ e, ‖φ e‖ ≤ C * ‖e‖)
    (a : Gauss c E) (t : σ →₀ ℕ) : mapLinearMap φ hφ a t = φ (a t) := by
  simp [mapLinearMap, IsRestrictedFamily.coe_mapLinearMap]

/-- The coefficient map `LinearMap.id` with any valid bound induces the identity
on Gauss families. -/
@[simp]
theorem mapLinearMap_id {C : ℝ}
    (hC : ∀ e : E, ‖e‖ ≤ C * ‖e‖) :
    mapLinearMap (c := c) (E := E) (LinearMap.id (R := R)) (C := C) hC =
      LinearMap.id := by
  apply LinearMap.ext
  intro a
  apply Gauss.ext
  intro t
  simp only [mapLinearMap_apply, LinearMap.id_apply]

/-- The map on Gauss families induced by `ψ ∘ₗ φ` is the composite of the induced maps,
for any bounds on `ψ`, `φ`, and `ψ ∘ₗ φ`. -/
theorem mapLinearMap_comp {F G : Type*}
    [SeminormedAddCommGroup F] [Module R F] [IsBoundedSMul R F]
    [SeminormedAddCommGroup G] [Module R G] [IsBoundedSMul R G]
    (ψ : F →ₗ[R] G) (φ : E →ₗ[R] F) {C₁ C₂ C₃ : ℝ}
    (hψ : ∀ f, ‖ψ f‖ ≤ C₁ * ‖f‖) (hφ : ∀ e, ‖φ e‖ ≤ C₂ * ‖e‖)
    (hψφ : ∀ e, ‖(ψ ∘ₗ φ) e‖ ≤ C₃ * ‖e‖) :
    mapLinearMap (c := c) (ψ ∘ₗ φ) hψφ = (mapLinearMap ψ hψ).comp (mapLinearMap φ hφ) := by
  apply LinearMap.ext
  intro a
  apply Gauss.ext
  intro t
  simp only [mapLinearMap_apply, LinearMap.comp_apply]

/-- An injective bounded coefficient map `φ` induces an injective map on Gauss families. -/
theorem mapLinearMap_injective {F : Type*} [SeminormedAddCommGroup F] [Module R F]
    [IsBoundedSMul R F] {φ : E →ₗ[R] F} {C : ℝ} (hφ : ∀ e, ‖φ e‖ ≤ C * ‖e‖)
    (hinj : Function.Injective φ) : Function.Injective (mapLinearMap (c := c) φ hφ) := by
  intro a b hab
  apply Gauss.ext
  intro t
  have ht : mapLinearMap φ hφ a t = mapLinearMap φ hφ b t :=
    congrArg (fun s : Gauss c F ↦ s t) hab
  exact hinj (by simpa only [mapLinearMap_apply] using ht)

/-- Forgetting the Gauss topology commutes with a bounded coefficient map. -/
theorem _root_.LinearMap.toAddSubgroup_mapGaussFamily
    {F : Type*} [SeminormedAddCommGroup F] [Module R F]
    [IsBoundedSMul R F] (φ : E →ₗ[R] F) {C : ℝ} (hφ : ∀ e, ‖φ e‖ ≤ C * ‖e‖)
    (a : Gauss c E) :
    (mapLinearMap φ hφ a).toAddSubgroup =
      IsRestrictedFamily.mapLinearMap φ hφ a.toAddSubgroup := by
  apply IsRestrictedFamily.ext
  intro t
  simp [mapLinearMap_apply]

end Module

variable [hc : ∀ i, Fact (0 < c i)]

/-- Restricted families carry the weighted Gauss seminorm. -/
instance instSeminormedAddCommGroup : SeminormedAddCommGroup (Gauss c E) :=
  AddGroupSeminorm.toSeminormedAddCommGroup
    { toFun a := ⨆ t, ‖(a : (σ →₀ ℕ) → E) t‖ * t.prod (c · ^ ·)
      map_zero' := by simp
      add_le' a b := by
        refine ciSup_le fun t ↦ ?_
        calc
          _ ≤ (‖(a : (σ →₀ ℕ) → E) t‖ + ‖(b : (σ →₀ ℕ) → E) t‖) *
              t.prod (c · ^ ·) := mul_le_mul_of_nonneg_right (norm_add_le _ _)
                (prod_pow_pos t).le
          _ ≤ _ := by
            rw [add_mul]
            exact add_le_add
              (le_ciSup
                (isRestrictedFamily_iff.mp
                  (mem_addSubgroup.mp a.toAddSubgroup.property)).bddAbove_range_of_cofinite t)
              (le_ciSup
                (isRestrictedFamily_iff.mp
                  (mem_addSubgroup.mp b.toAddSubgroup.property)).bddAbove_range_of_cofinite t)
      neg' a := by simp }

/-- The norm is the supremum of the weighted coefficient norms. Restrictedness ensures that
this supremum is bounded. -/
theorem norm_eq_iSup (a : Gauss c E) :
    ‖a‖ = ⨆ t, ‖(a : (σ →₀ ℕ) → E) t‖ * t.prod (c · ^ ·) := (rfl)

/-- A weighted coefficient norm is bounded by the Gauss norm of the family. -/
theorem norm_coeff_mul_prod_le (a : Gauss c E) (t : σ →₀ ℕ) :
    ‖(a : (σ →₀ ℕ) → E) t‖ * t.prod (c · ^ ·) ≤ ‖a‖ :=
  le_ciSup (isRestrictedFamily_iff.mp
    (mem_addSubgroup.mp a.toAddSubgroup.property)).bddAbove_range_of_cofinite t

/-- A restricted family attains its Gauss seminorm at some coefficient index. -/
theorem exists_norm_coeff_mul_prod_eq_norm (a : Gauss c E) :
    ∃ t : σ →₀ ℕ, ‖a t‖ * t.prod (c · ^ ·) = ‖a‖ := by
  obtain ⟨t, hmax⟩ :=
    (isRestrictedFamily_iff.mp (mem_addSubgroup.mp a.toAddSubgroup.property)).exists_forall_le_of_le
      (a := 0)
    (mul_nonneg (norm_nonneg (a 0)) (prod_pow_pos (c := c) 0).le)
  have hnorm_le : ‖a‖ ≤ ‖a t‖ * t.prod (c · ^ ·) := by
    rw [norm_eq_iSup]
    exact ciSup_le hmax
  exact ⟨t, (norm_coeff_mul_prod_le a t).antisymm hnorm_le⟩

/-- The indices at which `a` attains its nonzero Gauss seminorm form a finite set.
This set is nonempty by `exists_norm_coeff_mul_prod_eq_norm`. -/
theorem finite_setOf_norm_coeff_mul_prod_eq_norm (a : Gauss c E) (ha : ‖a‖ ≠ 0) :
    {t : σ →₀ ℕ | ‖a t‖ * t.prod (c · ^ ·) = ‖a‖}.Finite := by
  have hpos : 0 < ‖a‖ := lt_of_le_of_ne (norm_nonneg a) ha.symm
  have htendsto : Tendsto (fun t : σ →₀ ℕ ↦ ‖a t‖ * t.prod (c · ^ ·)) cofinite (nhds 0) :=
    isRestrictedFamily_iff.mp (mem_addSubgroup.mp a.toAddSubgroup.property)
  have hfinite : {t : σ →₀ ℕ | ‖a‖ ≤ ‖a t‖ * t.prod (c · ^ ·)}.Finite := by
    simpa only [eventually_cofinite, not_lt] using htendsto.eventually (gt_mem_nhds hpos)
  exact hfinite.subset fun _ ht ↦ ht.ge

/-- The Gauss seminorm is a norm when the coefficient seminorm is a norm. -/
instance instNormedAddCommGroup {F : Type*} [NormedAddCommGroup F] :
    NormedAddCommGroup (Gauss c F) :=
  NormedAddCommGroup.ofSeparation fun a ha ↦ by
    apply ext
    intro t
    have h := norm_coeff_mul_prod_le a t
    rw [ha] at h
    simpa using norm_eq_zero.mp (nonpos_of_mul_nonpos_left h (prod_pow_pos t)
      |>.antisymm (norm_nonneg _))

/-- A bound on the Gauss norm is equivalent to the same bound on every weighted coefficient. -/
theorem norm_le_iff {a : Gauss c E} {B : ℝ} :
    ‖a‖ ≤ B ↔ ∀ t, ‖(a : (σ →₀ ℕ) → E) t‖ * t.prod (c · ^ ·) ≤ B :=
  ⟨fun h t ↦ (norm_coeff_mul_prod_le a t).trans h, fun h ↦ ciSup_le h⟩

/-- A uniform coefficient norm bound gives the same bound for the Gauss seminorm. The constant
`L` may be any real number: if it is negative, all coefficients vanish. -/
theorem norm_le_mul_of_norm_coeff_le [SeminormedAddCommGroup F] {a : Gauss c E}
    {b : Gauss c F} {L : ℝ} (h : ∀ t, ‖a t‖ ≤ L * ‖b t‖) :
    ‖a‖ ≤ L * ‖b‖ := by
  rcases le_or_gt 0 L with hL | hL
  · refine norm_le_iff.mpr fun t ↦ calc
      _ ≤ (L * ‖b t‖) * t.prod (c · ^ ·) :=
        mul_le_mul_of_nonneg_right (h t) (prod_pow_pos t).le
      _ ≤ L * ‖b‖ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (norm_coeff_mul_prod_le b t) hL
  · -- a negative constant forces every coefficient of `a` and `b` to vanish
    have hb t : ‖b t‖ = 0 := by nlinarith [h t, norm_nonneg (a t), norm_nonneg (b t)]
    have ha t : ‖a t‖ = 0 := le_antisymm (by simpa [hb t] using h t) (norm_nonneg _)
    rw [le_antisymm (norm_le_iff.mpr fun t ↦ by simp [hb t]) (norm_nonneg b), mul_zero]
    exact norm_le_iff.mpr fun t ↦ by simp [ha t]

/-- Coefficient projections have bound the inverse of the monomial weight. -/
theorem norm_coeff_le (a : Gauss c E) (t : σ →₀ ℕ) :
    ‖(a : (σ →₀ ℕ) → E) t‖ ≤ (t.prod (c · ^ ·))⁻¹ * ‖a‖ := by
  rw [inv_mul_eq_div, le_div_iff₀ (prod_pow_pos t)]
  exact norm_coeff_mul_prod_le a t

/-- Coefficients are uniformly continuous for the Gauss norm. -/
theorem uniformContinuous_coeff (t : σ →₀ ℕ) :
    UniformContinuous fun a : Gauss c E ↦
      (a : (σ →₀ ℕ) → E) t :=
  AddMonoidHomClass.uniformContinuous_of_bound
    ((Pi.evalAddMonoidHom _ t).comp
      ((IsRestrictedFamily.addSubgroup E c).subtype.comp toAddSubgroupAddEquiv.toAddMonoidHom))
    _ fun a ↦ norm_coeff_le a t

/-- Complete coefficient groups give complete restricted families for the Gauss norm. -/
instance [CompleteSpace E] : CompleteSpace (Gauss c E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun A hA ↦ ?_
  obtain ⟨a, hres, hunif⟩ := exists_weighted_coefficient_limit
    (fun i ↦ (Fact.out : 0 < c i).le) (fun k ↦ (A k : (σ →₀ ℕ) → E))
    (fun k ↦ isRestrictedFamily_iff.mp (mem_addSubgroup.mp (A k).toAddSubgroup.property)) (by
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hA ε hε
      refine ⟨N, fun k hk l hl t ↦ ?_⟩
      have h := norm_coeff_mul_prod_le (A k - A l) t
      rw [sub_apply, ofAddSubgroup_apply] at h
      exact h.trans_lt ((dist_eq_norm _ _).symm.trans_lt (hN k hk l hl)))
  refine ⟨ofAddSubgroup ⟨a, mem_addSubgroup.mpr (isRestrictedFamily_iff.mpr hres)⟩,
    Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hunif (ε / 2) (half_pos hε)
  refine ⟨N, fun k hk ↦ (?_ : _ ≤ ε / 2).trans_lt (half_lt_self hε)⟩
  rw [dist_eq_norm, norm_le_iff]
  intro t
  simpa only [sub_apply, ofAddSubgroup_apply] using hN k hk t

/-- The Gauss norm is ultrametric whenever the coefficient norm is. -/
instance [IsUltrametricDist E] : IsUltrametricDist (Gauss c E) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun a b ↦
    norm_le_iff.mpr fun t ↦ calc
      _ ≤ max ‖(a : (σ →₀ ℕ) → E) t‖ ‖(b : (σ →₀ ℕ) → E) t‖ *
          t.prod (c · ^ ·) := mul_le_mul_of_nonneg_right
            (IsUltrametricDist.norm_add_le_max _ _) (prod_pow_pos t).le
      _ = max (‖(a : (σ →₀ ℕ) → E) t‖ * t.prod (c · ^ ·))
          (‖(b : (σ →₀ ℕ) → E) t‖ * t.prod (c · ^ ·)) :=
            max_mul_of_nonneg _ _ (prod_pow_pos t).le
      _ ≤ _ := max_le_max (norm_coeff_mul_prod_le a t) (norm_coeff_mul_prod_le b t)

section Scalar

variable [SeminormedRing R] [Module R E] [IsBoundedSMul R E]

/-- A single-coefficient family has its weighted coefficient norm. -/
@[simp]
theorem norm_ofFinsupp_single (t : σ →₀ ℕ) (e : E) :
    ‖ofFinsupp R c (Finsupp.single t e)‖ = ‖e‖ * t.prod (c · ^ ·) := by
  classical
  apply le_antisymm
  · apply norm_le_iff.mpr
    intro s
    by_cases h : s = t
    · subst s
      simp
    · simp [h, mul_nonneg (norm_nonneg e) (prod_pow_pos t).le]
  · simpa using norm_coeff_mul_prod_le (ofFinsupp R c (Finsupp.single t e)) t

variable (R) in
/-- **Finite-support truncations converge**: a restricted family is the unconditional sum of its
single coefficients, so its truncations to finite sets of exponents tend to it in the Gauss norm,
at every positive polyradius. -/
theorem hasSum_ofFinsupp_single (a : Gauss c E) :
    HasSum (fun t ↦ ofFinsupp R c (Finsupp.single t (a t))) a := by
  classical
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  -- only finitely many weighted coefficient norms are at least `ε / 2`
  have hF : {t | ε / 2 ≤ ‖a t‖ * t.prod (c · ^ ·)}.Finite := by
    simpa [eventually_cofinite, not_lt] using
      (isRestrictedFamily_iff.mp (mem_addSubgroup.mp a.toAddSubgroup.property)).eventually
        (gt_mem_nhds (half_pos hε))
  refine (eventually_ge_atTop hF.toFinset).mono fun s hs ↦ ?_
  rw [dist_eq_norm']
  refine (norm_le_iff.mpr fun t ↦ ?_).trans_lt (half_lt_self hε)
  by_cases ht : t ∈ s
  · simpa [← map_sum, Finsupp.single_apply, ht] using (half_pos hε).le
  · simpa [← map_sum, Finsupp.single_apply, ht] using
      (not_le.mp fun h ↦ ht (hs (hF.mem_toFinset.mpr h))).le

variable (R) in
/-- **Finite-support families are dense** in the restricted families for the Gauss norm, at every
positive polyradius. -/
theorem denseRange_ofFinsupp : DenseRange (ofFinsupp (σ := σ) (E := E) R c) := by
  classical
  intro a
  exact mem_closure_of_tendsto (hasSum_ofFinsupp_single R a) <|
    .of_forall fun s ↦ ⟨∑ t ∈ s, Finsupp.single t (a t), by simp⟩

/-- Coefficientwise scalar multiplication is bounded for the Gauss norm. -/
instance : IsBoundedSMul R (Gauss c E) :=
  IsBoundedSMul.of_norm_smul_le fun (r : R) (a : Gauss c E) ↦ norm_le_iff.mpr fun t ↦ by
    rw [smul_apply]
    calc
      _ ≤ (‖r‖ * ‖(a : (σ →₀ ℕ) → E) t‖) * t.prod (c · ^ ·) :=
        mul_le_mul_of_nonneg_right (norm_smul_le _ _) (prod_pow_pos t).le
      _ ≤ ‖r‖ * ‖a‖ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (norm_coeff_mul_prod_le a t) (norm_nonneg r)

variable [SeminormedAddCommGroup F] [Module R F] [IsBoundedSMul R F]

/-- A coefficient map bounded by `C` induces a map of restricted families with the same bound. -/
theorem norm_mapLinearMap_le (φ : E →ₗ[R] F) {C : ℝ}
    (hφ : ∀ e, ‖φ e‖ ≤ C * ‖e‖) (a : Gauss c E) :
    ‖mapLinearMap φ hφ a‖ ≤ C * ‖a‖ :=
  norm_le_mul_of_norm_coeff_le fun t ↦ by
    rw [mapLinearMap_apply]
    exact hφ _

/-- The map induced by a bounded coefficient linear map is uniformly continuous. -/
theorem uniformContinuous_mapLinearMap (φ : E →ₗ[R] F) {C : ℝ}
    (hφ : ∀ e, ‖φ e‖ ≤ C * ‖e‖) :
    UniformContinuous (mapLinearMap (c := c) φ hφ) :=
  AddMonoidHomClass.uniformContinuous_of_bound (mapLinearMap (c := c) φ hφ) C
    (norm_mapLinearMap_le φ hφ)

variable (φ : E →ₗ[R] F) {C : ℝ} (hφ : ∀ e, ‖φ e‖ ≤ C * ‖e‖)

/-- Bounded coefficient lifts give Gauss lifts with the same bound. -/
theorem exists_mapLinearMap_eq_and_norm_le {L : ℝ}
    (hlift : ∀ y, ∃ x, φ x = y ∧ ‖x‖ ≤ L * ‖y‖) (b : Gauss c F) :
    ∃ a, mapLinearMap φ hφ a = b ∧ ‖a‖ ≤ L * ‖b‖ := by
  obtain ⟨a, ha, hcoeff⟩ :=
    IsRestrictedFamily.exists_mapLinearMap_eq_and_norm_coeff_le φ hφ hlift b.toAddSubgroup
  refine ⟨ofAddSubgroup a, ?_, norm_le_mul_of_norm_coeff_le hcoeff⟩
  · apply ext
    intro t
    simpa only [mapLinearMap_apply, ofAddSubgroup_apply,
      IsRestrictedFamily.coe_mapLinearMap, Function.comp_apply]
      using congrFun (congrArg Subtype.val ha) t

/-- A bounded coefficient map with uniformly bounded lifts induces an open map of Gauss
families, without completeness assumptions. -/
theorem isOpenMap_mapLinearMap {L : ℝ}
    (hlift : ∀ y, ∃ x, φ x = y ∧ ‖x‖ ≤ L * ‖y‖) :
    IsOpenMap (mapLinearMap (c := c) φ hφ) :=
  TauCeti.isOpenMap_of_exists_norm_le _ (exists_mapLinearMap_eq_and_norm_le φ hφ hlift)

/-- Bounded coefficient maps with uniformly bounded lifts induce quotient maps for the Gauss
topologies at positive real polyradii. -/
theorem isQuotientMap_mapLinearMap {L : ℝ}
    (hlift : ∀ y, ∃ x, φ x = y ∧ ‖x‖ ≤ L * ‖y‖) :
    Topology.IsQuotientMap (mapLinearMap (c := c) φ hφ) := by
  have hcont : Continuous (mapLinearMap (c := c) φ hφ) :=
    (uniformContinuous_mapLinearMap (c := c) φ hφ).continuous
  apply (isOpenMap_mapLinearMap φ hφ hlift).isQuotientMap hcont
  intro b
  obtain ⟨a, ha⟩ := IsRestrictedFamily.mapLinearMap_surjective φ hφ hlift b.toAddSubgroup
  refine ⟨ofAddSubgroup a, ext fun t ↦ ?_⟩
  simpa only [mapLinearMap_apply, ofAddSubgroup_apply,
    IsRestrictedFamily.coe_mapLinearMap, Function.comp_apply]
    using congrFun (congrArg Subtype.val ha) t

end Scalar

/-- Over a normed field, restricted families with normed-space coefficients form a normed space
for the coefficientwise scalar action. -/
instance {K : Type*} [NormedField K] [NormedSpace K E] :
    NormedSpace K (Gauss c E) where
  norm_smul_le := norm_smul_le

section Convolution

variable [NormedRing R] [IsUltrametricDist R] [IsUltrametricDist E]
  [Module R E] [IsBoundedSMul R E]

/-- The scalar restricted series act on Gauss families by convolution. -/
instance : Module (IsRestricted.subring (R := R) c) (Gauss c E) :=
  toAddSubgroupAddEquiv.module _

omit hc in
/-- Forgetting the Gauss topology preserves convolution by a restricted scalar series. -/
@[simp]
theorem toAddSubgroup_isRestrictedSubring_smul (f : IsRestricted.subring (R := R) c)
    (a : Gauss c E) : (f • a).toAddSubgroup = f • a.toAddSubgroup := (rfl)

omit hc in
/-- Bounded coefficient maps commute with convolution by scalar restricted series. -/
@[simp]
theorem _root_.LinearMap.mapGaussFamily_isRestrictedSubring_smul
    {F : Type*} [SeminormedAddCommGroup F]
    [IsUltrametricDist F] [Module R F] [IsBoundedSMul R F]
    (φ : E →ₗ[R] F) {C : ℝ} (hφ : ∀ e, ‖φ e‖ ≤ C * ‖e‖)
    (f : IsRestricted.subring (R := R) c) (a : Gauss c E) :
    mapLinearMap φ hφ (f • a) = f • mapLinearMap φ hφ a := by
  apply toAddSubgroupAddEquiv.injective
  simpa only [toAddSubgroupAddEquiv_apply, LinearMap.toAddSubgroup_mapGaussFamily,
    toAddSubgroup_isRestrictedSubring_smul] using
      IsRestrictedFamily.mapLinearMap_isRestrictedSubring_smul φ hφ f a.toAddSubgroup

/-- Convolution by a scalar restricted series satisfies the Gauss norm inequality. -/
theorem norm_isRestrictedSubring_smul_le (f : IsRestricted.subring (R := R) c)
    (a : Gauss c E) : ‖f • a‖ ≤ ‖f‖ * ‖a‖ := by
  classical
  apply norm_le_iff.mpr
  intro t
  simp only [toAddSubgroup_isRestrictedSubring_smul, coe_isRestrictedSubring_smul,
    convSMul_apply]
  have ht := (prod_pow_pos (c := c) t).le
  calc
    _ ≤ ((Finset.antidiagonal t).sup' (HasAntidiagonal.nonempty_antidiagonal t)
        fun p ↦ ‖_root_.MvPowerSeries.coeff p.1 (f : MvPowerSeries σ R) • (a : (σ →₀ ℕ) → E) p.2‖) *
          t.prod (c · ^ ·) := mul_le_mul_of_nonneg_right
            ((HasAntidiagonal.nonempty_antidiagonal t).norm_sum_le_sup'_norm _) ht
    _ ≤ ‖f‖ * ‖a‖ := by
      rw [Finset.sup'_mul₀ ht]
      apply Finset.sup'_le
      intro p hp
      rw [← mem_antidiagonal.mp hp, prod_pow_add]
      calc
        _ ≤ (‖_root_.MvPowerSeries.coeff p.1 (f : MvPowerSeries σ R)‖ *
            ‖(a : (σ →₀ ℕ) → E) p.2‖) *
            (p.1.prod (c · ^ ·) * p.2.prod (c · ^ ·)) :=
          mul_le_mul_of_nonneg_right (norm_smul_le _ _)
            (mul_nonneg (prod_pow_pos p.1).le (prod_pow_pos p.2).le)
        _ = (‖_root_.MvPowerSeries.coeff p.1 (f : MvPowerSeries σ R)‖ *
            p.1.prod (c · ^ ·)) * (‖(a : (σ →₀ ℕ) → E) p.2‖ *
            p.2.prod (c · ^ ·)) := mul_mul_mul_comm _ _ _ _
        _ ≤ ‖f‖ * ‖a‖ := mul_le_mul
          (_root_.MvPowerSeries.norm_coeff_mul_prod_le f p.1)
          (norm_coeff_mul_prod_le a p.2)
            (mul_nonneg (norm_nonneg _) (prod_pow_pos p.2).le) (norm_nonneg f)

/-- Restricted scalar series act by bounded scalar multiplication on restricted families. -/
instance : IsBoundedSMul (IsRestricted.subring (R := R) c)
    (Gauss c E) :=
  IsBoundedSMul.of_norm_smul_le norm_isRestrictedSubring_smul_le

/-- The existing ring-valued coefficient comparison preserves the Gauss norm. -/
@[simp]
theorem norm_subringLinearEquiv (f : IsRestricted.subring (R := R) c) :
    ‖ofAddSubgroup (IsRestrictedFamily.subringLinearEquiv f)‖ = ‖f‖ := by
  rw [norm_eq_iSup, _root_.MvPowerSeries.norm_eq_gaussNorm, gaussNorm]
  simp only [coe_subringLinearEquiv]

section Comm

variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R]

variable (R) in
/-- The ring-valued coefficient comparison as a linear isometric equivalence between the scalar
restricted series and the Gauss families of their coefficients, at every positive polyradius. -/
def subringLinearIsometryEquiv : IsRestricted.subring (R := R) c ≃ₗᵢ[R] Gauss c R where
  toLinearEquiv := (IsRestrictedFamily.subringLinearEquiv.restrictScalars R).trans
    (toAddSubgroupLinearEquiv R).symm
  norm_map' := norm_subringLinearEquiv

/-- The coefficient isometry sends a restricted series to its family of coefficients. -/
@[simp]
theorem subringLinearIsometryEquiv_apply (f : IsRestricted.subring (R := R) c) (t : σ →₀ ℕ) :
    subringLinearIsometryEquiv R f t = _root_.MvPowerSeries.coeff t (f : MvPowerSeries σ R) := by
  rw [← LinearIsometryEquiv.coe_toLinearEquiv]
  simp only [subringLinearIsometryEquiv, LinearEquiv.trans_apply,
    LinearEquiv.restrictScalars_apply, toAddSubgroupLinearEquiv_symm_apply,
    coe_subringLinearEquiv]

/-- The inverse coefficient isometry sends a Gauss family to the series with those
coefficients. -/
@[simp]
theorem subringLinearIsometryEquiv_symm_apply (a : Gauss c R) (t : σ →₀ ℕ) :
    _root_.MvPowerSeries.coeff t
      ((subringLinearIsometryEquiv R).symm a : MvPowerSeries σ R) = a t := by
  rw [← subringLinearIsometryEquiv_apply, LinearIsometryEquiv.apply_symm_apply]

end Comm

variable [SeminormedAddCommGroup F] [IsUltrametricDist F] [Module R F] [IsBoundedSMul R F]

/-- A coefficient map bounded by `C` induces a continuous linear map of Gauss families over the
scalar restricted series. -/
def mapContinuousLinearMap (φ : E →ₗ[R] F) {C : ℝ} (hφ : ∀ e, ‖φ e‖ ≤ C * ‖e‖) :
    Gauss c E →L[IsRestricted.subring (R := R) c] Gauss c F where
  toFun := mapLinearMap φ hφ
  map_add' := map_add _
  map_smul' := LinearMap.mapGaussFamily_isRestrictedSubring_smul φ hφ
  cont := (uniformContinuous_mapLinearMap φ hφ).continuous

/-- The induced continuous linear map applies the coefficient map coefficientwise. -/
@[simp]
theorem mapContinuousLinearMap_apply (φ : E →ₗ[R] F) {C : ℝ} (hφ : ∀ e, ‖φ e‖ ≤ C * ‖e‖)
    (a : Gauss c E) (t : σ →₀ ℕ) : mapContinuousLinearMap φ hφ a t = φ (a t) :=
  mapLinearMap_apply φ hφ a t

/-- The induced continuous linear map has the underlying function of `mapLinearMap`. -/
theorem coe_mapContinuousLinearMap (φ : E →ₗ[R] F) {C : ℝ} (hφ : ∀ e, ‖φ e‖ ≤ C * ‖e‖) :
    ⇑(mapContinuousLinearMap (c := c) φ hφ) = mapLinearMap φ hφ :=
  (rfl)

/-- The induced continuous linear map is bounded by the coefficient bound. -/
theorem norm_mapContinuousLinearMap_le (φ : E →ₗ[R] F) {C : ℝ} (hφ : ∀ e, ‖φ e‖ ≤ C * ‖e‖)
    (a : Gauss c E) : ‖mapContinuousLinearMap φ hφ a‖ ≤ C * ‖a‖ :=
  norm_mapLinearMap_le φ hφ a

/-- The identity coefficient map induces the identity. -/
@[simp]
theorem mapContinuousLinearMap_id {C : ℝ} (hφ : ∀ e : E, ‖LinearMap.id (R := R) e‖ ≤ C * ‖e‖) :
    mapContinuousLinearMap (c := c) LinearMap.id hφ = .id _ _ := by
  ext a t
  simp

/-- Composite coefficient maps induce the composite continuous linear maps. -/
theorem mapContinuousLinearMap_comp {G : Type*} [SeminormedAddCommGroup G] [IsUltrametricDist G]
    [Module R G] [IsBoundedSMul R G] (ψ : F →ₗ[R] G) (φ : E →ₗ[R] F) {B C D : ℝ}
    (hψ : ∀ f, ‖ψ f‖ ≤ B * ‖f‖) (hφ : ∀ e, ‖φ e‖ ≤ C * ‖e‖)
    (hψφ : ∀ e, ‖(ψ ∘ₗ φ) e‖ ≤ D * ‖e‖) :
    mapContinuousLinearMap (c := c) (ψ ∘ₗ φ) hψφ =
      (mapContinuousLinearMap ψ hψ).comp (mapContinuousLinearMap φ hφ) := by
  ext a t
  simp

/-- The induced continuous linear map sends finitely supported families to finitely supported
families. -/
@[simp]
theorem mapContinuousLinearMap_ofFinsupp (φ : E →ₗ[R] F) {C : ℝ}
    (hφ : ∀ e, ‖φ e‖ ≤ C * ‖e‖) (a : (σ →₀ ℕ) →₀ E) :
    mapContinuousLinearMap φ hφ (ofFinsupp R c a) = ofFinsupp R c (a.mapRange φ φ.map_zero) := by
  ext t
  simp

/-- A coefficient equivalence bounded in both directions induces a topological isomorphism of
Gauss families over the scalar restricted series. -/
def mapContinuousLinearEquiv (e : E ≃ₗ[R] F) {C D : ℝ} (he : ∀ x, ‖e x‖ ≤ C * ‖x‖)
    (he' : ∀ y, ‖e.symm y‖ ≤ D * ‖y‖) :
    Gauss c E ≃L[IsRestricted.subring (R := R) c] Gauss c F :=
  .ofContinuousLinearMap (mapContinuousLinearMap e.toLinearMap he)
    (mapContinuousLinearMap e.symm.toLinearMap he')
    (ContinuousLinearMap.ext fun b ↦ ext fun t ↦ by simp)
    (ContinuousLinearMap.ext fun a ↦ ext fun t ↦ by simp)

/-- The induced isomorphism applies the coefficient equivalence coefficientwise. -/
@[simp]
theorem mapContinuousLinearEquiv_apply (e : E ≃ₗ[R] F) {C D : ℝ}
    (he : ∀ x, ‖e x‖ ≤ C * ‖x‖) (he' : ∀ y, ‖e.symm y‖ ≤ D * ‖y‖)
    (a : Gauss c E) (t : σ →₀ ℕ) : mapContinuousLinearEquiv e he he' a t = e (a t) :=
  mapLinearMap_apply _ he a t

/-- The inverse of the induced isomorphism applies the inverse equivalence coefficientwise. -/
@[simp]
theorem mapContinuousLinearEquiv_symm_apply (e : E ≃ₗ[R] F) {C D : ℝ}
    (he : ∀ x, ‖e x‖ ≤ C * ‖x‖) (he' : ∀ y, ‖e.symm y‖ ≤ D * ‖y‖)
    (b : Gauss c F) (t : σ →₀ ℕ) :
    (mapContinuousLinearEquiv e he he').symm b t = e.symm (b t) :=
  mapLinearMap_apply _ he' b t

/-- The induced isomorphism, as a continuous linear map, is the induced continuous linear map. -/
@[simp]
theorem toContinuousLinearMap_mapContinuousLinearEquiv (e : E ≃ₗ[R] F) {C D : ℝ}
    (he : ∀ x, ‖e x‖ ≤ C * ‖x‖) (he' : ∀ y, ‖e.symm y‖ ≤ D * ‖y‖) :
    (mapContinuousLinearEquiv (c := c) e he he' : Gauss c E →L[IsRestricted.subring (R := R) c]
      Gauss c F) = mapContinuousLinearMap e.toLinearMap he :=
  (rfl)

/-- The inverse of the induced isomorphism is induced by the inverse equivalence. -/
theorem mapContinuousLinearEquiv_symm (e : E ≃ₗ[R] F) {C D : ℝ}
    (he : ∀ x, ‖e x‖ ≤ C * ‖x‖) (he' : ∀ y, ‖e.symm y‖ ≤ D * ‖y‖) :
    (mapContinuousLinearEquiv (c := c) e he he').symm = mapContinuousLinearEquiv e.symm he' he :=
  (rfl)

/-- The induced isomorphism is bounded by the coefficient bound. -/
theorem norm_mapContinuousLinearEquiv_le (e : E ≃ₗ[R] F) {C D : ℝ}
    (he : ∀ x, ‖e x‖ ≤ C * ‖x‖) (he' : ∀ y, ‖e.symm y‖ ≤ D * ‖y‖) (a : Gauss c E) :
    ‖mapContinuousLinearEquiv e he he' a‖ ≤ C * ‖a‖ :=
  norm_mapLinearMap_le _ he a

/-- The identity coefficient equivalence induces the identity. -/
@[simp]
theorem mapContinuousLinearEquiv_refl {C D : ℝ}
    (he : ∀ x : E, ‖LinearEquiv.refl R E x‖ ≤ C * ‖x‖)
    (he' : ∀ y : E, ‖(LinearEquiv.refl R E).symm y‖ ≤ D * ‖y‖) :
    mapContinuousLinearEquiv (c := c) (.refl R E) he he' = .refl _ _ := by
  ext a t
  simp

/-- Composite coefficient equivalences induce the composite isomorphisms. -/
theorem mapContinuousLinearEquiv_trans {G : Type*} [SeminormedAddCommGroup G]
    [IsUltrametricDist G] [Module R G] [IsBoundedSMul R G] (e : E ≃ₗ[R] F) (f : F ≃ₗ[R] G)
    {C D C' D' C'' D'' : ℝ} (he : ∀ x, ‖e x‖ ≤ C * ‖x‖) (he' : ∀ y, ‖e.symm y‖ ≤ D * ‖y‖)
    (hf : ∀ x, ‖f x‖ ≤ C' * ‖x‖) (hf' : ∀ y, ‖f.symm y‖ ≤ D' * ‖y‖)
    (hef : ∀ x, ‖e.trans f x‖ ≤ C'' * ‖x‖) (hef' : ∀ y, ‖(e.trans f).symm y‖ ≤ D'' * ‖y‖) :
    mapContinuousLinearEquiv (c := c) (e.trans f) hef hef' =
      (mapContinuousLinearEquiv e he he').trans (mapContinuousLinearEquiv f hf hf') := by
  ext a t
  simp

/-- The induced isomorphism sends finitely supported families to finitely supported families. -/
@[simp]
theorem mapContinuousLinearEquiv_ofFinsupp (e : E ≃ₗ[R] F) {C D : ℝ}
    (he : ∀ x, ‖e x‖ ≤ C * ‖x‖) (he' : ∀ y, ‖e.symm y‖ ≤ D * ‖y‖) (a : (σ →₀ ℕ) →₀ E) :
    mapContinuousLinearEquiv e he he' (ofFinsupp R c a) =
      ofFinsupp R c (a.mapRange e e.map_zero) := by
  ext t
  simp

end Convolution

end Gauss
end TauCeti.MvPowerSeries.IsRestrictedFamily
