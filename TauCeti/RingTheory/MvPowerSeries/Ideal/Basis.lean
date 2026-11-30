/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import TauCeti.RingTheory.MvPowerSeries.Basic
public import TauCeti.RingTheory.MvPowerSeries.Substitution

/-!
# Coordinate series with respect to a basis of an ideal

Given a `k`-basis `b` of an ideal `I ≤ A`, a multivariate formal power series
`f : MvPowerSeries σ A` with all coefficients in `I` decomposes coefficientwise into coordinate
series `MvPowerSeries.basisComp b hf i : MvPowerSeries σ k`, whose `d`-th coefficient is the
`i`-th `b`-coordinate of `coeff d f`.

When the `k`-module structure on `I` is compatible with a ring homomorphism `π : A →+* k`
(`∀ a y, ((π a • y : I) : A) = a * y.val`), `MvPowerSeries.basisComp` commutes with substitution
(`MvPowerSeries.basisComp_subst`) without requiring surjectivity of `π` or finiteness of the
basis, and for finite bases and surjective `π`, `f` reconstructs as
`∑ i, (b i : A) • liftOfSurjective hπ (basisComp b hf i)`
(`MvPowerSeries.eq_sum_smul_liftOfSurjective`).

## Main definitions

* `MvPowerSeries.basisComp`: the `i`-th basis component power series of `f` with coefficients in
  `I`.

## Main results

* `MvPowerSeries.coeff_basisComp`: coefficients of `basisComp b hf i`.
* `MvPowerSeries.constantCoeff_basisComp`: constant coefficient of `basisComp b hf i`.
* `MvPowerSeries.basisComp_congr`: independence of the membership proof and congruence in `f`.
* `MvPowerSeries.basisComp_add`: additivity of `basisComp`.
* `MvPowerSeries.eq_sum_smul_liftOfSurjective`: decomposition of `f` over lifted coordinate series.
* `MvPowerSeries.basisComp_eq_map_of_eq_sum_smul`: components of an explicit `b`-linear
  combination.
* `MvPowerSeries.map_eq_of_sum_smul_eq`, `MvPowerSeries.sum_smul_eq_of_map_eq`: linear
  independence criterion over `MvPowerSeries.map π`.
* `MvPowerSeries.basisComp_subst`: compatibility of `basisComp` with power series substitution.
-/

public section

namespace MvPowerSeries

variable {σ A k ι : Type*}

/-- Given a `k`-basis `b` of an ideal `I ≤ A` and a power series `f : MvPowerSeries σ A` with all
coefficients in `I`, the `i`-th coordinate series `basisComp b hf i : MvPowerSeries σ k` has `d`-th
coefficient equal to the `i`-th coordinate of `coeff d f` in `b`. -/
noncomputable def basisComp [Semiring A] [Semiring k] {I : Ideal A} [Module k I]
    (b : Module.Basis ι k I) {f : MvPowerSeries σ A} (hf : ∀ d, coeff d f ∈ I) (i : ι) :
    MvPowerSeries σ k :=
  fun d ↦ b.coord i ⟨coeff d f, hf d⟩

/-- The coefficients of `basisComp b hf i` are the `b`-coordinates of the coefficients of `f`. -/
@[simp]
theorem coeff_basisComp [Semiring A] [Semiring k] {I : Ideal A} [Module k I]
    (b : Module.Basis ι k I) {f : MvPowerSeries σ A} (hf : ∀ d, coeff d f ∈ I) (i : ι)
    (d : σ →₀ ℕ) :
    coeff d (basisComp b hf i) = b.coord i ⟨coeff d f, hf d⟩ := by
  rfl

/-- The constant coefficient of `basisComp b hf i` is the `i`-th basis coordinate of the constant
coefficient of `f` in `I`. -/
@[simp]
theorem constantCoeff_basisComp [Semiring A] [Semiring k] {I : Ideal A} [Module k I]
    (b : Module.Basis ι k I) {f : MvPowerSeries σ A} (hf : ∀ d, coeff d f ∈ I) (i : ι) :
    constantCoeff (basisComp b hf i) = b.coord i ⟨constantCoeff f, by simpa using hf 0⟩ := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_basisComp]
  congr 2

/-- `basisComp` is independent of the coefficientwise ideal-membership proof and respects equality
of series. -/
theorem basisComp_congr [Semiring A] [Semiring k] {I : Ideal A} [Module k I]
    (b : Module.Basis ι k I) {f₁ f₂ : MvPowerSeries σ A} {hf₁ : ∀ d, coeff d f₁ ∈ I}
    {hf₂ : ∀ d, coeff d f₂ ∈ I} (h : f₁ = f₂) (i : ι) :
    basisComp b hf₁ i = basisComp b hf₂ i := by
  subst h; rfl

/-- `basisComp` commutes with addition of power series with coefficients in `I`. -/
theorem basisComp_add [Semiring A] [Semiring k] {I : Ideal A} [Module k I]
    (b : Module.Basis ι k I) {f g : MvPowerSeries σ A} (hf : ∀ d, coeff d f ∈ I)
    (hg : ∀ d, coeff d g ∈ I) (i : ι) :
    basisComp b (f := f + g) (fun d ↦ by rw [map_add]; exact I.add_mem (hf d) (hg d)) i =
      basisComp b hf i + basisComp b hg i := by
  ext d
  have hadd : (⟨coeff d (f + g), by rw [map_add]; exact I.add_mem (hf d) (hg d)⟩ : I) =
      ⟨coeff d f, hf d⟩ + ⟨coeff d g, hg d⟩ := Subtype.ext (map_add _ f g)
  rw [map_add, coeff_basisComp, coeff_basisComp, coeff_basisComp, hadd, map_add]

/-- A power series with coefficients in `I` decomposes as
`∑ i, (b i : A) • liftOfSurjective hπ (basisComp b hf i)` when the `k`-module structure on `I` is
compatible with `π : A →+* k`. -/
theorem eq_sum_smul_liftOfSurjective [CommSemiring A] [Semiring k] {π : A →+* k}
    (hπ : Function.Surjective π) {I : Ideal A} [Module k I]
    (hsmul : ∀ (a : A) (y : I), ((π a • y : I) : A) = a * y.val) [Fintype ι]
    (b : Module.Basis ι k I) {f : MvPowerSeries σ A} (hf : ∀ d, coeff d f ∈ I) :
    f = ∑ i, (b i : A) • liftOfSurjective hπ (basisComp b hf i) := by
  ext d
  have hrepr : coeff d f = ∑ i, ((b.repr ⟨coeff d f, hf d⟩ i • b i : I) : A) := by
    simpa only [Submodule.coe_sum] using (congrArg Subtype.val (b.sum_repr ⟨coeff d f, hf d⟩)).symm
  rw [hrepr, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [coeff_smul, mul_comm, ← hsmul, ← coeff_map, map_liftOfSurjective,
      coeff_basisComp, Module.Basis.coord_apply]

/-- If `f = ∑ j, (b j : A) • gA j`, then the `i`-th basis component of `f` is
`MvPowerSeries.map π (gA i)`. -/
theorem basisComp_eq_map_of_eq_sum_smul [CommSemiring A] [Semiring k] {π : A →+* k}
    {I : Ideal A} [Module k I] (hsmul : ∀ (a : A) (y : I), ((π a • y : I) : A) = a * y.val)
    [Fintype ι] (b : Module.Basis ι k I) {f : MvPowerSeries σ A} (hf : ∀ d, coeff d f ∈ I)
    (gA : ι → MvPowerSeries σ A) (hsum : f = ∑ j, (b j : A) • gA j) (i : ι) :
    basisComp b hf i = MvPowerSeries.map π (gA i) := by
  ext d
  have hmem : (⟨coeff d f, hf d⟩ : I) = ∑ j, π (coeff d (gA j)) • b j := Subtype.ext <| by
    rw [Subtype.coe_mk, hsum, map_sum, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [coeff_smul, mul_comm, hsmul]
  rw [coeff_basisComp, coeff_map, hmem, Module.Basis.coord_apply]
  exact congrFun (b.repr_sum_self (fun j ↦ π (coeff d (gA j)))) i

/-- Linear independence of `b` descends to `MvPowerSeries.map π`: an equality
`∑ j, (b j : A) • gA j = ∑ j, (b j : A) • hA j` forces `map π (gA i) = map π (hA i)` for every
`i`. -/
theorem map_eq_of_sum_smul_eq [CommSemiring A] [Semiring k] {π : A →+* k} {I : Ideal A}
    [Module k I] (hsmul : ∀ (a : A) (y : I), ((π a • y : I) : A) = a * y.val) [Fintype ι]
    (b : Module.Basis ι k I) {gA hA : ι → MvPowerSeries σ A}
    (heq : ∑ j, (b j : A) • gA j = ∑ j, (b j : A) • hA j) (i : ι) :
    MvPowerSeries.map π (gA i) = MvPowerSeries.map π (hA i) := by
  have hmem (d : σ →₀ ℕ) : coeff d (∑ j, (b j : A) • gA j) ∈ I := by
    rw [map_sum]
    exact Ideal.sum_mem _ fun j _ ↦ by
      rw [coeff_smul]; exact I.mul_mem_right _ (b j).property
  rw [← basisComp_eq_map_of_eq_sum_smul hsmul b hmem gA rfl i,
    basisComp_eq_map_of_eq_sum_smul hsmul b hmem hA heq i]

/-- Conversely, if `MvPowerSeries.map π (gA i) = MvPowerSeries.map π (hA i)` for every `i`, then
`∑ j, (v j : A) • gA j = ∑ j, (v j : A) • hA j` for any `v : ι → I`. -/
theorem sum_smul_eq_of_map_eq [CommSemiring A] [Semiring k] {π : A →+* k} {I : Ideal A}
    [Module k I] (hsmul : ∀ (a : A) (y : I), ((π a • y : I) : A) = a * y.val) [Fintype ι]
    (v : ι → I) {gA hA : ι → MvPowerSeries σ A}
    (hmap : ∀ i, MvPowerSeries.map π (gA i) = MvPowerSeries.map π (hA i)) :
    ∑ j, (v j : A) • gA j = ∑ j, (v j : A) • hA j := by
  ext d; rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hd : π (coeff d (gA j)) = π (coeff d (hA j)) := by
    simpa [coeff_map] using congrArg (coeff d) (hmap j)
  rw [coeff_smul, coeff_smul, mul_comm (v j : A), mul_comm (v j : A),
    ← hsmul, ← hsmul, hd]

/-- `basisComp` commutes with substitution: the `i`-th basis component of `f.subst a` is the
`i`-th basis component of `f` substituted with `fun s ↦ MvPowerSeries.map π (a s)`. -/
theorem basisComp_subst {τ : Type*} [CommRing A] [CommRing k] {π : A →+* k}
    {I : Ideal A} [Module k I]
    (hsmul : ∀ (a : A) (y : I), ((π a • y : I) : A) = a * y.val)
    (b : Module.Basis ι k I) {f : MvPowerSeries σ A} (hf : ∀ d, coeff d f ∈ I)
    {a : σ → MvPowerSeries τ A} (ha : HasSubst a) (i : ι) :
    basisComp b (coeff_subst_mem_of_coeff_mem ha hf) i =
      (basisComp b hf i).subst (fun s ↦ MvPowerSeries.map π (a s)) := by
  classical
  ext e
  have hfin := coeff_subst_finite ha f e
  set s := hfin.toFinset
  have hterm (d : σ →₀ ℕ) :
      coeff d (basisComp b hf i) •
          coeff e (d.prod fun u m ↦ (MvPowerSeries.map π (a u)) ^ m) =
        b.coord i (π (coeff e (d.prod fun u m ↦ a u ^ m)) • ⟨coeff d f, hf d⟩) := by
    have hprod :
        d.prod (fun u m ↦ (MvPowerSeries.map π (a u)) ^ m) =
          MvPowerSeries.map π (d.prod fun u m ↦ a u ^ m) := by
      rw [map_finsuppProd]; simp [map_pow]
    rw [hprod, coeff_map, coeff_basisComp, smul_eq_mul, mul_comm, map_smul, smul_eq_mul]
  have hsup₁ :
      (fun d ↦ coeff d f • coeff e (d.prod fun u m ↦ a u ^ m)).support ⊆ s :=
    fun _ hd ↦ (Finset.mem_coe.trans (Set.Finite.mem_toFinset hfin)).mpr hd
  have hsup₂ :
      (fun d ↦ coeff d (basisComp b hf i) •
        coeff e (d.prod fun u m ↦ (MvPowerSeries.map π (a u)) ^ m)).support ⊆ s := by
    intro d hd
    rw [Function.mem_support, hterm] at hd
    refine (Finset.mem_coe.trans (Set.Finite.mem_toFinset hfin)).mpr ?_
    rw [Function.mem_support]
    intro h0
    apply hd
    have hzero : π (coeff e (d.prod fun u m ↦ a u ^ m)) • (⟨coeff d f, hf d⟩ : I) = 0 :=
      Subtype.ext (by rw [hsmul, mul_comm, ← smul_eq_mul, h0, Submodule.coe_zero])
    rw [hzero, map_zero]
  have hsum : coeff e (f.subst a) = ∑ d ∈ s, coeff d f • coeff e (d.prod fun u m ↦ a u ^ m) := by
    rw [coeff_subst ha, finsum_eq_sum_of_support_subset _ hsup₁]
  have hmem :
      (⟨coeff e (f.subst a), coeff_subst_mem_of_coeff_mem ha hf e⟩ : I) =
        ∑ d ∈ s, π (coeff e (d.prod fun u m ↦ a u ^ m)) • ⟨coeff d f, hf d⟩ :=
    Subtype.ext <| by
      rw [Submodule.coe_mk, hsum, Submodule.coe_sum]
      exact Finset.sum_congr rfl fun d _ ↦ by rw [hsmul, mul_comm, smul_eq_mul]
  rw [coeff_basisComp, hmem, map_sum, coeff_subst (ha.map π),
    finsum_eq_sum_of_support_subset _ hsup₂]
  exact Finset.sum_congr rfl fun d _ ↦ (hterm d).symm

end MvPowerSeries
