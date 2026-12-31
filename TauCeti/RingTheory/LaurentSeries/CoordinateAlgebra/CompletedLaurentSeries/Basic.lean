/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.CoordinateAlgebra.Basic
public import TauCeti.RingTheory.LaurentSeries.Derivative
import TauCeti.RingTheory.LaurentSeries.Multiplication
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Completed Laurent series over the coordinate algebra of Laurent tuples

Let `A = lim_N A_N` be the coordinate algebra `TauCeti.LaurentCoordinateAlgebra ι k` of `ι`-tuples
of Laurent series over `k`, the inverse limit of the polynomial algebras `A_N` in the coordinates
`q_(i,j)` with `j ≥ -N`. A family of Laurent series which varies algebraically over the ind-affine
space of such tuples has Laurent series with coefficients in `A_N` over the `N`-th stage, but the
order of their poles may grow with `N`. It is an element of the **completed Laurent series**
`lim_N A_N((t))`, which strictly contain `A((t))` when `ι` is nonempty and `k` is nontrivial. For
example, the universal tuple `q_i = ∑ⱼ q_(i,j) tʲ` has infinitely many terms of negative exponent.

This file constructs the ring `TauCeti.LaurentCoordinateAlgebra.CompletedLaurentSeries ι k` as this
inverse limit. Its elements are the series `∑ⱼ aⱼ tʲ` with `aⱼ` in `A` and `aⱼ → 0` as `j → -∞`,
multiplied by the convergent convolution products of the coefficients. It is a differential algebra
over `A` with the derivative `d/dt`.

A character `χ : A → R` which factors through a stage, that is, which is continuous for the discrete
topology of `R`, specialises completed Laurent series to Laurent series over `R`, by applying `χ` to
the coefficients. This is a homomorphism of differential algebras, natural in `R`. Specialisation
along the evaluation at a tuple `q` sends the universal tuple to `q`.

The topology of the completed Laurent series, and their description as the completed tensor product
`k((t)) ⊗^! A`, are in the files `Topology` and `Tensor` of this directory.

## Main definitions

* `TauCeti.LaurentCoordinateAlgebra.CompletedLaurentSeries`: the ring `lim_N A_N((t))`.

The following are in the namespace `TauCeti.LaurentCoordinateAlgebra.CompletedLaurentSeries`.

* `proj`, `ofProj`: the projections to the stages, and the series with given projections.
* `coeff`, `ofCoeff`: the coefficients, and the series with given coefficients.
* `ofLaurentSeries`: the inclusion of the Laurent series over `k`.
* `derivative`: the derivative `d/dt`, as a derivation over `A`.
* `universalTuple`: the universal tuple of Laurent series.
* `mapCoeff`: specialisation along a character of `A` which factors through a stage.

## Main results

* `isRingTowerLimit_proj`: the ring is the limit of the tower of the rings `A_N((t))`.
* `tendsto_coeff_atBot`: the coefficients tend to zero as the exponent tends to `-∞`.
* `hasSum_coeff_mul`: the coefficients of a product.
* `coeff_neg_one_derivative`, `coeff_neg_one_mul_derivative`: the residue, that is the coefficient
  of `t⁻¹`, vanishes on derivatives and satisfies integration by parts.
* `coeff_iterate_derivative`, `iterate_derivative_ofLaurentSeries_single`: iterated derivatives.
* `eq_zero_of_forall_sum_mul_iterate_derivative_single`: a differential operator with coefficients
  in the ring vanishes if it kills the monomials `tᵐ` for the orders `m` of its terms and `k` is
  torsion-free as an abelian group.
* `mapCoeff_derivative`, `mapCoeff_comp`: specialisation commutes with the derivatives and is
  natural in the algebra of values.
* `mapCoeff_eval_universalTuple`: every tuple of Laurent series with bounded poles is a
  specialisation of the universal tuple.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), Corollary 1.3.2, for the
  ind-scheme of opers on the punctured disc.
-/

public section

noncomputable section

open Filter HahnSeries Topology
open scoped LaurentSeries

namespace TauCeti.LaurentCoordinateAlgebra

-- The coefficientwise `k`-algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

variable (ι k : Type*) [CommRing k]

/-- The compatible sequences of Laurent series `x_N ∈ A_N((t))` over the stages, those with `x_N`
the coefficientwise restriction of `x_(N+1)` for every `N`, as a subalgebra of `∀ N, A_N((t))`. -/
private def compatibleLaurentSubalgebra : Subalgebra k (∀ N : ℕ, (Stage ι k N)⸨X⸩) :=
  { (ringTowerLimit fun N ↦
      (mapAlgHom (stageRestrict (ι := ι) (k := k) N.le_succ)).toRingHom) with
    algebraMap_mem' r := mem_ringTowerLimit.2 fun N ↦
      (mapAlgHom (stageRestrict (ι := ι) (k := k) N.le_succ)).commutes r }

/-- **Completed Laurent series** over the coordinate algebra `A = lim_N A_N`: the inverse limit
`lim_N A_N((t))` of the Laurent series over the stages. -/
def CompletedLaurentSeries : Type _ :=
  compatibleLaurentSubalgebra ι k

namespace CompletedLaurentSeries

local notation "𝒜" => LaurentCoordinateAlgebra ι k
local notation "ℱ" => CompletedLaurentSeries ι k

@[no_expose] instance : CommRing ℱ :=
  inferInstanceAs (CommRing (compatibleLaurentSubalgebra ι k))

@[no_expose] instance : Algebra k ℱ :=
  inferInstanceAs (Algebra k (compatibleLaurentSubalgebra ι k))

variable {ι k}

/-! ### The projections to the stages -/

/-- The projection `lim_N A_N((t)) → A_N((t))` to the stage `N`. -/
def proj (N : ℕ) : ℱ →ₐ[k] (Stage ι k N)⸨X⸩ :=
  (Pi.evalAlgHom k (fun N ↦ (Stage ι k N)⸨X⸩) N).comp (compatibleLaurentSubalgebra ι k).val

variable (ι k) in
/-- Completed Laurent series, with their projections, are the limit of the tower of the Laurent
series over the stages. -/
theorem isRingTowerLimit_proj :
    IsRingTowerLimit
      (fun N ↦ (mapAlgHom (stageRestrict (ι := ι) (k := k) N.le_succ)).toRingHom)
      fun N ↦ (proj (ι := ι) (k := k) N).toRingHom := by
  -- The ring is, by definition, the ring `ringTowerLimit` of this tower.
  have h : (fun N ↦ (proj (ι := ι) (k := k) N).toRingHom) = ringTowerLimit.π _ :=
    funext fun N ↦ RingHom.ext fun x ↦ (ringTowerLimit.π_apply _ N x).symm
  exact h ▸ isRingTowerLimit_ringTowerLimit _

/-- A completed Laurent series is determined by its projections to the stages. -/
theorem ext_proj {x y : ℱ} (h : ∀ N, proj N x = proj N y) : x = y :=
  (isRingTowerLimit_proj ι k).ext h

/-- The projections are compatible with the restrictions between stages. -/
@[simp]
theorem mapAlgHom_stageRestrict_proj {N M : ℕ} (h : N ≤ M) (x : ℱ) :
    mapAlgHom (stageRestrict h) (proj M x) = proj N x := by
  induction M, h using Nat.le_induction with
  | base => simp
  | succ M hNM ih =>
    rw [← ih, ← stageRestrict_comp_stageRestrict hNM M.le_succ, mapAlgHom_comp, AlgHom.comp_apply]
    exact congrArg _ ((isRingTowerLimit_proj ι k).τ_π M x)

/-- The completed Laurent series with given compatible projections to the stages. -/
def ofProj (x : ∀ N : ℕ, (Stage ι k N)⸨X⸩)
    (hx : ∀ N, mapAlgHom (stageRestrict N.le_succ) (x (N + 1)) = x N) : ℱ :=
  (isRingTowerLimit_proj ι k).lift x hx

/-- The projections of the series with given projections are the given ones. -/
@[simp]
theorem proj_ofProj (x : ∀ N : ℕ, (Stage ι k N)⸨X⸩)
    (hx : ∀ N, mapAlgHom (stageRestrict N.le_succ) (x (N + 1)) = x N) (N : ℕ) :
    proj N (ofProj x hx) = x N :=
  (isRingTowerLimit_proj ι k).π_lift x hx N

/-- Every completed Laurent series is the series with its own projections. -/
@[simp]
theorem ofProj_proj (x : ℱ) :
    ofProj (fun N ↦ proj N x) (fun N ↦ mapAlgHom_stageRestrict_proj N.le_succ x) = x :=
  ext_proj fun N ↦ proj_ofProj _ _ N

/-! ### Constants and coefficients -/

/-- Completed Laurent series form an algebra over the coordinate algebra, by the constant series. -/
instance : Algebra 𝒜 ℱ :=
  ((isRingTowerLimit_proj ι k).liftRingHom
    (fun N ↦ (HahnSeries.C (Γ := ℤ)).comp (LaurentCoordinateAlgebra.proj N).toRingHom) fun N ↦
      RingHom.ext fun a ↦ by simp).toAlgebra

/-- The projections of a constant series are constant. -/
@[simp]
theorem proj_algebraMap (N : ℕ) (a : 𝒜) :
    proj N (algebraMap 𝒜 ℱ a) = HahnSeries.C (LaurentCoordinateAlgebra.proj N a) :=
  (isRingTowerLimit_proj ι k).π_liftRingHom _ _ N a

-- The priority puts this rule before the generic `map_smul`, which would start a long search for an
-- action of the coordinate algebra on `A_N((t))`.
/-- Scalar multiplication is multiplication by a constant in every stage. -/
@[simp high]
theorem proj_smul (N : ℕ) (a : 𝒜) (x : ℱ) :
    proj N (a • x) = HahnSeries.C (LaurentCoordinateAlgebra.proj N a) * proj N x := by
  rw [Algebra.smul_def, map_mul, proj_algebraMap]

instance : IsScalarTower k 𝒜 ℱ :=
  .of_algebraMap_eq fun r ↦ ext_proj fun N ↦ by
    rw [proj_algebraMap, AlgHom.commutes, AlgHom.commutes, HahnSeries.algebraMap_apply]

/-- The coefficient of `tʲ` of a completed Laurent series, an element of the coordinate algebra:
its image in the stage `N` is the coefficient of `tʲ` of the projection to `A_N((t))`. -/
def coeff (j : ℤ) : ℱ →ₗ[𝒜] 𝒜 where
  toFun x := ⟨fun N ↦ (proj N x).coeff j, mem_compatibleSubalgebra.2 fun N ↦ by
    rw [← coeff_mapAlgHom, mapAlgHom_stageRestrict_proj]⟩
  map_add' x y := LaurentCoordinateAlgebra.ext fun N ↦ by simp [LaurentCoordinateAlgebra.proj_apply]
  map_smul' a x := LaurentCoordinateAlgebra.ext fun N ↦ by
    simp [LaurentCoordinateAlgebra.proj_apply, proj_smul]

/-- The image in the stage `N` of a coefficient is the coefficient of the projection. -/
@[simp]
theorem proj_coeff (N : ℕ) (j : ℤ) (x : ℱ) :
    LaurentCoordinateAlgebra.proj N (coeff j x) = (proj N x).coeff j := by
  rw [LaurentCoordinateAlgebra.proj_apply, coeff, LinearMap.coe_mk, AddHom.coe_mk]

/-- A completed Laurent series is determined by its coefficients. -/
@[ext]
theorem ext {x y : ℱ} (h : ∀ j, coeff j x = coeff j y) : x = y :=
  ext_proj fun N ↦ HahnSeries.ext <| funext fun j ↦ by rw [← proj_coeff, h, proj_coeff]

/-- The coefficients of a completed Laurent series tend to zero as the exponent tends to `-∞`. -/
theorem tendsto_coeff_atBot (x : ℱ) : Tendsto (coeff · x) atBot (𝓝 0) :=
  tendsto_nhds_iff.2 fun N ↦ by
    filter_upwards [eventually_lt_atBot (proj N x).order] with j hj
    rw [proj_coeff, HahnSeries.coeff_eq_zero_of_lt_order hj, map_zero]

/-- The completed Laurent series `∑ⱼ aⱼ tʲ` with given coefficients `aⱼ`, tending to zero as
`j → -∞`. -/
def ofCoeff (a : ℤ → 𝒜) (ha : Tendsto a atBot (𝓝 0)) : ℱ :=
  ofProj
    (fun N ↦ HahnSeries.ofSuppBddBelow (fun j ↦ LaurentCoordinateAlgebra.proj N (a j)) <| by
      obtain ⟨b, hb⟩ := eventually_atBot.1 (tendsto_nhds_iff.1 ha N)
      exact ⟨b, fun j hj ↦ le_of_not_ge fun h ↦ hj (by simpa using hb j h)⟩)
    fun N ↦ HahnSeries.ext <| funext fun j ↦ by simp

/-- The coefficients of the series with given coefficients are the given ones. -/
@[simp]
theorem coeff_ofCoeff (a : ℤ → 𝒜) (ha : Tendsto a atBot (𝓝 0)) (j : ℤ) :
    coeff j (ofCoeff a ha) = a j :=
  LaurentCoordinateAlgebra.ext fun N ↦ by
    rw [proj_coeff, ofCoeff, proj_ofProj, HahnSeries.coeff_ofSuppBddBelow]

/-- Every completed Laurent series is the series with its own coefficients. -/
@[simp]
theorem ofCoeff_coeff (x : ℱ) : ofCoeff (coeff · x) (tendsto_coeff_atBot x) = x :=
  ext fun j ↦ coeff_ofCoeff _ _ j

/-- A constant series has its only nonzero coefficient at the exponent `0`. -/
@[simp]
theorem coeff_algebraMap (a : 𝒜) (j : ℤ) :
    coeff j (algebraMap 𝒜 ℱ a) = if j = 0 then a else 0 :=
  LaurentCoordinateAlgebra.ext fun N ↦ by
    rw [proj_coeff, proj_algebraMap, HahnSeries.C_apply, HahnSeries.coeff_single]
    split_ifs <;> simp_all

/-- The series `1` has its only nonzero coefficient at the exponent `0`. -/
@[simp]
theorem coeff_one (j : ℤ) : coeff j (1 : ℱ) = if j = 0 then 1 else 0 := by
  rw [← map_one (algebraMap 𝒜 ℱ), coeff_algebraMap]

/-- **The coefficients of a product** are the sums of the convergent convolution series. -/
theorem hasSum_coeff_mul (x y : ℱ) (n : ℤ) :
    HasSum (fun j ↦ coeff j x * coeff (n - j) y) (coeff n (x * y)) := by
  refine tendsto_nhds_iff.2 fun N ↦ ?_
  let _ : TopologicalSpace (Stage ι k N) := ⊥
  have : DiscreteTopology (Stage ι k N) := ⟨rfl⟩
  filter_upwards [(LaurentSeries.hasSum_coeff_mul (proj N x) (proj N y) n).eventually
    (mem_nhds_discrete.2 rfl)] with s hs
  simpa using hs.symm

/-! ### Laurent series with constant coefficients -/

variable (ι k) in
/-- The Laurent series over `k`, as completed Laurent series with constant functions as
coefficients. -/
def ofLaurentSeries : k⸨X⸩ →ₐ[k] ℱ where
  __ := (isRingTowerLimit_proj ι k).liftRingHom
    (fun N ↦ (mapAlgHom (Algebra.ofId k (Stage ι k N))).toRingHom) fun N ↦ RingHom.ext fun f ↦ by
      ext j : 2
      simp
  commutes' r := ext_proj fun N ↦
    ((isRingTowerLimit_proj ι k).π_liftRingHom _ _ N _).trans <|
      ((mapAlgHom (Algebra.ofId k (Stage ι k N))).commutes r).trans ((proj N).commutes r).symm

/-- In every stage, the inclusion of the Laurent series over `k` extends the coefficients. -/
@[simp]
theorem proj_ofLaurentSeries (N : ℕ) (f : k⸨X⸩) :
    proj N (ofLaurentSeries ι k f) = mapAlgHom (Algebra.ofId k (Stage ι k N)) f :=
  (isRingTowerLimit_proj ι k).π_liftRingHom _ _ N f

/-- The coefficients of a Laurent series over `k` are constant functions. -/
@[simp]
theorem coeff_ofLaurentSeries (j : ℤ) (f : k⸨X⸩) :
    coeff j (ofLaurentSeries ι k f) = algebraMap k 𝒜 (f.coeff j) :=
  LaurentCoordinateAlgebra.ext fun N ↦ by
    rw [proj_coeff, proj_ofLaurentSeries, coeff_mapAlgHom, AlgHom.commutes, Algebra.ofId_apply]

/-- Multiplication by the monomial `c tᵐ` shifts the coefficients and multiplies them by `c`. -/
@[simp]
theorem coeff_ofLaurentSeries_single_mul (m j : ℤ) (c : k) (x : ℱ) :
    coeff j (ofLaurentSeries ι k (single m c) * x) = c • coeff (j - m) x :=
  LaurentCoordinateAlgebra.ext fun N ↦ by
    rw [proj_coeff, map_mul, proj_ofLaurentSeries, mapAlgHom_single, coeff_single_mul,
      Algebra.ofId_apply, ← Algebra.smul_def, map_smul, proj_coeff]

/-! ### The derivative -/

variable (ι k) in
/-- **The derivative** `d/dt` of completed Laurent series, as a derivation over the coordinate
algebra: it is the relative derivative of Laurent series in every stage. -/
def derivative : Derivation 𝒜 ℱ ℱ :=
  Derivation.mk'
    { toFun x := ofProj (fun N ↦ relativeLaurentSeriesDerivation k (Stage ι k N) (proj N x))
        fun N ↦ by rw [← relativeLaurentSeriesDerivation_mapAlgHom, mapAlgHom_stageRestrict_proj]
      map_add' x y := ext_proj fun N ↦ by simp only [map_add, proj_ofProj]
      map_smul' a x := ext_proj fun N ↦ by
        simp only [proj_smul, proj_ofProj, RingHom.id_apply, HahnSeries.C_mul_eq_smul,
          relativeLaurentSeriesDerivation_apply, map_smul] }
    fun x y ↦ ext_proj fun N ↦ by
      simp [-relativeLaurentSeriesDerivation_apply]

/-- The derivative is the relative derivative of Laurent series in every stage. -/
@[simp]
theorem proj_derivative (N : ℕ) (x : ℱ) :
    proj N (derivative ι k x) =
      relativeLaurentSeriesDerivation k (Stage ι k N) (proj N x) :=
  proj_ofProj _ _ N

/-- The coefficients of the derivative. -/
@[simp]
theorem coeff_derivative (j : ℤ) (x : ℱ) :
    coeff j (derivative ι k x) = (j + 1) • coeff (j + 1) x :=
  LaurentCoordinateAlgebra.ext fun N ↦ by simp

/-- The derivative extends the derivative of Laurent series over `k`. -/
@[simp]
theorem derivative_ofLaurentSeries (f : k⸨X⸩) :
    derivative ι k (ofLaurentSeries ι k f) =
      ofLaurentSeries ι k (relativeLaurentSeriesDerivation k k f) :=
  ext_proj fun N ↦ by
    rw [proj_derivative, proj_ofLaurentSeries, relativeLaurentSeriesDerivation_mapAlgHom,
      proj_ofLaurentSeries]

/-- The residue of a derivative vanishes. -/
theorem coeff_neg_one_derivative (x : ℱ) : coeff (-1) (derivative ι k x) = 0 := by
  simp

/-- **Integration by parts**: the residue of `x y'` is minus the residue of `x' y`. -/
theorem coeff_neg_one_mul_derivative (x y : ℱ) :
    coeff (-1) (x * derivative ι k y) = -coeff (-1) (derivative ι k x * y) := by
  have h := coeff_neg_one_derivative (x * y)
  rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, mul_comm y] at h
  exact eq_neg_of_add_eq_zero_left h

/-- **The coefficients of an iterated derivative**: the coefficient of `tʲ` in the `n`-th derivative
of `x` is `(j + 1) ⋯ (j + n)` times the coefficient of `tʲ⁺ⁿ` in `x`. -/
@[simp]
theorem coeff_iterate_derivative (n : ℕ) (j : ℤ) (x : ℱ) :
    coeff j ((derivative ι k)^[n] x) = (ascPochhammer ℤ n).eval (j + 1) • coeff (j + n) x :=
  LaurentCoordinateAlgebra.ext fun N ↦ by
    have h : proj N ((derivative ι k)^[n] x) =
        (LaurentSeries.derivative (Stage ι k N))^[n] (proj N x) :=
      Function.Semiconj.iterate_right (fun y ↦ by simp) n x
    rw [proj_coeff, h, LaurentSeries.derivative_iterate_coeff, ← Polynomial.eval_eq_smeval,
      descPochhammer_eval_eq_ascPochhammer, map_zsmul, proj_coeff]
    congr 3
    ring

/-- **The iterated derivatives of the monomials**: the `n`-th derivative of `c tᵐ` is
`m (m - 1) ⋯ (m - n + 1) c tᵐ⁻ⁿ`. -/
theorem iterate_derivative_ofLaurentSeries_single (n : ℕ) (m : ℤ) (c : k) :
    (derivative ι k)^[n] (ofLaurentSeries ι k (single m c)) =
      (descPochhammer ℤ n).eval m • ofLaurentSeries ι k (single (m - n) c) := by
  refine ext fun j ↦ ?_
  rw [coeff_iterate_derivative, map_zsmul, coeff_ofLaurentSeries, coeff_ofLaurentSeries,
    descPochhammer_eval_eq_ascPochhammer]
  rcases eq_or_ne j (m - n) with rfl | hj
  · rw [sub_add_cancel, coeff_single_same, coeff_single_same]
  · rw [coeff_single_of_ne hj, coeff_single_of_ne (by omega), map_zero, smul_zero, smul_zero]

/-- The coefficients of the product of `x` with the `n`-th derivative of the monomial `c tᵐ`. -/
theorem coeff_mul_iterate_derivative_single (n : ℕ) (m j : ℤ) (c : k) (x : ℱ) :
    coeff j (x * (derivative ι k)^[n] (ofLaurentSeries ι k (single m c))) =
      (descPochhammer ℤ n).eval m • c • coeff (j - m + n) x := by
  rw [iterate_derivative_ofLaurentSeries_single, mul_smul_comm, map_zsmul, mul_comm,
    coeff_ofLaurentSeries_single_mul, sub_sub_eq_add_sub, add_sub_right_comm]

/-- **Differential operators are determined by their values at the monomials.** If the differential
operator `∑ᵣ xᵣ (d/dt)ʳ`, where `r` runs over a finite set `s`, kills `tᵐ` for every `m` in `s`,
then its coefficients `xᵣ` vanish. The abelian group `k` has to be torsion-free: in characteristic
`p` the operator `(d/dt)ᵖ` is zero. -/
theorem eq_zero_of_forall_sum_mul_iterate_derivative_single [HasUniqueDiv k] {s : Finset ℕ}
    {x : ℕ → ℱ}
    (h : ∀ m ∈ s, ∑ r ∈ s, x r * (derivative ι k)^[r] (ofLaurentSeries ι k (single (m : ℤ) 1)) = 0)
    {r : ℕ} (hr : r ∈ s) : x r = 0 := by
  refine ext fun j ↦ ?_
  rw [map_zero, ← sub_add_cancel j r]
  refine eq_zero_of_forall_sum_descPochhammer_eval_smul_eq_zero (s := s)
    (c := fun i ↦ coeff (j - r + i) (x i)) (fun m hm ↦ ?_) hr
  simpa [coeff_mul_iterate_derivative_single, -coeff_iterate_derivative] using
    congrArg (coeff (m + (j - r))) (h m hm)

/-! ### The universal tuple -/

variable (k) in
/-- **The universal tuple** of Laurent series: its `i`-th member is `∑ⱼ q_(i,j) tʲ`, whose
coefficients are the coordinates. Its image in every stage is the generic tuple. -/
def universalTuple (i : ι) : ℱ :=
  ofProj (fun N ↦ genericTuple ι k N i) fun N ↦ by simp [mapAlgHom_apply]

/-- The image of the universal tuple in the stage `N` is the generic tuple. -/
@[simp]
theorem proj_universalTuple (N : ℕ) (i : ι) : proj N (universalTuple k i) = genericTuple ι k N i :=
  proj_ofProj _ _ N

/-- The coefficients of the universal tuple are the coordinates. -/
@[simp]
theorem coeff_universalTuple (j : ℤ) (i : ι) : coeff j (universalTuple k i) = coord i j :=
  LaurentCoordinateAlgebra.ext fun N ↦ by
    rw [proj_coeff, proj_universalTuple, coeff_genericTuple]

/-! ### Specialisation along characters -/

section MapCoeff

variable {R S : Type*} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

/-- **Specialisation of completed Laurent series** along a character `χ` of the coordinate algebra
which factors through a stage: the homomorphism to `R((t))` applying `χ` to the coefficients. The
hypothesis on `χ` is continuity for the discrete topology of `R`
(`TauCeti.LaurentCoordinateAlgebra.continuous_iff_exists_proj_eq_zero`). -/
def mapCoeff (χ : 𝒜 →ₐ[k] R) (hχ : ∃ N, ∀ x, LaurentCoordinateAlgebra.proj N x = 0 → χ x = 0) :
    ℱ →ₐ[k] R⸨X⸩ :=
  (mapAlgHom (χ.comp (stageLift hχ.choose))).comp (proj hχ.choose)

/-- Specialisation along `χ` applies `χ` to the coefficients. -/
@[simp]
theorem coeff_mapCoeff (χ : 𝒜 →ₐ[k] R)
    (hχ : ∃ N, ∀ x, LaurentCoordinateAlgebra.proj N x = 0 → χ x = 0) (x : ℱ) (j : ℤ) :
    (mapCoeff χ hχ x).coeff j = χ (coeff j x) := by
  rw [mapCoeff, AlgHom.comp_apply, coeff_mapAlgHom, ← proj_coeff, AlgHom.comp_apply, ← sub_eq_zero,
    ← map_sub]
  exact hχ.choose_spec _ (by simp)

/-- Specialisation along `χ` applies `χ` to the constants. -/
@[simp]
theorem mapCoeff_algebraMap (χ : 𝒜 →ₐ[k] R)
    (hχ : ∃ N, ∀ x, LaurentCoordinateAlgebra.proj N x = 0 → χ x = 0) (a : 𝒜) :
    mapCoeff χ hχ (algebraMap 𝒜 ℱ a) = HahnSeries.C (χ a) := by
  ext j
  rw [coeff_mapCoeff, coeff_algebraMap, HahnSeries.C_apply, HahnSeries.coeff_single]
  split_ifs <;> simp_all

-- The priority puts this rule before the generic `map_smul`, as for `proj_smul`.
/-- Specialisation along `χ` applies `χ` to the scalars. -/
@[simp high]
theorem mapCoeff_smul (χ : 𝒜 →ₐ[k] R)
    (hχ : ∃ N, ∀ x, LaurentCoordinateAlgebra.proj N x = 0 → χ x = 0) (a : 𝒜) (x : ℱ) :
    mapCoeff χ hχ (a • x) = HahnSeries.C (χ a) * mapCoeff χ hχ x := by
  rw [Algebra.smul_def, map_mul, mapCoeff_algebraMap]

/-- Specialisation along the projection to the stage `N` is the projection to `A_N((t))`. -/
@[simp]
theorem mapCoeff_proj (N : ℕ) :
    mapCoeff (LaurentCoordinateAlgebra.proj N) ⟨N, fun _ ↦ id⟩ = proj (ι := ι) (k := k) N := by
  ext x j
  simp

/-- Specialisation is natural in the coefficient algebra. -/
theorem mapCoeff_comp (f : R →ₐ[k] S) (χ : 𝒜 →ₐ[k] R)
    (hχ : ∃ N, ∀ x, LaurentCoordinateAlgebra.proj N x = 0 → χ x = 0) :
    mapCoeff (f.comp χ) (hχ.imp fun _ h x hx ↦ by simp [h x hx]) =
      (mapAlgHom f).comp (mapCoeff χ hχ) := by
  ext x j
  simp

/-- Specialisation commutes with the derivatives. -/
@[simp]
theorem mapCoeff_derivative (χ : 𝒜 →ₐ[k] R)
    (hχ : ∃ N, ∀ x, LaurentCoordinateAlgebra.proj N x = 0 → χ x = 0) (x : ℱ) :
    mapCoeff χ hχ (derivative ι k x) =
      relativeLaurentSeriesDerivation k R (mapCoeff χ hχ x) := by
  ext j
  simp

/-- Specialisation fixes the Laurent series over `k`. -/
@[simp]
theorem mapCoeff_ofLaurentSeries (χ : 𝒜 →ₐ[k] R)
    (hχ : ∃ N, ∀ x, LaurentCoordinateAlgebra.proj N x = 0 → χ x = 0) (f : k⸨X⸩) :
    mapCoeff χ hχ (ofLaurentSeries ι k f) = mapAlgHom (Algebra.ofId k R) f := by
  ext j
  simp

/-- **Every tuple of Laurent series with bounded poles is a specialisation of the universal
tuple**, along the evaluation at this tuple. -/
@[simp]
theorem mapCoeff_eval_universalTuple (q : ι → R⸨X⸩) (hq : ∃ N, IsPoleBound q N) (i : ι) :
    mapCoeff (eval (k := k) q hq) (hq.imp fun _ hN _ ↦ eval_eq_zero_of_proj_eq_zero hq hN)
      (universalTuple k i) = q i := by
  ext j
  simp

/-- For a finite index type and a discrete algebra `R`, the specialisation of the universal tuple
along a continuous character is the tuple corresponding to this character. -/
theorem mapCoeff_universalTuple_of_continuous [Finite ι] [TopologicalSpace R] [DiscreteTopology R]
    (χ : {χ : 𝒜 →ₐ[k] R // Continuous χ}) (i : ι) :
    mapCoeff χ.val ((continuous_iff_exists_proj_eq_zero _).1 χ.property) (universalTuple k i) =
      (continuousCharacterEquiv R).symm χ i := by
  ext j
  simp

end MapCoeff

end CompletedLaurentSeries

end TauCeti.LaurentCoordinateAlgebra
