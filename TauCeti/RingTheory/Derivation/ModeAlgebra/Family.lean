/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Algebra
public import TauCeti.RingTheory.LaurentSeries.Derivative
import TauCeti.RingTheory.DifferentialPolynomial.Basic
import TauCeti.RingTheory.LaurentSeries.Multiplication

/-!
# Mode families of a commutative differential algebra

Let `V` be a commutative algebra over `k` with a derivation `D`. If `k` contains `ℚ`, then `V` is a
commutative vertex algebra with translation operator `D`, and its elements act on modules through
fields `Y(v, z) = ∑ₘ v[m] z^(-m-1)`. This file defines, over any `k`, the families of modes `v[m]`
with values in a commutative topological `k`-algebra `S`: they are linear in `v`, tend to zero as
`m → ∞`, and satisfy

* `1[m] = 0` for `m ≠ -1` and `1[-1] = 1`,
* the translation rule `(D v)[m] = -m v[m - 1]`,
* the rule for normally ordered products `(u v)[m] = ∑ⱼ u[j] v[m - 1 - j]`, a convergent sum over
  all integers `j`.

For a discrete algebra `S` these families are the same as the homomorphisms of differential algebras
from `V` to the Laurent series `S((t))` with the derivative `d/dt`
(`Derivation.ModeFamily.laurentEquiv`): `v[m]` is the coefficient of `t^(-m-1)` in the image of `v`.
If `k` contains `ℚ` and `V` is the algebra of functions on the jets of an affine scheme `X` over
`k`, they are the points of `X` with values in `S((t))`.

## Main definitions

* `Derivation.ModeFamily D S`: the mode families of `(V, D)` with values in `S`.
* `Derivation.ModeFamily.map`, `Derivation.ModeFamily.comp`: the image under a continuous
  homomorphism `S → S'`, and the restriction along a homomorphism `W → V` of differential algebras.
* `Derivation.ModeFamily.ofLaurent`: the mode family of a homomorphism of differential algebras to
  the Laurent series over `S`, for any topology on `S`.
* `Derivation.ModeFamily.laurentEquiv`: the mode families with values in a discrete algebra are the
  homomorphisms of differential algebras to its Laurent series.

## Main results

* `Derivation.ModeFamily.mode_mem_of_mem_adjoin`: the modes of the elements of a differential
  subalgebra lie in every closed subalgebra which contains the modes of its generators.
* `Derivation.ModeFamily.mode_eq_of_mem_adjoin`: the modes of the elements of a differential
  subalgebra in a Hausdorff algebra are determined by the modes of its generators.
* `Derivation.ModeFamily.ext_of_adjoin_eq_top`: a mode family with values in a Hausdorff
  algebra is determined by the modes of generators of the differential algebra.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced
  Mathematics 103 (2007), Chapters 2 and 3.
* E. Frenkel and D. Ben-Zvi, *Vertex Algebras and Algebraic Curves*, 2nd ed., Mathematical Surveys
  and Monographs 88 (2004), Chapters 1 and 4.
-/

public section

noncomputable section

open Filter Topology
open scoped LaurentSeries

namespace Derivation

variable {k V W S T : Type*} [CommRing k] [CommRing V] [Algebra k V] [CommRing W] [Algebra k W]
  [CommRing S] [Algebra k S] [TopologicalSpace S] [CommRing T] [Algebra k T] [TopologicalSpace T]

/-- A **mode family** of a commutative differential algebra `(V, D)` over `k`, with values in a
commutative topological `k`-algebra `S`: elements `v[m]` of `S`, for `v` in `V` and integers `m`,
which satisfy the rules for the coefficients of fields `Y(v, z) = ∑ₘ v[m] z^(-m-1)` such that
`Y(1, z) = 1`, `Y(D v, z) = ∂_z Y(v, z)` and `Y(u v, z) = Y(u, z) Y(v, z)`. -/
@[ext]
structure ModeFamily (D : Derivation k V V) (S : Type*) [CommRing S] [Algebra k S]
    [TopologicalSpace S] where
  /-- The mode `v[m]`, as a linear function of `v`. -/
  mode (m : ℤ) : V →ₗ[k] S
  /-- The field of `1` is constant. -/
  mode_one (m : ℤ) : mode m 1 = if m = -1 then 1 else 0
  /-- The translation rule `(D v)[m] = -m v[m - 1]`. -/
  mode_deriv (m : ℤ) (v : V) : mode m (D v) = -(m • mode (m - 1) v)
  /-- The modes `v[m]` tend to zero as `m → ∞`. -/
  tendsto_mode_atTop (v : V) : Tendsto (fun m ↦ mode m v) atTop (𝓝 0)
  /-- The rule for normally ordered products `(u v)[m] = ∑ⱼ u[j] v[m - 1 - j]`. -/
  hasSum_mode_mul (m : ℤ) (u v : V) :
    HasSum (fun j ↦ mode j u * mode (m - 1 - j) v) (mode m (u * v))

namespace ModeFamily

variable {D : Derivation k V V} {E : Derivation k W W}

attribute [simp] mode_one mode_deriv

/-- The field of a scalar is constant. -/
@[simp]
theorem mode_algebraMap (Y : ModeFamily D S) (m : ℤ) (r : k) :
    Y.mode m (algebraMap k V r) = if m = -1 then algebraMap k S r else 0 := by
  rw [Algebra.algebraMap_eq_smul_one, LinearMap.map_smul, mode_one, smul_ite, smul_zero,
    Algebra.algebraMap_eq_smul_one]

/-! ### Generators -/

section Generators

variable {ι : Type*} {y : ι → V}

/-- A closed subalgebra which contains the modes of the elements `y i` contains the modes of all
elements of the differential subalgebra generated by the `y i`. -/
theorem mode_mem_of_mem_adjoin (Y : ModeFamily D S) {B : Subalgebra k S}
    (hB : IsClosed (B : Set S)) (hy : ∀ i m, Y.mode m (y i) ∈ B) {v : V}
    (hv : v ∈ Algebra.adjoin k (Set.range fun p : ι × ℕ ↦ D^[p.2] (y p.1))) (m : ℤ) :
    Y.mode m v ∈ B := by
  rw [← TauCeti.DifferentialPolynomial.range_lift, AlgHom.mem_range] at hv
  obtain ⟨P, rfl⟩ := hv
  induction P using TauCeti.DifferentialPolynomial.induction_on_deriv generalizing m with
  | C r =>
    rw [MvPolynomial.algHom_C, mode_algebraMap]
    split_ifs
    exacts [B.algebraMap_mem r, B.zero_mem]
  | X i => simpa using hy i m
  | add P Q hP hQ =>
    rw [map_add, map_add]
    exact add_mem (hP m) (hQ m)
  | mul P Q hP hQ =>
    rw [map_mul]
    exact hB.mem_of_tendsto (Y.hasSum_mode_mul m _ _) <|
      .of_forall fun _ ↦ sum_mem fun _ _ ↦ mul_mem (hP _) (hQ _)
  | deriv P hP =>
    rw [TauCeti.DifferentialPolynomial.lift_deriv, mode_deriv]
    exact neg_mem (zsmul_mem (hP _) m)

/-- Two mode families with values in a Hausdorff algebra which have the same values at the elements
`y i` have the same values on the differential subalgebra generated by the `y i`. -/
theorem mode_eq_of_mem_adjoin [T2Space S] {Y Z : ModeFamily D S}
    (h : ∀ i m, Y.mode m (y i) = Z.mode m (y i)) {v : V}
    (hv : v ∈ Algebra.adjoin k (Set.range fun p : ι × ℕ ↦ D^[p.2] (y p.1))) (m : ℤ) :
    Y.mode m v = Z.mode m v := by
  rw [← TauCeti.DifferentialPolynomial.range_lift, AlgHom.mem_range] at hv
  obtain ⟨P, rfl⟩ := hv
  induction P using TauCeti.DifferentialPolynomial.induction_on_deriv generalizing m with
  | C r => simp only [MvPolynomial.algHom_C, mode_algebraMap]
  | X i => simpa using h i m
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul P Q hP hQ =>
    rw [map_mul]
    exact (Y.hasSum_mode_mul m _ _).unique <| by simpa only [hP, hQ] using Z.hasSum_mode_mul m _ _
  | deriv P hP => simp only [TauCeti.DifferentialPolynomial.lift_deriv, mode_deriv, hP]

/-- Two mode families with values in a Hausdorff algebra are equal if they have the same values at
elements `y i` which generate `V` as a differential algebra. -/
theorem ext_of_adjoin_eq_top [T2Space S] {Y Z : ModeFamily D S}
    (hy : Algebra.adjoin k (Set.range fun p : ι × ℕ ↦ D^[p.2] (y p.1)) = ⊤)
    (h : ∀ i m, Y.mode m (y i) = Z.mode m (y i)) : Y = Z := by
  ext m v
  exact mode_eq_of_mem_adjoin h (hy ▸ Algebra.mem_top) m

end Generators

/-! ### Functoriality -/

/-- The image of a mode family under a continuous homomorphism. -/
def map (φ : S →A[k] T) (Y : ModeFamily D S) : ModeFamily D T where
  mode m := φ.toLinearMap ∘ₗ Y.mode m
  mode_one m := by simp [apply_ite φ]
  mode_deriv m v := by simp
  tendsto_mode_atTop v := by
    simpa [Function.comp_def] using (φ.continuous.tendsto 0).comp (Y.tendsto_mode_atTop v)
  hasSum_mode_mul m u v := by
    simpa [Function.comp_def] using (Y.hasSum_mode_mul m u v).map φ φ.continuous

@[simp]
theorem map_mode (φ : S →A[k] T) (Y : ModeFamily D S) (m : ℤ) (v : V) :
    (Y.map φ).mode m v = φ (Y.mode m v) :=
  (rfl)

@[simp]
theorem map_id (Y : ModeFamily D S) : Y.map (.id k S) = Y := by
  ext; simp

@[simp]
theorem map_map {R : Type*} [CommRing R] [Algebra k R] [TopologicalSpace R] (χ : T →A[k] R)
    (φ : S →A[k] T) (Y : ModeFamily D S) : (Y.map φ).map χ = Y.map (χ.comp φ) := by
  ext; simp

/-- The restriction of a mode family along a homomorphism of differential algebras. -/
def comp (Y : ModeFamily D S) (ψ : W →ₐ[k] V) (hψ : ∀ w, ψ (E w) = D (ψ w)) : ModeFamily E S where
  mode m := Y.mode m ∘ₗ ψ.toLinearMap
  mode_one m := by simp
  mode_deriv m w := by simp [hψ]
  tendsto_mode_atTop w := Y.tendsto_mode_atTop (ψ w)
  hasSum_mode_mul m u v := by simpa using Y.hasSum_mode_mul m (ψ u) (ψ v)

@[simp]
theorem comp_mode (Y : ModeFamily D S) (ψ : W →ₐ[k] V) (hψ : ∀ w, ψ (E w) = D (ψ w)) (m : ℤ)
    (w : W) : (Y.comp ψ hψ).mode m w = Y.mode m (ψ w) :=
  (rfl)

@[simp]
theorem comp_id (Y : ModeFamily D S) : Y.comp (.id k V) (fun v ↦ by simp) = Y := by
  ext; simp

@[simp]
theorem comp_comp {U : Type*} [CommRing U] [Algebra k U] {F : Derivation k U U}
    (Y : ModeFamily D S) (ψ : W →ₐ[k] V) (hψ : ∀ w, ψ (E w) = D (ψ w)) (χ : U →ₐ[k] W)
    (hχ : ∀ u, χ (F u) = E (χ u)) :
    (Y.comp ψ hψ).comp χ hχ = Y.comp (ψ.comp χ) (fun u ↦ by simp [hψ, hχ]) := by
  ext; simp

/-- Restriction commutes with the image under a continuous homomorphism. -/
theorem comp_map (φ : S →A[k] T) (Y : ModeFamily D S) (ψ : W →ₐ[k] V)
    (hψ : ∀ w, ψ (E w) = D (ψ w)) : (Y.map φ).comp ψ hψ = (Y.comp ψ hψ).map φ := by
  ext; simp

/-! ### Mode families and Laurent series -/

section Laurent

-- The coefficientwise `k`-algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

/-- The modes of a homomorphism of differential algebras to the Laurent series over `S`: the mode
`v[m]` is the coefficient of `t^(-m-1)` in the image of `v`. The topology on `S` is arbitrary. If it
is discrete, every mode family is of this form (`Derivation.ModeFamily.laurentEquiv`). -/
def ofLaurent (φ : V →ₐ[k] S⸨X⸩)
    (hφ : ∀ v, φ (D v) = TauCeti.relativeLaurentSeriesDerivation k S (φ v)) : ModeFamily D S where
  mode m :=
    { toFun v := (φ v).coeff (-1 - m)
      map_add' := by simp
      map_smul' := by simp }
  mode_one m := by
    rw [LinearMap.coe_mk, AddHom.coe_mk, map_one, HahnSeries.coeff_one]
    split_ifs <;> first | rfl | omega
  mode_deriv m v := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, hφ, TauCeti.relativeLaurentSeriesDerivation_apply,
      LaurentSeries.coeff_derivative, ← neg_smul]
    congr 2 <;> ring
  tendsto_mode_atTop v := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (-1 - (φ v).order)] with m hm
    exact (HahnSeries.coeff_eq_zero_of_lt_order (by omega)).symm
  hasSum_mode_mul m u v := by
    simpa using LaurentSeries.hasSum_coeff_neg_one_sub_mul (φ u) (φ v) m

@[simp]
theorem ofLaurent_mode (φ : V →ₐ[k] S⸨X⸩)
    (hφ : ∀ v, φ (D v) = TauCeti.relativeLaurentSeriesDerivation k S (φ v)) (m : ℤ) (v : V) :
    (ofLaurent φ hφ).mode m v = (φ v).coeff (-1 - m) :=
  (rfl)

variable [DiscreteTopology S]

/-- The Laurent series `∑ₘ v[m] t^(-m-1)` of a mode family with values in a discrete algebra. -/
private def toLaurent (Y : ModeFamily D S) (v : V) : S⸨X⸩ :=
  .ofSuppBddBelow (fun j ↦ Y.mode (-1 - j) v) <| by
    obtain ⟨b, hb⟩ := eventually_atTop.1
      ((Y.tendsto_mode_atTop v).eventually (mem_nhds_discrete.2 (Set.mem_singleton 0)))
    exact ⟨-1 - b, fun j hj ↦ le_of_not_gt fun h ↦ hj (hb (-1 - j) (by omega))⟩

private theorem coeff_toLaurent (Y : ModeFamily D S) (v : V) (j : ℤ) :
    (toLaurent Y v).coeff j = Y.mode (-1 - j) v := by
  rw [toLaurent, HahnSeries.coeff_ofSuppBddBelow]

private theorem toLaurent_mul (Y : ModeFamily D S) (u v : V) :
    toLaurent Y (u * v) = toLaurent Y u * toLaurent Y v := by
  ext n
  have h := LaurentSeries.hasSum_coeff_neg_one_sub_mul (toLaurent Y u) (toLaurent Y v) (-1 - n)
  simp only [coeff_toLaurent, sub_sub_cancel] at h
  rw [coeff_toLaurent]
  exact (Y.hasSum_mode_mul (-1 - n) u v).unique h

/-- **Mode families with values in a discrete algebra** `S` are the homomorphisms of differential
algebras from `V` to the Laurent series over `S`. The mode `v[m]` is the coefficient of `t^(-m-1)`
in the image of `v`. -/
def laurentEquiv : ModeFamily D S ≃
    {φ : V →ₐ[k] S⸨X⸩ // ∀ v, φ (D v) = TauCeti.relativeLaurentSeriesDerivation k S (φ v)} where
  toFun Y := ⟨.ofLinearMap
      { toFun := toLaurent Y
        map_add' u v := by ext j; simp [coeff_toLaurent]
        map_smul' r v := by ext j; simp [coeff_toLaurent] }
      (by
        ext j
        rw [LinearMap.coe_mk, AddHom.coe_mk, coeff_toLaurent, mode_one, HahnSeries.coeff_one]
        split_ifs <;> first | rfl | omega)
      (toLaurent_mul Y), fun v ↦ by
      ext j
      simp only [AlgHom.ofLinearMap_apply, LinearMap.coe_mk, AddHom.coe_mk, coeff_toLaurent,
        mode_deriv, TauCeti.relativeLaurentSeriesDerivation_apply, LaurentSeries.coeff_derivative,
        ← neg_smul]
      rw [neg_sub, sub_neg_eq_add, show -1 - j - 1 = -1 - (j + 1) by ring]⟩
  invFun φ := ofLaurent φ.val φ.property
  left_inv Y := by
    ext m v
    simp [coeff_toLaurent]
  right_inv φ := by
    ext v j
    simp [coeff_toLaurent]

@[simp]
theorem coeff_laurentEquiv (Y : ModeFamily D S) (v : V) (j : ℤ) :
    ((laurentEquiv Y).val v).coeff j = Y.mode (-1 - j) v :=
  -- By construction `laurentEquiv Y` is `toLaurent Y` on elements.
  coeff_toLaurent Y v j

@[simp]
theorem laurentEquiv_symm_mode
    (φ : {φ : V →ₐ[k] S⸨X⸩ // ∀ v, φ (D v) = TauCeti.relativeLaurentSeriesDerivation k S (φ v)})
    (m : ℤ) (v : V) : (laurentEquiv.symm φ).mode m v = (φ.val v).coeff (-1 - m) :=
  -- By construction the inverse of `laurentEquiv` is `ofLaurent`.
  ofLaurent_mode φ.val φ.property m v

end Laurent

end ModeFamily

end Derivation
