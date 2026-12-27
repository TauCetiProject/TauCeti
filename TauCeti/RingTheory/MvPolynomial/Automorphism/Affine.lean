/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.RepresentationTheory.OfGL
public import TauCeti.RepresentationTheory.ToMultiplicative
public import TauCeti.RingTheory.MvPolynomial.LinearSubst
public import TauCeti.RingTheory.MvPolynomial.OrderAt
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Algebra.Polynomial.Degree.Comp
import TauCeti.RingTheory.MvPolynomial.Automorphism.Basic
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# The affine subgroup of the automorphism group of a polynomial ring

An automorphism `α` of the polynomial ring `R[X_σ]` is *affine* when every `α (X i)` has total
degree at most one. Over every commutative ring, and for every set of variables, these form a
subgroup `MvPolynomial.affineSubgroup σ R` of the group `R[X_σ] ≃ₐ[R] R[X_σ]`: after a translation
an affine automorphism is graded, and the inverse of a graded automorphism is graded.

The translations `X i ↦ X i + v i` are the image of `MvPolynomial.translationAutHom`, and for
finitely many variables the invertible matrices act by `MvPolynomial.linearAutHom`,
`(linearAutHom g p)(x) = p (g⁻¹ x)`. With this convention matrices act on translation vectors in
the standard way, `g T_v g⁻¹ = T_{g v}` (`MvPolynomial.linearAutHom_conj_translationAutHom`), and
the affine subgroup is the semidirect product of `σ → R` by `GL σ R`
(`MvPolynomial.affineSubgroupEquiv`).

## Main definitions

* `MvPolynomial.affineSubgroup`: the group of affine automorphisms.
* `MvPolynomial.translationAutHom`: the translations, as a homomorphism.
* `MvPolynomial.linearAutHom`: the linear automorphisms, as a homomorphism from `GL σ R`.
* `MvPolynomial.affineSubgroupEquiv`: the isomorphism of `(σ → R) ⋊ GL σ R` with the affine
  subgroup.

## Main results

* `MvPolynomial.mem_range_linearAutHom`: the linear automorphisms are those whose values on the
  variables are homogeneous of degree one.
* `MvPolynomial.mem_range_translationAutHom`: the translations are the automorphisms sending each
  variable `X i` to `X i + C r` for some constant `r`.
* `MvPolynomial.normal_range_translationAutHom_subgroupOf`: the translations are normal in the
  affine subgroup.
* `MvPolynomial.affineSubgroup_eq_top`: in at most one variable over a reduced ring every
  automorphism is affine.

## References

* A. van den Essen, *Polynomial Automorphisms and the Jacobian Conjecture*, Progress in
  Mathematics 190, Birkhäuser, 2000, Chapter 5.
-/

public section

open Matrix

namespace MvPolynomial

variable {σ R : Type*} [CommRing R]

/-! ### Translations -/

/-- The translations `X i ↦ X i + v i`, as a homomorphism from the additive group `σ → R` to the
automorphism group of `R[X_σ]`. -/
noncomputable def translationAutHom :
    Multiplicative (σ → R) →* (MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R) where
  toFun v := taylorEquiv v.toAdd
  map_one' := AlgEquiv.ext fun p ↦ by simp
  map_mul' v w := AlgEquiv.ext fun p ↦ by simp [taylor_taylor]

/-- The translation by `v` is the Taylor shift at `v`. -/
@[simp]
theorem translationAutHom_apply (v : Multiplicative (σ → R)) (p : MvPolynomial σ R) :
    translationAutHom v p = taylor v.toAdd p :=
  congrFun (coe_taylorEquiv v.toAdd) p

/-- The inverse of the translation by `v` is the Taylor shift at `-v`. -/
@[simp]
theorem translationAutHom_symm_apply (v : Multiplicative (σ → R)) (p : MvPolynomial σ R) :
    (translationAutHom v).symm p = taylor (-v.toAdd) p := by
  rw [← AlgEquiv.aut_inv, ← map_inv, translationAutHom_apply, toAdd_inv]

theorem translationAutHom_injective :
    Function.Injective (translationAutHom : Multiplicative (σ → R) →* _) := by
  refine (injective_iff_map_eq_one _).2 fun v hv ↦
    Multiplicative.toAdd.injective (funext fun i ↦ ?_)
  simpa using congr(constantCoeff ($hv (X i)))

/-- The translations are the automorphisms sending each variable `X i` to `X i + C r` for some
constant `r`. -/
theorem mem_range_translationAutHom {α : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R} :
    α ∈ (translationAutHom (σ := σ) (R := R)).range ↔ ∀ i, ∃ r, α (X i) = X i + C r := by
  constructor
  · rintro ⟨v, rfl⟩ i
    exact ⟨v.toAdd i, by simp⟩
  · intro h
    choose r hr using h
    exact ⟨.ofAdd r, algEquiv_ext fun i ↦ by simp [hr i]⟩

/-! ### The affine subgroup -/

/-- If the values of an automorphism of `R[X_σ]` on the variables are homogeneous of degree one,
then so are those of its inverse. -/
theorem isHomogeneous_symm_apply_X {α : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R}
    (hα : ∀ i, (α (X i)).IsHomogeneous 1) (i : σ) : (α.symm (X i)).IsHomogeneous 1 :=
  (isWeightedHomogeneous_algHom_apply_iff (M := ℕ) (w := 1) (v := 1)
    (α : MvPolynomial σ R →ₐ[R] MvPolynomial σ R) α.injective hα).1 <| by
    rw [AlgEquiv.coe_toAlgHom, α.apply_symm_apply]
    exact isHomogeneous_X R i

/-- Composing an affine automorphism `α` with the inverse of the translation by the constant terms
of the `α (X i)` gives a linear automorphism. -/
private theorem isHomogeneous_mul_inv_translationAutHom
    {α : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R} (hα : ∀ i, (α (X i)).totalDegree ≤ 1) (i : σ) :
    ((α * (translationAutHom (.ofAdd fun j ↦ constantCoeff (α (X j))))⁻¹)
      (X i)).IsHomogeneous 1 := by
  simpa [sub_eq_add_neg] using isHomogeneous_sub_C_of_totalDegree_le_one (hα i)

variable (σ R) in
/-- **The affine subgroup** of the automorphism group of `R[X_σ]`: the automorphisms `α` for which
every `α (X i)` has total degree at most one. -/
def affineSubgroup : Subgroup (MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R) where
  carrier := {α | ∀ i, (α (X i)).totalDegree ≤ 1}
  one_mem' i := TauCeti.totalDegree_X_le i
  mul_mem' {α β} hα hβ i := by
    have h : (α * β) (X i) = aeval (fun j ↦ α (X j)) (β (X i)) :=
      DFunLike.congr_fun (aeval_unique (α : MvPolynomial σ R →ₐ[R] MvPolynomial σ R)) _
    rw [h]
    exact (totalDegree_aeval_le (D := 1) _ fun j _ ↦ hα j).trans (by simpa using hβ i)
  inv_mem' {α} hα i := by
    -- `α⁻¹` is the inverse of a linear automorphism followed by a translation.
    let t : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R :=
      translationAutHom (.ofAdd fun j ↦ constantCoeff (α (X j)))
    have h : α⁻¹ = translationAutHom (.ofAdd fun j ↦ constantCoeff (α (X j)))⁻¹ * (α * t⁻¹)⁻¹ := by
      rw [map_inv, _root_.mul_inv_rev, inv_inv, inv_mul_cancel_left]
    rw [h, AlgEquiv.mul_apply, translationAutHom_apply, totalDegree_taylor]
    exact (isHomogeneous_symm_apply_X (isHomogeneous_mul_inv_translationAutHom hα) i).totalDegree_le

@[simp]
theorem mem_affineSubgroup {α : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R} :
    α ∈ affineSubgroup σ R ↔ ∀ i, (α (X i)).totalDegree ≤ 1 :=
  Iff.rfl

theorem translationAutHom_mem_affineSubgroup (v : Multiplicative (σ → R)) :
    translationAutHom v ∈ affineSubgroup σ R := fun i ↦ by
  simpa only [translationAutHom_apply, totalDegree_taylor] using TauCeti.totalDegree_X_le i

/-- The translations form a normal subgroup of the affine subgroup. -/
theorem normal_range_translationAutHom_subgroupOf :
    ((translationAutHom (σ := σ) (R := R)).range.subgroupOf (affineSubgroup σ R)).Normal := by
  refine ⟨?_⟩
  rintro ⟨_, _⟩ ⟨v, rfl⟩ ⟨α, hα⟩
  choose r hr using fun i ↦ exists_taylor_eq_add_C v.toAdd ((inv_mem hα : α⁻¹ ∈ _) i)
  refine ⟨.ofAdd r, algEquiv_ext fun i ↦ ?_⟩
  simp only [AlgEquiv.aut_inv] at hr
  simp [hr]

/-- In at most one variable over a reduced ring, every automorphism of the polynomial ring is
affine. -/
theorem affineSubgroup_eq_top [Subsingleton σ] [IsReduced R] : affineSubgroup σ R = ⊤ := by
  refine (Subgroup.eq_top_iff' _).2 fun α i ↦ ?_
  obtain ⟨_⟩ : Nonempty (Unique σ) := ⟨uniqueOfSubsingleton i⟩
  obtain ⟨a, b, h⟩ := AlgEquiv.exists_apply_X_eq_C_mul_X_add_C
    (((uniqueAlgEquiv R σ).symm.trans α).trans (uniqueAlgEquiv R σ))
  have hi : α (X i) = C (a : R) * X default + C b := by
    rw [Subsingleton.elim i default, ← (uniqueAlgEquiv R σ).injective.eq_iff]
    simpa using h
  rw [hi]
  exact (totalDegree_add _ _).trans (max_le ((isHomogeneous_C_mul_X _ _).totalDegree_le) (by simp))

/-! ### Linear automorphisms and the semidirect product decomposition -/

section Linear

variable [Fintype σ] [DecidableEq σ]

/-- The linear automorphisms of `R[X_σ]`, as a homomorphism from the general linear group: `g`
acts by precomposition with `g⁻¹`, so `X i ↦ ∑ j, (g⁻¹) i j X j`. -/
noncomputable def linearAutHom : GL σ R →* (MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R) where
  toFun g := linearSubstAlgEquiv g⁻¹
  map_one' := AlgEquiv.ext fun p ↦ by simp
  map_mul' g h := AlgEquiv.ext fun p ↦ by simp [_root_.mul_inv_rev, linearSubst_mul_apply]

/-- The matrix `g` acts on polynomials by the linear substitution along `g⁻¹`. -/
@[simp]
theorem linearAutHom_apply (g : GL σ R) (p : MvPolynomial σ R) :
    linearAutHom g p = linearSubst (g⁻¹ : GL σ R).val p :=
  linearSubstAlgEquiv_apply _ _

/-- The inverse of the linear automorphism of `g` is the linear substitution along `g`. -/
@[simp]
theorem linearAutHom_symm_apply (g : GL σ R) (p : MvPolynomial σ R) :
    (linearAutHom g).symm p = linearSubst g.val p := by
  rw [← AlgEquiv.aut_inv, ← map_inv, linearAutHom_apply, inv_inv]

/-- The linear automorphisms are the automorphisms whose values on the variables are homogeneous
of degree one. -/
theorem mem_range_linearAutHom {α : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R} :
    α ∈ (linearAutHom : GL σ R →* _).range ↔ ∀ i, (α (X i)).IsHomogeneous 1 := by
  refine ⟨?_, fun hα ↦ ?_⟩
  · rintro ⟨g, rfl⟩ i
    rw [linearAutHom_apply]
    exact (isHomogeneous_X R i).linearSubst _
  · obtain ⟨g, hg⟩ := α.isUnit_jacobiMatrixAt 0
    refine ⟨g⁻¹, algEquiv_ext fun i ↦ ?_⟩
    have h := homogeneousComponent_one_eq_sum (α (X i))
    rw [homogeneousComponent_eq_self (hα i)] at h
    simpa only [linearAutHom_apply, inv_inv, linearSubst_X, hg, TauCeti.jacobiMatrixAt_zero,
      Matrix.of_apply, smul_eq_C_mul] using h.symm

theorem linearAutHom_mem_affineSubgroup (g : GL σ R) :
    linearAutHom g ∈ affineSubgroup σ R := fun i ↦
  (mem_range_linearAutHom.1 ⟨g, rfl⟩ i).totalDegree_le

/-- Conjugating the translation by `v` by the linear automorphism of `g` gives the translation by
`g v`, that is, by the standard representation of `GL σ R` on `σ → R`. -/
theorem linearAutHom_conj_translationAutHom (g : GL σ R) (v : Multiplicative (σ → R)) :
    linearAutHom g * translationAutHom v * (linearAutHom g)⁻¹ =
      translationAutHom ((Representation.ofGL (MonoidHom.id (GL σ R))).toMulAut g v) := by
  refine mul_inv_eq_of_eq_mul (algEquiv_ext fun i ↦ ?_)
  have h : ∑ j, (g⁻¹).val i j * (g.val *ᵥ v.toAdd) j = v.toAdd i := by
    rw [← mulVec_apply_eq_sum, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      one_mulVec]
  simp only [AlgEquiv.mul_apply, translationAutHom_apply, taylor_X, map_add, linearAutHom_apply,
    linearSubst_X, map_sum, map_mul, taylor_C, Representation.toMulAut_apply, toAdd_ofAdd,
    Representation.ofGL_apply, MonoidHom.id_apply, toLin'_apply', mulVecLin_apply, mul_add,
    Finset.sum_add_distrib]
  simp only [← C_mul]
  rw [← map_sum, h, algHom_C, algebraMap_eq]

/-- The homomorphism from the semidirect product `(σ → R) ⋊ GL σ R` to the automorphism group of
`R[X_σ]` sending `(v, g)` to the translation by `v` times the linear automorphism of `g`. -/
private noncomputable def affineHom :
    Multiplicative (σ → R) ⋊[(Representation.ofGL (MonoidHom.id (GL σ R))).toMulAut] GL σ R →*
      (MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R) :=
  SemidirectProduct.lift translationAutHom linearAutHom fun g ↦
    MonoidHom.ext fun v ↦ (linearAutHom_conj_translationAutHom g v).symm

private theorem affineHom_apply
    (x : Multiplicative (σ → R) ⋊[(Representation.ofGL (MonoidHom.id (GL σ R))).toMulAut]
      GL σ R) :
    affineHom x = translationAutHom x.left * linearAutHom x.right :=
  (rfl)

private theorem affineHom_apply_X
    (x : Multiplicative (σ → R) ⋊[(Representation.ofGL (MonoidHom.id (GL σ R))).toMulAut] GL σ R)
    (i : σ) :
    affineHom x (X i) = ∑ j, C ((x.right⁻¹).val i j) * (X j + C (x.left.toAdd j)) := by
  simp [affineHom_apply]

private theorem affineHom_injective : Function.Injective (affineHom (σ := σ) (R := R)) := by
  refine (injective_iff_map_eq_one _).2 fun x hx ↦ ?_
  have hg : x.right = 1 := by
    rw [← inv_eq_one]
    ext i j
    have h := congr(($hx (X i)).coeff (Finsupp.single j 1))
    rw [affineHom_apply_X] at h
    simpa [coeff_sum, mul_add, coeff_C_mul, coeff_C, coeff_X, Finsupp.single_left_inj,
      Matrix.one_apply, eq_comm (a := i)] using h
  have hv : translationAutHom x.left = 1 := by
    simpa [affineHom_apply, hg] using hx
  exact SemidirectProduct.ext (translationAutHom_injective (hv.trans (map_one _).symm)) hg

theorem linearAutHom_injective : Function.Injective (linearAutHom (σ := σ) (R := R)) := by
  have h : ((affineHom (σ := σ) (R := R)).comp SemidirectProduct.inr) = linearAutHom :=
    SemidirectProduct.lift_comp_inr _ _ _
  rw [← h, MonoidHom.coe_comp]
  exact affineHom_injective.comp SemidirectProduct.inr_injective

private theorem range_affineHom : (affineHom (σ := σ) (R := R)).range = affineSubgroup σ R := by
  refine le_antisymm ?_ fun α hα ↦ ?_
  · rintro _ ⟨x, rfl⟩
    rw [affineHom_apply]
    exact mul_mem (translationAutHom_mem_affineSubgroup _) (linearAutHom_mem_affineSubgroup _)
  · obtain ⟨g, hg⟩ := mem_range_linearAutHom.2 (isHomogeneous_mul_inv_translationAutHom hα)
    rw [← eq_mul_inv_iff_mul_eq.1 hg, mul_inv_eq_iff_eq_mul.1
      (linearAutHom_conj_translationAutHom g _)]
    exact ⟨⟨_, g⟩, affineHom_apply _⟩

variable (σ R) in
/-- **The affine subgroup as a semidirect product.** The pair `(v, g)` corresponds to the
translation `X i ↦ X i + v i` times the linear automorphism of `g`, that is, to the automorphism
`X i ↦ ∑ j, (g⁻¹) i j (X j + v j)`. -/
noncomputable def affineSubgroupEquiv :
    Multiplicative (σ → R) ⋊[(Representation.ofGL (MonoidHom.id (GL σ R))).toMulAut] GL σ R ≃*
      affineSubgroup σ R :=
  (MonoidHom.ofInjective affineHom_injective).trans (MulEquiv.subgroupCongr range_affineHom)

theorem coe_affineSubgroupEquiv
    (x : Multiplicative (σ → R) ⋊[(Representation.ofGL (MonoidHom.id (GL σ R))).toMulAut] GL σ R) :
    (affineSubgroupEquiv σ R x : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R) =
      translationAutHom x.left * linearAutHom x.right :=
  affineHom_apply x

@[simp]
theorem coe_affineSubgroupEquiv_apply_X
    (x : Multiplicative (σ → R) ⋊[(Representation.ofGL (MonoidHom.id (GL σ R))).toMulAut] GL σ R)
    (i : σ) :
    (affineSubgroupEquiv σ R x : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R) (X i) =
      ∑ j, C ((x.right⁻¹).val i j) * (X j + C (x.left.toAdd j)) :=
  affineHom_apply_X x i

end Linear

end MvPolynomial
