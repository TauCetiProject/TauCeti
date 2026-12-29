/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Coeff.ToMvPolynomial
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic
public import TauCeti.RingTheory.MvPolynomial.Automorphism.Degree
public import TauCeti.RingTheory.MvPolynomial.Automorphism.Tame
public import TauCeti.RingTheory.MvPolynomial.Automorphism.Triangular
import TauCeti.Algebra.MvPolynomial.AffineMap
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.Algebra.MvPolynomial.Variables
import TauCeti.RingTheory.MvPolynomial.Automorphism.Basic

/-!
# The affine and triangular subgroups of the automorphism group of the plane

Let `R` be a commutative ring and write `R[x, y]` for `MvPolynomial (Fin 2) R`, with `x = X 0` and
`y = X 1`. The triangular subgroup `J = MvPolynomial.triangularSubgroup (Fin 2) R` consists of the
automorphisms `x ↦ a x + b`, `y ↦ c y + h(x)`. This file describes `J`, its intersection
`B` with the affine subgroup, and generators of `J`, of the affine subgroup and of the tame
subgroup.

The *shears* `x ↦ x`, `y ↦ y + h(x)` form a normal subgroup `U` of `J` isomorphic to the additive
group of `R[X]`. The automorphisms `x ↦ a x + b`, `y ↦ c y`, with `a` and `c` units, form a
complement `Q`, isomorphic to `TauCeti.AffineGroup R × Rˣ`, and `Q` acts on `U` by the `R`-linear
representation `MvPolynomial.shearRep`.

## Main definitions

* `MvPolynomial.shearAutHom`: the shears `y ↦ y + h(x)`, as a homomorphism from `R[X]`.
* `MvPolynomial.affineProdUnitsAutHom`: the automorphisms `x ↦ a⁻¹ (x + b)`, `y ↦ c⁻¹ y`, as a
  homomorphism from `TauCeti.AffineGroup R × Rˣ`.
* `MvPolynomial.shearRep`: the representation of `TauCeti.AffineGroup R × Rˣ` on `R[X]` by which it
  acts on the shears.
* `MvPolynomial.triangularSubgroupFinTwoEquiv`: the isomorphism of `J` with the semidirect
  product of `R[X]` by `TauCeti.AffineGroup R × Rˣ`.
* `MvPolynomial.swapAut`: the exchange of `x` and `y`.

## Main results

* `MvPolynomial.mem_triangularSubgroup_fin_two`: the explicit form of the elements of `J`.
* `MvPolynomial.normal_range_shearAutHom_subgroupOf`: the shears are normal in `J`.
* `MvPolynomial.totalDegree_apply_X_zero_of_mem_triangularSubgroup` and
  `MvPolynomial.mem_affineSubgroup_fin_two_iff_of_mem_triangularSubgroup`: for an element of `J`
  the image of `x` has degree one, and the element is affine if and only if the image of `y` has
  degree one.
  The degree of `c y + h(x)` is `max 1 (deg h)`, by
  `Polynomial.totalDegree_C_mul_X_add_toMvPolynomial`.
* `AlgEquiv.totalDegree_eq_totalDegree_apply_X_one_of_mem_triangularSubgroup`: the degree of an
  element of `J` is the degree of the image of `y`.
* `AlgEquiv.totalDegree_shearAutHom`: the degree of the shear by `h` is `max 1 (deg h)`.
* `AlgEquiv.totalDegree_inv_of_mem_triangularSubgroup`: an element of `J` and its inverse have the
  same degree.
* `MvPolynomial.mem_affineSubgroup_inf_triangularSubgroup_fin_two`: the explicit form of the
  elements of `B`.
* `MvPolynomial.affineSubgroup_inf_triangularSubgroup_sup_range_shearAutHom`: `B` and the shears
  generate `J`.
* `MvPolynomial.affineSubgroup_inf_triangularSubgroup_sup_zpowers_swapAut`: over a local ring, `B`
  and the exchange generate the affine subgroup.
* `MvPolynomial.tameSubgroup_fin_two`: the affine subgroup and `J` generate the tame subgroup.

## References

* A. van den Essen, *Polynomial Automorphisms and the Jacobian Conjecture*, Progress in
  Mathematics 190, Birkhäuser, 2000, Chapter 5.
-/

public section

open Polynomial (toMvPolynomial)
open scoped Polynomial

namespace MvPolynomial

variable {R : Type*} [CommRing R]

/-- A polynomial in `R[x, y]` not involving one of the variables is a polynomial in the other. -/
private theorem exists_toMvPolynomial_eq {i j : Fin 2} (hij : i ≠ j) {p : MvPolynomial (Fin 2) R}
    (hp : p ∈ supported R {i}ᶜ) : ∃ h : R[X], h.toMvPolynomial j = p := by
  have hs : ({i}ᶜ : Set (Fin 2)) = {j} := by ext k; simp; omega
  rwa [hs, ← Polynomial.range_toMvPolynomial] at hp

/-! ### Triangular automorphisms of the plane -/

/-- The triangular automorphisms of `R[x, y]` are the automorphisms `x ↦ a x + b`,
`y ↦ c y + h(x)` with `a` and `c` units. -/
theorem mem_triangularSubgroup_fin_two
    {α : MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R} :
    α ∈ triangularSubgroup (Fin 2) R ↔ ∃ (a : Rˣ) (b : R) (c : Rˣ) (h : R[X]),
      α (X 0) = C (a : R) * X 0 + C b ∧ α (X 1) = C (c : R) * X 1 + h.toMvPolynomial 0 := by
  rw [mem_triangularSubgroup, isTriangular_def, Fin.forall_fin_two]
  constructor
  · rintro ⟨⟨a, g, hg, h₀⟩, c, k, hk, h₁⟩
    have hg' : g ∈ supported R (∅ : Set (Fin 2)) :=
      mem_supported.2 fun j hj ↦ absurd (hg j hj) (Fin.not_lt_zero j)
    have hk' : k ∈ supported R ({0} : Set (Fin 2)) :=
      mem_supported.2 fun j hj ↦ (Fin.lt_one_iff j).1 (hk j hj)
    rw [supported_empty] at hg'
    rw [← Polynomial.range_toMvPolynomial] at hk'
    obtain ⟨b, rfl⟩ := Algebra.mem_bot.1 hg'
    obtain ⟨h, rfl⟩ := hk'
    exact ⟨a, b, c, h, h₀, h₁⟩
  · rintro ⟨a, b, c, h, h₀, h₁⟩
    refine ⟨⟨a, C b, by simp, h₀⟩, c, _, fun j hj ↦ ?_, h₁⟩
    rw [Finset.mem_singleton.1 (h.vars_toMvPolynomial_subset 0 hj)]
    exact Fin.zero_lt_one

/-- An automorphism `x ↦ a x + b`, `y ↦ c y + h(x)` of `R[x, y]` is triangular: the coefficients
`a` and `c` are automatically units. -/
theorem mem_triangularSubgroup_fin_two_of_apply_X
    {α : MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R} {a b c : R} {h : R[X]}
    (h₀ : α (X 0) = C a * X 0 + C b) (h₁ : α (X 1) = C c * X 1 + h.toMvPolynomial 0) :
    α ∈ triangularSubgroup (Fin 2) R := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).1 (α.isUnit_jacobiMatrixAt 0)
  have hdet : (TauCeti.jacobiMatrixAt (fun i ↦ α (X i)) 0).det = a * c := by
    rw [Matrix.det_fin_two]
    simp [TauCeti.jacobiMatrixAt_apply, h₀, h₁, ← Polynomial.aeval_X_eq_toMvPolynomial]
  rw [hdet, IsUnit.mul_iff] at hu
  obtain ⟨⟨a, rfl⟩, c, rfl⟩ := hu
  exact mem_triangularSubgroup_fin_two.2 ⟨a, b, c, h, h₀, h₁⟩

/-! ### Shears -/

/-- The shears `x ↦ x`, `y ↦ y + h(x)` of `R[x, y]`, as a homomorphism from the additive group of
`R[X]` to the automorphism group. -/
noncomputable def shearAutHom :
    Multiplicative R[X] →* (MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R) :=
  (elementaryAutHom 1).comp <| AddMonoidHom.toMultiplicative <| AddMonoidHom.ofClass <|
    (toMvPolynomial (R := R) (0 : Fin 2)).codRestrict (supported R {1}ᶜ) fun h ↦
      mem_supported.2 fun j hj ↦ by
        rw [Finset.mem_singleton.1 (h.vars_toMvPolynomial_subset 0 hj)]
        exact Fin.zero_ne_one

@[simp]
theorem shearAutHom_apply_X_zero (h : Multiplicative R[X]) : shearAutHom h (X 0) = X 0 :=
  elementaryAutHom_apply_X_of_ne _ _ Fin.zero_ne_one

@[simp]
theorem shearAutHom_apply_X_one (h : Multiplicative R[X]) :
    shearAutHom h (X 1) = X 1 + h.toAdd.toMvPolynomial 0 :=
  elementaryAutHom_apply_X_self _ _

@[simp]
theorem shearAutHom_symm_apply_X_zero (h : Multiplicative R[X]) :
    (shearAutHom h).symm (X 0) = X 0 := by
  rw [AlgEquiv.symm_apply_eq, shearAutHom_apply_X_zero]

@[simp]
theorem shearAutHom_symm_apply_X_one (h : Multiplicative R[X]) :
    (shearAutHom h).symm (X 1) = X 1 - h.toAdd.toMvPolynomial 0 := by
  rw [← AlgEquiv.aut_inv, ← map_inv, shearAutHom_apply_X_one, toAdd_inv, map_neg, sub_eq_add_neg]

theorem shearAutHom_injective : Function.Injective (shearAutHom (R := R)) := fun h k hk ↦
  Multiplicative.toAdd.injective <| Polynomial.toMvPolynomial_injective (0 : Fin 2) <| by
    simpa using congr($hk (X 1))

theorem shearAutHom_mem_triangularSubgroup (h : Multiplicative R[X]) :
    shearAutHom h ∈ triangularSubgroup (Fin 2) R :=
  mem_triangularSubgroup_fin_two.2 ⟨1, 0, 1, h.toAdd, by simp, by simp⟩

/-- The shears are the elementary automorphisms in the variable `y`. -/
theorem range_shearAutHom : (shearAutHom (R := R)).range = (elementaryAutHom 1).range := by
  refine le_antisymm (by rintro _ ⟨h, rfl⟩; exact ⟨_, rfl⟩) ?_
  rintro _ ⟨h, rfl⟩
  obtain ⟨p, hp⟩ := exists_toMvPolynomial_eq Fin.zero_ne_one.symm h.toAdd.property
  exact ⟨.ofAdd p, algEquiv_ext <| Fin.forall_fin_two.2 ⟨(by simp), (by simpa using hp)⟩⟩

/-! ### The complement of the shears -/

/-- The automorphisms `x ↦ a⁻¹ (x + b)`, `y ↦ c⁻¹ y` of `R[x, y]`, as a homomorphism from the
product of the affine group of the line, with elements `(b, a)`, and `Rˣ`. -/
noncomputable def affineProdUnitsAutHom :
    TauCeti.AffineGroup R × Rˣ →* (MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R) :=
  (AlgEquiv.algHomUnitsEquiv R (MvPolynomial (Fin 2) R)).toMonoidHom.comp <| MonoidHom.toHomUnits
    { toFun q := aeval ![C ((q.1.right⁻¹ : Rˣ) : R) * (X 0 + C q.1.left.toAdd),
        C ((q.2⁻¹ : Rˣ) : R) * X 1]
      map_one' := algHom_ext <| Fin.forall_fin_two.2 ⟨by simp, by simp⟩
      map_mul' q r := by
        refine algHom_ext <| Fin.forall_fin_two.2 ⟨?_, ?_⟩
        · simp
          linear_combination (C ((r.1.right⁻¹ : Rˣ) : R) * C r.1.left.toAdd) *
            C_inv_mul_C (σ := Fin 2) q.1.right
        · simp
          ring }

/-- The automorphism `affineProdUnitsAutHom q` is evaluation at
`![a⁻¹ (x + b), c⁻¹ y]`, for `q = ((b, a), c)`. -/
theorem affineProdUnitsAutHom_apply (q : TauCeti.AffineGroup R × Rˣ)
    (p : MvPolynomial (Fin 2) R) :
    affineProdUnitsAutHom q p = aeval ![C ((q.1.right⁻¹ : Rˣ) : R) * (X 0 + C q.1.left.toAdd),
      C ((q.2⁻¹ : Rˣ) : R) * X 1] p :=
  (rfl)

@[simp]
theorem affineProdUnitsAutHom_apply_X_zero (q : TauCeti.AffineGroup R × Rˣ) :
    affineProdUnitsAutHom q (X 0) = C ((q.1.right⁻¹ : Rˣ) : R) * (X 0 + C q.1.left.toAdd) := by
  simp [affineProdUnitsAutHom_apply]

@[simp]
theorem affineProdUnitsAutHom_apply_X_one (q : TauCeti.AffineGroup R × Rˣ) :
    affineProdUnitsAutHom q (X 1) = C ((q.2⁻¹ : Rˣ) : R) * X 1 := by
  simp [affineProdUnitsAutHom_apply]

/-- The inverse of `affineProdUnitsAutHom q` sends `x` to `a x - b`, for `q = ((b, a), c)`. -/
@[simp]
theorem affineProdUnitsAutHom_symm_apply_X_zero (q : TauCeti.AffineGroup R × Rˣ) :
    (affineProdUnitsAutHom q).symm (X 0) = C (q.1.right : R) * X 0 - C q.1.left.toAdd := by
  rw [AlgEquiv.symm_apply_eq]
  simp only [map_sub, map_mul, algEquiv_C, affineProdUnitsAutHom_apply_X_zero]
  linear_combination (-(X 0 + C q.1.left.toAdd)) * C_inv_mul_C (σ := Fin 2) q.1.right

/-- The inverse of `affineProdUnitsAutHom q` sends `y` to `c y`, for `q = ((b, a), c)`. -/
@[simp]
theorem affineProdUnitsAutHom_symm_apply_X_one (q : TauCeti.AffineGroup R × Rˣ) :
    (affineProdUnitsAutHom q).symm (X 1) = C (q.2 : R) * X 1 := by
  rw [AlgEquiv.symm_apply_eq, map_mul, algEquiv_C, affineProdUnitsAutHom_apply_X_one, ← mul_assoc,
    C_mul_C_inv, one_mul]

theorem affineProdUnitsAutHom_mem_affineSubgroup (q : TauCeti.AffineGroup R × Rˣ) :
    affineProdUnitsAutHom q ∈ affineSubgroup (Fin 2) R :=
  mem_affineSubgroup.2 <| Fin.forall_fin_two.2
    ⟨totalDegree_le_one_iff_fin_two.2 ⟨((q.1.right⁻¹ : Rˣ) : R), 0,
      ((q.1.right⁻¹ : Rˣ) : R) * q.1.left.toAdd, by simp [mul_add]⟩,
    totalDegree_le_one_iff_fin_two.2 ⟨0, ((q.2⁻¹ : Rˣ) : R), 0, by simp⟩⟩

theorem affineProdUnitsAutHom_mem_triangularSubgroup (q : TauCeti.AffineGroup R × Rˣ) :
    affineProdUnitsAutHom q ∈ triangularSubgroup (Fin 2) R :=
  mem_triangularSubgroup_fin_two.2 ⟨q.1.right⁻¹, ((q.1.right⁻¹ : Rˣ) : R) * q.1.left.toAdd, q.2⁻¹,
    0, by simp [mul_add], by simp⟩

/-- The automorphisms `affineProdUnitsAutHom q` are the automorphisms `x ↦ a x + b`, `y ↦ c y` with
`a` and `c` units. -/
theorem mem_range_affineProdUnitsAutHom
    {α : MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R} :
    α ∈ (affineProdUnitsAutHom (R := R)).range ↔ ∃ (a : Rˣ) (b : R) (c : Rˣ),
      α (X 0) = C (a : R) * X 0 + C b ∧ α (X 1) = C (c : R) * X 1 := by
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q.1.right⁻¹, ((q.1.right⁻¹ : Rˣ) : R) * q.1.left.toAdd, q.2⁻¹, by simp [mul_add],
      by simp⟩
  · rintro ⟨a, b, c, h₀, h₁⟩
    refine ⟨(⟨.ofAdd ((a⁻¹ : Rˣ) * b), a⁻¹⟩, c⁻¹),
      algEquiv_ext <| Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · rw [h₀, affineProdUnitsAutHom_apply_X_zero]
      simp only [inv_inv, toAdd_ofAdd, C_mul]
      linear_combination C b * C_inv_mul_C (σ := Fin 2) a
    · rw [h₁, affineProdUnitsAutHom_apply_X_one, inv_inv]

variable (R) in
/-- The representation of `TauCeti.AffineGroup R × Rˣ` on `R[X]` by which the automorphisms
`x ↦ a⁻¹ (x + b)`, `y ↦ c⁻¹ y` act on the shears: `((b, a), c)` sends `h` to
`c h(a⁻¹ (X + b))`. -/
noncomputable def shearRep : Representation R (TauCeti.AffineGroup R × Rˣ) R[X] where
  toFun q := (q.2 : R) • (Polynomial.aeval (Polynomial.C ((q.1.right⁻¹ : Rˣ) : R) *
    (Polynomial.X + Polynomial.C q.1.left.toAdd))).toLinearMap
  map_one' := by ext; simp
  map_mul' q r := by
    refine LinearMap.ext fun h ↦ ?_
    have h' : (Polynomial.C ((q.1.right⁻¹ : Rˣ) : R) * Polynomial.C (q.1.right : R)) = 1 := by
      rw [← Polynomial.C_mul, Units.inv_mul, Polynomial.C_1]
    simp only [mul_apply_eq_comp, LinearMap.smul_apply, AlgHom.toLinearMap_apply, map_smul,
      smul_smul, Prod.snd_mul, Units.val_mul, ← Polynomial.aeval_algHom_apply]
    rw [mul_comm (r.2 : R)]
    congr 3
    simp
    linear_combination (Polynomial.C ((r.1.right⁻¹ : Rˣ) : R) * Polynomial.C r.1.left.toAdd) * h'

/-- The element `((b, a), c)` acts on `R[X]` by `h ↦ c h(a⁻¹ (X + b))`. -/
@[simp]
theorem shearRep_apply (q : TauCeti.AffineGroup R × Rˣ) (h : R[X]) :
    shearRep R q h = (q.2 : R) • h.comp (Polynomial.C ((q.1.right⁻¹ : Rˣ) : R) *
      (Polynomial.X + Polynomial.C q.1.left.toAdd)) :=
  (rfl)

/-- Conjugating the shear by `h` by `affineProdUnitsAutHom q` gives the shear by
`shearRep R q h`. -/
theorem affineProdUnitsAutHom_conj_shearAutHom (q : TauCeti.AffineGroup R × Rˣ)
    (h : Multiplicative R[X]) :
    affineProdUnitsAutHom q * shearAutHom h * (affineProdUnitsAutHom q)⁻¹ =
      shearAutHom ((shearRep R).toMulAut q h) := by
  refine mul_inv_eq_of_eq_mul (algEquiv_ext <| Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · simp
  · have hq : affineProdUnitsAutHom q (h.toAdd.toMvPolynomial 0) =
        (h.toAdd.comp (Polynomial.C ((q.1.right⁻¹ : Rˣ) : R) *
          (Polynomial.X + Polynomial.C q.1.left.toAdd))).toMvPolynomial 0 := by
      rw [Polynomial.algHom_toMvPolynomial, affineProdUnitsAutHom_apply_X_zero,
        Polynomial.comp_eq_aeval, ← Polynomial.aeval_algHom_apply]
      simp
    simp only [AlgEquiv.mul_apply, shearAutHom_apply_X_one, map_add, map_mul, hq,
      affineProdUnitsAutHom_apply_X_one, algEquiv_C, Representation.toMulAut_apply, toAdd_ofAdd,
      shearRep_apply, map_smul, smul_eq_C_mul]
    linear_combination (-(h.toAdd.comp (Polynomial.C ((q.1.right⁻¹ : Rˣ) : R) *
          (Polynomial.X + Polynomial.C q.1.left.toAdd))).toMvPolynomial 0) *
      C_inv_mul_C (σ := Fin 2) q.2

/-! ### The semidirect product decomposition -/

/-- The homomorphism sending `(h, q)` to the shear by `h` times `affineProdUnitsAutHom q`. -/
private noncomputable def triangularHom :
    Multiplicative R[X] ⋊[(shearRep R).toMulAut] (TauCeti.AffineGroup R × Rˣ) →*
      (MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R) :=
  SemidirectProduct.lift shearAutHom affineProdUnitsAutHom fun q ↦
    MonoidHom.ext fun h ↦ (affineProdUnitsAutHom_conj_shearAutHom q h).symm

private theorem triangularHom_apply
    (x : Multiplicative R[X] ⋊[(shearRep R).toMulAut] (TauCeti.AffineGroup R × Rˣ)) :
    triangularHom x = shearAutHom x.left * affineProdUnitsAutHom x.right :=
  (rfl)

private theorem triangularHom_apply_X_zero
    (x : Multiplicative R[X] ⋊[(shearRep R).toMulAut] (TauCeti.AffineGroup R × Rˣ)) :
    triangularHom x (X 0) =
      C ((x.right.1.right⁻¹ : Rˣ) : R) * (X 0 + C x.right.1.left.toAdd) := by
  simp [triangularHom_apply]

private theorem triangularHom_apply_X_one
    (x : Multiplicative R[X] ⋊[(shearRep R).toMulAut] (TauCeti.AffineGroup R × Rˣ)) :
    triangularHom x (X 1) =
      C ((x.right.2⁻¹ : Rˣ) : R) * (X 1 + x.left.toAdd.toMvPolynomial 0) := by
  simp [triangularHom_apply]

theorem affineProdUnitsAutHom_injective :
    Function.Injective (affineProdUnitsAutHom (R := R)) := by
  refine (injective_iff_map_eq_one _).2 fun q hq ↦ ?_
  have h₀ := congr($hq (X 0))
  have h₁ := congr($hq (X 1))
  rw [affineProdUnitsAutHom_apply_X_zero, AlgEquiv.one_apply] at h₀
  rw [affineProdUnitsAutHom_apply_X_one, AlgEquiv.one_apply] at h₁
  have ha : q.1.right = 1 := by
    simpa [mul_add, coeff_C_mul, coeff_C, ← Units.val_inv_eq_inv_val] using
      congr(($h₀).coeff (Finsupp.single 0 1))
  have hc : q.2 = 1 := by
    simpa [coeff_C_mul] using congr(($h₁).coeff (Finsupp.single 1 1))
  have hb : q.1.left.toAdd = 0 := by simpa [ha] using congr(constantCoeff $h₀)
  exact Prod.ext (TauCeti.AffineGroup.ext hb (by rw [ha]; rfl)) hc

private theorem triangularHom_injective : Function.Injective (triangularHom (R := R)) := by
  refine (injective_iff_map_eq_one _).2 fun x hx ↦ ?_
  rw [triangularHom_apply] at hx
  -- Setting `y = 0` in the images of `y` shows that the shear is trivial.
  have hh : x.left⁻¹ = 1 := by
    have h : affineProdUnitsAutHom x.right (X 1) = shearAutHom x.left⁻¹ (X 1) := by
      rw [eq_inv_of_mul_eq_one_right hx, map_inv]
    rw [affineProdUnitsAutHom_apply_X_one, shearAutHom_apply_X_one] at h
    refine Multiplicative.toAdd.injective (Polynomial.toMvPolynomial_injective (0 : Fin 2) ?_)
    simpa [Polynomial.aeval_X_eq_toMvPolynomial] using
      congr(aeval ![(X 0 : MvPolynomial (Fin 2) R), 0] $h).symm
  rw [inv_eq_one] at hh
  rw [hh, map_one, one_mul] at hx
  exact SemidirectProduct.ext hh (affineProdUnitsAutHom_injective (hx.trans (map_one _).symm))

private theorem range_triangularHom :
    (triangularHom (R := R)).range = triangularSubgroup (Fin 2) R := by
  refine le_antisymm ?_ fun α hα ↦ ?_
  · rintro _ ⟨x, rfl⟩
    rw [triangularHom_apply]
    exact mul_mem (shearAutHom_mem_triangularSubgroup _)
      (affineProdUnitsAutHom_mem_triangularSubgroup _)
  · obtain ⟨a, b, c, h, h₀, h₁⟩ := mem_triangularSubgroup_fin_two.1 hα
    refine ⟨⟨.ofAdd (((c⁻¹ : Rˣ) : R) • h), (⟨.ofAdd ((a⁻¹ : Rˣ) * b), a⁻¹⟩, c⁻¹)⟩,
      algEquiv_ext <| Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · rw [h₀, triangularHom_apply_X_zero]
      simp only [inv_inv, toAdd_ofAdd, C_mul]
      linear_combination C b * C_inv_mul_C (σ := Fin 2) a
    · rw [h₁, triangularHom_apply_X_one]
      simp only [inv_inv, toAdd_ofAdd, map_smul, smul_eq_C_mul]
      linear_combination h.toMvPolynomial 0 * C_inv_mul_C (σ := Fin 2) c

variable (R) in
/-- **The triangular subgroup of the plane as a semidirect product.** The pair `(h, q)` corresponds
to the shear by `h` times `affineProdUnitsAutHom q`: for `q = ((b, a), c)`, this is the automorphism
`x ↦ a⁻¹ (x + b)`, `y ↦ c⁻¹ (y + h(x))`. -/
noncomputable def triangularSubgroupFinTwoEquiv :
    Multiplicative R[X] ⋊[(shearRep R).toMulAut] (TauCeti.AffineGroup R × Rˣ) ≃*
      triangularSubgroup (Fin 2) R :=
  (MonoidHom.ofInjective triangularHom_injective).trans (MulEquiv.subgroupCongr range_triangularHom)

theorem coe_triangularSubgroupFinTwoEquiv
    (x : Multiplicative R[X] ⋊[(shearRep R).toMulAut] (TauCeti.AffineGroup R × Rˣ)) :
    (triangularSubgroupFinTwoEquiv R x : MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R) =
      shearAutHom x.left * affineProdUnitsAutHom x.right :=
  triangularHom_apply x

@[simp]
theorem coe_triangularSubgroupFinTwoEquiv_apply_X_zero
    (x : Multiplicative R[X] ⋊[(shearRep R).toMulAut] (TauCeti.AffineGroup R × Rˣ)) :
    (triangularSubgroupFinTwoEquiv R x : MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R)
      (X 0) =
      C ((x.right.1.right⁻¹ : Rˣ) : R) * (X 0 + C x.right.1.left.toAdd) :=
  triangularHom_apply_X_zero x

@[simp]
theorem coe_triangularSubgroupFinTwoEquiv_apply_X_one
    (x : Multiplicative R[X] ⋊[(shearRep R).toMulAut] (TauCeti.AffineGroup R × Rˣ)) :
    (triangularSubgroupFinTwoEquiv R x : MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R)
      (X 1) =
      C ((x.right.2⁻¹ : Rˣ) : R) * (X 1 + x.left.toAdd.toMvPolynomial 0) :=
  triangularHom_apply_X_one x

/-- The shears form a normal subgroup of the triangular subgroup. -/
theorem normal_range_shearAutHom_subgroupOf :
    ((shearAutHom (R := R)).range.subgroupOf (triangularSubgroup (Fin 2) R)).Normal := by
  refine ⟨?_⟩
  rintro ⟨_, _⟩ ⟨h, rfl⟩ α
  obtain ⟨x, rfl⟩ := (triangularSubgroupFinTwoEquiv R).surjective α
  refine ⟨x.left * (shearRep R).toMulAut x.right h * x.left⁻¹, ?_⟩
  rw [map_mul, map_mul, ← affineProdUnitsAutHom_conj_shearAutHom, map_inv]
  simp only [Subgroup.subtype_apply, Subgroup.coe_mul, Subgroup.coe_inv,
    coe_triangularSubgroupFinTwoEquiv]
  group

/-! ### The degree of a triangular automorphism -/

/-- For a triangular automorphism `x ↦ a x + b`, `y ↦ c y + h(x)`, the image of `x` has degree
one. -/
theorem totalDegree_apply_X_zero_of_mem_triangularSubgroup [Nontrivial R]
    {α : MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R}
    (hα : α ∈ triangularSubgroup (Fin 2) R) : (α (X 0)).totalDegree = 1 := by
  obtain ⟨a, b, -, -, h₀, -⟩ := mem_triangularSubgroup_fin_two.1 hα
  simpa [h₀] using Polynomial.totalDegree_C_mul_X_add_toMvPolynomial Fin.zero_ne_one a.ne_zero
    (Polynomial.C b)

/-- A triangular automorphism `x ↦ a x + b`, `y ↦ c y + h(x)` is affine if and only if the image
of `y` has degree one. -/
theorem mem_affineSubgroup_fin_two_iff_of_mem_triangularSubgroup [Nontrivial R]
    {α : MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R}
    (hα : α ∈ triangularSubgroup (Fin 2) R) :
    α ∈ affineSubgroup (Fin 2) R ↔ (α (X 1)).totalDegree = 1 := by
  obtain ⟨-, -, c, h, -, h₁⟩ := mem_triangularSubgroup_fin_two.1 hα
  rw [mem_affineSubgroup, Fin.forall_fin_two,
    totalDegree_apply_X_zero_of_mem_triangularSubgroup hα, h₁,
    Polynomial.totalDegree_C_mul_X_add_toMvPolynomial Fin.zero_ne_one.symm c.ne_zero]
  omega

/-- The degree of a triangular automorphism `x ↦ a x + b`, `y ↦ c y + h(x)` is the degree of the
image of `y`. -/
theorem _root_.AlgEquiv.totalDegree_eq_totalDegree_apply_X_one_of_mem_triangularSubgroup
    {α : MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R}
    (hα : α ∈ triangularSubgroup (Fin 2) R) : α.totalDegree = (α (X 1)).totalDegree := by
  cases subsingleton_or_nontrivial R
  · rw [AlgEquiv.totalDegree_fin_two, Subsingleton.elim (α (X 0)) (α (X 1)), max_self]
  rw [AlgEquiv.totalDegree_fin_two, totalDegree_apply_X_zero_of_mem_triangularSubgroup hα]
  exact max_eq_right (α.totalDegree_apply_X_pos 1)

/-- The degree of the shear `x ↦ x`, `y ↦ y + h(x)` is the larger of `1` and the degree of `h`. -/
@[simp]
theorem _root_.AlgEquiv.totalDegree_shearAutHom [Nontrivial R] (h : Multiplicative R[X]) :
    (shearAutHom h).totalDegree = max 1 h.toAdd.natDegree := by
  rw [AlgEquiv.totalDegree_eq_totalDegree_apply_X_one_of_mem_triangularSubgroup
    (shearAutHom_mem_triangularSubgroup h), shearAutHom_apply_X_one]
  simpa using Polynomial.totalDegree_C_mul_X_add_toMvPolynomial (R := R)
    (Fin.zero_ne_one (n := 0)).symm one_ne_zero h.toAdd

/-- A triangular automorphism of the plane and its inverse have the same degree. -/
theorem _root_.AlgEquiv.totalDegree_inv_of_mem_triangularSubgroup
    {α : MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R}
    (hα : α ∈ triangularSubgroup (Fin 2) R) : α⁻¹.totalDegree = α.totalDegree := by
  cases subsingleton_or_nontrivial R
  · rw [show α⁻¹ = α from AlgEquiv.ext fun _ ↦ Subsingleton.elim _ _]
  obtain ⟨x, hx⟩ := (triangularSubgroupFinTwoEquiv R).surjective ⟨α, hα⟩
  obtain rfl : _ = α := congrArg Subtype.val hx
  have hq := affineProdUnitsAutHom_mem_affineSubgroup x.right
  -- The inverse of the shear by `h` is the shear by `-h`, which has the same degree.
  have hshear : (shearAutHom x.left)⁻¹.totalDegree = (shearAutHom x.left).totalDegree := by
    simp [← map_inv]
  rw [coe_triangularSubgroupFinTwoEquiv, mul_inv_rev,
    AlgEquiv.totalDegree_mul_of_mem_affineSubgroup_left (inv_mem hq),
    AlgEquiv.totalDegree_mul_of_mem_affineSubgroup_right hq, hshear]

/-! ### Affine triangular automorphisms, and generators -/

/-- The affine triangular automorphisms of `R[x, y]` are the automorphisms `x ↦ a x + b`,
`y ↦ c y + d x + e` with `a` and `c` units. -/
theorem mem_affineSubgroup_inf_triangularSubgroup_fin_two
    {α : MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R} :
    α ∈ affineSubgroup (Fin 2) R ⊓ triangularSubgroup (Fin 2) R ↔
      ∃ (a : Rˣ) (b : R) (c : Rˣ) (d e : R),
        α (X 0) = C (a : R) * X 0 + C b ∧ α (X 1) = C (c : R) * X 1 + C d * X 0 + C e := by
  constructor
  · rintro ⟨hα, hα'⟩
    obtain ⟨a, b, c, h, h₀, h₁⟩ := mem_triangularSubgroup_fin_two.1 hα'
    nontriviality R
    have hh := mem_affineSubgroup.1 hα 1
    rw [h₁, Polynomial.totalDegree_C_mul_X_add_toMvPolynomial Fin.zero_ne_one.symm c.ne_zero] at hh
    refine ⟨a, b, c, h.coeff 1, h.coeff 0, h₀, ?_⟩
    conv_lhs => rw [h₁, Polynomial.eq_X_add_C_of_natDegree_le_one ((le_max_right _ _).trans hh)]
    simp [add_assoc]
  · rintro ⟨a, b, c, d, e, h₀, h₁⟩
    exact ⟨mem_affineSubgroup.2 <| Fin.forall_fin_two.2
        ⟨totalDegree_le_one_iff_fin_two.2 ⟨a, 0, b, by simp [h₀]⟩,
          totalDegree_le_one_iff_fin_two.2 ⟨d, c, e, by rw [h₁, add_comm (C (c : R) * X 1)]⟩⟩,
      mem_triangularSubgroup_fin_two.2
        ⟨a, b, c, Polynomial.C d * Polynomial.X + Polynomial.C e, h₀, by simp [h₁, add_assoc]⟩⟩

/-- The triangular subgroup of the plane is generated by the affine triangular automorphisms and
the shears. -/
theorem affineSubgroup_inf_triangularSubgroup_sup_range_shearAutHom :
    affineSubgroup (Fin 2) R ⊓ triangularSubgroup (Fin 2) R ⊔ (shearAutHom (R := R)).range =
      triangularSubgroup (Fin 2) R := by
  refine le_antisymm (sup_le inf_le_right ?_) fun α hα ↦ ?_
  · rintro _ ⟨h, rfl⟩
    exact shearAutHom_mem_triangularSubgroup h
  · obtain ⟨x, rfl⟩ : ∃ x, (triangularSubgroupFinTwoEquiv R x :
        MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R) = α :=
      ((triangularSubgroupFinTwoEquiv R).surjective ⟨α, hα⟩).imp fun _ ↦ congrArg Subtype.val
    rw [coe_triangularSubgroupFinTwoEquiv]
    exact mul_mem (Subgroup.mem_sup_right ⟨_, rfl⟩) (Subgroup.mem_sup_left
      ⟨affineProdUnitsAutHom_mem_affineSubgroup _, affineProdUnitsAutHom_mem_triangularSubgroup _⟩)

variable (R) in
/-- The exchange `x ↦ y`, `y ↦ x` of the variables of `R[x, y]`. -/
noncomputable def swapAut : MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R :=
  renameEquiv R (Equiv.swap 0 1)

@[simp]
theorem swapAut_apply_X_zero : swapAut R (X 0) = X 1 := by simp [swapAut]

@[simp]
theorem swapAut_apply_X_one : swapAut R (X 1) = X 0 := by simp [swapAut]

@[simp]
theorem swapAut_mul_self : swapAut R * swapAut R = 1 :=
  algEquiv_ext <| Fin.forall_fin_two.2 ⟨(by simp), (by simp)⟩

/-- The exchange of the variables is its own inverse. -/
@[simp]
theorem swapAut_symm : (swapAut R).symm = swapAut R :=
  algEquiv_ext <| Fin.forall_fin_two.2
    ⟨by simp [AlgEquiv.symm_apply_eq], by simp [AlgEquiv.symm_apply_eq]⟩

/-- The exchange of the variables is its own inverse in the automorphism group. -/
@[simp]
theorem swapAut_inv : (swapAut R)⁻¹ = swapAut R :=
  (AlgEquiv.aut_inv _).trans swapAut_symm

theorem swapAut_mem_affineSubgroup : swapAut R ∈ affineSubgroup (Fin 2) R :=
  mem_affineSubgroup.2 <| Fin.forall_fin_two.2 ⟨by simp [TauCeti.totalDegree_X_le],
    by simp [TauCeti.totalDegree_X_le]⟩

theorem swapAut_notMem_triangularSubgroup [Nontrivial R] :
    swapAut R ∉ triangularSubgroup (Fin 2) R := fun h ↦ by
  obtain ⟨a, b, -, -, h₀, -⟩ := mem_triangularSubgroup_fin_two.1 h
  simpa [coeff_C_mul, coeff_C, coeff_X, Finsupp.single_eq_single_iff] using
    congr(($h₀).coeff (Finsupp.single 1 1))

/-- The conjugate by the exchange of the shear by `h` is `x ↦ x + h(y)`, `y ↦ y`. -/
private theorem swapAut_conj_shearAutHom_apply_X_zero (h : Multiplicative R[X]) :
    (swapAut R * shearAutHom h * swapAut R) (X 0) = X 0 + h.toAdd.toMvPolynomial 1 := by
  simp [Polynomial.algHom_toMvPolynomial, Polynomial.aeval_X_eq_toMvPolynomial]

private theorem swapAut_conj_shearAutHom_apply_X_one (h : Multiplicative R[X]) :
    (swapAut R * shearAutHom h * swapAut R) (X 1) = X 1 := by
  simp

/-- An automorphism `x ↦ p x + q y + r`, `y ↦ t x + s y + w` with `s` a unit is generated by the
affine triangular automorphisms and the exchange. -/
private theorem mem_sup_zpowers_swapAut {α : MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R}
    {p q r t w : R} {s : Rˣ}
    (h₀ : α (X 0) = C p * X 0 + C q * X 1 + C r)
    (h₁ : α (X 1) = C t * X 0 + C (s : R) * X 1 + C w) :
    α ∈ affineSubgroup (Fin 2) R ⊓ triangularSubgroup (Fin 2) R ⊔ Subgroup.zpowers (swapAut R) := by
  have hα : α ∈ affineSubgroup (Fin 2) R := mem_affineSubgroup.2 <| Fin.forall_fin_two.2
    ⟨totalDegree_le_one_iff_fin_two.2 ⟨_, _, _, h₀⟩, totalDegree_le_one_iff_fin_two.2 ⟨_, _, _, h₁⟩⟩
  -- Composing with `x ↦ x - q s⁻¹ y` removes `y` from the image of `x`.
  set l : R[X] := -(Polynomial.C (q * (s⁻¹ : Rˣ)) * Polynomial.X) with hl
  have hswap : swapAut R ∈ affineSubgroup (Fin 2) R ⊓ triangularSubgroup (Fin 2) R ⊔
      Subgroup.zpowers (swapAut R) :=
    Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
  have hshear : shearAutHom (.ofAdd l) ∈
      affineSubgroup (Fin 2) R ⊓ triangularSubgroup (Fin 2) R :=
    mem_affineSubgroup_inf_triangularSubgroup_fin_two.2
      ⟨1, 0, 1, -(q * (s⁻¹ : Rˣ)), 0, by simp,
        by rw [shearAutHom_apply_X_one, toAdd_ofAdd]; simp [hl]⟩
  set β := swapAut R * shearAutHom (.ofAdd l) * swapAut R with hβ
  have hβmem : β ∈ affineSubgroup (Fin 2) R ⊓ triangularSubgroup (Fin 2) R ⊔
      Subgroup.zpowers (swapAut R) :=
    mul_mem (mul_mem hswap (Subgroup.mem_sup_left hshear)) hswap
  refine (Subgroup.mul_mem_cancel_right _ hβmem).1 (Subgroup.mem_sup_left ⟨mul_mem hα
    (mul_mem (mul_mem swapAut_mem_affineSubgroup hshear.1) swapAut_mem_affineSubgroup), ?_⟩)
  refine mem_triangularSubgroup_fin_two_of_apply_X (a := p - q * (s⁻¹ : Rˣ) * t)
    (b := r - q * (s⁻¹ : Rˣ) * w) (c := s)
    (h := Polynomial.C t * Polynomial.X + Polynomial.C w) ?_ ?_
  · rw [AlgEquiv.mul_apply, hβ, swapAut_conj_shearAutHom_apply_X_zero]
    simp [hl, h₀, h₁]
    linear_combination (-C q * X 1) * C_inv_mul_C (σ := Fin 2) s
  · rw [AlgEquiv.mul_apply, hβ, swapAut_conj_shearAutHom_apply_X_one, h₁]
    simp
    ring

/-- Over a local ring, and in particular over a field, the affine subgroup of the plane is generated
by the affine triangular automorphisms and the exchange of the variables. -/
theorem affineSubgroup_inf_triangularSubgroup_sup_zpowers_swapAut [IsLocalRing R] :
    affineSubgroup (Fin 2) R ⊓ triangularSubgroup (Fin 2) R ⊔ Subgroup.zpowers (swapAut R) =
      affineSubgroup (Fin 2) R := by
  refine le_antisymm (sup_le inf_le_left ?_) fun α hα ↦ ?_
  · rw [Subgroup.zpowers_le]
    exact swapAut_mem_affineSubgroup
  obtain ⟨p, q, r, h₀⟩ := totalDegree_le_one_iff_fin_two.1 (mem_affineSubgroup.1 hα 0)
  obtain ⟨t, s, w, h₁⟩ := totalDegree_le_one_iff_fin_two.1 (mem_affineSubgroup.1 hα 1)
  -- The Jacobian determinant `p s - q t` is a unit, so `s` or `q` is.
  have hu := (Matrix.isUnit_iff_isUnit_det _).1 (α.isUnit_jacobiMatrixAt 0)
  have hdet : (TauCeti.jacobiMatrixAt (fun i ↦ α (X i)) 0).det = p * s + -(q * t) := by
    rw [Matrix.det_fin_two]
    simp [TauCeti.jacobiMatrixAt_apply, h₀, h₁, sub_eq_add_neg]
  rw [hdet] at hu
  obtain hu | hu := IsLocalRing.isUnit_or_isUnit_of_isUnit_add hu
  · obtain ⟨s, rfl⟩ := isUnit_of_mul_isUnit_right hu
    exact mem_sup_zpowers_swapAut h₀ h₁
  · obtain ⟨q, rfl⟩ := isUnit_of_mul_isUnit_left (IsUnit.neg_iff _ |>.1 hu)
    refine (Subgroup.mul_mem_cancel_right _ (Subgroup.mem_sup_right
      (Subgroup.mem_zpowers (swapAut R)))).1 (mem_sup_zpowers_swapAut
        (p := t) (q := s) (r := w) (t := p) (s := q) (w := r) ?_ ?_)
    · simp [h₁]
    · simp [h₀]

/-- The tame subgroup of the plane is generated by the affine and the triangular subgroups. -/
theorem tameSubgroup_fin_two :
    tameSubgroup (Fin 2) R = affineSubgroup (Fin 2) R ⊔ triangularSubgroup (Fin 2) R := by
  have hshear : (elementaryAutHom (R := R) (1 : Fin 2)).range ≤ triangularSubgroup (Fin 2) R := by
    rw [← range_shearAutHom, ← affineSubgroup_inf_triangularSubgroup_sup_range_shearAutHom]
    exact le_sup_right
  refine le_antisymm (tameSubgroup_le le_sup_left <| Fin.forall_fin_two.2
    ⟨?_, hshear.trans le_sup_right⟩) (sup_le affineSubgroup_le_tameSubgroup ?_)
  · rintro _ ⟨h, rfl⟩
    obtain ⟨p, hp⟩ := exists_toMvPolynomial_eq Fin.zero_ne_one h.toAdd.property
    have : elementaryAutHom 0 h = swapAut R * shearAutHom (.ofAdd p) * swapAut R := by
      refine algEquiv_ext <| Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · rw [swapAut_conj_shearAutHom_apply_X_zero, elementaryAutHom_apply_X_self]
        exact congr(X 0 + $hp.symm)
      · rw [swapAut_conj_shearAutHom_apply_X_one,
          elementaryAutHom_apply_X_of_ne _ _ Fin.zero_ne_one.symm]
    have hswap := Subgroup.mem_sup_left (T := triangularSubgroup (Fin 2) R)
      (swapAut_mem_affineSubgroup (R := R))
    rw [this]
    exact mul_mem (mul_mem hswap
      (Subgroup.mem_sup_right (shearAutHom_mem_triangularSubgroup _))) hswap
  · rw [← affineSubgroup_inf_triangularSubgroup_sup_range_shearAutHom, range_shearAutHom]
    refine sup_le (inf_le_left.trans affineSubgroup_le_tameSubgroup) ?_
    rintro _ ⟨h, rfl⟩
    exact elementaryAutHom_mem_tameSubgroup 1 h

end MvPolynomial
