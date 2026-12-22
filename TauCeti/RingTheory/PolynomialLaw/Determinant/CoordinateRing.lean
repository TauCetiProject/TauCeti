/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.RingQuot.Abelianization
public import TauCeti.RingTheory.DividedPowerAlgebra.RobyAlgebra
public import TauCeti.RingTheory.PolynomialLaw.Determinant
public import TauCeti.RingTheory.PolynomialLaw.Power

/-!
# The determinant coordinate ring

For a commutative semiring `A`, an `A`-algebra `R`, possibly noncommutative, and `d : ℕ`, the
*determinant coordinate ring* `Z_A(R, d) = Γ^d_A(R)^ab` is the abelianization of the Roby algebra
`Γ^d_A(R)`, the degree-`d` divided powers of `R` with their internal product. Since the algebra
maps out of the Roby algebra classify the multiplicative polynomial laws homogeneous of degree
`d`, and an algebra map to a commutative algebra kills every commutator, the `A`-algebra maps
`Z_A(R, d) → B` to a commutative `A`-algebra `B` are the multiplicative laws `R → B` homogeneous of
degree `d`, by composition with the universal law `x ↦ γ_d(x)`. For `B = A` these are the
`d`-dimensional `A`-valued determinants on `R`.

Two computations check the construction: `Z_A(R, 1)` is the abelianization of `R`, and
`Z_A(A, d)` is `A` itself, with universal law `a ↦ a ^ d`.

## Main declarations

* `TauCeti.Determinant.CoordinateRing A R d`: the determinant coordinate ring `Z_A(R, d)`.
* `TauCeti.Determinant.CoordinateRing.gamma`: the universal multiplicative law `R → Z_A(R, d)`,
  homogeneous of degree `d`.
* `TauCeti.Determinant.CoordinateRing.algHomEquiv`: algebra maps `Z_A(R, d) → B` to a commutative
  algebra `B` are the multiplicative laws `R → B` homogeneous of degree `d`.
* `TauCeti.Determinant.CoordinateRing.algHomEquivDeterminant`: the `A`-points of `Z_A(R, d)` are
  the `d`-dimensional `A`-valued determinants on `R`.
* `TauCeti.Determinant.CoordinateRing.dimOneAlgEquiv`: `Z_A(R, 1)` is the abelianization of `R`.
* `TauCeti.Determinant.CoordinateRing.selfAlgEquiv`: `Z_A(A, d) ≅ A`, with `γ_d(a) ↦ a ^ d`.

## References

* [G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings*, Proposition 1.6 and Example 1.7](https://arxiv.org/abs/0809.0415)
* [N. Roby, *Lois polynômes multiplicatives universelles*, C. R. Acad. Sci. Paris 290 (1980)]
-/

public section

noncomputable section

universe u

open DividedPowerAlgebra

namespace TauCeti

namespace Determinant

variable (A : Type u) [CommSemiring A] (R : Type*) [Semiring R] [Algebra A R] (d : ℕ)

/-- The **determinant coordinate ring** `Z_A(R, d) = Γ^d_A(R)^ab`: the abelianization of the
Roby algebra `Γ^d_A(R)`, the degree-`d` divided powers of `R` with their internal product. Its
`A`-algebra maps to a commutative `A`-algebra `B` are the multiplicative polynomial laws `R → B`
homogeneous of degree `d` (`TauCeti.Determinant.CoordinateRing.algHomEquiv`); for `B = A`, the
`d`-dimensional determinants on `R`. -/
abbrev CoordinateRing : Type _ :=
  RingQuot (commRel (RobyAlgebra A R d))

namespace CoordinateRing

/-- The universal multiplicative law `R → Z_A(R, d)`, homogeneous of degree `d`, sending `x` to
the class of `γ_d(x)`. -/
def gamma : R →ₚₗ[A] CoordinateRing A R d :=
  (RingQuot.mkAlgHom A (commRel (RobyAlgebra A R d))).toLinearMap.toPolynomialLaw.comp
    (RobyAlgebra.gamma A R d)

variable {A R d}

/-- The universal law sends `x` to the class of `γ_d(x)`. -/
theorem ground_gamma_apply (x : R) :
    (gamma A R d).ground x =
      RingQuot.mkAlgHom A (commRel (RobyAlgebra A R d)) ((RobyAlgebra.gamma A R d).ground x) := by
  rw [gamma, PolynomialLaw.ground_comp, LinearMap.ground_toPolynomialLaw, AlgHom.toLinearMap_apply]

/-- The universal law is homogeneous of degree `d`. -/
theorem isHomogeneousOfDegree_gamma : (gamma A R d).IsHomogeneousOfDegree d := by
  simpa [gamma] using
    (RingQuot.mkAlgHom A _).toLinearMap.isHomogeneousOfDegree_toPolynomialLaw.comp
      (RobyAlgebra.isHomogeneousOfDegree_gamma (R := A) (A := R) (d := d))

/-- The universal law followed by the law of a linear map out of `Z_A(R, d)` is homogeneous of
degree `d`. -/
theorem isHomogeneousOfDegree_toPolynomialLaw_comp_gamma {M : Type*} [AddCommMonoid M]
    [Module A M] (u : CoordinateRing A R d →ₗ[A] M) :
    (u.toPolynomialLaw.comp (gamma A R d)).IsHomogeneousOfDegree d := by
  simpa using u.isHomogeneousOfDegree_toPolynomialLaw.comp isHomogeneousOfDegree_gamma

/-- The universal law is multiplicative. -/
theorem isMultiplicative_gamma : (gamma A R d).IsMultiplicative :=
  (RingQuot.mkAlgHom A _).isMultiplicative_toPolynomialLaw.comp RobyAlgebra.isMultiplicative_gamma

/-- `γ_d(x y) = γ_d(x) γ_d(y)` in `Z_A(R, d)`. -/
@[simp]
theorem ground_gamma_mul (x y : R) :
    (gamma A R d).ground (x * y) = (gamma A R d).ground x * (gamma A R d).ground y :=
  isMultiplicative_gamma.ground_mul x y

/-- The unit of `Z_A(R, d)` is `γ_d(1)`. -/
@[simp]
theorem ground_gamma_one : (gamma A R d).ground 1 = 1 :=
  isMultiplicative_gamma.ground_one

variable (A R d) (B : Type*) [CommSemiring B] [Algebra A B]

/-- **The determinant coordinate ring represents multiplicative laws**: for a commutative
`A`-algebra `B`, the `A`-algebra maps `Z_A(R, d) → B` are the multiplicative polynomial laws
`R → B` homogeneous of degree `d`, by composition with the universal law `gamma A R d`. -/
def algHomEquiv :
    (CoordinateRing A R d →ₐ[A] B) ≃
      {f : R →ₚₗ[A] B // f.IsHomogeneousOfDegree d ∧ f.IsMultiplicative} :=
  (commRelAlgHomEquiv (RobyAlgebra A R d) A B).trans (RobyAlgebra.algHomEquiv A R d B)

variable {A R d B}

/-- The law attached to an algebra map out of `Z_A(R, d)` is its composition with the universal
law. -/
@[simp]
theorem coe_algHomEquiv_apply (φ : CoordinateRing A R d →ₐ[A] B) :
    (algHomEquiv A R d B φ : R →ₚₗ[A] B) = φ.toLinearMap.toPolynomialLaw.comp (gamma A R d) := by
  rw [algHomEquiv, Equiv.trans_apply, RobyAlgebra.coe_algHomEquiv_apply, gamma,
    commRelAlgHomEquiv_apply, AlgHom.comp_toLinearMap, LinearMap.toPolynomialLaw_comp,
    PolynomialLaw.comp_assoc]

/-- The law attached to an algebra map `φ` out of `Z_A(R, d)` takes the value `φ (γ_d(x))` at
`x`. -/
theorem ground_algHomEquiv_apply (φ : CoordinateRing A R d →ₐ[A] B) (x : R) :
    (algHomEquiv A R d B φ : R →ₚₗ[A] B).ground x = φ ((gamma A R d).ground x) := by
  rw [coe_algHomEquiv_apply, PolynomialLaw.ground_comp, LinearMap.ground_toPolynomialLaw,
    AlgHom.toLinearMap_apply]

/-- The algebra map classifying a multiplicative law `f`, composed with the universal law, is
`f`. -/
@[simp]
theorem algHomEquiv_symm_comp_gamma
    (f : {f : R →ₚₗ[A] B // f.IsHomogeneousOfDegree d ∧ f.IsMultiplicative}) :
    ((algHomEquiv A R d B).symm f).toLinearMap.toPolynomialLaw.comp (gamma A R d) = f := by
  rw [← coe_algHomEquiv_apply, Equiv.apply_symm_apply]

/-- The algebra map classifying a multiplicative law `f` sends the class of `γ_d(x)` to `f x`. -/
@[simp]
theorem algHomEquiv_symm_apply_ground_gamma
    (f : {f : R →ₚₗ[A] B // f.IsHomogeneousOfDegree d ∧ f.IsMultiplicative}) (x : R) :
    (algHomEquiv A R d B).symm f ((gamma A R d).ground x) = (f : R →ₚₗ[A] B).ground x := by
  rw [ground_gamma_apply, algHomEquiv, Equiv.symm_trans_apply,
    commRelAlgHomEquiv_symm_apply_mkAlgHom, RobyAlgebra.algHomEquiv_symm_apply_ground_gamma]

/-- Algebra maps out of `Z_A(R, d)` to a commutative algebra agree if their compositions with the
universal law agree. -/
@[ext 1200]
theorem algHom_ext {φ ψ : CoordinateRing A R d →ₐ[A] B}
    (h : φ.toLinearMap.toPolynomialLaw.comp (gamma A R d) =
      ψ.toLinearMap.toPolynomialLaw.comp (gamma A R d)) : φ = ψ :=
  (algHomEquiv A R d B).injective <| Subtype.ext <| by
    rw [coe_algHomEquiv_apply, coe_algHomEquiv_apply, h]

/-- The classification is natural in the target algebra: postcomposing an algebra map with
`ψ : B →ₐ[A] C` postcomposes its law with the law of `ψ`. -/
theorem algHomEquiv_comp {C : Type*} [CommSemiring C] [Algebra A C] (ψ : B →ₐ[A] C)
    (φ : CoordinateRing A R d →ₐ[A] B) :
    (algHomEquiv A R d C (ψ.comp φ) : R →ₚₗ[A] C) =
      ψ.toLinearMap.toPolynomialLaw.comp (algHomEquiv A R d B φ) := by
  rw [coe_algHomEquiv_apply, coe_algHomEquiv_apply, AlgHom.comp_toLinearMap,
    LinearMap.toPolynomialLaw_comp, PolynomialLaw.comp_assoc]

variable (A R d)

/-- **The determinant coordinate ring represents determinants**: the `A`-algebra maps
`Z_A(R, d) → A` are the `d`-dimensional `A`-valued determinants on `R`, by composition with the
universal law. -/
def algHomEquivDeterminant : (CoordinateRing A R d →ₐ[A] A) ≃ Determinant A R d where
  toFun φ := ⟨algHomEquiv A R d A φ, (algHomEquiv A R d A φ).property.1,
    (algHomEquiv A R d A φ).property.2⟩
  invFun D := (algHomEquiv A R d A).symm ⟨D.toLaw, D.isHomogeneousOfDegree, D.isMultiplicative⟩
  left_inv φ := by simp only [Subtype.coe_eta, Equiv.symm_apply_apply]
  right_inv D := by
    ext1
    simp only [Equiv.apply_symm_apply]

variable {A R d}

/-- The law of the determinant attached to `φ : Z_A(R, d) → A` is the composition of `φ` with the
universal law. -/
@[simp]
theorem toLaw_algHomEquivDeterminant_apply (φ : CoordinateRing A R d →ₐ[A] A) :
    (algHomEquivDeterminant A R d φ).toLaw = φ.toLinearMap.toPolynomialLaw.comp (gamma A R d) :=
  coe_algHomEquiv_apply φ

/-- The determinant attached to `φ : Z_A(R, d) → A` takes the value `φ (γ_d(x))` at `x`. -/
@[simp]
theorem algHomEquivDeterminant_apply_apply (φ : CoordinateRing A R d →ₐ[A] A) (x : R) :
    algHomEquivDeterminant A R d φ x = φ ((gamma A R d).ground x) := by
  rw [← Determinant.ground_toLaw]
  exact ground_algHomEquiv_apply φ x

/-- The algebra map classifying a determinant `D` sends the class of `γ_d(x)` to `D x`. -/
@[simp]
theorem algHomEquivDeterminant_symm_apply_ground_gamma (D : Determinant A R d) (x : R) :
    (algHomEquivDeterminant A R d).symm D ((gamma A R d).ground x) = D x := by
  rw [← D.ground_toLaw]
  exact algHomEquiv_symm_apply_ground_gamma _ x

/-- In degree one, the algebra map `Z_A(R, 1) → B` classifying an algebra map `f : R → B`,
composed with the universal law, is the law of `f`. -/
private theorem algHomEquiv_symm_algHomEquiv_comp_gamma (f : R →ₐ[A] B) :
    ((algHomEquiv A R 1 B).symm
        (PolynomialLaw.algHomEquiv A R B f)).toLinearMap.toPolynomialLaw.comp (gamma A R 1) =
      f.toLinearMap.toPolynomialLaw := by
  rw [algHomEquiv_symm_comp_gamma, PolynomialLaw.coe_algHomEquiv_apply]

/-- The algebra map `R^ab → Z_A(R, 1)` induced by `x ↦ γ_1(x)`, composed with the quotient map
`R → R^ab`, is the universal law of `Z_A(R, 1)`. -/
private theorem commRelAlgHomEquiv_symm_toAlgHom_comp_mkAlgHom :
    ((commRelAlgHomEquiv R A _).symm (isHomogeneousOfDegree_gamma.toAlgHom
        isMultiplicative_gamma)).toLinearMap.toPolynomialLaw.comp
      (RingQuot.mkAlgHom A (commRel R)).toLinearMap.toPolynomialLaw = gamma A R 1 := by
  rw [← LinearMap.toPolynomialLaw_comp, ← AlgHom.comp_toLinearMap,
    commRelAlgHomEquiv_symm_comp_mkAlgHom,
    PolynomialLaw.IsHomogeneousOfDegree.toPolynomialLaw_toAlgHom]

variable (A R) in
/-- In degree one the determinant coordinate ring is the abelianization of `R`:
`Z_A(R, 1) ≅ R^ab`, sending the class of `γ_1(x)` to the class of `x`. -/
def dimOneAlgEquiv : CoordinateRing A R 1 ≃ₐ[A] RingQuot (commRel R) :=
  AlgEquiv.ofAlgHom
    ((algHomEquiv A R 1 _).symm
      (PolynomialLaw.algHomEquiv A R _ (RingQuot.mkAlgHom A (commRel R))))
    ((commRelAlgHomEquiv R A _).symm
      (isHomogeneousOfDegree_gamma.toAlgHom isMultiplicative_gamma))
    (RingQuot.ringQuot_ext' A _ _ <| AlgHom.ext fun x ↦ by simp)
    (algHom_ext <| by
      rw [AlgHom.comp_toLinearMap, LinearMap.toPolynomialLaw_comp, ← PolynomialLaw.comp_assoc,
        algHomEquiv_symm_algHomEquiv_comp_gamma, commRelAlgHomEquiv_symm_toAlgHom_comp_mkAlgHom,
        AlgHom.toLinearMap_id, LinearMap.toPolynomialLaw_id, PolynomialLaw.id_comp])

/-- The isomorphism `Z_A(R, 1) ≅ R^ab` sends the class of `γ_1(x)` to the class of `x`. -/
@[simp]
theorem dimOneAlgEquiv_ground_gamma (x : R) :
    dimOneAlgEquiv A R ((gamma A R 1).ground x) = RingQuot.mkAlgHom A (commRel R) x := by
  simp [dimOneAlgEquiv]

/-- The isomorphism `R^ab ≅ Z_A(R, 1)` sends the class of `x` to the class of `γ_1(x)`. -/
@[simp]
theorem dimOneAlgEquiv_symm_mkAlgHom (x : R) :
    (dimOneAlgEquiv A R).symm (RingQuot.mkAlgHom A (commRel R) x) = (gamma A R 1).ground x := by
  rw [AlgEquiv.symm_apply_eq, dimOneAlgEquiv_ground_gamma]

variable (A d) in
/-- The determinant coordinate ring of the base ring is the base ring: `Z_A(A, d) ≅ A`, the
universal law being `a ↦ a ^ d`. -/
def selfAlgEquiv : CoordinateRing A A d ≃ₐ[A] A :=
  AlgEquiv.ofAlgHom
    ((algHomEquiv A A d A).symm ⟨PolynomialLaw.power A A d,
      PolynomialLaw.isHomogeneousOfDegree_power d, PolynomialLaw.isMultiplicative_power A A d⟩)
    (Algebra.ofId A _)
    (Subsingleton.elim _ _)
    (algHom_ext <| PolynomialLaw.IsHomogeneousOfDegree.ext_ring
      (isHomogeneousOfDegree_toPolynomialLaw_comp_gamma _)
      (isHomogeneousOfDegree_toPolynomialLaw_comp_gamma _)
      (by simp [PolynomialLaw.ground_id_apply]))

/-- The universal law of `Z_A(A, d)`, read in `A` through `selfAlgEquiv`, is `a ↦ a ^ d`. -/
theorem selfAlgEquiv_comp_gamma :
    (selfAlgEquiv A d).toLinearMap.toPolynomialLaw.comp (gamma A A d) =
      PolynomialLaw.power A A d :=
  algHomEquiv_symm_comp_gamma _

/-- The isomorphism `A ≅ Z_A(A, d)` is the structure map. -/
@[simp]
theorem selfAlgEquiv_symm_apply (a : A) :
    (selfAlgEquiv A d).symm a = algebraMap A (CoordinateRing A A d) a := by
  simp [selfAlgEquiv]

/-- The isomorphism `Z_A(A, d) ≅ A` sends the class of `γ_d(a)` to `a ^ d`. -/
@[simp]
theorem selfAlgEquiv_ground_gamma (a : A) : selfAlgEquiv A d ((gamma A A d).ground a) = a ^ d := by
  simp [selfAlgEquiv]

end CoordinateRing

end Determinant

end TauCeti
