/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PolynomialLaw.Determinant.BaseChange
public import TauCeti.RingTheory.PolynomialLaw.Determinant.Continuous
public import TauCeti.RingTheory.TensorProduct.MonoidAlgebra
import TauCeti.RingTheory.PolynomialLaw.Determinant.Reconstruction

/-!
# Coefficient change of determinants on monoid algebras

For a monoid `G`, a ring map `φ : A →+* B` and a `d`-dimensional determinant `D` on `A[G]`, the
*coefficient change* `D.coefficientChange φ` is the `d`-dimensional determinant on `B[G]`
obtained from the scalar extension `D ⊗_A B` (`TauCeti.Determinant.baseChange`, for the
`A`-algebra structure on `B` given by `φ`) by restriction along the `B`-algebra map
`B[G] → B ⊗[A] A[G]`, `g ↦ 1 ⊗ g` (the inverse of `MonoidAlgebra.tensorCommAlgEquivL`); no
commutativity of `G` is needed. On the image of `x ∈ A[G]` under the coefficient map
`A[G] → B[G]` it takes the value `φ (D x)`, and its characteristic coefficients, trace and
characteristic polynomial there are the images of those of `D` at `x`. Coefficient change along
the identity is `D` and coefficient change along a composite is the iterated coefficient change,
as equalities of polynomial laws.

Since a determinant on `B[G]` is determined by its characteristic polynomials at the elements of
`G` (`TauCeti.Determinant.eq_of_charpoly_eq`), a determinant `E` on `B[G]` is the coefficient
change of `D` exactly when `χ_E(g, X)` is the coefficientwise image of `χ_D(g, X)` for every
`g ∈ G` (`TauCeti.Determinant.isCoefficientChange_iff_coefficientChange_eq`). This is the
comparison between determinants over a coefficient ring and over its quotients and products that
is used when continuous determinants over a compact ring are glued from their images in a jointly
injective family of rings, or when a determinant over a complete ring is assembled from its
reductions modulo a descending chain of ideals.

## Main declarations

* `TauCeti.Determinant.coefficientChange`: the coefficient change of a determinant on `A[G]`
  along a ring map `A →+* B`.
* `TauCeti.Determinant.coefficientChange_apply_mapRingHom`,
  `TauCeti.Determinant.charCoeff_coefficientChange_mapRingHom`,
  `TauCeti.Determinant.trace_coefficientChange_mapRingHom`,
  `TauCeti.Determinant.charpoly_coefficientChange_mapRingHom`: values, characteristic
  coefficients, trace and characteristic polynomial on the image of the coefficient map.
* `TauCeti.Determinant.coefficientChange_id`,
  `TauCeti.Determinant.coefficientChange_coefficientChange`: functoriality.
* `TauCeti.Determinant.IsCoefficientChange`: the characteristic-polynomial form of coefficient
  change, and `TauCeti.Determinant.isCoefficientChange_iff_coefficientChange_eq` identifying it
  with `coefficientChange`.
* `TauCeti.Determinant.coefficientChange_algebraMap`: for an `A`-algebra `B`, coefficient change
  along `algebraMap A B` is scalar extension followed by restriction to `B[G]`.
* `TauCeti.Determinant.coefficientChange_comap_mapDomainAlgHom`: compatibility with restriction
  along a monoid map.
* `TauCeti.Determinant.IsContinuous.coefficientChange`: coefficient change along a continuous
  ring map preserves continuity.

## References

* [G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings*, §1.1, Remark 1.4 and
  §2.30](https://arxiv.org/abs/0809.0415)
-/

public section

noncomputable section

universe u

open TensorProduct Polynomial

namespace TauCeti

namespace Determinant

section CommSemiring

variable {A : Type u} [CommSemiring A] {G : Type*} [Monoid G] {d : ℕ}
  {B : Type*} [CommSemiring B]

/-- The coefficient change `D.coefficientChange φ` of a determinant `D` on `A[G]` along a ring
map `φ : A →+* B`: the scalar extension of `D` to `B` (an `A`-algebra through `φ`), restricted
along `B[G] → B ⊗[A] A[G]`, `g ↦ 1 ⊗ g`. -/
def coefficientChange (D : Determinant A (MonoidAlgebra A G) d) (φ : A →+* B) :
    Determinant B (MonoidAlgebra B G) d :=
  letI := φ.toAlgebra
  (D.baseChange B).comap (MonoidAlgebra.tensorCommAlgEquivL A B G).symm.toAlgHom

variable (D : Determinant A (MonoidAlgebra A G) d) (φ : A →+* B)

/-- The value of the coefficient change at the image of `x ∈ A[G]` under the coefficient map
`A[G] → B[G]` is `φ (D x)`. -/
@[simp]
theorem coefficientChange_apply_mapRingHom (x : MonoidAlgebra A G) :
    D.coefficientChange φ (MonoidAlgebra.mapRingHom G φ x) = φ (D x) := by
  let := φ.toAlgebra
  have hx : (MonoidAlgebra.tensorCommAlgEquivL A B G).symm.toAlgHom
      (MonoidAlgebra.mapRingHom G φ x) = 1 ⊗ₜ x :=
    (AlgEquiv.symm_apply_eq _).2 (MonoidAlgebra.tensorCommAlgEquivL_one_tmul A B G x).symm
  rw [coefficientChange, comap_apply, hx, baseChange_apply_one_tmul, RingHom.algebraMap_toAlgebra]

/-- The value of the coefficient change at `g ∈ G` is the image of the value of `D` at `g`. -/
theorem coefficientChange_apply_of (g : G) :
    D.coefficientChange φ (MonoidAlgebra.of B G g) = φ (D (MonoidAlgebra.of A G g)) := by
  simpa using D.coefficientChange_apply_mapRingHom φ (MonoidAlgebra.of A G g)

/-- The characteristic coefficients of the coefficient change at the image of `x ∈ A[G]` are the
images of those of `D` at `x`. -/
@[simp]
theorem charCoeff_coefficientChange_mapRingHom (i : ℕ) (x : MonoidAlgebra A G) :
    (D.coefficientChange φ).charCoeff i (MonoidAlgebra.mapRingHom G φ x) =
      φ (D.charCoeff i x) := by
  let := φ.toAlgebra
  have hx : (MonoidAlgebra.tensorCommAlgEquivL A B G).symm.toAlgHom
      (MonoidAlgebra.mapRingHom G φ x) = 1 ⊗ₜ x :=
    (AlgEquiv.symm_apply_eq _).2 (MonoidAlgebra.tensorCommAlgEquivL_one_tmul A B G x).symm
  rw [coefficientChange, charCoeff_comap, hx, charCoeff_baseChange, RingHom.algebraMap_toAlgebra]

/-- The characteristic coefficients of the coefficient change at `g ∈ G` are the images of those
of `D` at `g`. -/
theorem charCoeff_coefficientChange_of (i : ℕ) (g : G) :
    (D.coefficientChange φ).charCoeff i (MonoidAlgebra.of B G g) =
      φ (D.charCoeff i (MonoidAlgebra.of A G g)) := by
  simpa using D.charCoeff_coefficientChange_mapRingHom φ i (MonoidAlgebra.of A G g)

/-- The trace of the coefficient change at the image of `x ∈ A[G]` is the image of the trace of
`D` at `x`. -/
@[simp]
theorem trace_coefficientChange_mapRingHom (x : MonoidAlgebra A G) :
    (D.coefficientChange φ).trace (MonoidAlgebra.mapRingHom G φ x) = φ (D.trace x) := by
  rw [trace_apply, trace_apply, charCoeff_coefficientChange_mapRingHom]

/-- For an `A`-algebra `B`, coefficient change along `algebraMap A B` is the scalar extension
`D ⊗_A B` restricted along `B[G] → B ⊗[A] A[G]`, `g ↦ 1 ⊗ g`, for the given `A`-algebra
structure on `B`. -/
theorem coefficientChange_algebraMap [Algebra A B] :
    D.coefficientChange (algebraMap A B) =
      (D.baseChange B).comap (MonoidAlgebra.tensorCommAlgEquivL A B G).symm.toAlgHom := by
  -- The `A`-algebra structure induced by `algebraMap A B` is the given one; `congr!` reduces the
  -- goal to this equality of instances, on which both scalar extensions depend.
  have h : (algebraMap A B).toAlgebra = ‹Algebra A B› :=
    Algebra.algebra_ext _ _ fun _ ↦ rfl
  rw [coefficientChange]
  congr!

/-- Coefficient change along the identity of `A` is `D`, as a polynomial law. -/
@[simp]
theorem coefficientChange_id : D.coefficientChange (RingHom.id A) = D := by
  have h : (MonoidAlgebra.tensorCommAlgEquivL A A G).symm.toAlgHom =
      (Algebra.TensorProduct.lid A (MonoidAlgebra A G)).symm.toAlgHom :=
    MonoidAlgebra.algHom_ext (fun g ↦ by simp) (Algebra.ext_id _ _ _)
  rw [← Algebra.algebraMap_self, coefficientChange_algebraMap, h, comap_baseChange_self]

/-- Coefficient change along `ψ ∘ φ` is coefficient change along `φ` followed by coefficient
change along `ψ`, as polynomial laws. -/
@[simp]
theorem coefficientChange_coefficientChange {C : Type*} [CommSemiring C] (ψ : B →+* C) :
    (D.coefficientChange φ).coefficientChange ψ = D.coefficientChange (ψ.comp φ) := by
  let := φ.toAlgebra
  let := ψ.toAlgebra
  let : Algebra A C := (ψ.comp φ).toAlgebra
  have : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  -- Both sides are restrictions of `D ⊗_A C`; compare the two algebra maps
  -- `C[G] → C ⊗[A] A[G]` on the elements of `G`.
  have h : (TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv A B (MonoidAlgebra A G)
      C).toAlgHom.comp ((Algebra.TensorProduct.map (AlgHom.id C C)
        (MonoidAlgebra.tensorCommAlgEquivL A B G).symm.toAlgHom).comp
          (MonoidAlgebra.tensorCommAlgEquivL B C G).symm.toAlgHom) =
      (MonoidAlgebra.tensorCommAlgEquivL A C G).symm.toAlgHom :=
    MonoidAlgebra.algHom_ext (fun g ↦ by simp) (Algebra.ext_id _ _ _)
  rw [coefficientChange, coefficientChange, coefficientChange, baseChange_comap,
    baseChange_baseChange, ← comap_comp, ← comap_comp, h]

/-- Coefficient change commutes with restriction along `A[H] → A[G]` for a monoid map
`f : H →* G`, as polynomial laws. -/
@[simp]
theorem coefficientChange_comap_mapDomainAlgHom {H : Type*} [Monoid H] (f : H →* G) :
    (D.comap (MonoidAlgebra.mapDomainAlgHom A A f)).coefficientChange φ =
      (D.coefficientChange φ).comap (MonoidAlgebra.mapDomainAlgHom B B f) := by
  let := φ.toAlgebra
  -- Both sides are restrictions of `D ⊗_A B`; compare the two algebra maps
  -- `B[H] → B ⊗[A] A[G]` on the elements of `H`.
  have h : (Algebra.TensorProduct.map (AlgHom.id B B)
      (MonoidAlgebra.mapDomainAlgHom A A f)).comp
        (MonoidAlgebra.tensorCommAlgEquivL A B H).symm.toAlgHom =
      (MonoidAlgebra.tensorCommAlgEquivL A B G).symm.toAlgHom.comp
        (MonoidAlgebra.mapDomainAlgHom B B f) :=
    MonoidAlgebra.algHom_ext (fun h ↦ by simp) (Algebra.ext_id _ _ _)
  rw [coefficientChange, coefficientChange, baseChange_comap, ← comap_comp, ← comap_comp, h]

end CommSemiring

section CommRing

variable {A : Type u} [CommRing A] {G : Type*} [Monoid G] {d : ℕ} {B : Type*} [CommRing B]
  (D : Determinant A (MonoidAlgebra A G) d) (φ : A →+* B)

/-- The characteristic polynomial of the coefficient change at the image of `x ∈ A[G]` is the
coefficientwise image of the characteristic polynomial of `D` at `x`. -/
@[simp]
theorem charpoly_coefficientChange_mapRingHom (x : MonoidAlgebra A G) :
    (D.coefficientChange φ).charpoly (MonoidAlgebra.mapRingHom G φ x) =
      (D.charpoly x).map φ := by
  simp [charpoly_eq_sum, Polynomial.map_sum]

/-- The characteristic polynomial of the coefficient change at `g ∈ G` is the coefficientwise
image of the characteristic polynomial of `D` at `g`. -/
theorem charpoly_coefficientChange_of (g : G) :
    (D.coefficientChange φ).charpoly (MonoidAlgebra.of B G g) =
      (D.charpoly (MonoidAlgebra.of A G g)).map φ := by
  simpa using D.charpoly_coefficientChange_mapRingHom φ (MonoidAlgebra.of A G g)

/-- A determinant `E` on `B[G]` is a coefficient change of the determinant `D` on `A[G]` along
`φ : A →+* B` if at every `g ∈ G` its characteristic polynomial is the coefficientwise image of
that of `D`. By `TauCeti.Determinant.isCoefficientChange_iff_coefficientChange_eq` this holds
exactly when `E = D.coefficientChange φ`. -/
def IsCoefficientChange (D : Determinant A (MonoidAlgebra A G) d) (φ : A →+* B)
    (E : Determinant B (MonoidAlgebra B G) d) : Prop :=
  ∀ g : G, (D.charpoly (MonoidAlgebra.of A G g)).map φ = E.charpoly (MonoidAlgebra.of B G g)

/-- `D.IsCoefficientChange φ E` unfolded: at every `g ∈ G` the characteristic polynomial of `E`
is the coefficientwise image of that of `D`. -/
theorem isCoefficientChange_iff {E : Determinant B (MonoidAlgebra B G) d} :
    D.IsCoefficientChange φ E ↔
      ∀ g : G,
        (D.charpoly (MonoidAlgebra.of A G g)).map φ = E.charpoly (MonoidAlgebra.of B G g) :=
  Iff.rfl

/-- A determinant `E` on `B[G]` is a coefficient change of `D` along `φ` exactly when it is the
coefficient change `D.coefficientChange φ`, as a polynomial law. -/
theorem isCoefficientChange_iff_coefficientChange_eq {E : Determinant B (MonoidAlgebra B G) d} :
    D.IsCoefficientChange φ E ↔ D.coefficientChange φ = E := by
  refine ⟨fun h ↦ eq_of_charpoly_eq _ _ fun g ↦ ?_, fun h g ↦ ?_⟩
  · rw [charpoly_coefficientChange_of, h g]
  · rw [← h, charpoly_coefficientChange_of]

/-- The coefficient change of `D` along `φ` is a coefficient change of `D` along `φ`. -/
theorem isCoefficientChange_coefficientChange :
    D.IsCoefficientChange φ (D.coefficientChange φ) :=
  (D.isCoefficientChange_iff_coefficientChange_eq φ).2 rfl

/-- Coefficient change along a continuous ring map preserves continuity of determinants. -/
theorem IsContinuous.coefficientChange [TopologicalSpace G] [TopologicalSpace A]
    [TopologicalSpace B] {D : Determinant A (MonoidAlgebra A G) d} (hD : D.IsContinuous)
    {φ : A →+* B} (hφ : Continuous φ) : (D.coefficientChange φ).IsContinuous :=
  isContinuous_iff.2 fun i ↦ by
    simp only [charpoly_coefficientChange_of, coeff_map]
    exact hφ.comp (isContinuous_iff.1 hD i)

end CommRing

end Determinant

end TauCeti
