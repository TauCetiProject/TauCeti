/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PolynomialLaw.Determinant.BaseChange
public import TauCeti.RingTheory.PolynomialLaw.Determinant.Continuous
public import TauCeti.RingTheory.PolynomialLaw.Determinant.MonoidAlgebra
public import Mathlib.RingTheory.Ideal.Quotient.Defs
import TauCeti.RingTheory.PolynomialLaw.Determinant.Reconstruction
import Mathlib.Topology.Algebra.Group.Neighborhood

/-!
# Changing the coefficients of a determinant on a monoid

For a ring map `φ : A →+* B`, transport `D.baseChange B` along
`MonoidAlgebra.tensorCommAlgEquivL` to obtain a determinant on `B[G]`.
Over every further coefficient algebra `T`, this evaluates on `T[G]` by the original law.
Thus successive changes of coefficients compose even over semirings.

Over rings, `isCoefficientChange_iff` lets one recognize this equality of laws by comparing
characteristic polynomials on the monoid elements alone. This allows one to specify reductions
of a determinant by their characteristic polynomials.

Coefficient change commutes with restriction along a monoid map
(`coefficientChange_comap_mapDomainAlgHom`), and coefficient change along a continuous ring map
preserves continuity (`IsContinuous.coefficientChange`). Conversely, a determinant is continuous
if its reductions modulo arbitrarily small ideals have locally constant characteristic coefficients
(`isContinuous_of_isLocallyConstant_coefficientChange`).

See [Chenevier, §1.1, Remark 1.4 and §2.30](https://arxiv.org/abs/0809.0415).
-/

public section

noncomputable section

open TensorProduct MonoidAlgebra Topology

namespace TauCeti.Determinant

variable {A B C G : Type*} [Monoid G] {d : ℕ}

section CommSemiring

variable [CommSemiring A] [CommSemiring B] [CommSemiring C]
  (D : Determinant A (MonoidAlgebra A G) d) (φ : A →+* B)

/-- Change the coefficients of a determinant on `G` along `φ`, using the induced
`A`-algebra structure on `B`. -/
def coefficientChange : Determinant B (MonoidAlgebra B G) d :=
  letI := φ.toAlgebra
  (D.baseChange B).comap (tensorCommAlgEquivL A B G).symm.toAlgHom

/-- Coefficient change is scalar extension under the canonical identification of the
extended monoid algebra with `B[G]`. -/
theorem coefficientChange_eq_comap [Algebra A B] :
    D.coefficientChange (algebraMap A B) =
      (D.baseChange B).comap (tensorCommAlgEquivL A B G).symm.toAlgHom := by
  exact congrArg (fun (_ : Algebra A B) ↦
    (D.baseChange B).comap (tensorCommAlgEquivL A B G).symm.toAlgHom) toAlgebra_algebraMap

/-- The ground value on an arbitrary element of `B[G]` is the evaluation of the original
law over `B` with its `A`-algebra structure given by `φ`. -/
theorem coefficientChange_apply (x : MonoidAlgebra B G) :
    D.coefficientChange φ x =
      letI := φ.toAlgebra
      D.evalMonoidAlgebra (of A G) B x := by
  let := φ.toAlgebra
  rw [coefficientChange, comap_apply, baseChange_apply,
    ← evalMonoidAlgebra_of_tensorCommAlgEquivL, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]

/-- Evaluation on arbitrary sums after a further extension uses the composite scalar map. -/
theorem evalMonoidAlgebra_coefficientChange (T : Type*) [CommSemiring T] [Algebra B T]
    (x : MonoidAlgebra T G) :
    (D.coefficientChange φ).evalMonoidAlgebra (of B G) T x =
      letI := ((algebraMap B T).comp φ).toAlgebra
      D.evalMonoidAlgebra (of A G) T x := by
  let := φ.toAlgebra
  let := ((algebraMap B T).comp φ).toAlgebra
  have : IsScalarTower A B T := IsScalarTower.of_algebraMap_eq' rfl
  unfold coefficientChange
  rw [evalMonoidAlgebra_comap, evalMonoidAlgebra_apply, rid_toFun_baseChange,
    evalMonoidAlgebra_apply]
  congr 2
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g t => simp [MonoidAlgebra.of_apply]

@[simp]
theorem coefficientChange_id : D.coefficientChange (RingHom.id A) = D := by
  apply ext_evalMonoidAlgebra
  intro T _ _ x
  rw [evalMonoidAlgebra_coefficientChange]
  exact congrArg (fun (_ : Algebra A T) ↦ D.evalMonoidAlgebra (of A G) T x) toAlgebra_algebraMap

@[simp]
theorem coefficientChange_coefficientChange (ψ : B →+* C) :
    (D.coefficientChange φ).coefficientChange ψ = D.coefficientChange (ψ.comp φ) := by
  apply ext_evalMonoidAlgebra
  intro T _ _ x
  rw [evalMonoidAlgebra_coefficientChange, evalMonoidAlgebra_coefficientChange,
    evalMonoidAlgebra_coefficientChange]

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
        (tensorCommAlgEquivL A B H).symm.toAlgHom =
      (tensorCommAlgEquivL A B G).symm.toAlgHom.comp
        (MonoidAlgebra.mapDomainAlgHom B B f) :=
    MonoidAlgebra.algHom_ext (fun h ↦ by simp) (Algebra.ext_id _ _ _)
  rw [coefficientChange, coefficientChange, baseChange_comap, ← comap_comp, ← comap_comp, h]

/-- Every characteristic coefficient commutes with change of coefficients. -/
@[simp]
theorem charCoeff_coefficientChange_mapRingHom (i : ℕ) (x : MonoidAlgebra A G) :
    (D.coefficientChange φ).charCoeff i (mapRingHom G φ x) = φ (D.charCoeff i x) := by
  let := φ.toAlgebra
  rw [coefficientChange, charCoeff_comap, AlgEquiv.coe_toAlgHom, ← RingHom.algebraMap_toAlgebra φ,
    tensorCommAlgEquivL_symm_mapRingHom, charCoeff_baseChange]

/-- On a sum with coefficients in the original ring, coefficient change maps the value. -/
@[simp]
theorem coefficientChange_apply_mapRingHom (x : MonoidAlgebra A G) :
    D.coefficientChange φ (mapRingHom G φ x) = φ (D x) := by
  simpa only [charCoeff_dim] using D.charCoeff_coefficientChange_mapRingHom φ d x

@[simp]
theorem trace_coefficientChange_mapRingHom (x : MonoidAlgebra A G) :
    (D.coefficientChange φ).trace (mapRingHom G φ x) = φ (D.trace x) := by
  rw [trace_apply, trace_apply, charCoeff_coefficientChange_mapRingHom]

@[simp↓]
theorem charCoeff_coefficientChange_of (i : ℕ) (g : G) :
    (D.coefficientChange φ).charCoeff i (of B G g) = φ (D.charCoeff i (of A G g)) := by
  simpa [MonoidAlgebra.of_apply] using D.charCoeff_coefficientChange_mapRingHom φ i (of A G g)

@[simp↓]
theorem coefficientChange_apply_of (g : G) :
    D.coefficientChange φ (of B G g) = φ (D (of A G g)) := by
  simpa only [charCoeff_dim] using D.charCoeff_coefficientChange_of φ d g

@[simp↓]
theorem trace_coefficientChange_of (g : G) :
    (D.coefficientChange φ).trace (of B G g) = φ (D.trace (of A G g)) := by
  rw [trace_apply, trace_apply, charCoeff_coefficientChange_of]

end CommSemiring

section CommRing

variable [CommRing A] [CommRing B] (D : Determinant A (MonoidAlgebra A G) d) (φ : A →+* B)
  (E : Determinant B (MonoidAlgebra B G) d)

/-- Changing coefficients maps the characteristic polynomial coefficientwise. -/
@[simp]
theorem charpoly_coefficientChange_mapRingHom (x : MonoidAlgebra A G) :
    (D.coefficientChange φ).charpoly (mapRingHom G φ x) = (D.charpoly x).map φ := by
  simp [charpoly_eq_sum, Polynomial.map_sum]

@[simp↓]
theorem charpoly_coefficientChange_of (g : G) :
    (D.coefficientChange φ).charpoly (of B G g) = (D.charpoly (of A G g)).map φ := by
  simpa [MonoidAlgebra.of_apply] using D.charpoly_coefficientChange_mapRingHom φ (of A G g)

/-- The characteristic polynomials of `E` on monoid elements are the images under `φ` of
those of `D`. -/
def IsCoefficientChange : Prop :=
  ∀ g : G, (D.charpoly (of A G g)).map φ = E.charpoly (of B G g)

theorem isCoefficientChange_iff_forall_charpoly :
    D.IsCoefficientChange φ E ↔
      ∀ g : G, (D.charpoly (of A G g)).map φ = E.charpoly (of B G g) :=
  Iff.rfl

/-- Testing on monoid elements characterizes coefficient change as an equality of laws. -/
@[simp]
theorem isCoefficientChange_iff :
    D.IsCoefficientChange φ E ↔ D.coefficientChange φ = E := by
  refine ⟨fun h ↦ eq_of_charpoly_eq _ _ fun g ↦ ?_, ?_⟩
  · rw [charpoly_coefficientChange_of, h g]
  · rintro rfl g
    rw [charpoly_coefficientChange_of]

/-- The coefficient change of `D` along `φ` is a coefficient change of `D` along `φ`. -/
theorem isCoefficientChange_coefficientChange :
    D.IsCoefficientChange φ (D.coefficientChange φ) :=
  (D.isCoefficientChange_iff φ _).2 rfl

/-- Coefficient change along a continuous ring map preserves continuity of determinants. -/
theorem IsContinuous.coefficientChange [TopologicalSpace G] [TopologicalSpace A]
    [TopologicalSpace B] {D : Determinant A (MonoidAlgebra A G) d} (hD : D.IsContinuous)
    {φ : A →+* B} (hφ : Continuous φ) : (D.coefficientChange φ).IsContinuous :=
  isContinuous_iff.2 fun i ↦ by
    simp only [charpoly_coefficientChange_of, Polynomial.coeff_map]
    exact hφ.comp (isContinuous_iff.1 hD i)

/-- A determinant on `A[G]` is continuous if its reductions modulo ideals `J i`, such that every
neighbourhood of `0` contains one of them, have locally constant characteristic coefficients. -/
theorem isContinuous_of_isLocallyConstant_coefficientChange [TopologicalSpace G]
    [TopologicalSpace A] [IsTopologicalAddGroup A] {ι : Type*} {J : ι → Ideal A}
    (hJ : ∀ U ∈ 𝓝 (0 : A), ∃ i, (J i : Set A) ⊆ U) (E : Determinant A (MonoidAlgebra A G) d)
    (h : ∀ i k, IsLocallyConstant fun g : G ↦
      ((E.coefficientChange (Ideal.Quotient.mk (J i))).charpoly (of (A ⧸ J i) G g)).coeff k) :
    E.IsContinuous := by
  refine isContinuous_iff.2 fun k ↦ continuous_iff_continuousAt.2 fun g ↦ ?_
  rw [ContinuousAt, ((𝓝 (0 : A)).basis_sets.nhds_of_zero _).tendsto_right_iff]
  intro U hU
  obtain ⟨i, hi⟩ := hJ U hU
  filter_upwards [(h i k).eventually_eq g] with g' hg'
  simp only [charpoly_coefficientChange_of, Polynomial.coeff_map] at hg'
  exact hi (Ideal.Quotient.eq.1 hg')

end CommRing

end TauCeti.Determinant
