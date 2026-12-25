/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.JordanChevalley.Matrix
public import TauCeti.RepresentationTheory.WeilDeligne.AlgebraicComposition.Product
public import TauCeti.RepresentationTheory.WeilDeligne.FrobeniusSemisimplification.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Representation.JordanDecomposition
import TauCeti.LinearAlgebra.JordanChevalley.Basis

/-!
# Frobenius semisimplification commutes with algebraic representations

Let `ρ` be a finite-dimensional algebraic representation of `GLₙ`, or of a finite product of general
linear groups, over a field of characteristic zero. The Frobenius semisimplification of a composite
`ρ ∘ (r, N)` is the composite of `ρ` with the Frobenius semisimplification of `(r, N)`. This is an
equality of parameters: both have monodromy `dρ(N)`, and `ρ` carries the semisimple factor of each
`r(w)` to the semisimple factor of `ρ(r(w))`.

## Main results

* `TauCeti.WeilDeligneParameter.frobeniusSemisimplification_algebraicCompPi`: representations of a
  product `∏ᵢ GL(Vᵢ)`.
* `TauCeti.WeilDeligneParameter.frobeniusSemisimplification_algebraicComp`: representations of
  `GL(V)`.
* `TauCeti.WeilDeligneParameter.finite_image_algebraicCompPi_r_ker`,
  `.finite_image_algebraicComp_r_ker`: the composite has finite inertia image if the given
  parameters have.

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in *Modular functions
  of one variable II*, Lecture Notes in Math. 349 (1973), §8.4.1, p. 568 and §§8.5–8.6, p. 570.
-/

public section

namespace TauCeti.WeilDeligneParameter

open GeneralLinear LinearMap.GeneralLinearGroup

universe u

variable {E : Type u} [Field E] {W : Type*} [Group W] [TopologicalSpace W]
  [SeparatelyContinuousMul W] {deg : W →* Multiplicative ℤ} {q : ℕ}

section Matrix

variable {V : Type*} [AddCommGroup V] [Module E V] {n : ℕ}

omit [SeparatelyContinuousMul W] in
/-- The matrices of a parameter have finite inertia image if the parameter has. -/
theorem finite_image_matrixHom_ker (D : WeilDeligneParameter E W V deg q)
    (b : Module.Basis (Fin n) E V) (hI : (D.r '' (deg.ker : Set W)).Finite) :
    (D.matrixHom b '' (deg.ker : Set W)).Finite := by
  refine Set.Finite.of_finite_image ((hI.image (LinearMap.toMatrix b b)).subset ?_)
    Units.val_injective.injOn
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  exact ⟨_, ⟨w, hw, rfl⟩, (D.coe_matrixHom b w).symm⟩

/-- The matrices of the Frobenius semisimplification are the semisimple factors of the matrices of
the parameter. -/
theorem matrixHom_frobeniusSemisimplification [CharZero E] [FiniteDimensional E V]
    (D : WeilDeligneParameter E W V deg q) (hI : (D.r '' (deg.ker : Set W)).Finite)
    (b : Module.Basis (Fin n) E V) (w : W) :
    (D.frobeniusSemisimplification hI).matrixHom b w =
      Matrix.GeneralLinearGroup.semisimplePart (D.matrixHom b w) := by
  have h (D' : WeilDeligneParameter E W V deg q) : D'.matrixHom b w =
      Units.map (LinearMap.toMatrixAlgEquiv b : Module.End E V →* Matrix (Fin n) (Fin n) E)
        (D'.r.toHomUnits w) :=
    Units.ext (by rw [coe_matrixHom, LinearMap.coe_unitsMap_toMatrixAlgEquiv,
      MonoidHom.coe_toHomUnits])
  rw [h, h, toHomUnits_frobeniusSemisimplification_r, unitsMap_toMatrixAlgEquiv_semisimplePart]

end Matrix

section Single

variable {V : Type*} [AddCommGroup V] [Module E V] {n : ℕ} (D : WeilDeligneParameter E W V deg q)
  (b : Module.Basis (Fin n) E V) (M : Type*) [AddCommGroup M] [Module E M]
  [Comodule E (coordinateHopfAlgebra E n) M] [FiniteDimensional E M]

/-- The composite of a parameter with finite inertia image has finite inertia image. -/
theorem finite_image_algebraicComp_r_ker (hI : (D.r '' (deg.ker : Set W)).Finite) :
    ((D.algebraicComp b M).r '' (deg.ker : Set W)).Finite := by
  refine ((D.finite_image_matrixHom_ker b hI).image (matrixAction M)).subset ?_
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨_, ⟨w, hw, rfl⟩, (algebraicComp_r D b M w).symm⟩

/-- **Frobenius semisimplification commutes with algebraic representations of `GL(V)`.** -/
theorem frobeniusSemisimplification_algebraicComp [CharZero E] [FiniteDimensional E V]
    (hI : (D.r '' (deg.ker : Set W)).Finite)
    (h : ((D.algebraicComp b M).r '' (deg.ker : Set W)).Finite) :
    (D.algebraicComp b M).frobeniusSemisimplification h =
      (D.frobeniusSemisimplification hI).algebraicComp b M := by
  refine WeilDeligneParameter.ext_toHomUnits (fun w ↦ ?_) (by simp)
  have hr (D' : WeilDeligneParameter E W V deg q) : (D'.algebraicComp b M).r.toHomUnits w =
      (matrixAction M).toHomUnits (D'.matrixHom b w) :=
    Units.ext (algebraicComp_r D' b M w)
  rw [toHomUnits_frobeniusSemisimplification_r, hr, hr, matrixHom_frobeniusSemisimplification,
    toHomUnits_matrixAction_semisimplePart]

end Single

section Product

variable {ι : Type*} [Finite ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module E (V i)]
  {n : ι → ℕ} (D : ∀ i, WeilDeligneParameter E W (V i) deg q)
  (b : ∀ i, Module.Basis (Fin (n i)) E (V i)) (M : Type*) [AddCommGroup M] [Module E M]
  [Comodule E (coordinateHopfAlgebraPi E n) M] [FiniteDimensional E M]

/-- The composite of a finite family of parameters with finite inertia images has finite inertia
image. -/
theorem finite_image_algebraicCompPi_r_ker
    (hI : ∀ i, ((D i).r '' (deg.ker : Set W)).Finite) :
    ((algebraicCompPi D b M).r '' (deg.ker : Set W)).Finite := by
  refine ((Set.Finite.pi' fun i ↦ (D i).finite_image_matrixHom_ker (b i) (hI i)).image
    (matrixActionPi M)).subset ?_
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨_, fun i ↦ ⟨w, hw, rfl⟩, (algebraicCompPi_r D b M w).symm⟩

/-- **Frobenius semisimplification commutes with algebraic representations of `∏ᵢ GL(Vᵢ)`.** -/
theorem frobeniusSemisimplification_algebraicCompPi [CharZero E] [∀ i, FiniteDimensional E (V i)]
    (hI : ∀ i, ((D i).r '' (deg.ker : Set W)).Finite)
    (h : ((algebraicCompPi D b M).r '' (deg.ker : Set W)).Finite) :
    (algebraicCompPi D b M).frobeniusSemisimplification h =
      algebraicCompPi (fun i ↦ (D i).frobeniusSemisimplification (hI i)) b M := by
  refine WeilDeligneParameter.ext_toHomUnits (fun w ↦ ?_) (by simp)
  have hr (D' : ∀ i, WeilDeligneParameter E W (V i) deg q) :
      (algebraicCompPi D' b M).r.toHomUnits w =
        (matrixActionPi M).toHomUnits fun i ↦ (D' i).matrixHom (b i) w :=
    Units.ext (algebraicCompPi_r D' b M w)
  rw [toHomUnits_frobeniusSemisimplification_r, hr, hr]
  simp only [matrixHom_frobeniusSemisimplification]
  rw [toHomUnits_matrixActionPi_semisimplePart]

end Product

end TauCeti.WeilDeligneParameter
