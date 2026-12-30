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

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in *Modular functions
  of one variable II*, Lecture Notes in Math. 349 (1973), §8.4.1, p. 568 and §§8.5–8.6, p. 570.
-/

public section

namespace TauCeti.WeilDeligneParameter

open GeneralLinear LinearMap.GeneralLinearGroup
open GroupWeilDeligneParameter (ofLinear ofLinear_algebraicComp_r)

universe u

variable {E : Type u} [Field E] {W : Type*} [Group W] [TopologicalSpace W]
  [SeparatelyContinuousMul W] {deg : W →* Multiplicative ℤ} {q : ℕ}

section Matrix

variable {V : Type*} [AddCommGroup V] [Module E V] {n : ℕ}

/-- The matrices of the Frobenius semisimplification are the semisimple factors of the matrices of
the parameter. -/
@[simp]
theorem matrixHom_frobeniusSemisimplification [CharZero E] [FiniteDimensional E V]
    (D : WeilDeligneParameter E W V deg q) (hI : (D.r '' (deg.ker : Set W)).Finite)
    (b : Module.Basis (Fin n) E V) (w : W) :
    (D.frobeniusSemisimplification hI).r.matrixHom b w =
      Matrix.GeneralLinearGroup.semisimplePart (D.r.matrixHom b w) := by
  have h (D' : WeilDeligneParameter E W V deg q) : D'.r.matrixHom b w =
      Units.map (LinearMap.toMatrixAlgEquiv b : Module.End E V →* Matrix (Fin n) (Fin n) E)
        (D'.r.toHomUnits w) :=
    Units.ext (by rw [Representation.coe_matrixHom, LinearMap.coe_unitsMap_toMatrixAlgEquiv,
      MonoidHom.coe_toHomUnits])
  rw [h, h, toHomUnits_frobeniusSemisimplification_r, unitsMap_toMatrixAlgEquiv_semisimplePart]

end Matrix

section Single

variable {V : Type*} [AddCommGroup V] [Module E V] {n : ℕ} (D : WeilDeligneParameter E W V deg q)
  (b : Module.Basis (Fin n) E V) (M : Type*) [AddCommGroup M] [Module E M]
  [Comodule E (coordinateHopfAlgebra E n) M] [FiniteDimensional E M]

/-- **Frobenius semisimplification commutes with algebraic representations of `GL(V)`.** -/
theorem frobeniusSemisimplification_algebraicComp [CharZero E] [FiniteDimensional E V]
    (hI : (D.r '' (deg.ker : Set W)).Finite)
    (h : (((ofLinear D b).algebraicComp M).r '' (deg.ker : Set W)).Finite) :
    ((ofLinear D b).algebraicComp M).frobeniusSemisimplification h =
      (ofLinear (D.frobeniusSemisimplification hI) b).algebraicComp M := by
  refine WeilDeligneParameter.ext_toHomUnits (fun w ↦ ?_) (by simp)
  have hr (D' : WeilDeligneParameter E W V deg q) :
      ((ofLinear D' b).algebraicComp M).r.toHomUnits w =
        (matrixAction M).toHomUnits (D'.r.matrixHom b w) :=
    Units.ext (ofLinear_algebraicComp_r D' b M w)
  rw [toHomUnits_frobeniusSemisimplification_r, hr, hr, matrixHom_frobeniusSemisimplification,
    toHomUnits_matrixAction_semisimplePart]

end Single

section Product

variable {ι : Type*} [Finite ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module E (V i)]
  {n : ι → ℕ} (D : ∀ i, WeilDeligneParameter E W (V i) deg q)
  (b : ∀ i, Module.Basis (Fin (n i)) E (V i)) (M : Type*) [AddCommGroup M] [Module E M]
  [Comodule E (coordinateHopfAlgebraPi E n) M] [FiniteDimensional E M]

/-- **Frobenius semisimplification commutes with algebraic representations of `∏ᵢ GL(Vᵢ)`.** -/
theorem frobeniusSemisimplification_algebraicCompPi [CharZero E] [∀ i, FiniteDimensional E (V i)]
    (hI : ∀ i, ((D i).r '' (deg.ker : Set W)).Finite)
    (h : ((algebraicCompPi D b M).r '' (deg.ker : Set W)).Finite) :
    (algebraicCompPi D b M).frobeniusSemisimplification h =
      algebraicCompPi (fun i ↦ (D i).frobeniusSemisimplification (hI i)) b M := by
  refine WeilDeligneParameter.ext_toHomUnits (fun w ↦ ?_) (by simp)
  have hr (D' : ∀ i, WeilDeligneParameter E W (V i) deg q) :
      (algebraicCompPi D' b M).r.toHomUnits w =
        (matrixActionPi M).toHomUnits fun i ↦ (D' i).r.matrixHom (b i) w :=
    Units.ext (algebraicCompPi_r D' b M w)
  rw [toHomUnits_frobeniusSemisimplification_r, hr, hr]
  simp only [matrixHom_frobeniusSemisimplification]
  rw [toHomUnits_matrixActionPi_semisimplePart]

end Product

end TauCeti.WeilDeligneParameter
