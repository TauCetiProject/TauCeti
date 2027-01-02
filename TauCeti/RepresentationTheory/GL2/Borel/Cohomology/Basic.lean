/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Taylor
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
public import TauCeti.LinearAlgebra.SymmetricPower.FinTwo
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.FinTwo
public import TauCeti.RepresentationTheory.ClassicalGroups.Weight.SymmetricPower
import TauCeti.LinearAlgebra.Basis.Diagonal
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.FinTwo
import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Tensor

/-!
# Borel cohomology of symmetric powers of a plane

Let `F` be a finite field of order `p ^ r`, `B` an upper-triangular subgroup of `GL₂(F)` whose
diagonal entries lie in a subgroup `T` of the diagonal torus, and let `k < p` and `j : ℤ`.
The group `B` acts on `Symᵏ(E²) ⊗ detʲ` over a field `E` containing `F`. This module defines
the coefficient representations `gl2CoeffMapRep` and `borelCoeffRep` and records the explicit
torus and unipotent action formulas used in the resonance argument. The Borel subgroups and
the polynomial model of the symmetric power are supplied by
`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel`,
`TauCeti.LinearAlgebra.SymmetricPower.FinTwo` and
`TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.FinTwo`.

The companion module `TauCeti.RepresentationTheory.GL2.Borel.Cohomology.Vanishing` proves the
resulting vanishing of `H¹(B, Symᵏ ⊗ detʲ)` when `k < p` and every resonance on `T` has
Frobenius index `0` and monomial index below `k`, and of `H¹(G, Symᵏ ⊗ detʲ)` for every
`B ≤ G ≤ GL₂(F)` with `p ∤ [G : B]` under the same hypotheses; the cocycle normalization and
coboundary arguments are carried out in that module.
-/

public section

open TauCeti Matrix Polynomial
open scoped TensorProduct

namespace TauCeti.GL2

section CoefficientRepresentations

variable {F E : Type*} [CommRing F] [CommRing E]

/-- The representation `Symᵏ(E²) ⊗ detʲ` of `GL₂(F)` through `φ`. -/
noncomputable def gl2CoeffMapRep (φ : F →+* E) (k : ℕ) (j : ℤ) :
    Representation E (GL (Fin 2) F) (Sym[E]^k(Fin 2 → E)) :=
  (Representation.charTwist
    ((Matrix.GeneralLinearGroup.det (n := Fin 2) (R := E)) ^ j)
    (symPowerRep E 2 k)).comp (Matrix.GeneralLinearGroup.map φ)

/-- The value of `gl2CoeffMapRep` on an element and a vector: the determinant twist scaled by
`det (map φ g) ^ j`, acting on the symmetric power. -/
@[simp]
theorem gl2CoeffMapRep_apply (φ : F →+* E) (k : ℕ) (j : ℤ)
    (g : GL (Fin 2) F) (v : Sym[E]^k(Fin 2 → E)) :
    gl2CoeffMapRep φ k j g v =
      ((((Matrix.GeneralLinearGroup.det (n := Fin 2) (R := E)) ^ j)
          (Matrix.GeneralLinearGroup.map φ g) : Eˣ) : E) •
        symPowerRep E 2 k (Matrix.GeneralLinearGroup.map φ g) v := by
  rw [gl2CoeffMapRep, MonoidHom.comp_apply, Representation.charTwist_apply_apply]

/-- The representation `Symᵏ(E²) ⊗ detʲ` of the Borel subgroup, as the restriction of
`gl2CoeffMapRep`. -/
noncomputable def borelCoeffRep (φ : F →+* E) (T : Subgroup (Fˣ × Fˣ)) (k : ℕ) (j : ℤ) :
    Representation E (borelSubgroup T) (Sym[E]^k(Fin 2 → E)) :=
  (gl2CoeffMapRep φ k j).comp (borelSubgroup T).subtype

/-- `borelCoeffRep` acts on a Borel element through `gl2CoeffMapRep`. -/
theorem borelCoeffRep_apply (φ : F →+* E) (T : Subgroup (Fˣ × Fˣ)) (k : ℕ) (j : ℤ)
    (g : borelSubgroup T) :
    borelCoeffRep φ T k j g = gl2CoeffMapRep φ k j g :=
  (rfl)

/-- On polynomials, the unipotent action is translation by `φ x`. -/
theorem symToPoly_borelCoeffRep_unipotentToBorel (φ : F →+* E)
    (T : Subgroup (Fˣ × Fˣ)) (k : ℕ) (j : ℤ) (x : F) (v : Sym[E]^k(Fin 2 → E)) :
    symToPoly (E := E) k (borelCoeffRep φ T k j (unipotentToBorel T x) v) =
      Polynomial.taylor (φ x) (symToPoly (E := E) k v) := by
  have hmap : Matrix.GeneralLinearGroup.map φ
      ((unipotentToBorel T x : borelSubgroup T) : GL (Fin 2) F) =
      Matrix.GeneralLinearGroup.upperRightHom (φ x) := by
    rw [coe_unipotentToBorel, Matrix.GeneralLinearGroup.map_upperRightHom]
  rw [borelCoeffRep_apply, gl2CoeffMapRep_apply, hmap]
  have hdet : Matrix.GeneralLinearGroup.det (n := Fin 2) (R := E)
      (Matrix.GeneralLinearGroup.upperRightHom (φ x)) = 1 := by
    rw [upperRightHom_eq_transvectionUnit (R := E) (φ x), det_transvectionUnit]
  have hchar : (((Matrix.GeneralLinearGroup.det (n := Fin 2) (R := E)) ^ j)
      (Matrix.GeneralLinearGroup.upperRightHom (φ x)) : E) = 1 := by
    rw [pow_apply, hdet]
    simp
  rw [hchar, one_smul]
  exact symToPoly_symPowerRep_upperRightHom k (φ x) v

/-- The `m`-th monomial basis vector of `Symᵏ(E²)` has weight `(k - m, m)` after twisting by
`det^j`. -/
private theorem symFinTwoBasis_mem_weightSpace_charTwist (k : ℕ) (j : ℤ) (m : Fin (k + 1)) :
    symFinTwoBasis E k m ∈
      weightSpace (Representation.charTwist
        ((Matrix.GeneralLinearGroup.det (n := Fin 2) (R := E)) ^ j)
        (symPowerRep E 2 k))
        ![((k - (m : ℕ) : ℕ) : ℤ) + j, (m : ℤ) + j] := by
  rw [weightSpace_charTwist_detPow]
  have hvec : (![((k - (m : ℕ) : ℕ) : ℤ) + j, (m : ℤ) + j] : Fin 2 → ℤ) - (fun _ => j) =
      ![((k - (m : ℕ) : ℕ) : ℤ), (m : ℤ)] := by
    ext i
    fin_cases i <;> simp
  rw [hvec]
  exact symFinTwoBasis_mem_weightSpace (K := E) k m

/-- The twisted diagonal action on a monomial basis vector scales by the shifted weight. -/
private theorem charTwist_diagGL_symFinTwoBasis (k : ℕ) (j : ℤ) (u : Fin 2 → Eˣ)
    (m : Fin (k + 1)) :
    (Representation.charTwist
        ((Matrix.GeneralLinearGroup.det (n := Fin 2) (R := E)) ^ j)
        (symPowerRep E 2 k)) (GeneralLinearGroup.diagonal u) (symFinTwoBasis E k m) =
      ((weightChar E ![((k - (m : ℕ) : ℕ) : ℤ) + j, (m : ℤ) + j] u : Eˣ) : E) •
        symFinTwoBasis E k m :=
  apply_of_mem_weightSpace (symFinTwoBasis_mem_weightSpace_charTwist (E := E) k j m) u

private theorem torusToBorel_weightChar_eq (φ : F →+* E) (T : Subgroup (Fˣ × Fˣ))
    (k : ℕ) (j : ℤ) (t : T) (m : Fin (k + 1)) :
    ((weightChar E
        ![((k - (m : ℕ) : ℕ) : ℤ) + j, (m : ℤ) + j]
        (fun i : Fin 2 => Units.map (φ : F →* E) (![t.val.1, t.val.2] i)) : Eˣ) : E) =
      φ (((t.val.1 ^ ((k : ℤ) - (m : ℕ) + j) *
        t.val.2 ^ ((m : ℤ) + j) : Fˣ) : F)) := by
  have hk : ((k - (m : ℕ) : ℕ) : ℤ) = (k : ℤ) - (m : ℕ) := by
    exact Nat.cast_sub (Nat.lt_succ_iff.mp m.isLt)
  have hchar : weightChar E
      ![((k - (m : ℕ) : ℕ) : ℤ) + j, (m : ℤ) + j]
        (fun i : Fin 2 => Units.map (φ : F →* E) (![t.val.1, t.val.2] i)) =
      Units.map (φ : F →* E)
        (t.val.1 ^ ((k : ℤ) - (m : ℕ) + j) * t.val.2 ^ ((m : ℤ) + j)) := by
    rw [weightChar_apply, torusCharacter_def, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hk, ← map_zpow (Units.map (φ : F →* E)) t.val.1,
      ← map_zpow (Units.map (φ : F →* E)) t.val.2, ← map_mul]
  rw [hchar]
  simp only [Units.coe_map]
  rfl

/-- The `m`-th monomial basis vector is an eigenvector for every diagonal Borel element. -/
theorem borelCoeffRep_torusToBorel_symFinTwoBasis (φ : F →+* E)
    (T : Subgroup (Fˣ × Fˣ)) (k : ℕ) (j : ℤ) (t : T) (m : Fin (k + 1)) :
    borelCoeffRep φ T k j (torusToBorel T t) (symFinTwoBasis E k m) =
      φ (((t.val.1 ^ ((k : ℤ) - (m : ℕ) + j) *
        t.val.2 ^ ((m : ℤ) + j) : Fˣ) : F)) • symFinTwoBasis E k m := by
  rw [borelCoeffRep_apply, gl2CoeffMapRep_apply]
  have hmap : Matrix.GeneralLinearGroup.map φ
      ((torusToBorel T t : borelSubgroup T) : GL (Fin 2) F) =
      GeneralLinearGroup.diagonal
        (fun i : Fin 2 => Units.map (φ : F →* E) (![t.val.1, t.val.2] i)) := by
    rw [coe_torusToBorel, GL2Borel.coe_torusHom_eq_diagonal, map_diagGL]
  rw [hmap]
  rw [← Representation.charTwist_apply_apply]
  rw [charTwist_diagGL_symFinTwoBasis]
  congr 1
  exact torusToBorel_weightChar_eq φ T k j t m

/-- On a basis coordinate, a diagonal Borel element multiplies by the weight of that coordinate. -/
private theorem borelCoeffRep_torusToBorel_repr (φ : F →+* E)
    (T : Subgroup (Fˣ × Fˣ)) (k : ℕ) (j : ℤ) (t : T)
    (v : Sym[E]^k(Fin 2 → E)) (r : Fin (k + 1)) :
    (symFinTwoBasis E k).repr (borelCoeffRep φ T k j (torusToBorel T t) v) r =
      φ (((t.val.1 ^ ((k : ℤ) - (r : ℕ) + j) *
        t.val.2 ^ (((r : ℕ) : ℤ) + j) : Fˣ) : F)) * (symFinTwoBasis E k).repr v r :=
  (symFinTwoBasis E k).repr_apply_eq_mul_of_apply_eq_smul (symFinTwoBasis E k)
    (fun i => borelCoeffRep_torusToBorel_symFinTwoBasis φ T k j t i) v r

/-- Coefficient formula for a diagonal Borel element acting on a polynomial. -/
theorem symToPoly_borelCoeffRep_torusToBorel_coeff (φ : F →+* E)
    (T : Subgroup (Fˣ × Fˣ)) (k : ℕ) (j : ℤ) (t : T)
    (v : Sym[E]^k(Fin 2 → E)) (m : ℕ) :
    (symToPoly (E := E) k (borelCoeffRep φ T k j (torusToBorel T t) v)).coeff m =
      if m ≤ k then
        φ (((t.val.1 ^ ((k : ℤ) - m + j) * t.val.2 ^ ((m : ℤ) + j) : Fˣ) : F)) *
          (symToPoly (E := E) k v).coeff m
      else 0 := by
  by_cases hm : m ≤ k
  · simp only [symToPoly_coeff, hm, ↓reduceDIte]
    exact borelCoeffRep_torusToBorel_repr φ T k j t v ⟨m, Nat.lt_succ_of_le hm⟩
  · rw [symToPoly_coeff, symToPoly_coeff]
    simp [hm]

end CoefficientRepresentations

end TauCeti.GL2
