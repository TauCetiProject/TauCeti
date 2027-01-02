/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
public import TauCeti.LinearAlgebra.SymmetricPower.FinTwo
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.ClassicalGroups.GL2Coefficient.SymPowerDetTwist
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.FinTwo
public import TauCeti.RepresentationTheory.ClassicalGroups.Weight.SymmetricPower
import TauCeti.LinearAlgebra.Basis.Diagonal
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.FinTwo
import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Tensor

/-!
# Borel cohomology of symmetric powers of a plane

Let `F` and `E` be commutative rings with a ring homomorphism `φ : F →+* E`, let `T` be a subgroup
of the diagonal torus `Fˣ × Fˣ`, and let `k : ℕ` and `j : ℤ`. This module defines the
coefficient representation `subgroupOfTorusSymPowerDetTwistRep φ T k j` of the subgroup of the
Borel attached to `T`, on `Symᵏ(E²)`, and records the explicit torus and unipotent action formulas
used in the resonance argument. The base representation `symPowerDetTwistRep φ k j` of `GL₂(F)`
lives in `TauCeti.RepresentationTheory.ClassicalGroups.GL2Coefficient.SymPowerDetTwist`; the
subgroup of the Borel and the polynomial model of the symmetric power are supplied by
`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel`,
`TauCeti.LinearAlgebra.SymmetricPower.FinTwo` and
`TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.FinTwo`.

The companion module `TauCeti.RepresentationTheory.GL2.Borel.Cohomology.Vanishing` takes `F` finite
of order `p ^ r`, `E` a field containing `F`, and `k < p`, and proves the resulting vanishing of
`H¹(B, Symᵏ ⊗ detʲ)` when every resonance on `T` has Frobenius index `0` and monomial index below
`k`, and of `H¹(G, Symᵏ ⊗ detʲ)` for `B ≤ G ≤ GL₂(F)` with `p ∤ [G : B]` under the same
hypotheses; the cocycle normalization and coboundary arguments are carried out in that module.
-/

public section

open TauCeti Matrix Polynomial
open scoped TensorProduct

namespace TauCeti.GL2

section CoefficientRepresentations

variable {F E : Type*} [CommRing F] [CommRing E]

/-- The representation `Symᵏ(E²) ⊗ detʲ` of the subgroup of the Borel attached to `T`, as the
restriction of `symPowerDetTwistRep`. -/
noncomputable def subgroupOfTorusSymPowerDetTwistRep (φ : F →+* E)
    (T : Subgroup (Fˣ × Fˣ)) (k : ℕ) (j : ℤ) :
    Representation E (GL2Borel.subgroupOfTorus T) (Sym[E]^k(Fin 2 → E)) :=
  (symPowerDetTwistRep φ k j).comp (GL2Borel.subgroupOfTorus T).subtype

/-- The restriction representation is the composite of `symPowerDetTwistRep` with the inclusion
of `GL2Borel.subgroupOfTorus T`. -/
@[simp]
theorem subgroupOfTorusSymPowerDetTwistRep_eq_comp (φ : F →+* E)
    (T : Subgroup (Fˣ × Fˣ)) (k : ℕ) (j : ℤ) :
    subgroupOfTorusSymPowerDetTwistRep φ T k j =
      (symPowerDetTwistRep φ k j).comp (GL2Borel.subgroupOfTorus T).subtype :=
  (rfl)

/-- `subgroupOfTorusSymPowerDetTwistRep` acts on an element of the subgroup through
`symPowerDetTwistRep`. -/
theorem subgroupOfTorusSymPowerDetTwistRep_apply (φ : F →+* E)
    (T : Subgroup (Fˣ × Fˣ)) (k : ℕ) (j : ℤ)
    (g : GL2Borel.subgroupOfTorus T) :
    subgroupOfTorusSymPowerDetTwistRep φ T k j g = symPowerDetTwistRep φ k j g :=
  (rfl)

/-- On polynomials, the unipotent action is translation by `φ x`. -/
theorem symFinTwoToPolynomial_subgroupOfTorusSymPowerDetTwistRep_unipotentToSubgroupOfTorus
    (φ : F →+* E) (T : Subgroup (Fˣ × Fˣ)) (k : ℕ) (j : ℤ) (x : F)
    (v : Sym[E]^k(Fin 2 → E)) :
    symFinTwoToPolynomial (E := E) k
        (subgroupOfTorusSymPowerDetTwistRep φ T k j
          (GL2Borel.unipotentToSubgroupOfTorus T x) v) =
      Polynomial.taylor (φ x) (symFinTwoToPolynomial (E := E) k v) := by
  have hmap : Matrix.GeneralLinearGroup.map φ
      ((GL2Borel.unipotentToSubgroupOfTorus T x : GL2Borel.subgroupOfTorus T) : GL (Fin 2) F) =
      Matrix.GeneralLinearGroup.upperRightHom (φ x) := by
    rw [GL2Borel.coe_unipotentToSubgroupOfTorus, Matrix.GeneralLinearGroup.map_upperRightHom]
  rw [subgroupOfTorusSymPowerDetTwistRep_apply, symPowerDetTwistRep_apply, hmap]
  have hdet : Matrix.GeneralLinearGroup.det (n := Fin 2) (R := E)
      (Matrix.GeneralLinearGroup.upperRightHom (φ x)) = 1 := by
    rw [upperRightHom_eq_transvectionUnit (R := E) (φ x), det_transvectionUnit]
  have hchar : (((Matrix.GeneralLinearGroup.det (n := Fin 2) (R := E)) ^ j)
      (Matrix.GeneralLinearGroup.upperRightHom (φ x)) : E) = 1 := by
    rw [pow_apply, hdet]
    simp
  rw [hchar, one_smul]
  exact symFinTwoToPolynomial_symPowerRep_upperRightHom k (φ x) v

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

private theorem torusToSubgroupOfTorus_weightChar_eq (φ : F →+* E)
    (T : Subgroup (Fˣ × Fˣ)) (k : ℕ) (j : ℤ) (t : T) (m : Fin (k + 1)) :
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
  simp only [Units.coe_map, MonoidHom.coe_ofClass]

/-- The `m`-th monomial basis vector is an eigenvector for every diagonal Borel element. -/
theorem subgroupOfTorusSymPowerDetTwistRep_torusToSubgroupOfTorus_symFinTwoBasis
    (φ : F →+* E) (T : Subgroup (Fˣ × Fˣ)) (k : ℕ) (j : ℤ) (t : T) (m : Fin (k + 1)) :
    subgroupOfTorusSymPowerDetTwistRep φ T k j
        (GL2Borel.torusToSubgroupOfTorus T t) (symFinTwoBasis E k m) =
      φ (((t.val.1 ^ ((k : ℤ) - (m : ℕ) + j) *
        t.val.2 ^ ((m : ℤ) + j) : Fˣ) : F)) • symFinTwoBasis E k m := by
  rw [subgroupOfTorusSymPowerDetTwistRep_apply, symPowerDetTwistRep_apply]
  have hmap : Matrix.GeneralLinearGroup.map φ
      ((GL2Borel.torusToSubgroupOfTorus T t : GL2Borel.subgroupOfTorus T) : GL (Fin 2) F) =
      GeneralLinearGroup.diagonal
        (fun i : Fin 2 => Units.map (φ : F →* E) (![t.val.1, t.val.2] i)) := by
    rw [GL2Borel.coe_torusToSubgroupOfTorus, GL2Borel.coe_torusHom_eq_diagonal, map_diagGL]
  rw [hmap]
  rw [← Representation.charTwist_apply_apply]
  rw [charTwist_diagGL_symFinTwoBasis]
  congr 1
  exact torusToSubgroupOfTorus_weightChar_eq φ T k j t m

/-- On a basis coordinate, a diagonal element multiplies by the weight of that coordinate. -/
private theorem subgroupOfTorusSymPowerDetTwistRep_torusToSubgroupOfTorus_repr
    (φ : F →+* E) (T : Subgroup (Fˣ × Fˣ)) (k : ℕ) (j : ℤ) (t : T)
    (v : Sym[E]^k(Fin 2 → E)) (r : Fin (k + 1)) :
    (symFinTwoBasis E k).repr
        (subgroupOfTorusSymPowerDetTwistRep φ T k j
          (GL2Borel.torusToSubgroupOfTorus T t) v) r =
      φ (((t.val.1 ^ ((k : ℤ) - (r : ℕ) + j) *
        t.val.2 ^ (((r : ℕ) : ℤ) + j) : Fˣ) : F)) * (symFinTwoBasis E k).repr v r :=
  (symFinTwoBasis E k).repr_apply_eq_mul_of_apply_eq_smul (symFinTwoBasis E k)
    (fun i => subgroupOfTorusSymPowerDetTwistRep_torusToSubgroupOfTorus_symFinTwoBasis
      φ T k j t i) v r

/-- Coefficient formula for a diagonal element acting on a polynomial. -/
theorem coeff_symFinTwoToPolynomial_subgroupOfTorusSymPowerDetTwistRep_torus (φ : F →+* E)
    (T : Subgroup (Fˣ × Fˣ)) (k : ℕ) (j : ℤ) (t : T)
    (v : Sym[E]^k(Fin 2 → E)) (m : ℕ) :
    (symFinTwoToPolynomial (E := E) k
        (subgroupOfTorusSymPowerDetTwistRep φ T k j
          (GL2Borel.torusToSubgroupOfTorus T t) v)).coeff m =
      if m ≤ k then
        φ (((t.val.1 ^ ((k : ℤ) - m + j) * t.val.2 ^ ((m : ℤ) + j) : Fˣ) : F)) *
          (symFinTwoToPolynomial (E := E) k v).coeff m
      else 0 := by
  by_cases hm : m ≤ k
  · simp only [coeff_symFinTwoToPolynomial, hm, ↓reduceDIte]
    exact subgroupOfTorusSymPowerDetTwistRep_torusToSubgroupOfTorus_repr
      φ T k j t v ⟨m, Nat.lt_succ_of_le hm⟩
  · rw [coeff_symFinTwoToPolynomial, coeff_symFinTwoToPolynomial]
    simp [hm]

end CoefficientRepresentations

end TauCeti.GL2
