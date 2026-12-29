/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.FinThree.Dihedral
public import TauCeti.RepresentationTheory.CharacterTable.Dixon.Rational.Dihedral.Three
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Symmetric.SignCharacter
public import TauCeti.RepresentationTheory.Symmetric.Standard
public import TauCeti.RepresentationTheory.SymmetricPower
import TauCeti.LinearAlgebra.Charpoly.FinrankTwo
import TauCeti.LinearAlgebra.SymmetricPower.Trace
import TauCeti.RepresentationTheory.FDRep.Basic

/-!
# Characters of the symmetric powers of the standard representation of `S₃`

Over every commutative ring, the standard module and its symmetric square and cube have characters
`(2, 0, -1)`, `(3, 1, 0)` and `(4, 0, 1)` in the class order identity, transposition, `3`-cycle.
The standard character and the sign determine the symmetric-power traces by the rank-two
recurrence, without a primitive cube root of unity or division by `2` or `3`.

## Main results

* `TauCeti.char_standardRepresentation_fin_three_one`,
  `TauCeti.char_standardRepresentation_fin_three_swap` and
  `TauCeti.char_standardRepresentation_fin_three_finRotate`: the standard character values.
* `TauCeti.trace_symmetricPower_two_standardRepresentation_fin_three` and
  `TauCeti.trace_symmetricPower_three_standardRepresentation_fin_three`: the characters are
  `1 + χ` and `1 + sgn + χ`, where `χ` is the standard character.
* `TauCeti.dihedralGroupThreeCharacterTable_eq_character`: cast into any commutative ring, the
  displayed dihedral table gives the trivial, sign and standard characters of `S₃`. The
  isomorphism sends `r 1` to `finRotate 3` and `sr 0` to `(0 1)`. The column order is identity,
  rotation, reflection, so the last two classes change places.

## References

* W. Fulton and J. Harris, *Representation Theory: A First Course*, Springer GTM 129 (1991),
  §1.3 and §2.1.
-/

public section

namespace TauCeti

/-! ### Characters of the standard module

We specialize `TauCeti.char_standardRepresentation_fin_three` to the class representatives. -/

section Character

variable (K : Type*) [CommRing K]

/-- **`χ_{V₃}(1) = 2`.** -/
theorem char_standardRepresentation_fin_three_one :
    (standardRepresentation K (Fin 3)).character 1 = 2 := by
  rw [char_standardRepresentation_fin_three, ite_eq_left rfl]

/-- **`χ_{V₃}(σ) = 0`** for the transposition `σ = (0 1)`, which fixes one point. -/
theorem char_standardRepresentation_fin_three_swap :
    (standardRepresentation K (Fin 3)).character (Equiv.swap 0 1) = 0 := by
  rw [char_standardRepresentation_fin_three]
  simp +decide

/-- **`χ_{V₃}(τ) = -1`** for the cycle `τ = (0 1 2)`, which fixes no point. -/
theorem char_standardRepresentation_fin_three_finRotate :
    (standardRepresentation K (Fin 3)).character (finRotate 3) = -1 := by
  rw [char_standardRepresentation_fin_three]
  simp +decide

end Character

/-! ### The characters of the symmetric square and cube

The characters of `Sym² V₃` and `Sym³ V₃` are stated as traces, `LinearMap.trace` of the action:
`Representation.character` asks for an additive group structure on the carrier, and the
representation `Representation.symmetricPower` is built on the additive monoid structure of the
symmetric power.

Each transposition acts on `V₃` by a traceless involution, so its determinant is `-1`.
Thus the determinant character is the sign. For trace `t` and determinant `d`, the recurrence
`LinearMap.trace_symmetricPower_map_eq_lucasU` gives `t² - d` and `t³ - 2dt` in degrees two
and three. -/

section Trace

variable {k : Type*} [CommRing k]

/-- The symmetric-power traces of `V₃` are the Lucas sequence of its character and the sign,
shifted by one. -/
private theorem trace_symmetricPower_standardRepresentation_fin_three (n : ℕ)
    (g : Equiv.Perm (Fin 3)) :
    LinearMap.trace k _ ((standardRepresentation k (Fin 3)).symmetricPower n g) =
      lucasU ((standardRepresentation k (Fin 3)).character g) (Equiv.Perm.sign g : ℤ) (n + 1) := by
  nontriviality k
  have hV : Module.finrank k
      (augmentationSubrepresentation k (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule = 2 := by simp
  suffices hdet : LinearMap.det (standardRepresentation k (Fin 3) g) =
      ((Equiv.Perm.sign g : ℤ) : k) by
    rw [Representation.symmetricPower_apply, LinearMap.trace_symmetricPower_map_eq_lucasU _ hV,
      hdet, Representation.character]
  induction g using Equiv.Perm.swap_induction_on with
  | one => simp
  | swap_mul g i j hij ih =>
    have hswap : LinearMap.det (standardRepresentation k (Fin 3) (Equiv.swap i j)) = -1 := by
      rw [LinearMap.det_eq_neg_one_iff_trace_eq_zero_of_mul_self_eq_one hV]
      · rw [← Representation.character, char_standardRepresentation_fin_three]
        simp [hij]
      · rw [← map_mul, Equiv.swap_mul_self, map_one]
    simp [hswap, ih, hij]

/-- **The character of `Sym² V₃` is `1 + χ_{V₃}`**, the character of `1 ⊕ V₃`
(compare `TauCeti.symmetricGroupThreeSymSqEquiv`). This holds over every commutative ring. -/
theorem trace_symmetricPower_two_standardRepresentation_fin_three (g : Equiv.Perm (Fin 3)) :
    LinearMap.trace k _ ((standardRepresentation k (Fin 3)).symmetricPower 2 g) =
      1 + (standardRepresentation k (Fin 3)).character g := by
  rw [trace_symmetricPower_standardRepresentation_fin_three, lucasU_three,
    char_standardRepresentation_fin_three]
  split_ifs with hg hs
  · norm_num [hg]
  · norm_num [hs]
  · norm_num [(Int.units_eq_one_or _).resolve_right hs]

/-- **`χ_{Sym² V₃}(1) = 3`.** -/
theorem trace_symmetricPower_two_standardRepresentation_fin_three_one :
    LinearMap.trace k _ ((standardRepresentation k (Fin 3)).symmetricPower 2 1) = 3 := by
  rw [trace_symmetricPower_two_standardRepresentation_fin_three,
    char_standardRepresentation_fin_three_one]
  norm_num

/-- **`χ_{Sym² V₃}(σ) = 1`** for the transposition `σ = (0 1)`. -/
theorem trace_symmetricPower_two_standardRepresentation_fin_three_swap :
    LinearMap.trace k _
      ((standardRepresentation k (Fin 3)).symmetricPower 2 (Equiv.swap 0 1)) = 1 := by
  rw [trace_symmetricPower_two_standardRepresentation_fin_three,
    char_standardRepresentation_fin_three_swap, add_zero]

/-- **`χ_{Sym² V₃}(τ) = 0`** for the cycle `τ = (0 1 2)`. -/
theorem trace_symmetricPower_two_standardRepresentation_fin_three_finRotate :
    LinearMap.trace k _
      ((standardRepresentation k (Fin 3)).symmetricPower 2 (finRotate 3)) = 0 := by
  rw [trace_symmetricPower_two_standardRepresentation_fin_three,
    char_standardRepresentation_fin_three_finRotate, add_neg_cancel]

/-- **The character of `Sym³ V₃` is `1 + sgn + χ_{V₃}`**, the character of `1 ⊕ sgn ⊕ V₃`.
Unlike the isomorphism `TauCeti.symmetricGroupThreeSymCubeEquiv`, this holds over every
commutative ring. -/
theorem trace_symmetricPower_three_standardRepresentation_fin_three (g : Equiv.Perm (Fin 3)) :
    LinearMap.trace k _ ((standardRepresentation k (Fin 3)).symmetricPower 3 g) =
      1 + (Equiv.Perm.sign g : ℤ) + (standardRepresentation k (Fin 3)).character g := by
  rw [trace_symmetricPower_standardRepresentation_fin_three, lucasU_add_two _ _ 2,
    lucasU_three, lucasU_two, char_standardRepresentation_fin_three]
  split_ifs with hg hs
  · norm_num [hg]
  · norm_num [hs]
  · norm_num [(Int.units_eq_one_or _).resolve_right hs]

/-- **`χ_{Sym³ V₃}(1) = 4`.** -/
theorem trace_symmetricPower_three_standardRepresentation_fin_three_one :
    LinearMap.trace k _ ((standardRepresentation k (Fin 3)).symmetricPower 3 1) = 4 := by
  rw [trace_symmetricPower_three_standardRepresentation_fin_three, map_one,
    char_standardRepresentation_fin_three_one]
  norm_num

/-- **`χ_{Sym³ V₃}(σ) = 0`** for the transposition `σ = (0 1)`. -/
theorem trace_symmetricPower_three_standardRepresentation_fin_three_swap :
    LinearMap.trace k _
      ((standardRepresentation k (Fin 3)).symmetricPower 3 (Equiv.swap 0 1)) = 0 := by
  rw [trace_symmetricPower_three_standardRepresentation_fin_three,
    char_standardRepresentation_fin_three_swap, Equiv.Perm.sign_swap (by decide)]
  norm_num

/-- **`χ_{Sym³ V₃}(τ) = 1`** for the cycle `τ = (0 1 2)`. -/
theorem trace_symmetricPower_three_standardRepresentation_fin_three_finRotate :
    LinearMap.trace k _
      ((standardRepresentation k (Fin 3)).symmetricPower 3 (finRotate 3)) = 1 := by
  rw [trace_symmetricPower_three_standardRepresentation_fin_three,
    char_standardRepresentation_fin_three_finRotate, sign_finRotate]
  norm_num

end Trace

/-! ### Comparison with the character table of the dihedral group of order six -/

/-- **The rows of the dihedral table of order six as trace characters of `S₃`.**
After casting the entries of `TauCeti.dihedralGroupThreeCharacterTable` into any commutative ring,
the rows `(1, 1, 1)`, `(1, 1, -1)` and `(2, -1, 0)` give the trivial, sign and standard characters,
respectively. Under `TauCeti.dihedralGroupThreeMulEquivPerm` the numbered class representatives
map to the identity, a `3`-cycle and a transposition. The first two rows agree in characteristic
two. -/
theorem dihedralGroupThreeCharacterTable_eq_character {K : Type*} [CommRing K]
    (i j : DihedralGroupThreeClassIndex) :
    (dihedralGroupThreeCharacterTable i j : K) =
      ![(Representation.trivial K (Equiv.Perm (Fin 3)) K).character,
        (Representation.ofLinearCharacter (signLinearCharacter K (Fin 3))).character,
        (standardRepresentation K (Fin 3)).character] i
        (dihedralGroupThreeMulEquivPerm ((dihedralClassData 3).rep j)) := by
  have hrep : ∀ j, (dihedralClassData 3).rep j = ![1, .r 2, .sr 2] j := by
    intro j
    fin_cases j <;> rfl
  rw [dihedralGroupThreeCharacterTable_apply, hrep]
  -- Expose the class count so that `fin_cases` produces literal indices.
  change Fin 3 at i j
  fin_cases i <;> fin_cases j <;>
    simp [-dihedralGroupThreeMulEquivPerm_r, -dihedralGroupThreeMulEquivPerm_sr,
      -char_standardRepresentation, -Representation.char_one, -Equiv.swap_inv,
      dihedralGroupThreeMulEquivPerm_r_two, dihedralGroupThreeMulEquivPerm_sr_two,
      Representation.char_conj, Representation.char_trivial, CommSemiring.finrank_self,
      Representation.char_ofLinearCharacter, coe_signLinearCharacter_apply,
      char_standardRepresentation_fin_three_one, char_standardRepresentation_fin_three_swap,
      char_standardRepresentation_fin_three_finRotate, sign_finRotate]

end TauCeti
