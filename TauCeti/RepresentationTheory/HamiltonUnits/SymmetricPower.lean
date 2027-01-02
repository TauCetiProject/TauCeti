/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Quaternion.ComplexGL
public import TauCeti.Analysis.SpecialFunctions.Complex.ArchimedeanCharacter
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.SU2.SymmetricPower
import TauCeti.RepresentationTheory.ClassicalGroups.Rational.Analytic
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.SU2.Completeness
import TauCeti.RepresentationTheory.SU2.Irreducible
import TauCeti.RepresentationTheory.SU2.Weyl.Character
import TauCeti.Topology.Algebra.Quaternion.Unitary

/-!
# The representations `Symⁿ ⊗ Nrdˢ` of the nonzero Hamilton quaternions

Through the embedding `Quaternion.unitsToGL` of `ℍˣ` in `GL₂(ℂ)`, the symmetric power `Symⁿ(ℂ²)` is
a representation of `ℍˣ`. We twist it by the character `q ↦ Nrd(q)ˢ = ‖q‖^{2s}` for a complex number
`s`. For an integer `m` the twist by `Nrdᵐ` is the algebraic representation `Symⁿ ⊗ detᵐ`.

## Main definitions

* `TauCeti.hamiltonSymPower n s`: the representation `Symⁿ ⊗ Nrdˢ` of `ℍˣ`.

## Main results

* `TauCeti.hamiltonSymPower_intCast`: for `m : ℤ` the twist is by the `m`-th power of the
  determinant.
* `TauCeti.charTwist_hamiltonSymPower`: the twist of `Symⁿ ⊗ Nrdˢ` by `Nrdᵗ` is
  `Symⁿ ⊗ Nrd^(s + t)`.
* `TauCeti.continuous_dual_hamiltonSymPower_apply`: the matrix coefficients of `Symⁿ ⊗ Nrdˢ` are
  continuous.
* `TauCeti.hamiltonSymPower_comp_specialUnitaryGroupToUnits`: the restriction to `SU(2)` is `Symⁿ`.
* `TauCeti.isIrreducible_hamiltonSymPower`: `Symⁿ ⊗ Nrdˢ` is irreducible.
* `TauCeti.hamiltonSymPower_map_algebraMap_apply`: a real scalar `t` acts by
  `|t| ^ (n + 2s) * sgn(t) ^ n`.
* `TauCeti.character_hamiltonSymPower_eq_sin_div_sin`: the character at `q`, with real part
  `‖q‖ cos θ`, is `‖q‖ ^ (n + 2s) * (sin ((n + 1) θ) / sin θ)`.

## References

* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer, 1970, §5.
-/

public section

open Matrix Quaternion
open scoped TensorProduct

namespace TauCeti

/-- **The representation `Symⁿ ⊗ Nrdˢ` of `ℍˣ`**: the `n`-th symmetric power of the standard
representation of `GL₂(ℂ)`, restricted along `Quaternion.unitsToGL` and twisted by the character
`q ↦ ‖q‖ ^ (2s)`, the `s`-th power of the reduced norm. -/
noncomputable def hamiltonSymPower (n : ℕ) (s : ℂ) :
    Representation ℂ ℍ[ℝ]ˣ (Sym[ℂ]^n(Fin 2 → ℂ)) :=
  Representation.charTwist (normCpowCharacter ℍ[ℝ] (2 * s)).toMonoidHom
    ((symPowerRep ℂ 2 n).comp unitsToGL)

variable (n : ℕ) (s : ℂ)

/-- `TauCeti.hamiltonSymPower n s` is the twist of the restriction of `Symⁿ` to `ℍˣ` by the
character `q ↦ ‖q‖ ^ (2s)`. -/
theorem hamiltonSymPower_def :
    hamiltonSymPower n s =
      Representation.charTwist (normCpowCharacter ℍ[ℝ] (2 * s)).toMonoidHom
        ((symPowerRep ℂ 2 n).comp unitsToGL) :=
  (rfl)

@[simp]
theorem hamiltonSymPower_apply_apply (q : ℍ[ℝ]ˣ) (v : Sym[ℂ]^n(Fin 2 → ℂ)) :
    hamiltonSymPower n s q v =
      (‖(q : ℍ[ℝ])‖ : ℂ) ^ (2 * s) • symPowerRep ℂ 2 n (unitsToGL q) v := by
  rw [hamiltonSymPower_def, Representation.charTwist_apply_apply,
    ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass, coe_normCpowCharacter_apply,
    MonoidHom.comp_apply]

/-- **Twisting `Symⁿ ⊗ Nrdˢ` by `Nrdᵗ`** gives `Symⁿ ⊗ Nrd^(s + t)`. -/
theorem charTwist_hamiltonSymPower (t : ℂ) :
    Representation.charTwist (normCpowCharacter ℍ[ℝ] (2 * t)).toMonoidHom (hamiltonSymPower n s) =
      hamiltonSymPower n (s + t) := by
  have h : (normCpowCharacter ℍ[ℝ] (2 * t)).toMonoidHom *
      (normCpowCharacter ℍ[ℝ] (2 * s)).toMonoidHom =
        (normCpowCharacter ℍ[ℝ] (2 * (s + t))).toMonoidHom := by
    rw [show 2 * (s + t) = 2 * t + 2 * s by ring, normCpowCharacter_add]
    refine MonoidHom.ext fun q ↦ ?_
    simp only [mul_apply, ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass]
  rw [hamiltonSymPower_def, hamiltonSymPower_def, Representation.charTwist_charTwist, h]

open scoped Matrix.Norms.Operator in
/-- **The matrix coefficients of `Symⁿ ⊗ Nrdˢ` are continuous** on `ℍˣ`. -/
theorem continuous_dual_hamiltonSymPower_apply (n : ℕ) (s : ℂ)
    (φ : Module.Dual ℂ (Sym[ℂ]^n(Fin 2 → ℂ))) (v : Sym[ℂ]^n(Fin 2 → ℂ)) :
    Continuous fun q ↦ φ (hamiltonSymPower n s q v) := by
  have h := ((isPolynomialRep_symPowerRep 2 n).isRationalRep.contMDiff_dual_apply φ v).continuous
  have hs : Continuous fun q ↦ (normCpowCharacter ℍ[ℝ] (2 * s) q : ℂ) :=
    Units.continuous_val.comp (map_continuous _)
  refine (hs.mul (h.comp continuous_unitsToGL)).congr fun q ↦ ?_
  rw [Pi.mul_apply, Function.comp_apply, coe_normCpowCharacter_apply, hamiltonSymPower_apply_apply,
    map_smul, smul_eq_mul]

/-- For `n = 0` the representation `Sym⁰ ⊗ Nrdˢ` is the character `Nrdˢ` of `ℍˣ`; in particular it
is trivial for `s = 0`. -/
theorem hamiltonSymPower_zero_apply (q : ℍ[ℝ]ˣ) (v : Sym[ℂ]^0(Fin 2 → ℂ)) :
    hamiltonSymPower 0 s q v = (‖(q : ℍ[ℝ])‖ : ℂ) ^ (2 * s) • v := by
  rw [hamiltonSymPower_apply_apply, symPowerRep, Representation.symmetricPower_zero, one_apply,
    one_apply_eq_self]

/-- For an integer `m`, the representation `Symⁿ ⊗ Nrdᵐ` is the restriction to `ℍˣ` of the algebraic
representation `Symⁿ ⊗ detᵐ` of `GL₂(ℂ)`. -/
theorem hamiltonSymPower_intCast (m : ℤ) :
    hamiltonSymPower n m =
      (Representation.charTwist (GeneralLinearGroup.det ^ m) (symPowerRep ℂ 2 n)).comp
        unitsToGL := by
  refine MonoidHom.ext fun q ↦ LinearMap.ext fun v ↦ ?_
  have h : (‖(q : ℍ[ℝ])‖ : ℂ) ^ (2 * m : ℂ) = ((‖(q : ℍ[ℝ])‖ : ℂ) ^ 2) ^ m := by
    rw [Complex.cpow_mul_int, Complex.cpow_ofNat]
  rw [hamiltonSymPower_apply_apply, h, MonoidHom.comp_apply, Representation.charTwist_apply_apply,
    pow_apply, Units.val_zpow_eq_zpow_val, det_unitsToGL]

/-- The embedding of `ℍˣ` in `GL₂(ℂ)` restricts to the inclusion of `SU(2)`. -/
@[simp]
theorem _root_.Quaternion.unitsToGL_specialUnitaryGroupToUnits (g : SU2) :
    unitsToGL (specialUnitaryGroupToUnits g) = SU2.toGL g :=
  Units.ext <| by rw [coe_unitsToGL_specialUnitaryGroupToUnits, SU2.coe_toGL]

/-- An element of `SU(2)` acts on `Symⁿ ⊗ Nrdˢ` as it does on `Symⁿ`. -/
@[simp]
theorem hamiltonSymPower_specialUnitaryGroupToUnits (g : SU2) :
    hamiltonSymPower n s (specialUnitaryGroupToUnits g) = SU2.symPower n g := by
  refine LinearMap.ext fun v ↦ ?_
  rw [hamiltonSymPower_apply_apply, norm_specialUnitaryGroupToUnits, Complex.ofReal_one,
    Complex.one_cpow, one_smul, unitsToGL_specialUnitaryGroupToUnits, SU2.symPower_apply]

/-- **The restriction of `Symⁿ ⊗ Nrdˢ` to `SU(2)` is `Symⁿ`.** -/
@[simp]
theorem hamiltonSymPower_comp_specialUnitaryGroupToUnits :
    (hamiltonSymPower n s).comp specialUnitaryGroupToUnits = SU2.symPower n :=
  MonoidHom.ext (hamiltonSymPower_specialUnitaryGroupToUnits n s)

/-- **`Symⁿ ⊗ Nrdˢ` is an irreducible representation of `ℍˣ`.** -/
theorem isIrreducible_hamiltonSymPower : (hamiltonSymPower n s).IsIrreducible := by
  have h := SU2.isIrreducible_symPower n
  rw [← hamiltonSymPower_comp_specialUnitaryGroupToUnits n s] at h
  exact .of_comp specialUnitaryGroupToUnits

/-- **The scalars of `Symⁿ ⊗ Nrdˢ`**: a real number `t` acts by `|t| ^ (n + 2s) * sgn(t) ^ n`. -/
theorem hamiltonSymPower_map_algebraMap_apply (t : ℝˣ) (v : Sym[ℂ]^n(Fin 2 → ℂ)) :
    hamiltonSymPower n s (Units.map (algebraMap ℝ ℍ[ℝ]) t) v =
      (realUnitsCharacter (n + 2 * s) n t : ℂ) • v := by
  have hadd : realUnitsCharacter (n + 2 * s) n =
      realUnitsCharacter n n * realUnitsCharacter (2 * s) 0 := by
    rw [← realUnitsCharacter_add, add_zero]
  have hn : (realUnitsCharacter n n t : ℂ) = ((t : ℝ) : ℂ) ^ n := by
    exact_mod_cast coe_realUnitsCharacter_intCast n t
  have hs : (realUnitsCharacter (2 * s) 0 t : ℂ) = (‖(t : ℝ)‖ : ℂ) ^ (2 * s) := by
    rw [realUnitsCharacter_zero_right, coe_normCpowCharacter_apply]
  have ht : ‖(Units.map (algebraMap ℝ ℍ[ℝ]) t : ℍ[ℝ]ˣ).val‖ = ‖(t : ℝ)‖ := by
    simp
  have ht' : ((Units.map (algebraMap ℝ ℂ) t : ℂˣ) : ℂ) = ((t : ℝ) : ℂ) := by
    simp
  have hχ : (realUnitsCharacter (n + 2 * s) n t : ℂ) =
      (‖(t : ℝ)‖ : ℂ) ^ (2 * s) * ((t : ℝ) : ℂ) ^ n := by
    rw [hadd, mul_apply, Units.val_mul, hn, hs]
    ring
  rw [hamiltonSymPower_apply_apply, unitsToGL_map_algebraMap, symPowerRep_scalar, smul_smul, ht,
    ht', hχ]

/-- For integers `n` and `m`, a real number `t` acts on `Symⁿ ⊗ detᵐ` by `t ^ (n + 2m)`. -/
theorem hamiltonSymPower_intCast_map_algebraMap_apply (m : ℤ) (t : ℝˣ)
    (v : Sym[ℂ]^n(Fin 2 → ℂ)) :
    hamiltonSymPower n m (Units.map (algebraMap ℝ ℍ[ℝ]) t) v =
      ((t : ℝ) : ℂ) ^ (n + 2 * m : ℤ) • v := by
  rw [hamiltonSymPower_map_algebraMap_apply, ← coe_realUnitsCharacter_intCast]
  push_cast
  rw [CharTwo.two_eq_zero (R := ZMod 2), zero_mul, add_zero]

/-- **The character of `Symⁿ ⊗ Nrdˢ` at a nonzero quaternion.** If `q` has real part `‖q‖ cos θ`,
that is reduced trace `2 ‖q‖ cos θ`, and `sin θ ≠ 0`, then the character at `q` is
`‖q‖ ^ (n + 2s) * (sin ((n + 1) θ) / sin θ)`. -/
theorem character_hamiltonSymPower_eq_sin_div_sin {q : ℍ[ℝ]ˣ} {θ : ℝ}
    (hq : (q : ℍ[ℝ]).re = ‖(q : ℍ[ℝ])‖ * Real.cos θ) (hθ : Real.sin θ ≠ 0) :
    (hamiltonSymPower n s).character q = (‖(q : ℍ[ℝ])‖ : ℂ) ^ (n + 2 * s) *
      ((Real.sin ((n + 1) * θ) / Real.sin θ : ℝ) : ℂ) := by
  obtain ⟨t, g, ht, h⟩ := exists_eq_algebraMap_mul_specialUnitaryGroupToUnits q
  have ht0 : 0 < (t : ℝ) := ht ▸ norm_pos_iff.2 q.ne_zero
  have htrace : (g : Matrix (Fin 2) (Fin 2) ℂ).trace =
      ((SU2.torusExp θ : SU2) : Matrix (Fin 2) (Fin 2) ℂ).trace := by
    have hre : (q : ℍ[ℝ]).re = t * (specialUnitaryGroupToUnits g : ℍ[ℝ]).re := by
      rw [h, Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, ← Algebra.smul_def,
        Quaternion.re_smul, smul_eq_mul]
    rw [hq, ← ht] at hre
    rw [← coe_unitsToGL_specialUnitaryGroupToUnits, coe_unitsToGL, trace_toComplexMatrix,
      ← mul_left_cancel₀ ht0.ne' hre, SU2.trace_torusExp,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hop : hamiltonSymPower n s q =
      (realUnitsCharacter (n + 2 * s) n t : ℂ) • SU2.symPower n g := by
    refine LinearMap.ext fun v ↦ ?_
    rw [h, map_mul, mul_apply_eq_comp, hamiltonSymPower_map_algebraMap_apply,
      hamiltonSymPower_specialUnitaryGroupToUnits, LinearMap.smul_apply]
  have hchar : (hamiltonSymPower n s).character q =
      realUnitsCharacter (n + 2 * s) n t * (SU2.symPower n).character g := by
    simp only [Representation.character, hop, map_smul, smul_eq_mul]
  -- The character of `Symⁿ` on `SU(2)` depends only on the trace.
  have hg : (SU2.symPower n).character g = (SU2.symPower n).character (SU2.torusExp θ) := by
    rw [SU2.character_symPower_eq_chebyshevU_eval, SU2.character_symPower_eq_chebyshevU_eval,
      htrace]
  rw [hchar, hg, SU2.character_symPower_torusExp_eq_sin_div_sin n hθ,
    coe_realUnitsCharacter_apply_of_pos _ _ ht0, ht]

end TauCeti
