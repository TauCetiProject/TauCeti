/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.FDRep.Continuous.LinearCharacter
public import TauCeti.RepresentationTheory.RepresentationRing.Compact
public import TauCeti.RepresentationTheory.RepresentationRing.Finrank
public import TauCeti.Topology.Algebra.Matrix.OrthogonalGroup.BlockSubgroup
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Basic
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# The representation ring of the orthogonal group

The orthogonal group `O(n)` is compact, so its representation ring
`TauCeti.contRepRing 𝕜 (Matrix.orthogonalGroup n ℝ)` over `𝕜 = ℝ` or `ℂ` is detected by
characters. Every orthogonal matrix is conjugate in `O(n)` to a block matrix of signs `±1` and plane
rotations, an element of the image of a block embedding
`TauCeti.orthogonalBlockHom e : O(1)^s × SO(2)^r →ₜ* O(n)`
(`TauCeti.exists_mul_orthogonalBlockHom_mul_inv_eq`). Hence a virtual representation of `O(n)`
is determined by its restrictions to the block subgroups `O(1)^s × SO(2)^r`, `s + 2r = n`
(`TauCeti.eq_of_forall_contRepRingRes_orthogonalBlockHom_eq`).

This is how Atiyah and Singer compute the `O(n)`-equivariant index of the Bott class of `ℝⁿ`: the
external product theorem gives its value on each block subgroup from the cases of `O(1)` acting
on `ℝ` and `SO(2)` acting on `ℝ²`, and detection then gives it on `O(n)`. Neither family alone
suffices: the maximal torus `SO(2)^r` of `SO(n)` misses the elements of determinant `-1`, and the
finite group `O(1)^n` of diagonal sign matrices misses the plane rotations by irrational angles, so
it cannot detect `R(O(2))`. Together the block subgroups separate the determinant from the trivial
representation, since the determinant of a block matrix is the product of its `O(1)` signs
(`TauCeti.det_orthogonalBlockHom`).

The determinant class `[det] = TauCeti.orthogonalDet 𝕜 n` is the class of the line on which an
orthogonal matrix acts by its determinant. It has dimension `1` and squares to `1`. For `n = 1` it
is the sign representation `s` of `O(1) = {±1}`, and the two cases that the block subgroups reduce
to are settled in the representation ring as follows, once the index theory has produced the
equations.

* **`O(1)`.** The index `b` of the Bott class of `ℝ` satisfies `(1 - s) * b = 1 - s`, from the de
  Rham operator of the circle, and has dimension `1`. These force `b = 1`
  (`TauCeti.eq_one_of_one_sub_orthogonalDet_mul_eq`). The dimension is needed: since `s * s = 1`,
  `b = 2 + s` also solves the first equation.
* **`SO(2)`.** The index `b` of the Bott class of `ℝ²` satisfies `2 • b = 2`, from the de Rham
  operator of the sphere `S²`. The representation ring of a compact group is torsion-free (the
  `IsAddTorsionFree` instance on `TauCeti.contRepRing`), so `b = 1`.

## Main definitions

* `TauCeti.orthogonalDet 𝕜 n`: the determinant class in `R(O(n))`.

## Main results

* `TauCeti.eq_of_forall_contRepRingRes_orthogonalBlockHom_eq`: two virtual continuous
  representations of `O(n)` with the same restriction to every block subgroup are equal.
* `TauCeti.repRingCharacter_contRepRingToRepRing_orthogonalDet`,
  `TauCeti.repRingFinrank_contRepRingToRepRing_orthogonalDet` and
  `TauCeti.orthogonalDet_mul_self`: the character of `[det]` is the determinant, its dimension is
  `1`, and `[det] * [det] = 1`.
* `TauCeti.eq_one_of_one_sub_orthogonalDet_mul_eq`: in `R(O(1))`, `(1 - s) * b = 1 - s` and
  `dim b = 1` force `b = 1`.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §4, for the reduction from `O(n)` to the subgroups `O(1)^a × SO(2)^b` and the
  computation of the `O(1)` and `SO(2)` Bott indices.
-/

public section

open Matrix

namespace TauCeti

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **The block subgroups detect the representation ring of `O(n)`.** Two virtual continuous
representations of the orthogonal group `O(n)` over `ℝ` or `ℂ` are equal as soon as their
restrictions along every block embedding `O(1)^s × SO(2)^r →ₜ* O(n)` agree. -/
theorem eq_of_forall_contRepRingRes_orthogonalBlockHom_eq
    {x y : contRepRing 𝕜 (orthogonalGroup n ℝ)}
    (h : ∀ (s r : ℕ) (e : Fin s ⊕ Fin 2 × Fin r ≃ n),
      contRepRingRes 𝕜 (orthogonalBlockHom e) x = contRepRingRes 𝕜 (orthogonalBlockHom e) y) :
    x = y :=
  eq_of_forall_contRepRingRes_eq (fun i : Σ s r : ℕ, Fin s ⊕ Fin 2 × Fin r ≃ n ↦
      orthogonalBlockHom i.2.2)
    (fun g ↦ by
      obtain ⟨s, r, e, p, c, hg⟩ := exists_mul_orthogonalBlockHom_mul_inv_eq g
      exact ⟨⟨s, r, e⟩, p, c, hg⟩)
    fun i ↦ h i.1 i.2.1 i.2.2

/-! ### The determinant class -/

variable (𝕜 n)

/-- The determinant of an orthogonal matrix, which is `±1`, as a linear character of `O(n)` with
values in `𝕜ˣ`: the unitary determinant `Matrix.UnitaryGroup.detUnitary` followed by `ℝ → 𝕜`. -/
noncomputable def orthogonalDetChar : orthogonalGroup n ℝ →* 𝕜ˣ :=
  (Units.map (algebraMap ℝ 𝕜 : ℝ →* 𝕜)).comp (Unitary.toUnits.comp UnitaryGroup.detUnitary)

/-- The value of the determinant character is the determinant, as an element of `𝕜`. -/
@[simp]
theorem coe_orthogonalDetChar_apply (g : orthogonalGroup n ℝ) :
    (orthogonalDetChar 𝕜 n g : 𝕜) = ((g : Matrix n n ℝ).det : 𝕜) := by
  simp [orthogonalDetChar, Unitary.val_toUnits_apply]

/-- The determinant character of `O(n)` is continuous. -/
theorem continuous_orthogonalDetChar : Continuous fun g ↦ (orthogonalDetChar 𝕜 n g : 𝕜) := by
  simp only [coe_orthogonalDetChar_apply]
  exact RCLike.continuous_ofReal.comp continuous_subtypeVal.matrix_det

/-- **The determinant class** `[det] ∈ R(O(n))`: the class in the representation ring of the line
`𝕜` on which an orthogonal matrix acts by its determinant `±1`. For `n = 1` it is the class of the
sign representation of `O(1) = {±1}`. -/
noncomputable def orthogonalDet : contRepRing 𝕜 (orthogonalGroup n ℝ) :=
  SplitK0.of <|
    ContFDRep.ofLinearCharacter (orthogonalDetChar 𝕜 n) (continuous_orthogonalDetChar 𝕜 n)

/-- The determinant class is the class of the line on which `O(n)` acts through the determinant
character `TauCeti.orthogonalDetChar`. -/
theorem orthogonalDet_def : orthogonalDet 𝕜 n = SplitK0.of
    (ContFDRep.ofLinearCharacter (orthogonalDetChar 𝕜 n) (continuous_orthogonalDetChar 𝕜 n)) :=
  (rfl)

variable {𝕜 n}

/-- The character of the determinant class is the determinant. -/
@[simp]
theorem repRingCharacter_contRepRingToRepRing_orthogonalDet (g : orthogonalGroup n ℝ) :
    repRingCharacter 𝕜 _ (contRepRingToRepRing 𝕜 _ (orthogonalDet 𝕜 n)) g =
      ((g : Matrix n n ℝ).det : 𝕜) := by
  rw [orthogonalDet, contRepRingToRepRing_of, repRingCharacter_of,
    ContFDRep.ofLinearCharacter_obj, FDRep.char_ofLinearCharacter, coe_orthogonalDetChar_apply]

/-- The determinant class has virtual dimension `1`. -/
@[simp]
theorem repRingFinrank_contRepRingToRepRing_orthogonalDet :
    repRingFinrank 𝕜 _ (contRepRingToRepRing 𝕜 _ (orthogonalDet 𝕜 n)) = 1 := by
  rw [orthogonalDet, contRepRingToRepRing_of, repRingFinrank_of, ContFDRep.ofLinearCharacter_obj,
    FDRep.finrank_ofLinearCharacter, Nat.cast_one]

/-- **The determinant class squares to `1`**, since the determinant of an orthogonal matrix is
`±1`. -/
@[simp]
theorem orthogonalDet_mul_self : orthogonalDet 𝕜 n * orthogonalDet 𝕜 n = 1 := by
  refine repRingCharacter_contRepRingToRepRing_injective (funext fun g ↦ ?_)
  simp only [map_mul, map_one, Pi.mul_apply, Pi.one_apply,
    repRingCharacter_contRepRingToRepRing_orthogonalDet]
  exact_mod_cast det_mul_self_of_mem_orthogonalGroup g.property

/-! ### The Bott equation for `O(1)` -/

/-- **The Bott equation for `O(1)` determines `b = 1`.** Let `s = [det]` be the class of the sign
representation of `O(1) = {±1}`. If a virtual representation `b` satisfies `(1 - s) * b = 1 - s`
and has virtual dimension `1`, then `b = 1`.

This is how the `O(1)`-equivariant index of the Bott class of `ℝ` is computed: the de Rham operator
of the circle gives the first equation and the ordinary index gives the second. The dimension is
needed, since `s * s = 1` (`TauCeti.orthogonalDet_mul_self`) makes `b = 2 + s` a solution of the
first equation as well. -/
theorem eq_one_of_one_sub_orthogonalDet_mul_eq {b : contRepRing 𝕜 (orthogonalGroup (Fin 1) ℝ)}
    (h : (1 - orthogonalDet 𝕜 (Fin 1)) * b = 1 - orthogonalDet 𝕜 (Fin 1))
    (hb : repRingFinrank 𝕜 _ (contRepRingToRepRing 𝕜 _ b) = 1) : b = 1 := by
  refine repRingCharacter_contRepRingToRepRing_injective (funext fun g ↦ ?_)
  have hg := congrFun (congrArg (fun x ↦ repRingCharacter 𝕜 _ (contRepRingToRepRing 𝕜 _ x)) h) g
  simp only [map_sub, map_mul, map_one, Pi.sub_apply, Pi.mul_apply, Pi.one_apply,
    repRingCharacter_contRepRingToRepRing_orthogonalDet] at hg
  simp only [map_one, Pi.one_apply]
  by_cases hd : (g : Matrix (Fin 1) (Fin 1) ℝ).det = 1
  · -- `SO(1)` is trivial, so `g = 1`, where the character is the dimension.
    have hg1 : g = 1 := Subtype.ext <|
      congrArg (fun A : specialOrthogonalGroup (Fin 1) ℝ ↦ (A : Matrix (Fin 1) (Fin 1) ℝ)) <|
        Subsingleton.elim ⟨g, g.property, hd⟩ 1
    rw [hg1, repRingCharacter_apply_one, hb, Int.cast_one]
  · have hne : (1 - ((g : Matrix (Fin 1) (Fin 1) ℝ).det : 𝕜)) ≠ 0 := by
      rw [sub_ne_zero, ne_comm]
      exact_mod_cast hd
    exact mul_left_cancel₀ hne (hg.trans (mul_one _).symm)

end TauCeti
