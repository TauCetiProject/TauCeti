/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Borel
public import TauCeti.Topology.VectorBundle.Associated.Circle.Character
public import TauCeti.Analysis.Fourier.Pontryagin.Torus
import TauCeti.Analysis.Complex.Circle.BigOperators

/-!
# Euler classes of the weight lines of a torus

Let `T = (S¹)^ι` be the torus of a finite type `ι`, written `ι → sphere (0 : ℂ) 1` as in the finite
torus model. For an integer vector `a : ι → ℤ`, its character of weight `a` is

`χ_a(t) = ∏ᵢ tᵢ ^ aᵢ`

(`TauCeti.ComplexProjectiveSpace.torusWeightCharacter`, the character
`TauCeti.circleProductCharacter a` of `ι → Circle`), and every continuous character of `T` is of
this form. Characters multiply as weights add, so `χ_a` is written additively as the weight
`∑ᵢ aᵢ χᵢ` in the coordinate characters `χᵢ(t) = tᵢ`
(`TauCeti.ComplexProjectiveSpace.torusCoordinateCharacter`). The **weight line** `ℂ_a` is `ℂ` with
the action of `T` through `χ_a`, `TauCeti.CharacterLine (torusWeightCharacter a)`.

The equivariant Euler class of `ℂ_a` is the Euler class of its Borel construction, the complex line
bundle `ET ×_T ℂ_a → BT`. On the finite stage `ETₙ ×_T ℂ_a → BTₙ = (CPⁿ)^ι`
(`TauCeti.ComplexProjectiveSpace.TorusBorel`) of the finite torus model, put

`uᵢ = c₁(ETₙ ×_T ℂ_{χᵢ}) ∈ H²((CPⁿ)^ι; ℤ)`

(`TauCeti.ComplexProjectiveSpace.torusCoordinateClass`), the class of the standard coordinate
character. This file proves that **the weight line of `∑ᵢ aᵢ χᵢ` has Euler class `∑ᵢ aᵢ uᵢ`**:

`c₁(ETₙ ×_T ℂ_a) = ∑ᵢ aᵢ uᵢ`

(`lineFirstChernClass_torusBorel_characterLine_torusWeightCharacter`, in the namespace
`TauCeti.ComplexProjectiveSpace`). It follows from the additivity of the first Chern class of the
line of a character in the character (`TauCeti.PrincipalBundle.characterFirstChernClass_mul`).
For instance, the weight line of weight `2` of the circle (`ι` with one element) has Euler class
`2u`, and for the rank-zero torus (`ι` empty) every weight line has Euler class zero.

The classes `uᵢ` are defined here as first Chern classes of coordinate character lines; their
comparison with the hyperplane classes `hᵢ` of the factors `CPⁿ` is not treated here. The proofs
use only that the finite torus model is a principal `T`-bundle, not which right action it carries,
but the sign of that comparison depends on the action. For the right action `x · t = t⁻¹ • x` of
`TauCeti.ComplexProjectiveSpace.torusModelPrincipalBundle`, the class `[x, w]` corresponds to the
functional `xᵢ ↦ w` on the tautological line of the `i`-th factor, so the line of `χᵢ` is the
pullback of `O(1)` and `uᵢ = hᵢ`. The standard convention, under which this line is the
tautological `O(−1)` and `uᵢ = −hᵢ`, is that of the right action `x · t = t • x`, the action of the
Hopf bundle `TauCeti.ComplexProjectiveSpace.hopfPrincipalBundle`.

## Main definitions

* `TauCeti.ComplexProjectiveSpace.torusWeightCharacter a`: the character `t ↦ ∏ᵢ tᵢ ^ aᵢ` of
  weight `a`.
* `TauCeti.ComplexProjectiveSpace.torusCoordinateCharacter i`: the coordinate character
  `t ↦ tᵢ`.
* `TauCeti.ComplexProjectiveSpace.torusCoordinateClass ι n i`: the class `uᵢ ∈ H²((CPⁿ)^ι; ℤ)`.

## Main results

* `TauCeti.ComplexProjectiveSpace.coe_torusWeightCharacter_apply`: `χ_a(t) = ∏ᵢ tᵢ ^ aᵢ`.
* `TauCeti.ComplexProjectiveSpace.torusWeightCharacter_add`: `χ_(a + b) = χ_a χ_b`.
* `TauCeti.ComplexProjectiveSpace.characterFirstChernClass_torusWeightCharacter`: the line of
  `χ_a` associated to the finite torus model has first Chern class `∑ᵢ aᵢ uᵢ`.
* `lineFirstChernClass_torusBorel_characterLine_torusWeightCharacter`, in the namespace
  `TauCeti.ComplexProjectiveSpace`: the same for the Borel construction `ETₙ ×_T ℂ_a` of the
  weight line.

## References

* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28,
  §2 (equivariant Euler classes of weight lines).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, §27.1.
-/

public section

noncomputable section

open Bundle Metric Module TauCeti.PrincipalBundle

namespace TauCeti.ComplexProjectiveSpace

variable {ι : Type}

/-- The torus `(S¹)^ι = ι → sphere (0 : ℂ) 1` of the finite torus model, read coordinatewise as
`ι → Circle`, the torus of `TauCeti.circleProductCharacter`. -/
def torusToCircle : (ι → sphere (0 : ℂ) 1) →ₜ* (ι → Circle) where
  toFun t i := ⟨t i, (t i).property⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_pi fun i ↦
    (continuous_subtypeVal.comp (continuous_apply i)).subtype_mk _

/-- The coordinates of `t` in `ι → Circle` are its coordinates. -/
@[simp]
theorem coe_torusToCircle_apply (t : ι → sphere (0 : ℂ) 1) (i : ι) :
    (torusToCircle t i : ℂ) = t i :=
  (rfl)

variable [Fintype ι]

/-- The **character of weight `a`** of the torus `(S¹)^ι`, for an integer vector `a : ι → ℤ`: the
character `t ↦ ∏ᵢ tᵢ ^ aᵢ` (`TauCeti.circleProductCharacter`), written additively as the weight
`∑ᵢ aᵢ χᵢ` in the coordinate characters `χᵢ`. Every continuous character of the torus is of this
form for a unique `a` (`TauCeti.finiteProductCircleCharacters`). -/
def torusWeightCharacter (a : ι → ℤ) : (ι → sphere (0 : ℂ) 1) →ₜ* Circle where
  toFun t := circleProductCharacter a (torusToCircle t)
  map_one' := by rw [map_one, map_one]
  map_mul' _ _ := by rw [map_mul, map_mul]
  continuous_toFun :=
    (map_continuous (circleProductCharacter a)).comp (map_continuous torusToCircle)

/-- The character of weight `a` of the torus `ι → sphere (0 : ℂ) 1` is the character
`TauCeti.circleProductCharacter a` of `ι → Circle`. -/
theorem torusWeightCharacter_apply (a : ι → ℤ) (t : ι → sphere (0 : ℂ) 1) :
    torusWeightCharacter a t = circleProductCharacter a (torusToCircle t) :=
  (rfl)

/-- The character of weight `a` sends `t` to `∏ᵢ tᵢ ^ aᵢ`. -/
@[simp]
theorem coe_torusWeightCharacter_apply (a : ι → ℤ) (t : ι → sphere (0 : ℂ) 1) :
    (torusWeightCharacter a t : ℂ) = ∏ i, (t i : ℂ) ^ a i := by
  simp [torusWeightCharacter_apply]

/-- Addition of weights is multiplication of characters. -/
@[simp]
theorem torusWeightCharacter_add (a b : ι → ℤ) :
    torusWeightCharacter (a + b) = torusWeightCharacter a * torusWeightCharacter b := by
  refine ContinuousMonoidHom.ext fun t ↦ ?_
  rw [ContinuousMonoidHom.mul_apply, torusWeightCharacter_apply, torusWeightCharacter_apply,
    torusWeightCharacter_apply, circleProductCharacter_add]
  rfl

variable [DecidableEq ι]

/-- The **coordinate character** `χᵢ`, `t ↦ tᵢ`, of the torus `(S¹)^ι`: the character of weight
`Pi.single i 1`. -/
def torusCoordinateCharacter (i : ι) : (ι → sphere (0 : ℂ) 1) →ₜ* Circle :=
  torusWeightCharacter (Pi.single i 1)

/-- The character of weight `Pi.single i 1` is the coordinate character `χᵢ`. -/
theorem torusWeightCharacter_single_one (i : ι) :
    torusWeightCharacter (Pi.single i 1) = torusCoordinateCharacter i :=
  (rfl)

/-- The coordinate character `χᵢ` sends `t` to `tᵢ`. -/
@[simp]
theorem coe_torusCoordinateCharacter_apply (i : ι) (t : ι → sphere (0 : ℂ) 1) :
    (torusCoordinateCharacter i t : ℂ) = t i := by
  simp [torusCoordinateCharacter, Pi.single_apply]

variable (ι) (n : ℕ)

/-- The **class `uᵢ` of the coordinate character** on the finite stage `BTₙ = (CPⁿ)^ι` of the
classifying space of the torus: the first Chern class of the line `ETₙ ×_T ℂ_{χᵢ}` associated to the
finite torus model `(S²ⁿ⁺¹)^ι → (CPⁿ)^ι` by the coordinate character `χᵢ`. -/
def torusCoordinateClass (i : ι) :
    (TopCat.of (ι → ComplexProjectiveSpace n)).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 :=
  characterFirstChernClass (MapFiber (torusModelProj ι n)) (torusCoordinateCharacter i)

/-- The class `uᵢ` is the first Chern class of the line of the coordinate character. -/
theorem torusCoordinateClass_def (i : ι) :
    torusCoordinateClass ι n i =
      characterFirstChernClass (MapFiber (torusModelProj ι n)) (torusCoordinateCharacter i) :=
  (rfl)

variable {ι n}

/-- **The line of the character of weight `a` has first Chern class `∑ᵢ aᵢ uᵢ`** on the finite stage
`(CPⁿ)^ι` of the classifying space of the torus. -/
theorem characterFirstChernClass_torusWeightCharacter (a : ι → ℤ) :
    characterFirstChernClass (MapFiber (torusModelProj ι n)) (torusWeightCharacter a) =
      ∑ i, a i • torusCoordinateClass ι n i := by
  -- The class of the line of `χ_a` is additive in the weight `a`, and `a = ∑ᵢ aᵢ eᵢ`.
  let f : (ι → ℤ) →+ _ := AddMonoidHom.mk'
    (fun a ↦ characterFirstChernClass (MapFiber (torusModelProj ι n)) (torusWeightCharacter a))
    fun a b ↦ by rw [torusWeightCharacter_add, characterFirstChernClass_mul]
  have hf (b : ι → ℤ) :
      characterFirstChernClass (MapFiber (torusModelProj ι n)) (torusWeightCharacter b) = f b :=
    rfl
  have ha : a = ∑ i, a i • Pi.single i (1 : ℤ) := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [hf, ha, map_sum]
  simp only [map_zsmul]
  simp only [← hf, torusWeightCharacter_single_one, torusCoordinateClass_def]

/-- **The weight line of `∑ᵢ aᵢ χᵢ` has Euler class `∑ᵢ aᵢ uᵢ`**: the Borel construction
`ETₙ ×_T ℂ_a` of the line `ℂ_a` on which the torus acts through the character of weight `a` is a
complex line bundle over `(CPⁿ)^ι` with first Chern class `∑ᵢ aᵢ uᵢ`. -/
theorem lineFirstChernClass_torusBorel_characterLine_torusWeightCharacter (a : ι → ℤ) :
    lineFirstChernClass (CharacterLine (torusWeightCharacter a))
        (TorusBorel ι n (CharacterLine (torusWeightCharacter a)))
        (CharacterLine.finrank_eq_one (torusWeightCharacter a)) =
      ∑ i, a i • torusCoordinateClass ι n i :=
  (characterFirstChernClass_def _ _).symm.trans (characterFirstChernClass_torusWeightCharacter a)

end TauCeti.ComplexProjectiveSpace
