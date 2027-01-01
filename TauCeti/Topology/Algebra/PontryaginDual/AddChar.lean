/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.PontryaginDual.Pairing

/-!
# The group of continuous additive characters

Fourier analysis on an abelian group `G` written additively uses continuous characters
`ψ : AddChar G Circle`, while Mathlib's Pontryagin dual consists of continuous homomorphisms from a
multiplicative group. This file bundles the continuous characters as a subgroup
`TauCeti.continuousAddChars G` of the group `AddChar G Circle` of all characters under pointwise
multiplication, and identifies it with the Pontryagin dual of `Multiplicative G`. The subgroup is
the index set of Fourier series on a compact abelian group, and its elements coerce to
`AddChar G Circle`, where dissociation and spans of characters are formulated.

## Main definitions

* `TauCeti.continuousAddChars`: the subgroup of continuous characters of `AddChar G Circle`.
* `TauCeti.continuousAddCharsEquivPontryaginDual`: its identification with
  `PontryaginDual (Multiplicative G)`.
-/

public section

noncomputable section

namespace TauCeti

variable (G : Type*) [AddCommGroup G] [TopologicalSpace G]

/-- The subgroup of continuous characters in the group `AddChar G Circle` of all characters of `G`
with values in the unit circle, under pointwise multiplication. -/
def continuousAddChars : Subgroup (AddChar G Circle) where
  carrier := {ψ | Continuous ψ}
  one_mem' := continuous_const
  mul_mem' hψ hχ := hψ.mul hχ
  inv_mem' {ψ} hψ := by
    refine hψ.inv.congr fun x ↦ ?_
    rw [Pi.inv_apply, AddChar.inv_apply']

variable {G}

/-- The elements of `continuousAddChars G` are the continuous characters. -/
@[simp]
theorem mem_continuousAddChars {ψ : AddChar G Circle} :
    ψ ∈ continuousAddChars G ↔ Continuous ψ := Iff.rfl

/-- An element of `continuousAddChars G` is a continuous character. -/
theorem continuous_coe_continuousAddChars (ψ : continuousAddChars G) :
    Continuous (ψ : AddChar G Circle) := mem_continuousAddChars.1 ψ.property

variable (G) in
/-- The continuous additive characters of `G` are the elements of the Pontryagin dual of
`Multiplicative G`. -/
def continuousAddCharsEquivPontryaginDual :
    continuousAddChars G ≃* PontryaginDual (Multiplicative G) where
  toFun ψ := (ψ : AddChar G Circle).toPontryaginDual (continuous_coe_continuousAddChars ψ)
  invFun χ := ⟨χ.toAddChar, mem_continuousAddChars.2 χ.continuous_toAddChar⟩
  left_inv ψ := Subtype.ext <|
    PontryaginDual.toAddChar_toPontryaginDual _ (continuous_coe_continuousAddChars ψ)
  right_inv χ := AddChar.toPontryaginDual_toAddChar χ
  map_mul' ψ χ := PontryaginDual.ext fun x ↦ by
    induction x using Multiplicative.rec with
    | ofAdd x => simp only [mul_apply, AddChar.toPontryaginDual_apply, Subgroup.coe_mul]

/-- The element of the Pontryagin dual attached to a continuous character has the same values. -/
@[simp]
theorem continuousAddCharsEquivPontryaginDual_apply_ofAdd (ψ : continuousAddChars G) (x : G) :
    continuousAddCharsEquivPontryaginDual G ψ (.ofAdd x) = (ψ : AddChar G Circle) x :=
  AddChar.toPontryaginDual_apply _ (continuous_coe_continuousAddChars ψ) x

/-- The continuous character attached to an element `χ` of the Pontryagin dual is
`χ.toAddChar`. -/
@[simp]
theorem coe_continuousAddCharsEquivPontryaginDual_symm
    (χ : PontryaginDual (Multiplicative G)) :
    (((continuousAddCharsEquivPontryaginDual G).symm χ : continuousAddChars G) :
      AddChar G Circle) = χ.toAddChar := (rfl)

end TauCeti

end
