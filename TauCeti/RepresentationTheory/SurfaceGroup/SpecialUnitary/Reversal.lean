/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SurfaceGroup.SpecialUnitary
import TauCeti.Data.List.ProdOfFn

/-!
# Reversing a tuple inverts its ordered commutator product

For a tuple `x = (A₁, B₁, …, A_g, B_g)` in `SU(r)`, the tuple `TauCeti.reverseSwap x` is
`(B_g, A_g, …, B₁, A₁)`: its `j`-th pair is the `(g + 1 - j)`-th pair of `x` with its two entries
exchanged. Since `⁅B, A⁆ = ⁅A, B⁆⁻¹`, the ordered commutator product of `reverseSwap x` is the
inverse of that of `x` (`TauCeti.commutatorProduct_reverseSwap`). Hence `reverseSwap` maps the
twisted relation set `relationSet r ζ g` onto `relationSet r ζ⁻¹ g`
(`TauCeti.reverseSwap_mem_relationSet_inv_iff`), for every `ζ : ℂ` and with no hypothesis on `ζ`:
a scalar matrix `ζ • 1` lying in `SU(r)` with `r ≥ 1` has `ζ ≠ 0`, and for `r = 0` all matrices
coincide. It commutes with simultaneous conjugation (`TauCeti.reverseSwap_conjAct_smul`) and is an
involution (`TauCeti.reverseSwap_reverseSwap`).

Reversing the orientation of a closed surface `X` replaces the degree `d` of a bundle by `-d`, and
so `ζ = exp(2πi d/r)` by `ζ⁻¹`; on holonomies, the standard generators of the punctured surface with
reversed orientation are read off in the reverse order, which is the map `reverseSwap`. This is the
algebraic part of the comparison of the representation models of `X` and of `X` with the opposite
orientation (Wehrheim–Woodward, *Floer field theory for coprime rank and degree*, Remark 3.3.7);
the induced homeomorphisms of relation sets and of their quotients by conjugation are in
`TauCeti.Geometry.Symplectic.GaugeModuli.RelationModel.Reversal`.

## Main definitions

* `TauCeti.reverseSwap`: the tuple `(A_j, B_j)_j ↦ (B_(g+1-j), A_(g+1-j))_j`.

## Main results

* `TauCeti.commutatorProduct_reverseSwap`: `reverseSwap` inverts the ordered commutator product.
* `TauCeti.reverseSwap_conjAct_smul`: `reverseSwap` commutes with simultaneous conjugation.
* `TauCeti.reverseSwap_mem_relationSet_inv_iff`, `TauCeti.reverseSwap_mem_relationSet_iff`:
  `reverseSwap` exchanges `relationSet r ζ g` and `relationSet r ζ⁻¹ g`.

## References

* Katrin Wehrheim and Chris T. Woodward, *Floer field theory for coprime rank and degree*,
  arXiv:1601.04924, Remark 3.3.7.
-/

public section

open Matrix
open scoped commutatorElement

namespace TauCeti

/-- The reversal `(A₁, B₁, …, A_g, B_g) ↦ (B_g, A_g, …, B₁, A₁)` of a tuple in `SU(r)`: the `j`-th
pair of `reverseSwap x` is the `(g + 1 - j)`-th pair of `x` with its entries exchanged. It inverts
the ordered commutator product (`TauCeti.commutatorProduct_reverseSwap`), and relates the holonomy
descriptions of a surface and of the same surface with the opposite orientation. -/
def reverseSwap {r g : ℕ}
    (x : Fin g → Matrix.specialUnitaryGroup (Fin r) ℂ × Matrix.specialUnitaryGroup (Fin r) ℂ) :
    Fin g → Matrix.specialUnitaryGroup (Fin r) ℂ × Matrix.specialUnitaryGroup (Fin r) ℂ :=
  fun j => (x j.rev).swap

@[simp]
theorem reverseSwap_apply {r g : ℕ}
    (x : Fin g → Matrix.specialUnitaryGroup (Fin r) ℂ × Matrix.specialUnitaryGroup (Fin r) ℂ)
    (j : Fin g) : reverseSwap x j = (x j.rev).swap :=
  (rfl)

/-- `reverseSwap` is an involution. -/
@[simp]
theorem reverseSwap_reverseSwap {r g : ℕ}
    (x : Fin g → Matrix.specialUnitaryGroup (Fin r) ℂ × Matrix.specialUnitaryGroup (Fin r) ℂ) :
    reverseSwap (reverseSwap x) = x :=
  funext fun j => by simp

/-- `reverseSwap` as an involutive function on tuples. -/
theorem reverseSwap_involutive {r g : ℕ} :
    Function.Involutive
      (reverseSwap : (Fin g → Matrix.specialUnitaryGroup (Fin r) ℂ ×
        Matrix.specialUnitaryGroup (Fin r) ℂ) → _) :=
  reverseSwap_reverseSwap

/-- **Reversal inverts the ordered commutator product**:
`⁅B_g, A_g⁆ ⋯ ⁅B₁, A₁⁆ = (⁅A₁, B₁⁆ ⋯ ⁅A_g, B_g⁆)⁻¹`. -/
@[simp]
theorem commutatorProduct_reverseSwap {r g : ℕ}
    (x : Fin g → Matrix.specialUnitaryGroup (Fin r) ℂ × Matrix.specialUnitaryGroup (Fin r) ℂ) :
    commutatorProduct r g (reverseSwap x) = (commutatorProduct r g x)⁻¹ := by
  simp [commutatorProduct_apply, List.inv_prod_ofFn, commutatorElement_inv]

/-- `reverseSwap` commutes with simultaneous conjugation in `SU(r)`. -/
@[simp]
theorem reverseSwap_conjAct_smul {r g : ℕ}
    (u : ConjAct (Matrix.specialUnitaryGroup (Fin r) ℂ))
    (x : Fin g → Matrix.specialUnitaryGroup (Fin r) ℂ × Matrix.specialUnitaryGroup (Fin r) ℂ) :
    reverseSwap (u • x) = u • reverseSwap x :=
  (rfl)

/-- If an element of `SU(r)` is the scalar matrix `ζ • 1`, its inverse is `ζ⁻¹ • 1`. For `r ≥ 1`
this uses `ζ ≠ 0`, forced by `ζ • 1` being invertible; for `r = 0` all matrices coincide. -/
private theorem coe_inv_eq_inv_smul_one_of_coe_eq {r : ℕ} {ζ : ℂ}
    {a : Matrix.specialUnitaryGroup (Fin r) ℂ} (ha : (a : Matrix (Fin r) (Fin r) ℂ) = ζ • 1) :
    ((a⁻¹ : Matrix.specialUnitaryGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) = ζ⁻¹ • 1 := by
  have h : ζ • ((a⁻¹ : Matrix.specialUnitaryGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) = 1 := by
    have := congrArg Subtype.val (inv_mul_cancel a)
    rwa [Submonoid.coe_mul, ha, Matrix.mul_smul, Matrix.mul_one, Submonoid.coe_one] at this
  rcases eq_or_ne ζ 0 with rfl | hζ
  · -- `0 = 1` in the matrix ring, so the matrix ring is trivial
    rw [zero_smul] at h
    have : Subsingleton (Matrix (Fin r) (Fin r) ℂ) := subsingleton_of_zero_eq_one h
    exact Subsingleton.elim _ _
  · rw [← h, smul_smul, inv_mul_cancel₀ hζ, one_smul]

/-- `reverseSwap` maps `relationSet r ζ g` into `relationSet r ζ⁻¹ g`. -/
theorem reverseSwap_mem_relationSet {r : ℕ} {ζ : ℂ} {g : ℕ}
    {x : Fin g → Matrix.specialUnitaryGroup (Fin r) ℂ × Matrix.specialUnitaryGroup (Fin r) ℂ}
    (hx : x ∈ relationSet r ζ g) : reverseSwap x ∈ relationSet r ζ⁻¹ g := by
  rw [mem_relationSet, commutatorProduct_reverseSwap]
  exact coe_inv_eq_inv_smul_one_of_coe_eq (mem_relationSet.1 hx)

/-- **Reversal exchanges the twisted relation sets of `ζ` and `ζ⁻¹`.** For every `ζ : ℂ`, a tuple
satisfies `⁅A₁, B₁⁆ ⋯ ⁅A_g, B_g⁆ = ζ • 1` exactly when its reversal satisfies the relation with
`ζ⁻¹`. -/
theorem reverseSwap_mem_relationSet_inv_iff {r : ℕ} {ζ : ℂ} {g : ℕ}
    {x : Fin g → Matrix.specialUnitaryGroup (Fin r) ℂ × Matrix.specialUnitaryGroup (Fin r) ℂ} :
    reverseSwap x ∈ relationSet r ζ⁻¹ g ↔ x ∈ relationSet r ζ g := by
  refine ⟨fun h => ?_, reverseSwap_mem_relationSet⟩
  simpa using reverseSwap_mem_relationSet h

/-- The reversal of a tuple lies in `relationSet r ζ g` exactly when the tuple lies in
`relationSet r ζ⁻¹ g`. -/
theorem reverseSwap_mem_relationSet_iff {r : ℕ} {ζ : ℂ} {g : ℕ}
    {x : Fin g → Matrix.specialUnitaryGroup (Fin r) ℂ × Matrix.specialUnitaryGroup (Fin r) ℂ} :
    reverseSwap x ∈ relationSet r ζ g ↔ x ∈ relationSet r ζ⁻¹ g := by
  simpa using (reverseSwap_mem_relationSet_inv_iff (ζ := ζ⁻¹) (x := x))

end TauCeti
