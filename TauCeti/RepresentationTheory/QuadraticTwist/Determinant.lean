/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.InvariantForm.CharEigenspace
public import TauCeti.RepresentationTheory.QuadraticTwist.Basic
import TauCeti.LinearAlgebra.Determinant.Basic

/-!
# The determinant of a quadratic twist on a character eigensubmodule

We keep the setting of `TauCeti.RepresentationTheory.QuadraticTwist.Basic`: a representation `ρ`
of `G` on `V`, a reflection `w` conjugating each rotation `δ a` to `δ a⁻¹`, a sign character `ε`
by which `ρ` acts on the rotations, and the twisted action `g ↦ w ^ e(g) ρ(g)`. Let `B` be an
alternating form on `V` that is invariant under the rotations and the reflection and on which `ρ`
acts through a character `χ`: `B (ρ g x) (ρ g y) = χ(g) B x y`. This is the cup product on the
`ℓ`-adic cohomology `H¹` of a cyclic cover with a reflection, with values in `H²`, the Tate twist
of the coefficients by `-1`, and `χ` is the inverse cyclotomic character.

The rotations pair the `θ`-eigensubmodule `V^θ` with `V^{θ⁻¹}` only, so `B` vanishes on `V^θ`
whenever `θ² ≠ 1`. Inserting the reflection repairs this. The form

`[x, y] = B x (w y)`

is alternating when `k` has no additive torsion, since `B y (w x) = B (w y) x = -B x (w y)`; it
scales by `χ(g)` under the twisted action (`Representation.compl₁₂_quadraticTwist_eq_smul`); and
when the order of `A` is a unit and `B` is left-separating, its restriction to `V^θ` is
left-separating, because `w` maps `V^θ` onto `V^{θ⁻¹}`. On a free module of rank two a
left-separating alternating form scaled by `χ(g)` forces the determinant to be `χ(g)`. Hence the
twisted action on a rank-two eigensubmodule `V^θ` has determinant `χ`
(`Representation.det_quadraticTwistCharEigenspace`). For the cohomology of a cyclic cover this is
the statement that each descended character system has determinant the inverse cyclotomic
character.

## Main results

* `Representation.compl₁₂_quadraticTwist_eq_smul`: the twisted action scales `[x, y]` by `χ`.
* `Representation.det_quadraticTwistCharEigenspace`: the twisted action on a free rank-two
  eigensubmodule of the rotations has determinant `χ`.

## References

* B. V. Le Hung, [*A geometric prime switch for elliptic curves over totally real and CM fields*](
  https://hexagonmath.org/pdf/2610.00156v1), Lemma 3.2 and its proof.
* OpenAI, [*Modularity of elliptic curves over imaginary quadratic fields*](
  https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Modularity-of-elliptic-curves-over-imaginary-quadratic-fields-October-4-2026/paper.pdf),
  Proposition 5.1 and its proof.
-/

public section

namespace Representation

open LinearMap (BilinForm)
open TauCeti.Representation (IsInvariantForm)

variable {k G A V : Type*} [CommRing k] [Monoid G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V) (w : Module.End k V) (hw : w * w = 1) (ε : G →* ℤˣ)
  (hρw : ∀ g, Commute (ρ g) w) {B : BilinForm k V} {χ : G →* kˣ}

/-- **The twisted action scales the reflected pairing by `χ`.** If `w` preserves `B` and
`B (ρ g x) (ρ g y) = χ(g) B x y`, then the pairing `[x, y] = B x (w y)` satisfies
`[w ^ e(g) ρ(g) x, w ^ e(g) ρ(g) y] = χ(g) [x, y]`. -/
theorem compl₁₂_quadraticTwist_eq_smul (hwB : TauCeti.BilinForm.IsIsometry B w)
    (hρB : ∀ g x y, B (ρ g x) (ρ g y) = χ g * B x y) (g : G) :
    (B.compl₂ w).compl₁₂ (ρ.quadraticTwist w hw ε hρw g) (ρ.quadraticTwist w hw ε hρw g) =
      χ g • B.compl₂ w := by
  ext x y
  simp only [LinearMap.compl₁₂_apply, LinearMap.compl₂_apply, LinearMap.smul_apply, Units.smul_def,
    smul_eq_mul]
  rcases Int.units_eq_one_or (ε g) with h | h
  · rw [quadraticTwist_apply_of_eq_one ρ w hw ε hρw h, ← mul_apply_eq_comp w (ρ g),
      ← (hρw g).eq, mul_apply_eq_comp, hρB]
  · rw [quadraticTwist_apply_of_eq_neg_one ρ w hw ε hρw h, mul_apply_eq_comp, mul_apply_eq_comp,
      hwB.apply, ← mul_apply_eq_comp w (ρ g), ← (hρw g).eq, mul_apply_eq_comp, hρB]

variable [Group A] (δ : Representation k A V) (hwδ : ∀ a, w * δ a = δ a⁻¹ * w)
  (hρδ : ∀ g a, ρ g * δ a = δ (a ^ ((ε g : ℤˣ) : ℤ)) * ρ g)

/-- **The twisted action on a rank-two eigensubmodule has determinant `χ`.** Let `B` be an
alternating, left-separating form, invariant under the rotations `δ` and the reflection `w`, on
which `ρ` acts through the character `χ`. Suppose that `k` has no additive torsion and that
the order of the finite group `A` is a unit in `k`. Then on a `θ`-eigensubmodule of the rotations
that is free of rank two, every operator `w ^ e(g) ρ(g)` of the twisted action has determinant
`χ(g)`. -/
theorem det_quadraticTwistCharEigenspace [Finite A] [IsAddTorsionFree k] (hB : B.IsAlt)
    (hB' : B.SeparatingLeft) (hδB : IsInvariantForm δ B) (hwB : TauCeti.BilinForm.IsIsometry B w)
    (hρB : ∀ g x y, B (ρ g x) (ρ g y) = χ g * B x y) (hA : IsUnit (Nat.card A : k))
    (θ : A →* kˣ) (b : Module.Basis (Fin 2) k (δ.charEigenspace θ)) (g : G) :
    LinearMap.det (ρ.quadraticTwistCharEigenspace w hw ε hρw δ hwδ hρδ θ g) = χ g := by
  set W := δ.charEigenspace θ
  -- The reflected pairing `[x, y] = B x (w y)` on `V^θ`.
  let ω : BilinForm k W := (B.compl₂ w).compl₁₂ W.subtype W.subtype
  have hω (x y : W) : ω x y = B x (w y) := (rfl)
  refine LinearMap.det_eq_of_compl₁₂_self_eq_smul_of_separatingLeft (ω := ω) b (fun x ↦ ?_)
    (fun x hx ↦ ?_) (LinearMap.ext₂ fun x y ↦ ?_)
  · -- `[x, x] = B (w x) (w (w x)) = B (w x) x = -[x, x]`.
    have hww : w (w x) = x := congr($hw x)
    have h : B x (w x) = -B x (w x) := by
      conv_lhs => rw [← hwB.apply, hww]
      exact (LinearMap.IsAlt.neg hB x (w x)).symm
    rw [hω]
    exact two_nsmul_eq_zero.1 (by rw [two_nsmul]; linear_combination h)
  · -- A vector of `V^θ` with `[x, V^θ] = 0` is orthogonal to `w (V^θ) = V^{θ⁻¹}`.
    refine Subtype.ext (hδB.eq_zero_of_mem_charEigenspace_of_forall_apply_eq_zero hB' hA x.property
      fun y hy ↦ ?_)
    have hwy : w y ∈ W :=
      (congrArg δ.charEigenspace (inv_inv θ)).le (apply_mem_charEigenspace_inv hwδ hy)
    simpa [hω, show w (w y) = y from congr($hw y)] using hx ⟨w y, hwy⟩
  · have h := congr($(compl₁₂_quadraticTwist_eq_smul ρ w hw ε hρw hwB hρB g) x y)
    simp only [LinearMap.compl₁₂_apply, LinearMap.compl₂_apply, LinearMap.smul_apply] at h ⊢
    rw [hω, hω, coe_quadraticTwistCharEigenspace_apply, coe_quadraticTwistCharEigenspace_apply, h,
      Units.smul_def]

end Representation
