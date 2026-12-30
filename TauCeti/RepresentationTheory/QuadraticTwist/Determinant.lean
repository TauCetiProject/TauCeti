/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.InvariantForm.CharEigenspace
public import TauCeti.RepresentationTheory.QuadraticTwist.Basic
import TauCeti.LinearAlgebra.BilinearForm.Restrict
import TauCeti.LinearAlgebra.BilinearForm.SelfAdjoint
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

When `k` is a domain, the rotations pair the `θ`-eigensubmodule `V^θ` with `V^{θ⁻¹}` only, so `B`
vanishes on `V^θ` whenever `θ² ≠ 1`. Inserting the reflection repairs this. The form

`[x, y] = B x (w y)`

is alternating when `2` is a non-zero-divisor in `k`: the isometric involution `w` is self-adjoint,
so `B x (w y) = B (w x) y`, and the latter form is alternating
(`LinearMap.BilinForm.IsAlt.isAlt_compLeft_iff`). It scales by `χ(g)` under the twisted action
(`Representation.compl₁₂_quadraticTwist_eq_smul`). When the order of `A` is a unit and `B` is
left-separating, its restriction to `V^θ` is left-separating, because `w` maps `V^θ` onto `V^{θ⁻¹}`
(`TauCeti.Representation.IsInvariantForm.separatingLeft_restrict_compl₂`). On a free module of
rank two a left-separating alternating form scaled by `χ(g)` forces the determinant to be `χ(g)`.
Hence the twisted action on a rank-two eigensubmodule `V^θ` has determinant `χ`
(`Representation.det_quadraticTwistCharEigenspaceRep`). For the cohomology of a cyclic cover this
says that the twisted Galois action on each `θ`-eigenspace of dimension two has determinant the
inverse cyclotomic character.

## Main results

* `Representation.compl₁₂_quadraticTwist_eq_smul`: if `ρ g` scales `B` by `c`, the twisted action
  of `g` scales `[x, y]` by `c`.
* `Representation.det_quadraticTwistCharEigenspaceRep`: if `ρ g` scales `B` by `c`, the twisted
  action of `g` on a free rank-two eigensubmodule of the rotations has determinant `c`.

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

variable {k G A V : Type*} [Monoid G]

section CommSemiring

variable [CommSemiring k] [AddCommMonoid V] [Module k V]
  (ρ : Representation k G V) (w : Module.End k V) (hw : w * w = 1) (ε : G →* ℤˣ)
  (hρw : ∀ g, Commute (ρ g) w) {B : BilinForm k V} {c : k} {g : G}

/-- **The twisted action scales the reflected pairing as `ρ` scales `B`.** If `w` preserves `B`
and `B (ρ g x) (ρ g y) = c B x y` for one `g`, then the pairing `[x, y] = B x (w y)` satisfies
`[w ^ e(g) ρ(g) x, w ^ e(g) ρ(g) y] = c [x, y]`. -/
theorem compl₁₂_quadraticTwist_eq_smul (hwB : TauCeti.BilinForm.IsIsometry B w)
    (hρB : ∀ x y, B (ρ g x) (ρ g y) = c * B x y) :
    (B.compl₂ w).compl₁₂ (ρ.quadraticTwist w hw ε hρw g) (ρ.quadraticTwist w hw ε hρw g) =
      c • B.compl₂ w := by
  ext x y
  simp only [LinearMap.compl₁₂_apply, LinearMap.compl₂_apply, LinearMap.smul_apply, smul_eq_mul]
  rcases Int.units_eq_one_or (ε g) with h | h
  · rw [quadraticTwist_apply_of_eq_one ρ w hw ε hρw h, ← mul_apply_eq_comp w (ρ g),
      ← (hρw g).eq, mul_apply_eq_comp, hρB]
  · rw [quadraticTwist_apply_of_eq_neg_one ρ w hw ε hρw h, mul_apply_eq_comp, mul_apply_eq_comp,
      hwB.apply, ← mul_apply_eq_comp w (ρ g), ← (hρw g).eq, mul_apply_eq_comp, hρB]

end CommSemiring

section CommRing

variable [CommRing k] [AddCommGroup V] [Module k V] [Group A]
  (ρ : Representation k G V) (w : Module.End k V) (hw : w * w = 1) (ε : G →* ℤˣ)
  (hρw : ∀ g, Commute (ρ g) w) {B : BilinForm k V} {c : k} {g : G}
  (δ : Representation k A V) (hwδ : ∀ a, w * δ a = δ a⁻¹ * w)
  (hρδ : ∀ g a, ρ g * δ a = δ (a ^ ((ε g : ℤˣ) : ℤ)) * ρ g)

/-- **The determinant of the twisted action on a rank-two eigensubmodule.** Let `B` be an
alternating, left-separating form, invariant under the rotations `δ` and the reflection `w`, and
let `ρ g` scale `B` by `c`. Suppose that `2` is a non-zero-divisor in `k` and that the order of `A`
is a unit in `k`. Then on a `θ`-eigensubmodule of the rotations that is free of rank two, the
operator `w ^ e(g) ρ(g)` of the twisted action has determinant `c`. In particular, if `ρ` acts on
`B` through a character `χ`, then the twisted action has determinant `χ`. -/
theorem det_quadraticTwistCharEigenspaceRep (h2 : IsLeftRegular (2 : k)) (hB : B.IsAlt)
    (hB' : B.SeparatingLeft) (hδB : IsInvariantForm δ B) (hwB : TauCeti.BilinForm.IsIsometry B w)
    (hρB : ∀ x y, B (ρ g x) (ρ g y) = c * B x y) (hA : IsUnit (Nat.card A : k))
    (θ : A →* kˣ) (b : Module.Basis (Fin 2) k (δ.charEigenspace θ)) :
    LinearMap.det (ρ.quadraticTwistCharEigenspaceRep w hw ε hρw δ hwδ hρδ θ g) = c := by
  -- The reflection is self-adjoint, so `[x, y] = B x (w y)` is also `B (w x) y`.
  have hw' : B.IsSelfAdjoint w := hwB.isAdjointPair_of_mul_eq_one hw
  have hwB' : B.compl₂ w = B.compLeft w := LinearMap.ext₂ fun x y ↦ (hw' x y).symm
  have halt : BilinForm.IsAlt (B.compl₂ w) := hwB' ▸ (hB.isAlt_compLeft_iff h2).2 hw'
  -- The reflected pairing on `V^θ` is alternating and left-separating.
  refine LinearMap.det_eq_of_compl₁₂_self_eq_smul_of_separatingLeft b (halt.restrict _)
    (hδB.separatingLeft_restrict_compl₂ hB' hA hw hwδ θ) (LinearMap.ext₂ fun x y ↦ ?_)
  simpa using congr($(compl₁₂_quadraticTwist_eq_smul ρ w hw ε hρw hwB hρB) x y)

end CommRing

end Representation
