/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PolynomialLaw.Determinant.Comap
public import TauCeti.Algebra.MonoidAlgebra.CharacterTwist

/-!
# Character twists of determinants

Restriction along the algebra automorphism `g ↦ θ(g) g` attached to a character
`θ : G →* Aˣ` gives the twist `D ⊗ θ`. At a group element `g`, its characteristic
coefficient of index `i` is multiplied by `θ(g)ⁱ`, and its value by `θ(g)ᵈ`.
Restriction along a monoid map evaluates the determinant on its image.

## References

* [P. Allen et al., *Potential automorphy over CM fields*, §2.2.20–24]
  (https://www.math.uchicago.edu/~fcale/papers/Ramanujan.pdf)
-/

public section

noncomputable section

universe u

open TensorProduct Polynomial

namespace TauCeti.Determinant

section MonoidRestriction

variable {A : Type u} [CommSemiring A] {d : ℕ}

/-- Restriction along `A[H] → A[G]` for a monoid map `f : H →* G` computes `D` at the image of
`h ∈ H`: it is the restriction of a determinant on `G` to `H`. -/
theorem comap_mapDomainAlgHom_apply_of {G H : Type*} [Monoid G] [Monoid H]
    (D : Determinant A (MonoidAlgebra A G) d) (f : H →* G) (h : H) :
    D.comap (MonoidAlgebra.mapDomainAlgHom A A f) (MonoidAlgebra.of A H h) =
      D (MonoidAlgebra.of A G (f h)) := by
  simp


end MonoidRestriction

section Twist

variable {A : Type u} [CommSemiring A] {G : Type*} [Monoid G] {d : ℕ}
  (D : Determinant A (MonoidAlgebra A G) d)

/-- The twist `D ⊗ θ` of a determinant on `G` by a character `θ : G →* Aˣ`: the restriction of
`D` along `g ↦ θ(g) g` (ACC §2.2.20–24). -/
def twist (θ : G →* Aˣ) : Determinant A (MonoidAlgebra A G) d :=
  D.comap (MonoidAlgebra.charTwist θ : MonoidAlgebra A G →ₐ[A] MonoidAlgebra A G)

theorem twist_eq_comap (θ : G →* Aˣ) :
    D.twist θ = D.comap (MonoidAlgebra.charTwist θ : MonoidAlgebra A G →ₐ[A] MonoidAlgebra A G) :=
  (rfl)

/-- The value of the twist at `x` is the value of `D` at the twisted element. -/
@[simp]
theorem twist_apply (θ : G →* Aˣ) (x : MonoidAlgebra A G) :
    D.twist θ x = D (MonoidAlgebra.charTwist θ x) := by
  rw [twist, comap_apply, AlgEquiv.coe_toAlgHom]

/-- The characteristic coefficients of the twist at `x` are those of `D` at the twisted
element. -/
@[simp]
theorem charCoeff_twist (θ : G →* Aˣ) (i : ℕ) (x : MonoidAlgebra A G) :
    (D.twist θ).charCoeff i x = D.charCoeff i (MonoidAlgebra.charTwist θ x) := by
  rw [twist, charCoeff_comap, AlgEquiv.coe_toAlgHom]

/-- The trace of the twist at `x` is the trace of `D` at the twisted element. -/
@[simp]
theorem trace_twist (θ : G →* Aˣ) (x : MonoidAlgebra A G) :
    (D.twist θ).trace x = D.trace (MonoidAlgebra.charTwist θ x) := by
  rw [trace_apply, trace_apply, charCoeff_twist]

/-- The characteristic coefficients of the twist at `g ∈ G`: `Λᵢ(D ⊗ θ, g) = θ(g)ⁱ Λᵢ(D, g)`. -/
theorem charCoeff_twist_of (θ : G →* Aˣ) (i : ℕ) (g : G) :
    (D.twist θ).charCoeff i (MonoidAlgebra.of A G g) =
      (θ g : A) ^ i * D.charCoeff i (MonoidAlgebra.of A G g) := by
  rw [charCoeff_twist, MonoidAlgebra.charTwist_of, charCoeff_smul]

/-- The value of the twist at `g ∈ G` is `θ(g)ᵈ D(g)`: the determinant character changes by
`θᵈ`. -/
theorem twist_apply_of (θ : G →* Aˣ) (g : G) :
    D.twist θ (MonoidAlgebra.of A G g) = (θ g : A) ^ d * D (MonoidAlgebra.of A G g) := by
  rw [twist_apply, MonoidAlgebra.charTwist_of, map_smul]

/-- Twisting by the trivial character does nothing. -/
@[simp]
theorem twist_one : D.twist 1 = D := by
  rw [twist, MonoidAlgebra.charTwist_one, AlgEquiv.refl_toAlgHom, comap_id]

/-- Twisting by `ψ` and then by `θ` is twisting by `θψ`. -/
@[simp]
theorem twist_twist (θ ψ : G →* Aˣ) : (D.twist ψ).twist θ = D.twist (θ * ψ) := by
  rw [twist, twist, twist, ← comap_comp]
  exact congrArg D.comap <| AlgHom.ext fun x ↦ by simp [mul_comm θ ψ]

end Twist

section TwistCharpoly

variable {A : Type u} [CommRing A] {G : Type*} [Monoid G] {d : ℕ}
  (D : Determinant A (MonoidAlgebra A G) d)

/-- The characteristic polynomial of the twist at `x` is that of `D` at the twisted element. -/
@[simp]
theorem charpoly_twist (θ : G →* Aˣ) (x : MonoidAlgebra A G) :
    (D.twist θ).charpoly x = D.charpoly (MonoidAlgebra.charTwist θ x) := by
  rw [twist, charpoly_comap, AlgEquiv.coe_toAlgHom]

/-- The characteristic polynomial of the twist at `g ∈ G`:
`χ(D ⊗ θ, g) = ∑ᵢ (-1)ⁱ θ(g)ⁱ Λᵢ(g) X^(d - i)` (ACC §2.2.20–24). -/
theorem charpoly_twist_of (θ : G →* Aˣ) (g : G) :
    (D.twist θ).charpoly (MonoidAlgebra.of A G g) =
      ∑ i ∈ Finset.range (d + 1),
        C ((-1) ^ i * (θ g : A) ^ i * D.charCoeff i (MonoidAlgebra.of A G g)) * X ^ (d - i) := by
  rw [charpoly_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [charCoeff_twist_of, mul_assoc]

end TwistCharpoly


end TauCeti.Determinant
