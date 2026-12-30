/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.Symmetric.SignCharacter
public import TauCeti.RepresentationTheory.Symmetric.Standard

/-!
# The sign twist of the standard representation of `S₃`

The two rotations of the three points are exchanged by odd permutations. The difference
of their actions on the sum-zero plane therefore intertwines its sign twist with the plane
itself. Faithfulness makes the difference nonzero, and irreducibility makes it invertible
when `3 ≠ 0`. In characteristic three the plane contains the constant vectors, whereas
its sign twist has no nonzero fixed vectors.
-/

public section

namespace TauCeti

variable {k : Type*} [Field k] [NeZero (3 : k)]

/-- Over a field in which `3 ≠ 0`, the difference of the two rotations identifies the
sign twist of the standard plane of `S₃` with the plane itself. -/
theorem nonempty_equiv_charTwist_sign_standardRepresentation_fin_three :
    Nonempty (Representation.Equiv
      (Representation.charTwist (signLinearCharacter k (Fin 3))
        (standardRepresentation k (Fin 3))) (standardRepresentation k (Fin 3))) := by
  let ρ := standardRepresentation k (Fin 3)
  let ε := signLinearCharacter k (Fin 3)
  let c := finRotate 3
  -- Even permutations commute with the rotations; odd ones exchange them.
  have parity : ∀ g : Equiv.Perm (Fin 3),
      (Equiv.Perm.sign g = 1 ∧ c * g = g * c ∧ c⁻¹ * g = g * c⁻¹) ∨
      (Equiv.Perm.sign g = -1 ∧ c * g = g * c⁻¹ ∧ c⁻¹ * g = g * c) := by
    unfold c
    decide
  let D : (Representation.charTwist ε ρ).IntertwiningMap ρ :=
    ⟨ρ c - ρ c⁻¹, fun g => by
      rw [Representation.charTwist_apply, LinearMap.comp_smul, LinearMap.sub_comp,
        LinearMap.comp_sub]
      simp only [ε, coe_signLinearCharacter_apply, ← Module.End.mul_eq_comp, ← map_mul]
      rcases parity g with ⟨hs, h, h'⟩ | ⟨hs, h, h'⟩ <;> rw [hs, h, h']
      · simp
      · rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
        exact (neg_one_smul k (ρ (g * c⁻¹) - ρ (g * c))).trans
          (neg_sub (ρ (g * c⁻¹)) (ρ (g * c)))⟩
  have : ρ.IsIrreducible := isIrreducible_standardRepresentation_fin_three (NeZero.ne (3 : k))
  refine Representation.IsIrreducible.nonempty_equiv_of_ne_zero D ?_
  intro h
  have he : ρ c - ρ c⁻¹ = 0 := congrArg (·.toLinearMap) h
  have heq : ρ c = ρ c⁻¹ := sub_eq_zero.mp he
  have hinj : Function.Injective ρ :=
    (standardRepresentation_injective_iff (k := k) (α := Fin 3)).mpr (by simp)
  exact (show c ≠ c⁻¹ by unfold c; decide) (hinj heq)

end TauCeti
