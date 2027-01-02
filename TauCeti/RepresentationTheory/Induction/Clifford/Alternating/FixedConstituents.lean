/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.Clifford.Alternating.Standard
public import TauCeti.RepresentationTheory.Induction.Clifford.SignKernel
public import TauCeti.RepresentationTheory.Symmetric.SignCharacter
import TauCeti.RepresentationTheory.Induction.Character
import TauCeti.RepresentationTheory.Induction.PointStabilizer
import TauCeti.RepresentationTheory.CharacterTable.Determined

/-!
# Recovering the fixed constituents for `A₄ ◁ S₄`

Applying `FDRep.liesOver_res_ker_iff_of_sign` to the permutation sign recovers a simple
symmetric-group representation from its alternating restriction up to sign twist, over any
field. This identifies the representations of `S₄` lying over the fixed trivial and
three-dimensional constituents of `A₄`, the latter when `2 ≠ 0`.

With at least two labels, inducing a restriction gives the sum of the original character
and its sign twist in every characteristic. The corresponding direct sum is proved here in
characteristic zero. It can fail in characteristic two: inducing the trivial line from `A₂`
gives the regular representation of `S₂`, not two trivial lines.

## References

* I. M. Isaacs, *Character Theory of Finite Groups*, Chapter 6.
* J.-P. Serre, *Linear Representations of Finite Groups*, §7.2.
* The coset character formula `TauCeti.character_indFDRep_sum_quotient`.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace FDRep

open TauCeti

variable {k : Type u} [Field k] {α : Type v} [Fintype α] [DecidableEq α]

section Induction

variable [Nontrivial α]

/-- Inducing a restricted symmetric-group representation adds its sign twist to its character.
This identity is valid in every characteristic. -/
@[simp]
theorem character_ind_res_alternatingGroup (B : FDRep k (Equiv.Perm α)) (g : Equiv.Perm α) :
    (indFDRep ((alternatingGroup α).resFDRep B)).character g =
      B.character g + (signLinearCharacter k α g : k) * B.character g := by
  classical
  by_cases hg : g ∈ alternatingGroup α
  · have hconj (x : Equiv.Perm α) : x⁻¹ * g * x ∈ alternatingGroup α := by
      simpa using (inferInstance : (alternatingGroup α).Normal).conj_mem g hg x⁻¹
    rw [character_indFDRep_sum_quotient]
    simp only [dite_eq_left (hconj _), Subgroup.resFDRep, character_actionRes,
      Subgroup.subtype_apply]
    have hc (x : Equiv.Perm α) : B.character (x⁻¹ * g * x) = B.character g := by
      simpa using B.char_conj g x⁻¹
    simp only [hc]
    simp [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, alternatingGroup.index_eq_two,
      coe_signLinearCharacter_apply, Equiv.Perm.mem_alternatingGroup.mp hg, two_mul]
  · rw [character_indFDRep_eq_zero_of_notMem _ hg]
    have hsign : Equiv.Perm.sign g = -1 :=
      (Int.units_eq_one_or (Equiv.Perm.sign g)).resolve_left
        (fun h => hg (Equiv.Perm.mem_alternatingGroup.mpr h))
    simp [coe_signLinearCharacter_apply, hsign]

variable [CharZero k]

/-- In characteristic zero, inducing a restricted symmetric-group representation recovers the
representation and its sign twist as a direct sum. -/
theorem nonempty_iso_ind_res_alternatingGroup (B : FDRep k (Equiv.Perm α)) :
    Nonempty (indFDRep ((alternatingGroup α).resFDRep B) ≅
      B ⊞ FDRep.of (Representation.charTwist (signLinearCharacter k α) B.ρ)) := by
  apply nonempty_iso_of_character_eq
  ext g
  simp only [char_biprod, Pi.add_apply, character_of, Representation.char_charTwist]
  exact character_ind_res_alternatingGroup B g

end Induction

/-- Over any field, a simple symmetric-group representation lies over the restriction of a
simple representation exactly when it is isomorphic to that representation or its sign twist.
The alternatives need not be distinct, in particular in characteristic two. -/
theorem liesOver_res_alternatingGroup_iff (W B : FDRep k (Equiv.Perm α)) [Simple W] [Simple B] :
    W.LiesOver (alternatingGroup α).subtype ((alternatingGroup α).resFDRep B) ↔
      Nonempty (B ≅ W) ∨
        Nonempty (FDRep.of (Representation.charTwist (signLinearCharacter k α) B.ρ) ≅ W) := by
  rw [alternatingGroup_eq_sign_ker]
  exact liesOver_res_ker_iff_of_sign W B Equiv.Perm.sign (signLinearCharacter k α)
    coe_signLinearCharacter_apply

/-- When `2 ≠ 0`, the simple representations of `S₄` lying over the three-dimensional
constituent of `A₄` are precisely the standard representation and its sign twist. -/
theorem liesOver_alternatingGroupFourStandard_iff [NeZero (2 : k)]
    (W : FDRep k (Equiv.Perm (Fin 4))) [Simple W] :
    W.LiesOver (alternatingGroup (Fin 4)).subtype (alternatingGroupFourStandard k) ↔
      Nonempty (FDRep.of (standardRepresentation k (Fin 4)) ≅ W) ∨
        Nonempty (FDRep.of (Representation.charTwist (signLinearCharacter k (Fin 4))
          (standardRepresentation k (Fin 4))) ≅ W) := by
  have : (standardRepresentation k (Fin 4)).IsIrreducible :=
    isIrreducible_standardRepresentation_fin_four k (by
      rw [show (4 : k) = 2 * 2 by norm_num]
      exact mul_ne_zero two_ne_zero two_ne_zero)
  simpa only [alternatingGroupFourStandard_def, of_ρ'] using
    liesOver_res_alternatingGroup_iff W (FDRep.of (standardRepresentation k (Fin 4)))

/-- Over any field, the simple representations lying over the trivial alternating-group
representation are precisely the trivial and sign representations. -/
theorem liesOver_trivial_alternatingGroup_iff (W : FDRep k (Equiv.Perm α)) [Simple W] :
    W.LiesOver (alternatingGroup α).subtype
        (FDRep.ofLinearCharacter (1 : alternatingGroup α →* kˣ)) ↔
      Nonempty (FDRep.ofLinearCharacter (1 : Equiv.Perm α →* kˣ) ≅ W) ∨
        Nonempty (FDRep.ofLinearCharacter (signLinearCharacter k α) ≅ W) := by
  have hB : Simple (FDRep.of (Representation.trivial k (Equiv.Perm α) k)) :=
    simple_of_of_isIrreducible _
  have h := liesOver_res_alternatingGroup_iff W
    (FDRep.of (Representation.trivial k (Equiv.Perm α) k))
  -- Restricting the trivial action preserves its carrier and trivial action by definition.
  have hres : (alternatingGroup α).resFDRep
      (FDRep.of (Representation.trivial k (Equiv.Perm α) k)) =
      FDRep.of (Representation.trivial k (alternatingGroup α) k) := (rfl)
  rw [hres] at h
  simpa only [ofLinearCharacter_def, of_ρ', Representation.ofLinearCharacter_one,
    Representation.charTwist_trivial] using h

end FDRep

namespace TauCeti

/-- The trivial and sign representations of a nontrivial symmetric group are nonisomorphic
when `2 ≠ 0`. These give distinct extensions of the trivial alternating-group representation. -/
theorem not_nonempty_iso_trivial_sign (k : Type*) [CommRing k] [NeZero (2 : k)]
    (α : Type*) [Fintype α] [DecidableEq α] [Nontrivial α] :
    ¬ Nonempty (FDRep.ofLinearCharacter (1 : Equiv.Perm α →* kˣ) ≅
      FDRep.ofLinearCharacter (signLinearCharacter k α)) := by
  rw [FDRep.nonempty_iso_ofLinearCharacter_iff,
    ← Representation.nonempty_equiv_ofLinearCharacter_iff, Representation.ofLinearCharacter_one]
  exact not_nonempty_equiv_trivial_sign k α

variable (k : Type*) [Field k] [NeZero (2 : k)]

/-- The standard representation of `S₄` and its sign twist are nonisomorphic when `2 ≠ 0`.
These give distinct extensions of `alternatingGroupFourStandard k`. -/
theorem not_nonempty_iso_standard_signTwist_fin_four :
    ¬ Nonempty (FDRep.of (standardRepresentation k (Fin 4)) ≅
      FDRep.of (Representation.charTwist (signLinearCharacter k (Fin 4))
        (standardRepresentation k (Fin 4)))) := by
  rintro ⟨e⟩
  have h := congrFun (FDRep.char_iso e) (Equiv.swap 0 1)
  have hcount : Nat.card {x : Fin 4 // Equiv.swap (0 : Fin 4) 1 x = x} = 2 := by
    rw [Nat.card_eq_fintype_card]
    decide
  simp only [FDRep.character_of, Representation.char_charTwist,
    char_standardRepresentation, char_ofMulAction, Equiv.Perm.smul_def,
    signLinearCharacter_swap (k := k) (by decide : (0 : Fin 4) ≠ 1),
    Units.val_neg, Units.val_one, hcount] at h
  have htwo : (2 : k) = 0 := by linear_combination h
  exact NeZero.ne (2 : k) htwo

end TauCeti
