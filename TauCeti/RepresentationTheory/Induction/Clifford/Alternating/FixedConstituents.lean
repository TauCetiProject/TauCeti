/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.Clifford.Alternating.Standard
public import TauCeti.RepresentationTheory.Symmetric.SignCharacter
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.Induction.LiesOver
import TauCeti.RepresentationTheory.Induction.Character
import TauCeti.RepresentationTheory.Induction.PointStabilizer
import TauCeti.RepresentationTheory.CharacterTable.Determined

/-!
# Recovering the fixed constituents for `A₄ ◁ S₄`

A simple symmetric-group representation lying over the restriction of another simple
representation is isomorphic to it or to its sign twist, over any field. Adding an alternating-group
intertwiner to its translate by any odd permutation gives a symmetric-group intertwiner. Unless
the two representations are isomorphic, every such sum vanishes by Schur's lemma, so the
original map intertwines the sign twist.
This recovers the representations of `S₄` lying over the fixed trivial and three-dimensional
constituents of `A₄`, the latter when `2 ≠ 0`.

With at least two labels, inducing a restriction gives the sum of the original character
and its sign twist in every characteristic. The corresponding direct sum is proved here in
characteristic zero. It can fail in characteristic two: inducing the trivial line from `A₂`
gives the regular representation of `S₂`, not two trivial lines.

## References

* I. M. Isaacs, *Character Theory of Finite Groups*, Chapter 6.
* J.-P. Serre, *Linear Representations of Finite Groups*, §7.2.
* The coset character formula `TauCeti.character_indFDRep_sum_quotient`, Mathlib's
  `Representation.linHom.invariantsEquivFDRepHom` and Schur's lemma `isIso_of_hom_simple`.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace FDRep

open TauCeti

variable {k : Type u} {α : Type v} [Fintype α] [DecidableEq α]

section Induction

variable [Field k] [Nontrivial α]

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

section Restriction

variable [CommRing k]

/-- Over any commutative ring, restricting a sign twist to the alternating group gives the
original restriction, by the identity on carriers. -/
noncomputable def resSignTwistAlternatingGroupIso (B : FDRep k (Equiv.Perm α)) :
    (alternatingGroup α).resFDRep
        (FDRep.of (Representation.charTwist (signLinearCharacter k α) B.ρ)) ≅
      (alternatingGroup α).resFDRep B := by
  refine Action.mkIso (Iso.refl _) fun g => ?_
  ext x
  -- Restriction preserves the carrier and precomposes the action by the inclusion.
  change Representation.charTwist (signLinearCharacter k α) B.ρ g.val x = B.ρ g.val x
  simp [Equiv.Perm.mem_alternatingGroup.mp g.property]

/-- The restriction isomorphism for a sign twist is the identity on elements. -/
@[simp]
theorem resSignTwistAlternatingGroupIso_hom_apply (B : FDRep k (Equiv.Perm α)) (x : B) :
    ((resSignTwistAlternatingGroupIso B).hom x : B) = x :=
  (rfl)

/-- The inverse restriction isomorphism for a sign twist is the identity on elements. -/
@[simp]
theorem resSignTwistAlternatingGroupIso_inv_apply (B : FDRep k (Equiv.Perm α)) (x : B) :
    ((resSignTwistAlternatingGroupIso B).inv x : B) = x :=
  (rfl)

end Restriction

variable [Field k]

/-- Over any field, a simple symmetric-group representation lies over the restriction of a
simple representation exactly when it is isomorphic to that representation or its sign twist.
The alternatives need not be distinct, in particular in characteristic two. -/
theorem liesOver_res_alternatingGroup_iff (W B : FDRep k (Equiv.Perm α)) [Simple W] [Simple B] :
    W.LiesOver (alternatingGroup α).subtype ((alternatingGroup α).resFDRep B) ↔
      Nonempty (B ≅ W) ∨
        Nonempty (FDRep.of (Representation.charTwist (signLinearCharacter k α) B.ρ) ≅ W) := by
  have hB := isIrreducible_of_simple B
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨φ, hφ⟩ := liesOver_iff.mp h
    let H := alternatingGroup α
    let e := (Representation.linHom.invariantsEquivFDRepHom (H.resFDRep B) (H.resFDRep W)).symm
    let f : B →ₗ[k] W := (e φ).val
    have hf : f ≠ 0 := fun h₀ => e.map_ne_zero_iff.mpr hφ (Subtype.ext h₀)
    let ρ := Representation.linHom B.ρ W.ρ
    have heven (g : Equiv.Perm α) (hg : Equiv.Perm.sign g = 1) : ρ g f = f := by
      let a : H := ⟨g, Equiv.Perm.mem_alternatingGroup.mpr hg⟩
      have ha := (Representation.linHom_apply (H.resFDRep B).ρ (H.resFDRep W).ρ a f).symm.trans
        ((Representation.mem_invariants _ _).mp (e φ).property a)
      simp only [Subgroup.resFDRep_ρ] at ha
      -- The inclusion sends `a` and `a⁻¹` to `g` and `g⁻¹` by definition.
      exact (Representation.linHom_apply B.ρ W.ρ g f).trans ha
    have recover (X : FDRep k (Equiv.Perm α)) [Simple X] (t : X →ₗ[k] W) (ht : t ≠ 0)
        (hfix : t ∈ (Representation.linHom X.ρ W.ρ).invariants) : Nonempty (X ≅ W) := by
      let E := Representation.linHom.invariantsEquivFDRepHom X W
      have hn : E ⟨t, hfix⟩ ≠ 0 :=
        E.map_ne_zero_iff.mpr fun h₀ => ht (congrArg Subtype.val h₀)
      have := isIso_of_hom_simple hn
      exact ⟨asIso (E ⟨t, hfix⟩)⟩
    refine or_iff_not_imp_left.mpr fun hne => ?_
    have hsign : f ∈ (Representation.charTwist (signLinearCharacter k α) ρ).invariants := by
      intro s
      rcases Int.units_eq_one_or (Equiv.Perm.sign s) with hs | hs
      · simp [hs, heven s hs]
      have hodd (g : Equiv.Perm α) (hg : Equiv.Perm.sign g = -1) : ρ g f = ρ s f := by
        apply (Representation.inv_apply_eq_iff ρ).mp
        rw [← mul_apply_eq_comp, ← map_mul]
        exact heven _ (by simp [hs, hg])
      -- A nonzero sum of the two translates would give the excluded isomorphism.
      have hsum : f + ρ s f = 0 := by
        by_contra hn
        refine hne (recover B _ hn ((Representation.mem_invariants ρ _).mpr fun g => ?_))
        rw [map_add, ← mul_apply_eq_comp, ← map_mul]
        rcases Int.units_eq_one_or (Equiv.Perm.sign g) with hg | hg
        · rw [heven g hg, hodd (g * s) (by simp [hg, hs])]
        · rw [hodd g hg, heven (g * s) (by simp [hg, hs]), add_comm]
      simp [hs, eq_neg_of_add_eq_zero_right hsum]
    refine recover (FDRep.of (Representation.charTwist (signLinearCharacter k α) B.ρ)) f hf ?_
    -- Twisting the source contributes the sign at the inverse, equal to the original sign.
    simpa only [ρ, of_ρ', Representation.mem_invariants, Representation.linHom_apply,
      Representation.charTwist_apply, LinearMap.smul_apply, LinearMap.comp_smul,
      coe_signLinearCharacter_apply, Equiv.Perm.sign_inv] using hsign
  · have : Nontrivial B := hB.nontrivial
    have hself := liesOver_res_self B (alternatingGroup α).subtype
    rintro (h | h) <;> obtain ⟨e⟩ := h
    · exact hself.of_iso_left e
    · exact (hself.of_res_iso (resSignTwistAlternatingGroupIso B).symm).of_iso_left e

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
