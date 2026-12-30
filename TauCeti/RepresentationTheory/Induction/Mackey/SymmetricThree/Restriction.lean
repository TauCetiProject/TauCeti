/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.Mackey.Basic
public import TauCeti.RepresentationTheory.Symmetric.SignCharacter
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
import TauCeti.Data.Fin.Basic
import TauCeti.GroupTheory.Perm.FinThree.Basic
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.FDRep.Prod
import TauCeti.RepresentationTheory.Induction.PointStabilizer

/-!
# The two Mackey terms for the sign character of a point stabilizer in `S₃`

Let `H` be the stabilizer of a point in `S₃`. The two double cosets are represented by
`1` and a transposition moving that point. The identity term of the Mackey restriction
formula is the sign representation of `H`. The other term is induced from the trivial
intersection of the two stabilizers and has the regular character of `H`.

Compute each term over every field, and sum them using the Mackey character formula.
When `2 ≠ 0`, the signed permutation model gives a decomposition of the restricted
representation as the trivial representation plus two copies of sign. This works even
in characteristic three, where the corresponding `S₃` decomposition fails.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, §7.3–7.4.
* I. M. Isaacs, *Character Theory of Finite Groups*, Chapter 5.
-/

public section

open CategoryTheory

namespace TauCeti

section Character

-- The Mackey summand and character decomposition APIs use one universe for the field and group.
variable (k : Type) [Field k] (a : Fin 3)

local notation "H" => MulAction.stabilizer (Equiv.Perm (Fin 3)) a
local notation "χ" => MonoidHom.comp (signLinearCharacter k (Fin 3)) (Subgroup.subtype H)
local notation "A" => FDRep.ofLinearCharacter χ

private theorem mackeyClassFun_sign_stabilizer_perm_fin_three (s : Equiv.Perm (Fin 3)) :
    mackeyClassFun s H H (A).character =
      fun y : (mackeySubgroup s H H).subgroupOf H => (χ (y : H) : k) := by
  funext y
  simp [mackeyClassFun_apply, coe_mackeyToH_apply, map_mul, map_inv, mul_comm]

/-- The Mackey character term is sign on the identity double coset and the regular
character on the other double coset. This formula is valid in every characteristic. -/
theorem character_mackeySummand_sign_stabilizer_perm_fin_three
    (s : Equiv.Perm (Fin 3)) (x : H) :
    (mackeySummand (K := H) s A).character x =
      if s ∈ H then (χ x : k) else if x = 1 then 2 else 0 := by
  classical
  rw [character_mackeySummand, mackeyClassFun_sign_stabilizer_perm_fin_three]
  -- Keep the finite-index instance inside this function when transporting its subgroup.
  -- Rewriting the subgroup directly would leave an instance with the old type.
  let F (J : Subgroup H) := Subgroup.indClassFun J (fun y => (χ (y : H) : k)) x
  have hF : Subgroup.indClassFun ((mackeySubgroup s H H).subgroupOf H)
      (fun y => (χ (y : H) : k)) x = F ((mackeySubgroup s H H).subgroupOf H) := rfl
  rw [hF]
  by_cases hs : s ∈ H
  · rw [ite_eq_left hs, mackeySubgroup_subgroupOf_self_of_mem hs]
    exact Subgroup.indClassFun_top
      (f := fun y => (χ (y : H) : k)) (fun y t => by simp [map_mul, map_inv, mul_comm]) x
  · have hbot : (mackeySubgroup s H H).subgroupOf H = ⊥ := by
      rw [mackeySubgroup_def,
        (isTISubgroup_iff_inf_conj_smul_eq_bot.mp
          (isTISubgroup_stabilizer_perm_fin_three a)) s hs,
        Subgroup.bot_subgroupOf]
    rw [ite_eq_right hs, hbot]
    simp only [F, Subgroup.indClassFun_bot, card_stabilizer_perm_fin_three]
    simp

/-- Restricting the sign representation induced from a point stabilizer of `S₃` gives
sign plus the regular character of the stabilizer. The two terms are exactly the two
Mackey terms. -/
theorem character_resFDRep_indFDRep_sign_stabilizer_perm_fin_three (x : H) :
    ((H).resFDRep (indFDRep A)).character x = (χ x : k) + if x = 1 then 2 else 0 := by
  classical
  let D₀ := DoubleCoset.mk H H (1 : Equiv.Perm (Fin 3))
  let D₁ := DoubleCoset.mk H H (Equiv.swap a (a + 1))
  have hswap : Equiv.swap a (a + 1) a ≠ a := by
    rw [Equiv.swap_apply_left]
    revert a
    decide
  have hne : D₀ ≠ D₁ := fun h => hswap
    ((doubleCosetMk_stabilizer_eq_one_iff a).mp h.symm)
  let := Fintype.ofFinite
    (DoubleCoset.Quotient (H : Set (Equiv.Perm (Fin 3))) (H : Set (Equiv.Perm (Fin 3))))
  have huniv : (Finset.univ : Finset
      (DoubleCoset.Quotient (H : Set (Equiv.Perm (Fin 3)))
        (H : Set (Equiv.Perm (Fin 3))))) = {D₀, D₁} := by
    ext D
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases hD : D = D₀
    · exact Or.inl hD
    · refine Or.inr ?_
      have hmem : D.out a ≠ a := fun h => hD
        ((DoubleCoset.out_eq' D).symm.trans
          ((doubleCosetMk_stabilizer_eq_one_iff a).mpr h))
      exact (DoubleCoset.out_eq' D).symm.trans
        (Quotient.sound' (doubleCoset_rel_stabilizer_of_ne_of_ne a hmem hswap))
  have h₀ : D₀.out ∈ H := (H).doubleCoset_out_mk_one_mem
  have h₁ : D₁.out ∉ H := fun h => hne
    ((DoubleCoset.out_eq' D₁).symm.trans
      ((doubleCosetMk_eq_mk_one_iff_mem H _).mpr h)).symm
  rw [character_resFDRep_indFDRep_mackey]
  rw [huniv, Finset.sum_pair hne]
  simp only [character_mackeySummand_sign_stabilizer_perm_fin_three,
    ite_eq_left h₀, ite_eq_right h₁]

/-- The restricted induced sign character is the trivial character plus twice sign,
including in positive characteristic. -/
theorem character_resFDRep_indFDRep_sign_stabilizer_perm_fin_three_eq_one_add (x : H) :
    ((H).resFDRep (indFDRep A)).character x = 1 + 2 * (χ x : k) := by
  classical
  rw [character_resFDRep_indFDRep_sign_stabilizer_perm_fin_three]
  by_cases hx : x = 1
  · subst x
    simp
  · have hval : (x : Equiv.Perm (Fin 3)) = Equiv.swap (a + 1) (a + 2) :=
      ((mem_stabilizer_perm_fin_three_iff a _).mp x.property).resolve_left
        (fun h => hx (Subtype.ext h))
    have hidx : (a + 1 : Fin 3) ≠ a + 2 := by revert a; decide
    simp [hx, hval, signLinearCharacter_swap hidx]
    ring

end Character

variable (k : Type*) [Field k] (a : Fin 3)

local notation "H" => MulAction.stabilizer (Equiv.Perm (Fin 3)) a
local notation "χ" => MonoidHom.comp (signLinearCharacter k (Fin 3)) (Subgroup.subtype H)

/-- When `2 ≠ 0`, the sign representation induced from a point stabilizer of `S₃`
restricts to the trivial representation plus two copies of sign. In characteristic two
the right side is trivial but the stabilizer still exchanges two basis vectors. -/
theorem nonempty_iso_resFDRep_indFDRep_sign_stabilizer_perm_fin_three [NeZero (2 : k)] :
    Nonempty ((H).resFDRep (indFDRep (FDRep.ofLinearCharacter χ)) ≅
      FDRep.of (Representation.trivial k H k) ⊞
        (FDRep.ofLinearCharacter χ ⊞ FDRep.ofLinearCharacter χ)) := by
  rw [FDRep.ofLinearCharacter_def, nonempty_fdRepIso_iff, Subgroup.resFDRep_ρ]
  let e := (indFDRepLinearCharacterStabilizerEquiv a (signLinearCharacter k (Fin 3))).res
    (H).subtype
  let T := FDRep.of (Representation.trivial k H k)
  let S := FDRep.of (Representation.ofLinearCharacter χ)
  let b := (FDRep.biprodEquivProd T (S ⊞ S)).trans
    ((Representation.Equiv.refl T.ρ).prodCongr (FDRep.biprodEquivProd S S))
  refine ⟨(e.trans ?_).trans b.symm⟩
  simp only [T, S, FDRep.of_ρ']
  -- The difference of the exchanged coordinates is fixed; their sum and the
  -- coordinate at the fixed point both transform by sign.
  let p := (MonoidAlgebra.basis (Fin 3) k).coord
  let L := (p (a + 1) - p (a + 2)).prod ((p a).prod (p (a + 1) + p (a + 2)))
  have hL (v : MonoidAlgebra k (Fin 3)) :
      L v = (v.coeff (a + 1) - v.coeff (a + 2), v.coeff a, v.coeff (a + 1) + v.coeff (a + 2)) := by
    simp [L, p, Module.Basis.coord_apply]
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    simp only [hL, Prod.mk_eq_zero, sub_eq_zero] at hv
    obtain ⟨he, ha, hs⟩ := hv
    rw [he, ← two_mul] at hs
    have hz := (mul_eq_zero.mp hs).resolve_left (NeZero.ne (2 : k))
    refine MonoidAlgebra.coeff_eq_zero.mp (DFunLike.coe_injective ?_)
    rw [FunLike.coe_zero]
    exact funext_fin_three a ha (he.trans hz) hz
  have : Module.Finite k (MonoidAlgebra k (Fin 3)) :=
    Module.Finite.of_basis (MonoidAlgebra.basis (Fin 3) k)
  have hdim : Module.finrank k (MonoidAlgebra k (Fin 3)) = Module.finrank k (k × k × k) := by
    rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis (Fin 3) k)]
    simp
  refine .mk (L.linearEquivOfInjective hinj hdim) fun x => LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.linearEquivOfInjective_apply, hL, Representation.prod_apply_apply,
    Representation.trivial_apply, Representation.ofLinearCharacter_apply,
    MonoidHom.comp_apply, Subgroup.subtype_apply]
  rcases (mem_stabilizer_perm_fin_three_iff a _).mp x.property with hx | hx
  · simp [hx]
  · have hidx : ∀ i : Fin 3, i + 1 ≠ i + 2 := by decide
    have hfix : Equiv.swap (a + 1) (a + 2) a = a := by
      simpa only [MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def] using
        swap_mem_stabilizer_perm_fin_three a
    rw [hx, Representation.charTwist_apply_apply, signLinearCharacter_swap (hidx a)]
    simp only [Units.val_neg, Units.val_one, MonoidAlgebra.coeff_smul_apply, smul_eq_mul,
      neg_one_mul, Representation.coeff_ofMulAction, Equiv.swap_inv, Equiv.Perm.smul_def,
      Equiv.swap_apply_left, Equiv.swap_apply_right, hfix, neg_sub_neg, neg_add_rev]

end TauCeti
