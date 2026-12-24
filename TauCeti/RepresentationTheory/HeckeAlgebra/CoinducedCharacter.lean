/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinduced.Spherical
public import TauCeti.RepresentationTheory.HeckeAlgebra.DoubleCoset
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.FiniteSupport.Basic

/-!
# The spherical Hecke character of a coinduced representation

Suppose `G = B K` and the representation `σ` of `B` on its coefficient ring is trivial
on `B ∩ K`. Evaluation at the identity identifies the `K`-fixed vectors in the coinduction
of `σ` with the coefficient ring. The Hecke action on this line gives an algebra character.

For the unramified principal series, `σ` acts by the inducing character times the positive
square root of the modular character. The value of the Hecke character is the sum of the
Hecke function times the normalized spherical vector over `G ⧸ K`.
-/

public noncomputable section

namespace Representation

open scoped Pointwise
open Subgroup.HeckeFunctionAlgebra

variable {G A : Type*} [Group G] [CommSemiring A] {B K : Subgroup G}
  (σ : Representation A B A) (hBK : ∀ g : G, ∃ b ∈ B, ∃ k ∈ K, g = b * k)
  (hσ : ∀ b : B, (b : G) ∈ K → σ b 1 = 1)

/-- Under `G = B K`, evaluation at `1` identifies the `K`-fixed line in the coinduction
of a character trivial on `B ∩ K` with the coefficient ring. -/
def coindSphericalEquiv :
    ↥(weightSpace ((σ.coind B.subtype).comp K.subtype) 1) ≃ₗ[A] A :=
  LinearEquiv.ofBijective ((σ.coindEvalOne B.subtype).toLinearMap.domRestrict _) <| by
    constructor
    · intro f g he
      change σ.coindEvalOne B.subtype f.val = σ.coindEvalOne B.subtype g.val at he
      rw [coindEvalOne_apply, coindEvalOne_apply] at he
      exact Subtype.ext (σ.coindV_eq_of_val_one_eq hBK
        (mem_weightSpace_comp_subgroup_subtype_one_iff.1 f.property)
        (mem_weightSpace_comp_subgroup_subtype_one_iff.1 g.property) he)
    · intro a
      have hfix (b : B) (hb : (b : G) ∈ K) : σ b a = a := by
        simpa using (map_smul (σ b) a (1 : A)).trans (congrArg (a • ·) (hσ b hb))
      obtain ⟨f, hf, he⟩ := σ.exists_coindV_le_stabilizer_val_one_eq hfix
      exact ⟨⟨f, mem_weightSpace_comp_subgroup_subtype_one_iff.2 fun _ hk ↦ hf hk⟩,
        (σ.coindEvalOne_apply B.subtype f).trans he⟩

@[simp]
theorem coindSphericalEquiv_apply (f : ↥(weightSpace ((σ.coind B.subtype).comp K.subtype) 1)) :
    σ.coindSphericalEquiv hBK hσ f = f.val.val 1 :=
  σ.coindEvalOne_apply B.subtype f.val

@[simp]
theorem coindSphericalEquiv_symm_apply_one (a : A) :
    ((σ.coindSphericalEquiv hBK hσ).symm a).val.val 1 = a :=
  (σ.coindSphericalEquiv_apply hBK hσ _).symm.trans (LinearEquiv.apply_symm_apply _ _)

/-- The spherical vector with prescribed value `a` at `1` takes the value `σ b a` at `b * k`. -/
theorem coindSphericalEquiv_symm_apply_mul (a : A) (b : B) {k : G} (hk : k ∈ K) :
    ((σ.coindSphericalEquiv hBK hσ).symm a).val.val (b * k) = σ b a := by
  rw [σ.coindV_val_mul_of_le_stabilizer
    (mem_weightSpace_comp_subgroup_subtype_one_iff.1
      ((σ.coindSphericalEquiv hBK hσ).symm a).property) b hk,
    coindSphericalEquiv_symm_apply_one]

/-- The character through which the Hecke algebra at `K` acts on the `K`-fixed line
in the representation coinduced from `σ`. -/
def coindHeckeCharacter : K.HeckeFunctionAlgebra A →ₐ[A] A :=
  ((AlgEquiv.toOpposite A A).trans (AlgEquiv.moduleEndSelf A)).symm.toAlgHom.comp <|
    ((σ.coindSphericalEquiv hBK hσ).conjAlgEquiv A).toAlgHom.comp <|
      (σ.coind B.subtype).heckeAction K

theorem coindHeckeCharacter_apply (f : K.HeckeFunctionAlgebra A) :
    σ.coindHeckeCharacter hBK hσ f = σ.coindSphericalEquiv hBK hσ
      ((σ.coind B.subtype).heckeAction K f ((σ.coindSphericalEquiv hBK hσ).symm 1)) :=
  (rfl)

/-- A Hecke operator acts on every spherical vector by the corresponding scalar. -/
theorem heckeAction_coind_apply (f : K.HeckeFunctionAlgebra A)
    (v : ↥(weightSpace ((σ.coind B.subtype).comp K.subtype) 1)) :
    (σ.coind B.subtype).heckeAction K f v = σ.coindHeckeCharacter hBK hσ f • v := by
  let e := σ.coindSphericalEquiv hBK hσ
  have hv : v = e v • e.symm 1 := by rw [← map_smul, smul_eq_mul, mul_one, e.symm_apply_apply]
  apply e.injective
  rw [map_smul, smul_eq_mul, mul_comm, coindHeckeCharacter_apply]
  calc
    _ = e ((σ.coind B.subtype).heckeAction K f (e v • e.symm 1)) := by rw [← hv]
    _ = _ := by rw [map_smul, map_smul, smul_eq_mul]

/-- The Hecke character is the sum of the Hecke function times the normalized spherical
vector over the left cosets of `K`. -/
theorem coindHeckeCharacter_eq_finsum (f : K.HeckeFunctionAlgebra A) :
    σ.coindHeckeCharacter hBK hσ f =
      ∑ᶠ q : G ⧸ K, f q.out * ((σ.coindSphericalEquiv hBK hσ).symm 1).val.val q.out := by
  let v := ((σ.coindSphericalEquiv hBK hσ).symm 1).val
  rw [coindHeckeCharacter_apply, coindSphericalEquiv_apply, coe_heckeAction_apply]
  rw [← σ.coindEvalOne_apply B.subtype]
  change (σ.coindEvalOne B.subtype).toLinearMap ((σ.coind B.subtype).heckeOp K f v) = _
  have hfin : Function.HasFiniteSupport (fun q : G ⧸ K ↦
      f q.out • (σ.coind B.subtype) q.out v) :=
    Function.HasFiniteSupport.smul_left f.isHeckeFunction.finite_support
      (fun q ↦ (σ.coind B.subtype) q.out v)
  rw [heckeOp_def, map_finsum _ hfin]
  refine finsum_congr fun q ↦ ?_
  rw [map_smul, smul_eq_mul]
  change f q.out * σ.coindEvalOne B.subtype (((σ.coind B.subtype) q.out) v) = _
  rw [coindEvalOne_apply, coe_coind_apply, one_mul]

/-- The character at the indicator of `K g K` is the sum of the normalized spherical
vector over any representatives for the cosets `x K` in `K g K`. -/
theorem coindHeckeCharacter_indicatorDoubleCoset {g : G}
    [(ConjAct.toConjAct g • K).IsFiniteRelIndex K] {ι : Type*} [Fintype ι]
    {r : ι → G} (hr : K.IsCosetSystem K g r) :
    σ.coindHeckeCharacter hBK hσ (indicatorDoubleCoset K A g) =
      ∑ i, ((σ.coindSphericalEquiv hBK hσ).symm 1).val.val (r i) := by
  let v := (σ.coindSphericalEquiv hBK hσ).symm 1
  rw [coindHeckeCharacter_apply, coindSphericalEquiv_apply, coe_heckeAction_apply,
    ← heckeOperator_apply_eq_heckeOp _ (indicatorDoubleCoset K A g).isHeckeFunction.finite_support,
    coe_indicatorDoubleCoset, ← doubleCosetOperator_def,
    doubleCosetOperator_apply_eq_finsum_of_isCosetSystem hr v.property,
    finsum_eq_sum_of_fintype, ← σ.coindEvalOne_apply B.subtype, map_sum]
  simp only [coindEvalOne_apply, coe_coind_apply, one_mul, v]

end Representation
