/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinduced.Spherical
public import TauCeti.RepresentationTheory.HeckeAlgebra.DoubleCoset
import Mathlib.Algebra.Algebra.Opposite
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.GroupTheory.Coset.SubgroupOf
import TauCeti.RepresentationTheory.HeckeOperator.Coinduced

/-!
# The spherical Hecke character of a coinduced representation

Suppose `G = B K` and the representation `σ` of `B` on its coefficient ring is trivial
on `B ∩ K`. Evaluation at the identity identifies the `K`-fixed vectors in the coinduction
of `σ` with the coefficient ring. The Hecke action on this line gives an algebra character.

For the unramified principal series, `σ` acts by the inducing character times the positive
square root of the modular character. The value of the Hecke character is the sum of the
Hecke function times the normalized spherical vector over `G ⧸ K`, or equivalently the sum over
`B ⧸ (B ∩ K)` of the Hecke function times the inducing character
(`Representation.coindHeckeCharacter_eq_finsum_quotient_subgroupOf`).
-/

public noncomputable section

namespace Representation

open scoped Pointwise
open Subgroup.HeckeFunctionAlgebra

variable {G A : Type*} [Group G] [CommSemiring A] {B K : Subgroup G}
  (σ : Representation A B A) (hBK : ∀ g : G, ∃ b ∈ B, ∃ k ∈ K, g = b * k)
  (hσ : ∀ b : B, (b : G) ∈ K → σ b = 1)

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
  rw [coindHeckeCharacter_apply, coindSphericalEquiv_apply, coe_heckeAction_apply,
    ← heckeOperator_apply_eq_heckeOp _ f.isHeckeFunction.finite_support,
    heckeOperator_coind_apply f.isHeckeFunction.finite_support]
  simp only [one_mul, smul_eq_mul]

/-- The Hecke character is the sum over the cosets `b (B ∩ K)` in `B` of the Hecke function
times the value `σ b 1` of the inducing character. -/
theorem coindHeckeCharacter_eq_finsum_quotient_subgroupOf (f : K.HeckeFunctionAlgebra A) :
    σ.coindHeckeCharacter hBK hσ f =
      ∑ᶠ b : B ⧸ K.subgroupOf B, f (b.out : B) * σ b.out 1 := by
  set v := (σ.coindSphericalEquiv hBK hσ).symm 1
  have hv : ∀ x : G, ∀ k ∈ K, v.val.val (x * k) = v.val.val x := fun x k hk ↦ by
    obtain ⟨b, hb, l, hl, rfl⟩ := hBK x
    rw [mul_assoc, coindSphericalEquiv_symm_apply_mul σ hBK hσ 1 ⟨b, hb⟩ (K.mul_mem hl hk),
      coindSphericalEquiv_symm_apply_mul σ hBK hσ 1 ⟨b, hb⟩ hl]
  have he : Function.Bijective (Subgroup.quotientSubgroupOfToQuotient K B) := by
    refine ⟨Subgroup.quotientSubgroupOfToQuotient_injective K B, fun q ↦ ?_⟩
    induction q using QuotientGroup.induction_on with | H x => ?_
    obtain ⟨b, hb, k, hk, rfl⟩ := hBK x
    exact ⟨((⟨b, hb⟩ : B) : B ⧸ K.subgroupOf B),
      (Subgroup.quotientSubgroupOfToQuotient_apply_mk K B ⟨b, hb⟩).trans
        (QuotientGroup.mk_mul_of_mem b hk).symm⟩
  rw [coindHeckeCharacter_eq_finsum]
  refine (finsum_eq_of_bijective _ he fun b ↦ ?_).symm
  rw [Subgroup.quotientSubgroupOfToQuotient_eq_mk_out, f.apply_out,
    QuotientGroup.apply_out_mk hv, ← mul_one ((b.out : B) : G),
    coindSphericalEquiv_symm_apply_mul σ hBK hσ 1 b.out K.one_mem, mul_one]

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

/-- A factorization of each representative of `K g K / K` gives the scalar directly
in terms of the inducing representation. The finite relative index ensures that
there are only finitely many terms. -/
theorem coindHeckeCharacter_indicatorDoubleCoset_eq_finsum {g : G}
    [(ConjAct.toConjAct g • K).IsFiniteRelIndex K] {ι : Type*}
    (b : ι → B) (k : ι → K)
    (hr : K.IsCosetSystem K g fun i ↦ (b i).val * (k i).val) :
    σ.coindHeckeCharacter hBK hσ (indicatorDoubleCoset K A g) = ∑ᶠ i, σ (b i) 1 := by
  let := hr.finite_of_isFiniteRelIndex
  let := Fintype.ofFinite ι
  rw [coindHeckeCharacter_indicatorDoubleCoset _ _ _ hr, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun i _ ↦
    coindSphericalEquiv_symm_apply_mul _ _ _ 1 (b i) (k i).property

/-- At an element `b` of `B` that normalizes `K`, the double coset `K b K` is a single left coset,
and its value under the Hecke character is `σ b 1`. In particular this holds for central `b`. -/
theorem coindHeckeCharacter_indicatorDoubleCoset_of_mem_normalizer {b : B}
    (hb : (b : G) ∈ Subgroup.normalizer (K : Set G))
    [(ConjAct.toConjAct (b : G) • K).IsFiniteRelIndex K] :
    σ.coindHeckeCharacter hBK hσ (indicatorDoubleCoset K A (b : G)) = σ b 1 := by
  rw [coindHeckeCharacter_indicatorDoubleCoset_eq_finsum σ hBK hσ (fun _ : Unit ↦ b) (fun _ ↦ 1)
    (by simpa using (Subgroup.isCosetSystem_one K).mul_left_of_mem_normalizer hb), finsum_unique]

end Representation
