/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinduced.Spherical
public import TauCeti.RepresentationTheory.HeckeAlgebra.DoubleCoset
import Mathlib.Algebra.Algebra.Opposite
import TauCeti.RepresentationTheory.HeckeAlgebra.ConstantTerm
import TauCeti.RepresentationTheory.HeckeOperator.Coinduced

/-!
# The spherical Hecke character of a coinduced representation

Suppose `G = B K` and the representation `σ` of `B` on its coefficient ring is trivial
on `B ∩ K`. Evaluation at the identity identifies the `K`-fixed vectors in the coinduction
of `σ` with the coefficient ring. The Hecke action on this line gives an algebra character.

For the unramified principal series, `σ` acts by the inducing character times the positive
square root of the modular character. The value of the Hecke character is the sum of the
Hecke function times the normalized spherical vector over `G ⧸ K`. If `σ` is trivial on a subgroup
`H` of `B`, such as the unipotent radical of a Borel subgroup, and the cosets of `K` are indexed by
products `t i * n` with `t i` in `B` and `n` in `H ⧸ (K ∩ H)`, then it is the sum of the values
`σ (t i) 1` times the constant terms of the Hecke function along `H`.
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

/-- **The Hecke character in terms of constant terms.** Let `σ` be trivial on the elements of a
subgroup `H` of `B`, and let the left cosets of `K` be indexed by pairs of an index `i` and a coset
`n` of `K ∩ H` in `H`, through `t i * n` with `t i` in `B`. Then the Hecke character has the value
`∑ (∑ f (t i * n)) * σ (t i) 1` at `f`, the outer sum over `i` and the inner one over `n`. -/
theorem coindHeckeCharacter_eq_finsum_finsum {H : Subgroup G} (hHB : H ≤ B)
    (hσH : ∀ b : B, (b : G) ∈ H → σ b = 1) {ι : Type*} {t : ι → B}
    (ht : Function.Bijective fun p : ι × (H ⧸ K.subgroupOf H) ↦
      (((t p.1 : G) * (p.2.out : G) : G) : G ⧸ K)) (f : K.HeckeFunctionAlgebra A) :
    σ.coindHeckeCharacter hBK hσ f =
      ∑ᶠ i, (∑ᶠ n : H ⧸ K.subgroupOf H, f ((t i : G) * (n.out : G))) * σ (t i) 1 := by
  rw [coindHeckeCharacter_eq_finsum]
  refine f.finsum_mul_eq_finsum_finsum_mul ht fun i n hn k hk ↦ ?_
  have h := σ.coindSphericalEquiv_symm_apply_mul hBK hσ 1 (t i * ⟨n, hHB hn⟩) hk
  rwa [map_mul, hσH ⟨n, _⟩ hn, mul_one] at h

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
