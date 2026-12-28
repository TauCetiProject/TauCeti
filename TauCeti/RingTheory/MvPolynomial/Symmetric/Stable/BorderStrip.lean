/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.BorderStripTableau
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Skew.Schur

import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.BorderStrip

/-!
# Skew characters in the ring of symmetric functions

The skew character `χ^(λ/μ)(a)` is the signed count of the border-strip tableaux of shape `λ/μ` and
type `a` (`TauCeti.skewCharacter`). For a partition `ρ` whose parts, in some order, are the list
`a`, this file proves in the ring `Λ_R` of symmetric functions over a commutative ring that

`s_μ · p_ρ = ∑_λ χ^(λ/μ)(a) · s_λ`,

so that, multiplication by `s_μ` being adjoint to skewing by it,

`χ^(λ/μ)(a) = ⟨p_ρ, s_(λ/μ)⟩`.

The right side involves only `ρ`, so the skew character does not depend on the order of the list
`a`. The border-strip tableaux themselves do depend on it: the shape `(2, 1)` has two border-strip
tableaux of type `(2, 1)`, of opposite signs, and none of type `(1, 2)`.

## Main statements

* `TauCeti.SymmetricFunction.of_stableSchur_mul_of_stablePsumPart`: the skew characters are the
  Schur coordinates of `s_μ · p_ρ`.
* `TauCeti.SymmetricFunction.hallInner_of_stablePsumPart_skewSchur`: the skew characters are the
  Hall inner products `⟨p_ρ, s_(λ/μ)⟩`.
* `TauCeti.skewCharacter_perm`: the skew character does not depend on the order of the type.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Sections 3, 5 and 7.
* R. P. Stanley, *Enumerative Combinatorics, Vol. 2*, Theorem 7.17.3 and Section 7.17.
-/

public section

namespace TauCeti

open DirectSum YoungDiagram

namespace SymmetricFunction

variable (R : Type*) [CommRing R]

/-- **The skew characters as coefficients**: `s_μ · p_ρ = ∑_λ χ^(λ/μ)(a) · s_λ`, where the list `a`
consists of the parts of `ρ` in any order and the sum runs over the partitions `λ` of
`m = |μ| + |ρ|`. -/
theorem of_stableSchur_mul_of_stablePsumPart {n k m : ℕ} (μ : n.Partition) (ρ : k.Partition)
    {a : List ℕ} (ha : (a : Multiset ℕ) = ρ.parts) (hm : n + k = m) :
    (of _ n (stableSchur R μ) * of _ k (stablePsumPart R ρ) : SymmetricFunction R) =
      ∑ lam : m.Partition,
        skewCharacter (ofPartition μ) (ofPartition lam) a • of _ m (stableSchur R lam) := by
  have hsum : a.sum = k := by rw [← Multiset.sum_coe, ha, ρ.parts_sum]
  refine ext_specialization fun d ↦ ?_
  simp only [map_mul, map_sum, map_zsmul, specialization_of, coe_stableSymmetricProj_stableSchur,
    coe_stableSymmetricProj_stablePsumPart]
  rw [← schurPoly_mul_prod_psum μ (fun x hx ↦ ρ.parts_pos (ha ▸ Multiset.mem_coe.mpr hx))
    (hsum ▸ hm), MvPolynomial.psumPart, ← ha, Multiset.map_coe, Multiset.prod_coe]

/-- **The skew characters as Hall inner products**: `⟨p_ρ, s_(λ/μ)⟩ = χ^(λ/μ)(a)`, where the list
`a` consists of the parts of `ρ` in any order. The diagrams `μ` and `λ` may be of any sizes. -/
theorem hallInner_of_stablePsumPart_skewSchur {k : ℕ} (inner outer : YoungDiagram)
    (ρ : k.Partition) {a : List ℕ} (ha : (a : Multiset ℕ) = ρ.parts) :
    hallInner R (of _ k (stablePsumPart R ρ)) (skewSchur R inner outer) =
      skewCharacter inner outer a := by
  have hsum : a.sum = k := by rw [← Multiset.sum_coe, ha, ρ.parts_sum]
  by_cases hk : k + inner.card = outer.card
  · rw [hallInner_comm, hallInner_skewSchur,
      of_stableSchur_mul_of_stablePsumPart R _ ρ ha (m := outer.card) (by omega)]
    simp_rw [← Int.cast_smul_eq_zsmul R, hallInner_of_stableSchur_sum_smul]
    simp
  · rw [hallInner_of_left, skewSchur_apply_eq_zero hk, map_zero,
      skewCharacter_eq_zero_of_card_ne (by omega), Int.cast_zero]

end SymmetricFunction

/-- **The skew character does not depend on the order of its type.** -/
theorem skewCharacter_perm (inner outer : YoungDiagram) {a b : List ℕ} (h : a.Perm b) :
    skewCharacter inner outer a = skewCharacter inner outer b := by
  by_cases h₀ : 0 ∈ a
  · rw [skewCharacter_eq_zero_of_zero_mem h₀, skewCharacter_eq_zero_of_zero_mem (h.mem_iff.mp h₀)]
  let ρ : a.sum.Partition :=
    ⟨a, fun {x} hx ↦ Nat.pos_of_ne_zero fun hx₀ ↦ h₀ (hx₀ ▸ Multiset.mem_coe.mp hx),
      Multiset.sum_coe a⟩
  have ha := SymmetricFunction.hallInner_of_stablePsumPart_skewSchur ℤ inner outer ρ (a := a) rfl
  have hb := SymmetricFunction.hallInner_of_stablePsumPart_skewSchur ℤ inner outer ρ (a := b)
    (Multiset.coe_eq_coe.mpr h.symm)
  simpa using ha.symm.trans hb

end TauCeti
