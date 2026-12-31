/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Defect.Basic
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Defect.Sylow
import TauCeti.Algebra.Group.Subgroup.Pointwise

/-!
# The defect of a block as a minimum and as a maximum

Let `k` be a field of characteristic `p`, `G` a finite group, `e_B` a block idempotent of `k[G]` and
`λ_B : Z(k[G]) → k` its central character, a `k`-algebra homomorphism with `λ_B(e_B) = 1`. Write
`ν(n)` for the exponent of `p` in `n`. By the two inclusions of the Min–Max theorem
(`TauCeti.IsBlockIdempotent.exists_le_conj_map_sylow_of_apply_ne_zero` and
`TauCeti.IsBlockIdempotent.exists_map_sylow_le_conj_of_coeff_ne_zero`), the defect `d` of `B`
satisfies

* `d ≤ ν(|C_G(x)|)` for every `x` with `λ_B(K_x) ≠ 0`, `K_x` being the class sum of `x`;
* `ν(|C_G(x)|) ≤ d` for every `x` at which the coefficient of `e_B` is nonzero.

An `x` in a defect class satisfies both conditions, so `d` is the minimum of `ν(|C_G(x)|)` over the
first set of elements and its maximum over the second.

## Main results

* `TauCeti.IsBlockIdempotent.blockDefect_le_of_apply_ne_zero`,
  `TauCeti.IsBlockIdempotent.le_blockDefect_of_coeff_ne_zero`: the two inequalities.
* `TauCeti.IsDefectClass.blockDefect_eq`: the defect is `ν(|C_G(x)|)` for `x` in a defect class.
* `TauCeti.IsBlockIdempotent.isLeast_blockDefect`,
  `TauCeti.IsBlockIdempotent.isGreatest_blockDefect`: the defect as a minimum and as a maximum.

## References

* A. Martínez, *Modular representation theory of finite groups*, Theorem 3.3, p. 18.
-/

public section

namespace TauCeti

open scoped Pointwise

variable {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]

namespace IsBlockIdempotent

/-- **Lower bound for the defect.** Let `e_B` be a block idempotent of `R[G]`, `R` an Artinian ring
of characteristic `p`. If the coefficient of `e_B` at `x` is nonzero, the exponent of `p` in
`|C_G(x)|` is at most the defect of `e_B`. -/
theorem le_blockDefect_of_coeff_ne_zero {R : Type*} [CommRing R] [IsArtinianRing R] [CharP R p]
    [Finite G] {b : Subalgebra.center R (MonoidAlgebra R G)} (hb : IsBlockIdempotent b) {x : G}
    (hx : (b : MonoidAlgebra R G).coeff x ≠ 0) :
    (Nat.card (Subgroup.centralizer {x})).factorization p ≤
      blockDefect p (b : MonoidAlgebra R G) := by
  obtain ⟨D, hD⟩ := hb.exists_isDefectGroup p
  obtain ⟨S⟩ := Sylow.nonempty (p := p) (G := Subgroup.centralizer {x})
  obtain ⟨g, hg⟩ := hb.exists_map_sylow_le_conj_of_coeff_ne_zero hD hx S
  have hcard := Subgroup.card_le_of_le hg
  rwa [card_conj_smul_eq, hb.card_eq_pow_blockDefect hD,
    Subgroup.card_map_of_injective (Subgroup.subtype_injective _), S.card_eq_multiplicity,
    Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt] at hcard

variable {k : Type*} [Field k] [CharP k p] [Fintype G] [DecidableEq G]
  {φ : Subalgebra.center k (MonoidAlgebra k G) →ₐ[k] k}
  {b : Subalgebra.center k (MonoidAlgebra k G)}

/-- **Upper bound for the defect.** Let `e_B` be a block idempotent of `k[G]`, `k` a field of
characteristic `p`, and `φ : Z(k[G]) → k` a `k`-algebra homomorphism with `φ(e_B) = 1`. If `φ` does
not vanish at the class sum of `x`, the defect of `e_B` is at most the exponent of `p` in
`|C_G(x)|`. -/
theorem blockDefect_le_of_apply_ne_zero (hb : IsBlockIdempotent b) (hφ : φ b = 1) {x : G}
    (hx : φ (classSumCenter (ConjClasses.mk x)) ≠ 0) :
    blockDefect p (b : MonoidAlgebra k G) ≤
      (Nat.card (Subgroup.centralizer {x})).factorization p := by
  obtain ⟨D, hD⟩ := hb.exists_isDefectGroup p
  obtain ⟨S⟩ := Sylow.nonempty (p := p) (G := Subgroup.centralizer {x})
  obtain ⟨g, hg⟩ := hb.exists_le_conj_map_sylow_of_apply_ne_zero hφ hD hx S
  have hcard := Subgroup.card_le_of_le hg
  rwa [card_conj_smul_eq, hb.card_eq_pow_blockDefect hD,
    Subgroup.card_map_of_injective (Subgroup.subtype_injective _), S.card_eq_multiplicity,
    Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt] at hcard

/-- **The defect at a defect class.** If the class of `x` is a defect class of `e_B` for its central
character `φ`, the defect of `e_B` is the exponent of `p` in `|C_G(x)|`. -/
theorem _root_.TauCeti.IsDefectClass.blockDefect_eq {x : G}
    (hC : IsDefectClass φ b (ConjClasses.mk x)) (hb : IsBlockIdempotent b) (hφ : φ b = 1) :
    blockDefect p (b : MonoidAlgebra k G) =
      (Nat.card (Subgroup.centralizer {x})).factorization p :=
  (hb.blockDefect_le_of_apply_ne_zero hφ hC.apply_classSumCenter_ne_zero).antisymm
    (hb.le_blockDefect_of_coeff_ne_zero hC.coeff_ne_zero)

/-- **The defect as a minimum** (Martínez, Theorem 3.3, p. 18). The defect of a block `B` with
central character `φ` is the least exponent of `p` in `|C_G(x)|`, over the `x` at whose class sum
`φ` does not vanish. -/
theorem isLeast_blockDefect (hb : IsBlockIdempotent b) (hφ : φ b = 1) :
    IsLeast ((fun x : G ↦ (Nat.card (Subgroup.centralizer {x})).factorization p) ''
      {x | φ (classSumCenter (ConjClasses.mk x)) ≠ 0}) (blockDefect p (b : MonoidAlgebra k G)) := by
  obtain ⟨C, hC⟩ := TauCeti.exists_isDefectClass hφ
  obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective C
  refine ⟨⟨x, hC.apply_classSumCenter_ne_zero, (hC.blockDefect_eq hb hφ).symm⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hb.blockDefect_le_of_apply_ne_zero hφ hy

omit [Fintype G] [DecidableEq G] in
/-- **The defect as a maximum** (Martínez, Theorem 3.3, p. 18). The defect of a block `B` that has a
central character `φ` is the greatest exponent of `p` in `|C_G(x)|`, over the `x` at which the
coefficient of `e_B` is nonzero. -/
theorem isGreatest_blockDefect [Finite G] (hb : IsBlockIdempotent b) (hφ : φ b = 1) :
    IsGreatest ((fun x : G ↦ (Nat.card (Subgroup.centralizer {x})).factorization p) ''
      {x | (b : MonoidAlgebra k G).coeff x ≠ 0}) (blockDefect p (b : MonoidAlgebra k G)) := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨C, hC⟩ := TauCeti.exists_isDefectClass hφ
  obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective C
  refine ⟨⟨x, hC.coeff_ne_zero, (hC.blockDefect_eq hb hφ).symm⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hb.le_blockDefect_of_coeff_ne_zero hy

end IsBlockIdempotent

end TauCeti
