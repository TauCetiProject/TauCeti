/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.Group.DiagonalQuotient
public import TauCeti.RingTheory.MvPolynomial.Quotient.Polystable.Character
import Mathlib.Algebra.Order.Ring.Finset
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Data.Finsupp.Weight.Single
import TauCeti.RingTheory.MvPolynomial.Quotient.Basic

/-!
# Weights and normalized monomials of a polystable block

Let `B = R[X_i : i ∈ σ] / (∏ i, X_i - ϖ)` be a polystable block in a nonempty finite set of
coordinates. The torus `T = {t ∈ 𝔾_m^σ | ∏ tᵢ = 1}` acts on `B` by scaling the coordinates, and
its character lattice is the **weight lattice**
`TauCeti.PolystableBlock.Weight σ = ℤ^σ / ℤ·(1, …, 1)`. The monomial `X ^ d` has the weight of
its exponent vector (`TauCeti.PolystableBlock.weight_coordinateWeight`).

Every weight `χ` has a unique representative with nonnegative exponents of minimum zero, its
**normalized exponent** `TauCeti.PolystableBlock.Weight.exponent χ`, and the weights correspond
exactly to the exponent vectors with some zero entry
(`TauCeti.PolystableBlock.Weight.exponentEquiv`). The **normalized monomial** of `χ` is
`TauCeti.PolystableBlock.weightMonomial ϖ χ`, the class of `X ^ (exponent χ)`. Since
`∏ X_i = ϖ` in `B`, the monomial `X ^ d` is `ϖ ^ (min_i d i)` times the normalized monomial of its
weight (`TauCeti.PolystableBlock.mk_monomial`), and so:

* the normalized monomials form a basis of `B` over `R`, indexed by the weights
  (`TauCeti.PolystableBlock.weightBasis`): `B` is the direct sum of the weight lines
  `V_χ = R · weightMonomial ϖ χ`;
* the product of the normalized monomials of `χ` and `ψ` is the normalized monomial of `χ + ψ`
  times the **parameter factor** `ϖ ^ (min_i (exponent χ i + exponent ψ i))`
  (`TauCeti.PolystableBlock.weightMonomial_mul_weightMonomial`). So the multiplication
  `V_χ ⊗ V_ψ → V_{χ + ψ}` is onto when the parameter factor is `1`, but in general it need not
  be onto: on the node `X₀ X₁ = ϖ` the coordinates have opposite weights and their product is `ϖ`
  times `1 = weightMonomial ϖ 0`.

In the `n`-th root stage of the block, the character decomposition
(`TauCeti.PolystableBlock.isInternal_characterSummand`) groups the weight lines by the reduction
of their weights modulo `n` (`TauCeti.PolystableBlock.Weight.toCharacter`). An element lies in the
character summand of `χ` exactly when its coordinates in the weight basis vanish outside the
weights reducing to `χ`
(`TauCeti.PolystableBlock.toRootStage_mem_characterSummand_iff_weightBasis_repr`).
In the `n`-th root stage, `B` is a module over the block with parameter `ϖ ^ n`, whose coordinates
are `t_i = X_i ^ n`. A weight `χ` of `B` is the weight `n⁻¹ χ` of the torus of the base, so the
weights of `B` form the lattice `n⁻¹ L`, for `L` the character lattice of the base, and the
character group of the root stage is `n⁻¹ L / L`. Accordingly, the root map sends the normalized
monomial of a weight `χ` of the base to that of `n • χ`
(`TauCeti.PolystableBlock.rootMap_weightMonomial`), the reduction modulo `n` is onto
(`TauCeti.PolystableBlock.Weight.toCharacter_surjective`), and its kernel consists of the
multiples `n • ψ`, the weights of the base
(`TauCeti.PolystableBlock.Weight.toCharacter_eq_zero_iff`), so the weights reducing to a
character form one coset of them (`TauCeti.PolystableBlock.Weight.toCharacter_eq_toCharacter_iff`).

## References

* B. Zavyalov, *Mod-p Poincaré Duality in p-adic Analytic Geometry*,
  [arXiv:2111.01830v3](https://arxiv.org/abs/2111.01830v3): Remark 4.2.14 (the normalized
  monomials of a polystable chart), Lemma 4.2.15 (their multiplication and the decomposition into
  weight lines) and Definition 4.2.17 (the character summands as sums of weight lines).
-/

public section

namespace TauCeti

open _root_.MvPolynomial

namespace PolystableBlock

section Weight

variable (σ : Type*)

/-- The **weight lattice** `ℤ^σ / ℤ·(1, …, 1)` of a polystable block in the coordinates `σ`: the
character lattice of the torus `{t ∈ 𝔾_m^σ | ∏ tᵢ = 1}`, which acts on the block by scaling the
coordinates. -/
abbrev Weight : Type _ :=
  DiagonalQuotient σ ℤ

/-- The weight of the coordinate `X_i`: the class of the `i`-th standard basis vector. -/
noncomputable def coordinateWeight (i : σ) : Weight σ :=
  QuotientAddGroup.mk (Finsupp.single i (1 : ℤ))

/-- The weight of `X_i` is the class of the `i`-th standard basis vector. -/
theorem coordinateWeight_def (i : σ) :
    coordinateWeight σ i = QuotientAddGroup.mk ⇑(Finsupp.single i (1 : ℤ)) :=
  (rfl)

variable {σ}

/-- The weight of the monomial `X ^ d` is the class of its exponent vector. -/
@[simp]
theorem weight_coordinateWeight (d : σ →₀ ℕ) :
    Finsupp.weight (coordinateWeight σ) d = QuotientAddGroup.mk fun i ↦ (d i : ℤ) :=
  Finsupp.weight_map_single_one (QuotientAddGroup.mk' (Pi.constAddMonoidHom σ ℤ).range) d

namespace Weight

/-- The **reduction modulo `n`** of weights: a weight `χ` of the block with parameter `ϖ` is a
weight `n⁻¹ χ` of the base of the `n`-th root stage, and its class modulo the character lattice of
the base is the reduction of `χ` modulo `n`. -/
def toCharacter (n : ℕ) : Weight σ →+ Character σ n :=
  DiagonalQuotient.map (Int.castAddHom (ZMod n))

/-- The reduction modulo `n` of the class of `v` is the class of its reduction. -/
@[simp]
theorem toCharacter_mk (n : ℕ) (v : σ → ℤ) :
    toCharacter n (v : Weight σ) = QuotientAddGroup.mk fun i ↦ (v i : ZMod n) :=
  DiagonalQuotient.map_mk _ v

/-- The weight of the coordinate `X_i` reduces modulo `n` to its character. -/
@[simp]
theorem toCharacter_coordinateWeight (n : ℕ) (i : σ) :
    toCharacter n (coordinateWeight σ i) = characterWeight σ n i := by
  rw [coordinateWeight_def, toCharacter_mk, characterWeight_def]
  congr 1
  ext j
  by_cases h : i = j <;> simp [h]

/-- The reduction modulo `n` is onto: every character of the `n`-th root stage is the reduction
of a weight. -/
theorem toCharacter_surjective (n : ℕ) : Function.Surjective (toCharacter (σ := σ) n) := by
  intro χ
  induction χ using QuotientAddGroup.induction_on with | H v =>
  choose w hw using fun i ↦ ZMod.intCast_surjective (v i)
  exact ⟨(w : Weight σ), by rw [toCharacter_mk]; simp_rw [hw]⟩

/-- **The kernel of the reduction modulo `n`.** A weight reduces to the trivial character exactly
when it is `n` times a weight, that is, when it is a weight of the base of the `n`-th root
stage. -/
theorem toCharacter_eq_zero_iff {n : ℕ} {χ : Weight σ} :
    toCharacter n χ = 0 ↔ ∃ ψ : Weight σ, χ = n • ψ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · induction χ using QuotientAddGroup.induction_on with | H v =>
    rw [toCharacter_mk, QuotientAddGroup.eq_zero_iff, AddMonoidHom.mem_range] at h
    obtain ⟨c, hc⟩ := h
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective c
    choose w hw using fun i ↦
      (ZMod.intCast_eq_intCast_iff_dvd_sub k (v i) n).1 (congrFun hc i)
    refine ⟨(w : Weight σ), ?_⟩
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_iff_sub_mem, AddMonoidHom.mem_range]
    exact ⟨k, funext fun i ↦ by simp; linarith [hw i]⟩
  · rintro ⟨ψ, rfl⟩
    induction ψ using QuotientAddGroup.induction_on with | H v =>
    rw [← QuotientAddGroup.mk_nsmul, toCharacter_mk, QuotientAddGroup.eq_zero_iff]
    exact ⟨0, funext fun i ↦ by simp⟩

/-- **The fibres of the reduction modulo `n`.** Two weights have the same reduction exactly when
they differ by `n` times a weight: the weights reducing to a character form a coset of the
multiples of `n`. -/
theorem toCharacter_eq_toCharacter_iff {n : ℕ} {χ ψ : Weight σ} :
    toCharacter n χ = toCharacter n ψ ↔ ∃ φ : Weight σ, χ - ψ = n • φ := by
  rw [← sub_eq_zero, ← map_sub, toCharacter_eq_zero_iff]

/-- The weight of a monomial reduces modulo `n` to its character. -/
theorem toCharacter_weight_coordinateWeight (n : ℕ) (d : σ →₀ ℕ) :
    toCharacter n (Finsupp.weight (coordinateWeight σ) d) =
      Finsupp.weight (characterWeight σ n) d := by
  rw [weight_coordinateWeight, toCharacter_mk, weight_characterWeight]
  simp

variable [Fintype σ] [Nonempty σ]

/-- The **normalized exponent** of a weight: its unique representative with nonnegative entries
of minimum zero (`TauCeti.PolystableBlock.Weight.exponent_eq_iff`), as an exponent vector. -/
noncomputable def exponent (χ : Weight σ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ (DiagonalQuotient.minZeroRep χ i).toNat

/-- The normalized exponent is the minimum-zero representative of the weight. -/
@[simp]
theorem natCast_exponent_apply (χ : Weight σ) (i : σ) :
    (χ.exponent i : ℤ) = DiagonalQuotient.minZeroRep χ i := by
  rw [exponent, Finsupp.coe_equivFunOnFinite_symm]
  exact Int.toNat_of_nonneg (DiagonalQuotient.minZeroRep_nonneg χ i)

/-- The normalized exponent of a weight has some zero entry. -/
theorem exists_exponent_eq_zero (χ : Weight σ) : ∃ i, χ.exponent i = 0 := by
  obtain ⟨i, hi⟩ := DiagonalQuotient.exists_minZeroRep_eq_zero χ
  exact ⟨i, by simpa [← natCast_exponent_apply] using hi⟩

/-- The normalized exponent of a weight has that weight. -/
theorem weight_exponent (χ : Weight σ) :
    Finsupp.weight (coordinateWeight σ) χ.exponent = χ := by
  rw [weight_coordinateWeight]
  simp_rw [natCast_exponent_apply]
  exact DiagonalQuotient.mk_minZeroRep χ

/-- **Uniqueness of normalized exponents.** The normalized exponent of `χ` is the only exponent
vector of weight `χ` with some zero entry. -/
theorem exponent_eq_iff {χ : Weight σ} {d : σ →₀ ℕ} :
    χ.exponent = d ↔ Finsupp.weight (coordinateWeight σ) d = χ ∧ ∃ i, d i = 0 := by
  refine ⟨?_, fun ⟨hd, i, hi⟩ ↦ Finsupp.ext fun j ↦ ?_⟩
  · rintro rfl
    exact ⟨weight_exponent χ, exists_exponent_eq_zero χ⟩
  · have := DiagonalQuotient.minZeroRep_eq_iff.2
      ⟨by rw [← weight_coordinateWeight, hd], fun k ↦ Int.natCast_nonneg (d k),
        ⟨i, by simp [hi]⟩⟩
    exact_mod_cast (natCast_exponent_apply χ j).trans (congrFun this j)

/-- Weights are determined by their normalized exponents. -/
theorem exponent_injective : Function.Injective (exponent (σ := σ)) :=
  Function.LeftInverse.injective weight_exponent

/-- The normalized exponent of the trivial weight is zero. -/
@[simp]
theorem exponent_zero : (0 : Weight σ).exponent = 0 :=
  exponent_eq_iff.2 ⟨map_zero _, Classical.arbitrary σ, rfl⟩

/-- The exponent vector `d` is the normalized exponent of its weight plus the constant vector at
its minimum. -/
theorem exponent_weight_add_const_inf' (d : σ →₀ ℕ) :
    (Finsupp.weight (coordinateWeight σ) d).exponent +
        Finsupp.equivFunOnFinite.symm (fun _ ↦ Finset.univ.inf' Finset.univ_nonempty d) = d := by
  ext i
  zify
  simp [weight_coordinateWeight, DiagonalQuotient.minZeroRep_mk]

/-- An exponent vector with some zero entry is the normalized exponent of its weight. -/
theorem exponent_weight_of_exists_eq_zero {d : σ →₀ ℕ} (h : ∃ i, d i = 0) :
    (Finsupp.weight (coordinateWeight σ) d).exponent = d :=
  exponent_eq_iff.2 ⟨rfl, h⟩

/-- **Normalizing a sum of weights.** The sum of the normalized exponents of `χ` and `ψ` is the
normalized exponent of `χ + ψ` plus the constant vector at its minimum. -/
theorem exponent_add_exponent (χ ψ : Weight σ) :
    χ.exponent + ψ.exponent = (χ + ψ).exponent +
      Finsupp.equivFunOnFinite.symm
        (fun _ ↦ Finset.univ.inf' Finset.univ_nonempty (χ.exponent + ψ.exponent)) := by
  ext i
  zify
  simpa using congrFun (DiagonalQuotient.minZeroRep_add_minZeroRep χ ψ) i

/-- **Normalizing opposite weights.** The normalized exponents of `χ` and `-χ` add up to the
constant vector at the largest normalized exponent of `χ`. -/
theorem exponent_add_exponent_neg (χ : Weight σ) :
    χ.exponent + (-χ).exponent =
      Finsupp.equivFunOnFinite.symm fun _ ↦ Finset.univ.sup' Finset.univ_nonempty χ.exponent := by
  ext i
  zify
  simpa using congrFun (DiagonalQuotient.minZeroRep_add_minZeroRep_neg χ) i

/-- The normalized exponent of `n • χ` is `n` times the normalized exponent of `χ`. -/
theorem exponent_nsmul (n : ℕ) (χ : Weight σ) : (n • χ).exponent = n • χ.exponent := by
  obtain ⟨i, hi⟩ := exists_exponent_eq_zero χ
  exact exponent_eq_iff.2 ⟨by rw [map_nsmul, weight_exponent], i, by simp [hi]⟩

/-- In at least two coordinates, the normalized exponent of the weight of `X_i` is the exponent
vector of `X_i`. -/
theorem exponent_coordinateWeight [Nontrivial σ] (i : σ) :
    (coordinateWeight σ i).exponent = Finsupp.single i 1 := by
  obtain ⟨j, hj⟩ := exists_ne i
  exact exponent_eq_iff.2 ⟨by rw [Finsupp.weight_single, one_smul], j, Finsupp.single_eq_of_ne hj⟩

variable (σ) in
/-- The weights correspond to the exponent vectors with some zero entry, through their normalized
exponents. -/
noncomputable def exponentEquiv : Weight σ ≃ {d : σ →₀ ℕ // ∃ i, d i = 0} where
  toFun χ := ⟨χ.exponent, χ.exists_exponent_eq_zero⟩
  invFun d := Finsupp.weight (coordinateWeight σ) (d : σ →₀ ℕ)
  left_inv := weight_exponent
  right_inv d := Subtype.ext (exponent_weight_of_exists_eq_zero d.property)

@[simp]
theorem coe_exponentEquiv_apply (χ : Weight σ) : (exponentEquiv σ χ : σ →₀ ℕ) = χ.exponent :=
  (rfl)

@[simp]
theorem exponentEquiv_symm_apply (d : {d : σ →₀ ℕ // ∃ i, d i = 0}) :
    (exponentEquiv σ).symm d = Finsupp.weight (coordinateWeight σ) (d : σ →₀ ℕ) :=
  (rfl)

end Weight

end Weight

variable {R σ : Type*} [CommRing R] [Fintype σ] [Nonempty σ] (ϖ : R)

local notation "π" a => Ideal.Quotient.mk (Ideal.span {∏ i : σ, (X i : MvPolynomial σ R) - C a})

/-- The **normalized monomial** of the weight `χ` in the block with parameter `ϖ`: the class of
the monomial whose exponent vector is the normalized exponent of `χ`. -/
noncomputable def weightMonomial (χ : Weight σ) : PolystableBlock R σ ϖ :=
  (π ϖ) (monomial χ.exponent 1)

/-- The normalized monomial of `χ` is the class of `X ^ (exponent χ)`. -/
theorem weightMonomial_def (χ : Weight σ) :
    weightMonomial ϖ χ = (π ϖ) (monomial χ.exponent 1) :=
  (rfl)

/-- The normalized monomial of the trivial weight is `1`. -/
@[simp]
theorem weightMonomial_zero : weightMonomial ϖ (0 : Weight σ) = 1 := by
  simp [weightMonomial_def]

/-- In at least two coordinates, the normalized monomial of the weight of `X_i` is the class
of `X_i`. -/
@[simp]
theorem weightMonomial_coordinateWeight [Nontrivial σ] (i : σ) :
    weightMonomial ϖ (coordinateWeight σ i) = (π ϖ) (X i) := by
  rw [weightMonomial_def, Weight.exponent_coordinateWeight, X]

/-- **Normalized monomials and the root map.** The root map sends the normalized monomial of `χ`
in the block with parameter `ϖ ^ n` to the normalized monomial of `n • χ` in the block with
parameter `ϖ`: the weight `χ` of the base is the weight `n • χ` of the root stage. -/
@[simp]
theorem rootMap_weightMonomial (n : ℕ) (χ : Weight σ) :
    rootMap n ϖ (weightMonomial (ϖ ^ n) χ) = weightMonomial ϖ (n • χ) := by
  rw [weightMonomial_def, rootMap_mk, expand_monomial, weightMonomial_def, Weight.exponent_nsmul]

/-- **Reduction to normalized monomials.** In the block, `c X ^ d` is `c ϖ ^ (min_i d i)` times
the normalized monomial of the weight of `d`. -/
theorem mk_monomial (d : σ →₀ ℕ) (c : R) :
    (π ϖ) (monomial d c) = (c * ϖ ^ Finset.univ.inf' Finset.univ_nonempty d) •
      weightMonomial ϖ (Finsupp.weight (coordinateWeight σ) d) := by
  set k := Finset.univ.inf' Finset.univ_nonempty d
  set e := (Finsupp.weight (coordinateWeight σ) d).exponent
  have hd : (monomial d c : MvPolynomial σ R) = (∏ i : σ, X i) ^ k * monomial e c := by
    rw [prod_X_pow_eq_monomial_equivFunOnFinite_symm, monomial_mul_monomial, one_mul, add_comm,
      Weight.exponent_weight_add_const_inf' d]
  have he : (C (c * ϖ ^ k) * monomial e 1 : MvPolynomial σ R) = C ϖ ^ k * monomial e c := by
    rw [C_mul_monomial, mul_one, ← C_pow, C_mul_monomial, mul_comm]
  rw [weightMonomial_def, ← Ideal.Quotient.mk_C_mul, he, hd]
  -- Both sides differ by a multiple of `(∏ X_i) ^ k - (C ϖ) ^ k`.
  refine Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ?_)
  rw [← sub_mul]
  exact (sub_dvd_pow_sub_pow _ _ k).mul_right _

/-- **Multiplication of normalized monomials.** The product of the normalized monomials of `χ`
and `ψ` is the normalized monomial of `χ + ψ` times the parameter factor
`ϖ ^ (min_i (exponent χ i + exponent ψ i))`. -/
theorem weightMonomial_mul_weightMonomial (χ ψ : Weight σ) :
    weightMonomial ϖ χ * weightMonomial ϖ ψ =
      ϖ ^ Finset.univ.inf' Finset.univ_nonempty (χ.exponent + ψ.exponent) •
        weightMonomial ϖ (χ + ψ) := by
  rw [weightMonomial_def, weightMonomial_def, ← map_mul, monomial_mul_monomial, one_mul,
    mk_monomial, map_add, Weight.weight_exponent, Weight.weight_exponent, one_mul]

/-- **Products of opposite normalized monomials.** The product of the normalized monomials of `χ`
and `-χ` is `ϖ ^ m`, where `m` is the largest normalized exponent of `χ`. On the node
`X₀ X₁ = ϖ`, the coordinates have opposite weights and their product is `ϖ`. -/
theorem weightMonomial_mul_weightMonomial_neg (χ : Weight σ) :
    weightMonomial ϖ χ * weightMonomial ϖ (-χ) =
      algebraMap R _ (ϖ ^ Finset.univ.sup' Finset.univ_nonempty χ.exponent) := by
  rw [weightMonomial_mul_weightMonomial, add_neg_cancel, weightMonomial_zero,
    Weight.exponent_add_exponent_neg, Algebra.algebraMap_eq_smul_one]
  simp

/-! ### The weight basis -/

/-- The normalized monomials are linearly independent over the coefficient ring. -/
theorem linearIndependent_weightMonomial : LinearIndependent R (weightMonomial (σ := σ) ϖ) := by
  have := (linearIndependent_mk_monomial_of_exists_eq_zero (R := R) ϖ).comp _
    (Weight.exponentEquiv σ).injective
  simpa only [Function.comp_def, Weight.coe_exponentEquiv_apply, ← weightMonomial_def] using this

/-- The normalized monomials span the block over the coefficient ring. -/
theorem span_weightMonomial : Submodule.span R (Set.range (weightMonomial (σ := σ) ϖ)) = ⊤ := by
  rw [eq_top_iff, ← Ideal.span_range_mk_monomial_eq_top, Submodule.span_le]
  rintro _ ⟨d, rfl⟩
  dsimp only
  rw [mk_monomial]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- **The weight basis.** The normalized monomials form a basis of the block over the coefficient
ring, indexed by the weights: the block is the direct sum of the weight lines. -/
noncomputable def weightBasis : Module.Basis (Weight σ) R (PolystableBlock R σ ϖ) :=
  .mk (linearIndependent_weightMonomial ϖ) (span_weightMonomial ϖ).ge

@[simp]
theorem coe_weightBasis : ⇑(weightBasis (σ := σ) ϖ) = weightMonomial ϖ :=
  Module.Basis.coe_mk _ _

/-- The coordinates of a normalized monomial in the weight basis. -/
@[simp]
theorem weightBasis_repr_weightMonomial (χ : Weight σ) :
    (weightBasis ϖ).repr (weightMonomial ϖ χ) = Finsupp.single χ 1 := by
  rw [← coe_weightBasis, Module.Basis.repr_self]

/-- The coordinates of the class of `c X ^ d` in the weight basis: `c ϖ ^ (min_i d i)` at the
weight of `d`. -/
theorem weightBasis_repr_mk_monomial (d : σ →₀ ℕ) (c : R) :
    (weightBasis ϖ).repr ((π ϖ) (monomial d c)) =
      Finsupp.single (Finsupp.weight (coordinateWeight σ) d)
        (c * ϖ ^ Finset.univ.inf' Finset.univ_nonempty d) := by
  rw [mk_monomial, map_smul, weightBasis_repr_weightMonomial, Finsupp.smul_single, smul_eq_mul,
    mul_one]

/-! ### Weight lines and character summands -/

variable {ϖ}

/-- The normalized monomial of a weight lies in the character summand of its reduction. -/
theorem toRootStage_weightMonomial_mem_characterSummand (n : ℕ) (χ : Weight σ) :
    toRootStage n ϖ (weightMonomial ϖ χ) ∈ characterSummand n ϖ (Weight.toCharacter n χ) := by
  have := toRootStage_mk_monomial_mem_characterSummand (n := n) (ϖ := ϖ) χ.exponent 1
  rwa [← Weight.toCharacter_weight_coordinateWeight, Weight.weight_exponent] at this

/-- **The character summands are sums of weight lines.** An element of the block lies in the
character summand of `χ` in the `n`-th root stage exactly when its coordinates in the weight basis
vanish at every weight that does not reduce to `χ`. -/
theorem toRootStage_mem_characterSummand_iff_weightBasis_repr {n : ℕ} {χ : Character σ n}
    {x : PolystableBlock R σ ϖ} :
    toRootStage n ϖ x ∈ characterSummand n ϖ χ ↔
      ∀ ψ : Weight σ, Weight.toCharacter n ψ ≠ χ → (weightBasis ϖ).repr x ψ = 0 := by
  classical
  -- The spans of the weight lines grouped by reduction modulo `n`, and the character summands
  -- pulled back to the block, are two internal decompositions of the block.
  let D (ψ : Character σ n) : Submodule R (PolystableBlock R σ ϖ) :=
    Submodule.span R (weightBasis ϖ '' {φ | Weight.toCharacter n φ = ψ})
  let : DirectSum.Decomposition D :=
    ((weightBasis ϖ).isInternal_span_image_fiber (Weight.toCharacter n)).chooseDecomposition
  let C (ψ : Character σ n) : AddSubmonoid (PolystableBlock R σ ϖ) :=
    (characterSummand n ϖ ψ).toAddSubmonoid.comap (toRootStage n ϖ)
  have hC : DirectSum.IsInternal C :=
    DirectSum.isInternal_comap (characterSummand (σ := σ) n ϖ) C (toRootStage n ϖ)
      (toRootStage n ϖ).injective (fun _ _ ↦ Iff.rfl)
      fun _ _ ↦ ⟨(toRootStage n ϖ).symm _, (toRootStage n ϖ).apply_symm_apply _⟩
  let : DirectSum.Decomposition C := hC.chooseDecomposition
  have hDC (ψ : Character σ n) ⦃y : PolystableBlock R σ ϖ⦄ (hy : y ∈ D ψ) : y ∈ C ψ := by
    induction hy using Submodule.span_induction with
    | mem _ hz =>
      obtain ⟨φ, rfl, rfl⟩ := hz
      rw [coe_weightBasis]
      exact toRootStage_weightMonomial_mem_characterSummand n φ
    | zero => exact zero_mem _
    | add _ _ _ _ hy hz => exact add_mem hy hz
    | smul r y _ hy =>
      rw [AddSubmonoid.mem_comap, Submodule.mem_toAddSubmonoid, toRootStage_smul]
      exact Submodule.smul_mem _ _ hy
  refine (DirectSum.Decomposition.mem_iff_of_mem_shift D C (σ := id) Function.injective_id hDC
    χ).symm.trans ?_
  rw [Module.Basis.mem_span_image]
  refine ⟨fun h ψ hψ ↦ ?_, fun h ψ hψ ↦ ?_⟩
  · exact Finsupp.notMem_support_iff.1 fun hmem ↦ hψ (h hmem)
  · exact not_not.1 fun hne ↦ Finsupp.mem_support_iff.1 hψ (h ψ hne)

end PolystableBlock

end TauCeti
