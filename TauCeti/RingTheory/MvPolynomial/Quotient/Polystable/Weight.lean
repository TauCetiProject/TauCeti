/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.Group.DiagonalQuotient
public import TauCeti.RingTheory.MvPolynomial.Quotient.Polystable.Character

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
  (`TauCeti.PolystableBlock.weightMonomial_mul_weightMonomial`). For a nonunit `ϖ` the
  multiplication `V_χ ⊗ V_ψ → V_{χ + ψ}` is not onto: on the node `X₀ X₁ = ϖ` the coordinates
  have opposite weights and their product is `ϖ` times the unit.

In the `n`-th root stage of the block, the character decomposition
(`TauCeti.PolystableBlock.isInternal_characterSummand`) groups the weight lines by the reduction
of their weights modulo `n` (`TauCeti.PolystableBlock.Weight.toCharacter`). An element lies in the
character summand of `χ` exactly when its coordinates in the weight basis vanish outside the
weights reducing to `χ` (`TauCeti.PolystableBlock.mem_characterSummand_iff_weightBasis_repr`).
In the `n`-th root stage, `B` is a module over the block with parameter `ϖ ^ n`, whose coordinates
are `t_i = X_i ^ n`. A weight `χ` of `B` is the weight `n⁻¹ χ` of the torus of the base, so the
weights of `B` form the lattice `n⁻¹ L`, for `L` the character lattice of the base, and the
character group of the root stage is `n⁻¹ L / L`.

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
  QuotientAddGroup.mk fun j ↦ ((Finsupp.single i 1 : σ →₀ ℕ) j : ℤ)

variable {σ}

/-- The weight of the monomial `X ^ d` is the class of its exponent vector. -/
@[simp]
theorem weight_coordinateWeight (d : σ →₀ ℕ) :
    Finsupp.weight (coordinateWeight σ) d = QuotientAddGroup.mk fun i ↦ (d i : ℤ) := by
  induction d using Finsupp.induction_linear with
  | zero =>
    rw [map_zero, ← QuotientAddGroup.mk_zero]
    exact congrArg _ (funext fun _ ↦ by simp)
  | add d e hd he =>
    rw [map_add, hd, he, ← QuotientAddGroup.mk_add]
    exact congrArg _ (funext fun _ ↦ by simp)
  | single i k =>
    rw [Finsupp.weight_single, coordinateWeight, ← QuotientAddGroup.mk_nsmul]
    congr 1
    ext j
    classical
    by_cases h : j = i <;> simp [Finsupp.single_apply, h]

namespace Weight

/-- The **reduction modulo `n`** of weights: a weight `χ` of the block with parameter `ϖ` is a
weight `n⁻¹ χ` of the base of the `n`-th root stage, and its class modulo the character lattice of
the base is the reduction of `χ` modulo `n`. -/
def toCharacter (n : ℕ) : Weight σ →+ Character σ n :=
  QuotientAddGroup.map _ _ (AddMonoidHom.compLeft (Int.castAddHom (ZMod n)) σ) <| by
    rintro _ ⟨c, rfl⟩
    exact ⟨c, funext fun _ ↦ by simp⟩

/-- The reduction modulo `n` of the class of `v` is the class of its reduction. -/
@[simp]
theorem toCharacter_mk (n : ℕ) (v : σ → ℤ) :
    toCharacter n (v : Weight σ) = QuotientAddGroup.mk fun i ↦ (v i : ZMod n) :=
  (rfl)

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
theorem exponent_weight_add (d : σ →₀ ℕ) :
    (Finsupp.weight (coordinateWeight σ) d).exponent +
        Finsupp.equivFunOnFinite.symm (fun _ ↦ Finset.univ.inf' Finset.univ_nonempty d) = d := by
  ext i
  zify
  have hinf : ((Finset.univ.inf' Finset.univ_nonempty d : ℕ) : ℤ) =
      Finset.univ.inf' Finset.univ_nonempty fun j ↦ (d j : ℤ) :=
    Finset.apply_inf'_eq_inf'_comp _ _ fun _ _ ↦ Nat.cast_min _ _
  simp [weight_coordinateWeight, DiagonalQuotient.minZeroRep_mk, hinf]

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
  conv_lhs => rw [← exponent_weight_add (χ.exponent + ψ.exponent)]
  rw [map_add, weight_exponent, weight_exponent]

/-- **Normalizing opposite weights.** The normalized exponents of `χ` and `-χ` add up to the
constant vector at the largest normalized exponent of `χ`. -/
theorem exponent_add_exponent_neg (χ : Weight σ) :
    χ.exponent + (-χ).exponent =
      Finsupp.equivFunOnFinite.symm fun _ ↦ Finset.univ.sup' Finset.univ_nonempty χ.exponent := by
  set M := Finset.univ.sup' Finset.univ_nonempty χ.exponent
  have hle (i : σ) : χ.exponent i ≤ M := Finset.le_sup' _ (Finset.mem_univ i)
  set d : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ M - χ.exponent i
  have hd : (-χ).exponent = d := by
    refine exponent_eq_iff.2 ⟨?_, ?_⟩
    · have hsum : d + χ.exponent = Finsupp.equivFunOnFinite.symm fun _ ↦ M := by
        ext i
        simp [d, Nat.sub_add_cancel (hle i)]
      have hconst : Finsupp.weight (coordinateWeight σ)
          (Finsupp.equivFunOnFinite.symm fun _ ↦ M) = 0 := by
        rw [weight_coordinateWeight, QuotientAddGroup.eq_zero_iff]
        exact ⟨M, funext fun _ ↦ by simp⟩
      rw [eq_neg_iff_add_eq_zero, ← hconst, ← hsum, map_add, weight_exponent]
    · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty χ.exponent
      exact ⟨i, by simp [d, ← hi, M]⟩
  ext i
  simp [hd, d, Nat.add_sub_cancel' (hle i)]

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

/-- **Reduction to normalized monomials.** In the block, `c X ^ d` is `c ϖ ^ (min_i d i)` times
the normalized monomial of the weight of `d`. -/
theorem mk_monomial (d : σ →₀ ℕ) (c : R) :
    (π ϖ) (monomial d c) = (c * ϖ ^ Finset.univ.inf' Finset.univ_nonempty d) •
      weightMonomial ϖ (Finsupp.weight (coordinateWeight σ) d) := by
  set k := Finset.univ.inf' Finset.univ_nonempty d
  set e := (Finsupp.weight (coordinateWeight σ) d).exponent
  have hd : (monomial d c : MvPolynomial σ R) = (∏ i : σ, X i) ^ k * monomial e c := by
    rw [prod_X_pow_eq_monomial_equivFunOnFinite_symm, monomial_mul_monomial, one_mul, add_comm,
      Weight.exponent_weight_add d]
  have he : (monomial e (c * ϖ ^ k) : MvPolynomial σ R) = C ϖ ^ k * monomial e c := by
    rw [← C_pow, C_mul_monomial, mul_comm]
  rw [weightMonomial_def, ← Ideal.Quotient.mkₐ_eq_mk R, ← map_smul, smul_monomial, smul_eq_mul,
    mul_one, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton, hd, he,
    ← sub_mul]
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
  have := (linearIndependent_mk_monomial (R := R) ϖ).comp _ (Weight.exponentEquiv σ).injective
  simpa only [Function.comp_def, Weight.coe_exponentEquiv_apply, ← weightMonomial_def] using this

/-- The normalized monomials span the block over the coefficient ring. -/
theorem span_weightMonomial : Submodule.span R (Set.range (weightMonomial (σ := σ) ϖ)) = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  clear ‹x ∈ ⊤›
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction f using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [mk_monomial]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  | add f g hf hg =>
    rw [map_add]
    exact add_mem hf hg

/-- **The weight basis.** The normalized monomials form a basis of the block over the coefficient
ring, indexed by the weights: the block is the direct sum of the weight lines. -/
noncomputable def weightBasis : Module.Basis (Weight σ) R (PolystableBlock R σ ϖ) :=
  .mk (linearIndependent_weightMonomial ϖ) (span_weightMonomial ϖ).ge

@[simp]
theorem coe_weightBasis : ⇑(weightBasis (σ := σ) ϖ) = weightMonomial ϖ :=
  Module.Basis.coe_mk _ _

/-! ### Weight lines and character summands -/

variable {ϖ}

/-- The normalized monomial of a weight lies in the character summand of its reduction. -/
theorem toRootStage_weightMonomial_mem_characterSummand (n : ℕ) (χ : Weight σ) :
    toRootStage n ϖ (weightMonomial ϖ χ) ∈ characterSummand n ϖ (Weight.toCharacter n χ) := by
  have := toRootStage_mk_monomial_mem_characterSummand (n := n) (ϖ := ϖ) χ.exponent 1
  rwa [← Weight.toCharacter_weight_coordinateWeight, Weight.weight_exponent] at this

/-- A combination of normalized monomials whose weights all reduce to `χ` lies in the character
summand of `χ`. -/
private theorem toRootStage_linearCombination_mem_characterSummand {n : ℕ} {χ : Character σ n}
    {c : Weight σ →₀ R} (hc : ∀ ψ, Weight.toCharacter n ψ ≠ χ → c ψ = 0) :
    toRootStage n ϖ (Finsupp.linearCombination R (weightMonomial ϖ) c) ∈
      characterSummand n ϖ χ := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun ψ hψ ↦ ?_
  obtain rfl : Weight.toCharacter n ψ = χ :=
    not_not.1 fun h ↦ Finsupp.mem_support_iff.1 hψ (hc ψ h)
  rw [toRootStage_smul]
  exact Submodule.smul_mem _ _ (toRootStage_weightMonomial_mem_characterSummand n ψ)

/-- **The character summands are sums of weight lines.** An element of the block lies in the
character summand of `χ` in the `n`-th root stage exactly when its coordinates in the weight basis
vanish at every weight that does not reduce to `χ`. -/
theorem mem_characterSummand_iff_weightBasis_repr {n : ℕ} {χ : Character σ n}
    {x : PolystableBlock R σ ϖ} :
    toRootStage n ϖ x ∈ characterSummand n ϖ χ ↔
      ∀ ψ : Weight σ, Weight.toCharacter n ψ ≠ χ → (weightBasis ϖ).repr x ψ = 0 := by
  classical
  refine ⟨fun hx ψ hψ ↦ ?_, fun h ↦ ?_⟩
  · -- Split `x` into its weight components reducing to `χ` and the others; the latter lie both
    -- in the summand of `χ` and in the sum of the other summands, hence vanish.
    set c := (weightBasis ϖ).repr x
    set z := Finsupp.linearCombination R (weightMonomial ϖ)
      (c.filter (Weight.toCharacter n · ≠ χ)) with hz_def
    have hy : toRootStage n ϖ (Finsupp.linearCombination R (weightMonomial ϖ)
        (c.filter (Weight.toCharacter n · = χ))) ∈ characterSummand n ϖ χ :=
      toRootStage_linearCombination_mem_characterSummand fun ψ hψ ↦ Finsupp.filter_apply_neg _ _ hψ
    have hz₁ : toRootStage n ϖ z ∈ characterSummand n ϖ χ := by
      have hx' : x = Finsupp.linearCombination R (weightMonomial ϖ)
          (c.filter (Weight.toCharacter n · = χ)) + z := by
        rw [← map_add, Finsupp.filter_add_filter_not, ← coe_weightBasis,
          (weightBasis ϖ).linearCombination_repr]
      rw [hx', map_add] at hx
      simpa using sub_mem hx hy
    have hz₂ : toRootStage n ϖ z ∈ ⨆ (ψ) (_ : ψ ≠ χ), characterSummand n ϖ ψ := by
      rw [hz_def, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
      refine Submodule.sum_mem _ fun ψ hψ ↦ ?_
      have hne : Weight.toCharacter n ψ ≠ χ := by
        by_contra hne
        exact Finsupp.mem_support_iff.1 hψ (Finsupp.filter_apply_neg _ _ (not_not.2 hne))
      rw [toRootStage_smul]
      exact Submodule.mem_iSup_of_mem _ <| Submodule.mem_iSup_of_mem hne <|
        Submodule.smul_mem _ _ (toRootStage_weightMonomial_mem_characterSummand n ψ)
    have hz : z = 0 := (toRootStage n ϖ).injective <| by
      rw [map_zero]
      exact Submodule.disjoint_def.1
        (iSupIndep_def.1 (isInternal_characterSummand n ϖ).submodule_iSupIndep χ) _ hz₁ hz₂
    have := congrArg (fun w ↦ (weightBasis ϖ).repr w ψ) hz
    simpa [z, ← coe_weightBasis, Finsupp.filter_apply, hψ] using this
  · rw [← (weightBasis ϖ).linearCombination_repr x, coe_weightBasis]
    exact toRootStage_linearCombination_mem_characterSummand h

end PolystableBlock

end TauCeti
