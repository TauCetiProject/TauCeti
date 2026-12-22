/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import TauCeti.RingTheory.MvPolynomial.Ideal.HilbertFunction
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Projection
import TauCeti.Algebra.Polynomial.Taylor
import TauCeti.Data.Finsupp.Multiset
import TauCeti.Data.Finsupp.Weight
import TauCeti.RingTheory.Derivation.DerivativeMonomial
import TauCeti.Topology.Algebra.Order.Polynomial

/-!
# Wüstholz's lower bound for multidegree Hilbert functions

Over a field `K` of characteristic zero, let `I` and `J` be ideals of `K[X]` and let
`δ₁, …, δ_ℓ` be derivations of `K[X]`. Suppose that every element of `I` *vanishes to order
`> S₀` on `J` along the `δ_i`*: every product of at most `S₀` of the derivations `δ_i` maps `I`
into `J`. Suppose moreover that `J` contains polynomials `Q₁, …, Q_ℓ` of multidegree at most `C`
forming a dual family for the `δ_i` modulo `J`, that is `δ_i Q_j ≡ δ_{ij} mod J`. Then for every
multidegree `T`,

`binom(S₀ + ℓ, ℓ) · H(J; T) ≤ H(I; T + S₀ C)`

(`TauCeti.MvPolynomial.choose_mul_multiWeightHilbertFunction_le`). This is inequality (8.20) in
the proof of W00, Theorem 8.18 (Wüstholz's lemma): if `E` is a complement in `K[X]_{≤T}` of the
polynomials lying in `J`, the products `P Q^m` with `P ∈ E` and `m` a monomial of degree at most
`S₀` in the `Q_j` have multidegree at most `T + S₀ C` and are linearly independent modulo `I`
(`Derivation.card_mul_finrank_le_finrank_map`); there are `binom(S₀ + ℓ, ℓ)` such monomials
(`Finsupp.card_degree_le_eq_choose`, read through `Finsupp.toMultiset`).

Along a ray `t • D` with `C = c • D`, the shift by `S₀ C` does not change the leading behaviour of
the Hilbert–Samuel polynomials, so for block weights their normalized coefficients compare: if the
Hilbert–Samuel polynomial `f` of `I` along `t • D` has degree at most `r`, so does the one `g` of
`J`, and `binom(S₀ + ℓ, ℓ) g_r ≤ f_r`
(`TauCeti.MvPolynomial.natDegree_multiWeightHilbertPolynomial_le_of_derivation`,
`TauCeti.MvPolynomial.choose_mul_coeff_multiWeightHilbertPolynomial_le`). When the zero sets of `I`
and `J` both have dimension `r`, this is W00, Theorem 8.18,
`binom(S₀ + ℓ, ℓ) 𝓗(J; D) ≤ 𝓗(I; D)`. In W00, `J` is the ideal of a finite union of translates of
an algebraic subgroup `G*` of `𝔾ₐ^{d₀} × 𝔾ₘ^{d₁}` (realized in a polynomial ring by an auxiliary
set of variables for the inverses of the torus coordinates), the `δ_i` are invariant derivations
along directions of a subspace `W` independent modulo the tangent space of `G*`, and the dual
family `Q_j` is that of W00, Lemma 8.15; then `ℓ = dim (W + T_e G*) / T_e G*`. Those
group-theoretic inputs are not treated here.

## Main results

* `TauCeti.MvPolynomial.choose_mul_multiWeightHilbertFunction_le`: W00, inequality (8.20).
* `TauCeti.MvPolynomial.natDegree_multiWeightHilbertPolynomial_le_of_derivation`,
  `TauCeti.MvPolynomial.choose_mul_coeff_multiWeightHilbertPolynomial_le`: the comparison of the
  Hilbert–Samuel polynomials along a ray, W00, Theorem 8.18.

## References

* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Springer (2000),
  §8.3.3, Theorem 8.18 and its proof (chapter by D. Roy).
* G. Wüstholz, *Multiplicity estimates on group varieties*, Ann. of Math. (2) 129 (1989),
  471–500.
-/

public section

open Module Filter

namespace TauCeti.MvPolynomial

open _root_.MvPolynomial

variable {σ κ ι K : Type*} [Field K] [CharZero K] {w : κ → σ → ℕ}

variable [Fintype ι] [DecidableEq ι] [Finite σ]

/-- **Wüstholz's dimension count** (W00, inequality (8.20) in the proof of Theorem 8.18). Suppose
`σ` is finite and every variable has a positive weight for some `k`. Let `δ_i` be `K`-derivations
of `K[X]`, over a field `K` of characteristic zero, and let `Q_j ∈ J` have multidegree at most `C`
and satisfy `δ_i Q_j ≡ δ_{ij} mod J`. If every product of at most `S₀` of the derivations `δ_i`
maps the ideal `I` into `J`, then for every multidegree `T`,
`binom(S₀ + ℓ, ℓ) · H(J; T) ≤ H(I; T + S₀ C)`, where `ℓ` is the number of derivations. -/
theorem choose_mul_multiWeightHilbertFunction_le (hw : ∀ i, ∃ k, w k i ≠ 0)
    (δ : ι → Derivation K (MvPolynomial σ K) (MvPolynomial σ K))
    {I J : Ideal (MvPolynomial σ K)} {Q : ι → MvPolynomial σ K} (hQ : ∀ j, Q j ∈ J)
    (hδQ : ∀ i j, δ i (Q j) - (if i = j then 1 else 0) ∈ J) {C : κ → ℕ}
    (hQC : ∀ j, Q j ∈ multiWeightFiltration K w C) {S₀ : ℕ}
    (hI : ∀ l : List ι, l.length ≤ S₀ → ∀ x ∈ I,
      (l.map fun i ↦ (δ i : Module.End K (MvPolynomial σ K))).prod x ∈ J)
    (T : κ → ℕ) :
    (S₀ + Fintype.card ι).choose (Fintype.card ι) * multiWeightHilbertFunction w J T ≤
      multiWeightHilbertFunction w I (T + S₀ • C) := by
  -- a complement `E` in `K[X]_{≤T}` of the polynomials lying in `J`
  set F := multiWeightFiltration K w T
  let φ : F →ₗ[K] MvPolynomial σ K ⧸ J := (Ideal.Quotient.mkₐ K J).toLinearMap ∘ₗ F.subtype
  obtain ⟨E', hE'⟩ := (LinearMap.ker φ).exists_isCompl
  have hE'rank : finrank K E' = multiWeightHilbertFunction w J T := by
    rw [multiWeightHilbertFunction_def, ← (Submodule.quotientEquivOfIsCompl _ _ hE').finrank_eq,
      φ.quotKerEquivRange.finrank_eq, LinearMap.range_comp, Submodule.range_subtype]
  have hErank : finrank K (E'.map F.subtype) = finrank K E' :=
    (Submodule.equivMapOfInjective _ F.injective_subtype E').finrank_eq.symm
  have hEJ : Disjoint (E'.map F.subtype) (J.restrictScalars K) := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨y, hy, rfl⟩ hJ
    have hker : y ∈ LinearMap.ker φ := by
      simpa [φ, Ideal.Quotient.eq_zero_iff_mem] using hJ
    simp [Submodule.disjoint_def.mp hE'.disjoint y hker hy]
  -- the monomials `Q^m` with `|m| ≤ S₀`, indexed by the exponent vectors of degree at most `S₀`
  let 𝒜 : Finset (Multiset ι) :=
    (Finset.univ : Finset {s : ι →₀ ℕ // s.degree ≤ S₀}).image fun s ↦ s.val.toMultiset
  have h𝒜 (m : Multiset ι) (hm : m ∈ 𝒜) : Multiset.card m ≤ S₀ := by
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hm
    simpa only [Finsupp.card_toMultiset_eq_degree] using s.property
  have h𝒜card : 𝒜.card = (S₀ + Fintype.card ι).choose (Fintype.card ι) := by
    have hinj : Function.Injective fun s : {s : ι →₀ ℕ // s.degree ≤ S₀} ↦ s.val.toMultiset :=
      (Function.LeftInverse.injective Finsupp.toMultiset_toFinsupp).comp Subtype.val_injective
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ← Nat.card_eq_fintype_card,
      Finsupp.card_degree_le_eq_choose]
  have := finiteDimensional_map_multiWeightFiltration hw I (T + S₀ • C)
  rw [← h𝒜card, ← hE'rank, ← hErank, multiWeightHilbertFunction_def]
  refine Derivation.card_mul_finrank_le_finrank_map δ hQ hδQ hI hEJ h𝒜 ?_
  rintro m hm _ ⟨y, -, rfl⟩
  -- `Q^m` has multidegree at most `|m| C ≤ S₀ C`
  obtain ⟨l, rfl⟩ : ∃ l : List ι, (l : Multiset ι) = m := Quot.exists_rep m
  have hQm := SetLike.list_prod_map_mem_graded l (fun _ ↦ C) Q fun j _ ↦ hQC j
  rw [List.map_const', List.sum_replicate] at hQm
  rw [Multiset.map_coe, Multiset.prod_coe]
  refine SetLike.mul_mem_graded y.property (multiWeightFiltration_mono (fun k ↦ ?_) hQm)
  simpa only [Pi.smul_apply, smul_eq_mul, Multiset.coe_card] using
    Nat.mul_le_mul_right (C k) (h𝒜 _ hm)

/-- W00, inequality (8.20), read on the Hilbert–Samuel polynomials `f` of `I` and `g` of `J` along
the ray `t • D`, for block weights and a dual family of multidegree at most `c • D`: for all large
`n`, `binom(S₀ + ℓ, ℓ) g(n)` is nonnegative and at most `f(n + S₀ c)`. -/
private theorem eventually_choose_mul_eval_multiWeightHilbertPolynomial_le
    (hw₁ : ∀ k i, w k i ≤ 1) (hw : ∀ i, ∃ k, ∀ k', k' ≠ k → w k' i = 0)
    (hpos : ∀ i, ∃ k, w k i ≠ 0) (δ : ι → Derivation K (MvPolynomial σ K) (MvPolynomial σ K))
    {I J : Ideal (MvPolynomial σ K)} {Q : ι → MvPolynomial σ K} (hQ : ∀ j, Q j ∈ J)
    (hδQ : ∀ i j, δ i (Q j) - (if i = j then 1 else 0) ∈ J) {D : κ → ℕ} {c : ℕ}
    (hQD : ∀ j, Q j ∈ multiWeightFiltration K w (c • D)) {S₀ : ℕ}
    (hI : ∀ l : List ι, l.length ≤ S₀ → ∀ x ∈ I,
      (l.map fun i ↦ (δ i : Module.End K (MvPolynomial σ K))).prod x ∈ J) :
    (∀ᶠ n : ℕ in atTop, 0 ≤ (Polynomial.C ((S₀ + Fintype.card ι).choose (Fintype.card ι) : ℚ) *
        multiWeightHilbertPolynomial w J D).eval (n : ℚ)) ∧
      ∀ᶠ n : ℕ in atTop,
        (Polynomial.C ((S₀ + Fintype.card ι).choose (Fintype.card ι) : ℚ) *
            multiWeightHilbertPolynomial w J D).eval (n : ℚ) ≤
          (Polynomial.taylor ((S₀ * c : ℕ) : ℚ) (multiWeightHilbertPolynomial w I D)).eval
            (n : ℚ) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [eventually_multiWeightHilbertFunction_nsmul_eq hw₁ hw J D] with n hn
    rw [Polynomial.eval_C_mul, ← hn]
    positivity
  · filter_upwards [eventually_multiWeightHilbertFunction_nsmul_eq hw₁ hw J D,
      tendsto_add_atTop_nat (S₀ * c) |>.eventually
        (eventually_multiWeightHilbertFunction_nsmul_eq hw₁ hw I D)] with n hJ hI'
    rw [Polynomial.eval_C_mul, Polynomial.taylor_eval, ← hJ, ← Nat.cast_add, ← hI', add_smul,
      mul_smul]
    exact_mod_cast choose_mul_multiWeightHilbertFunction_le hpos δ hQ hδQ hQD hI (n • D)

omit [Fintype ι] in
/-- **Wüstholz's lemma, degree part** (W00, Theorem 8.18). Suppose `σ` is finite and the weights
are block weights in which every variable has a positive weight. Let `δ_i` be `K`-derivations of
`K[X]`, over a field `K` of characteristic zero, and let `Q_j ∈ J` have multidegree at most `c • D`
and satisfy `δ_i Q_j ≡ δ_{ij} mod J`. If every product of at most `S₀` of the derivations `δ_i`
maps the ideal `I` into `J`, and the Hilbert–Samuel polynomial of `I` along the ray `t • D` has
degree at most `r`, so does that of `J`. -/
theorem natDegree_multiWeightHilbertPolynomial_le_of_derivation [Finite ι] (hw₁ : ∀ k i, w k i ≤ 1)
    (hw : ∀ i, ∃ k, ∀ k', k' ≠ k → w k' i = 0) (hpos : ∀ i, ∃ k, w k i ≠ 0)
    (δ : ι → Derivation K (MvPolynomial σ K) (MvPolynomial σ K))
    {I J : Ideal (MvPolynomial σ K)} {Q : ι → MvPolynomial σ K} (hQ : ∀ j, Q j ∈ J)
    (hδQ : ∀ i j, δ i (Q j) - (if i = j then 1 else 0) ∈ J) {D : κ → ℕ} {c : ℕ}
    (hQD : ∀ j, Q j ∈ multiWeightFiltration K w (c • D)) {S₀ : ℕ}
    (hI : ∀ l : List ι, l.length ≤ S₀ → ∀ x ∈ I,
      (l.map fun i ↦ (δ i : Module.End K (MvPolynomial σ K))).prod x ∈ J) {r : ℕ}
    (hr : (multiWeightHilbertPolynomial w I D).natDegree ≤ r) :
    (multiWeightHilbertPolynomial w J D).natDegree ≤ r := by
  have := Fintype.ofFinite ι
  have hN : ((S₀ + Fintype.card ι).choose (Fintype.card ι) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_left _ _)).ne'
  rw [← Polynomial.natDegree_C_mul hN]
  obtain ⟨h₀, h⟩ :=
    eventually_choose_mul_eval_multiWeightHilbertPolynomial_le hw₁ hw hpos δ hQ hδQ hQD hI
  exact Polynomial.natDegree_le_of_eventually_eval_le
    ((Polynomial.natDegree_taylor _ _).trans_le hr) h₀ h

/-- **Wüstholz's lemma** (W00, Theorem 8.18). Suppose `σ` is finite and the weights are block
weights in which every variable has a positive weight. Let `δ_i` be `K`-derivations of `K[X]`, over
a field `K` of characteristic zero, and let `Q_j ∈ J` have multidegree at most `c • D` and satisfy
`δ_i Q_j ≡ δ_{ij} mod J`. If every product of at most `S₀` of the derivations `δ_i` maps the ideal
`I` into `J`, and the Hilbert–Samuel polynomial `f` of `I` along the ray `t • D` has degree at most
`r`, then the Hilbert–Samuel polynomial `g` of `J` satisfies `binom(S₀ + ℓ, ℓ) g_r ≤ f_r`, where
`ℓ` is the number of derivations. When `f` and `g` both have degree `r`, this compares their
normalized leading coefficients: `binom(S₀ + ℓ, ℓ) 𝓗(J; D) ≤ 𝓗(I; D)`. -/
theorem choose_mul_coeff_multiWeightHilbertPolynomial_le (hw₁ : ∀ k i, w k i ≤ 1)
    (hw : ∀ i, ∃ k, ∀ k', k' ≠ k → w k' i = 0) (hpos : ∀ i, ∃ k, w k i ≠ 0)
    (δ : ι → Derivation K (MvPolynomial σ K) (MvPolynomial σ K))
    {I J : Ideal (MvPolynomial σ K)} {Q : ι → MvPolynomial σ K} (hQ : ∀ j, Q j ∈ J)
    (hδQ : ∀ i j, δ i (Q j) - (if i = j then 1 else 0) ∈ J) {D : κ → ℕ} {c : ℕ}
    (hQD : ∀ j, Q j ∈ multiWeightFiltration K w (c • D)) {S₀ : ℕ}
    (hI : ∀ l : List ι, l.length ≤ S₀ → ∀ x ∈ I,
      (l.map fun i ↦ (δ i : Module.End K (MvPolynomial σ K))).prod x ∈ J) {r : ℕ}
    (hr : (multiWeightHilbertPolynomial w I D).natDegree ≤ r) :
    ((S₀ + Fintype.card ι).choose (Fintype.card ι) : ℚ) *
        (multiWeightHilbertPolynomial w J D).coeff r ≤
      (multiWeightHilbertPolynomial w I D).coeff r := by
  rw [← Polynomial.coeff_C_mul, ← Polynomial.coeff_taylor_eq_coeff_of_natDegree_le hr
    ((S₀ * c : ℕ) : ℚ)]
  obtain ⟨h₀, h⟩ :=
    eventually_choose_mul_eval_multiWeightHilbertPolynomial_le hw₁ hw hpos δ hQ hδQ hQD hI
  exact Polynomial.coeff_le_of_eventually_eval_le
    ((Polynomial.natDegree_taylor _ _).trans_le hr) h₀ h

end TauCeti.MvPolynomial
