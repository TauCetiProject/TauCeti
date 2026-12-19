/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Regular.SMul
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.RingTheory.MvPolynomial.MultiWeightFiltration
import Mathlib.Data.Finsupp.Interval
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.ComputeDegree
import TauCeti.Analysis.Polynomial.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.HilbertFunction
import TauCeti.RingTheory.Regular.Finrank

/-!
# Multidegree Hilbert functions and Philippon's exact-sequence bound

Over a field `K`, fix a family of weights `w : κ → σ → ℕ` on the variables of `K[X]`, and let
`K[X]_{≤D}` be the polynomials of multidegree at most `D : κ → ℕ`
(`TauCeti.MvPolynomial.multiWeightFiltration`). The *Hilbert function* of an ideal `I` is

`H(I; D) = dim_K (K[X]_{≤D} + I) / I`,

the dimension of the image of the polynomials of multidegree at most `D` in `K[X] ⧸ I`
(`TauCeti.MvPolynomial.multiWeightHilbertFunction`). It is defined with `Module.finrank`, so it is
`0` by convention when this image is infinite-dimensional; when `σ` is finite and every variable
has a positive weight for some `k`, the image is finite-dimensional, and the Hilbert function is
then monotone in `D` and antitone in `I`. Under the same conditions on `σ` and `w`, the main result
is the exact-sequence bound at the heart of Philippon's upper bound for the degrees of
intersections: if `P` has multidegree at most `D` and is a nonzerodivisor modulo `I`, then for
every `T`,

`H(I + (P); D + T) + H(I; T) ≤ H(I; D + T)`

(`TauCeti.MvPolynomial.multiWeightHilbertFunction_sup_span_singleton_add_le`). Indeed the
quotient map `K[X] ⧸ I → K[X] ⧸ (I + (P))` maps the image of `K[X]_{≤D+T}` in `K[X] ⧸ I`
onto its image in `K[X] ⧸ (I + (P))`, and the kernel of this restriction contains `P` times the
image of `K[X]_{≤T}`, a copy of that image since multiplication by `P` is injective on
`K[X] ⧸ I`. This is the argument of
W00, Lemma 5.4 and Lemma 8.5, stated for arbitrary subspaces of a `K`-algebra in
`IsSMulRegular.finrank_map_sup_span_singleton_add_finrank_map_le`. Summed along a ray `C + s • D`
it gives `TauCeti.MvPolynomial.sum_multiWeightHilbertFunction_sup_span_singleton_add_le`;
comparing the leading terms of the Hilbert–Samuel polynomials in that sum is how these lemmas
bound the degree of the intersection with a hypersurface.

The Hilbert–Samuel polynomial along a ray exists for block weights, that is, when each variable
has weight at most `1` and a nonzero weight for at most one `k`: there is a polynomial
`P ∈ ℚ[X]`, integer-valued at the integers, with `H(I; t • D) = P(t)` for all large `t`
(`TauCeti.MvPolynomial.exists_hilbertPolynomial_multiWeightHilbertFunction_nsmul`). Indeed, for
such weights `K[X]_{≤(t+1)D} = (K[X]_{≤D})^(t+1)`, so `H(I; (t + 1) • D)` is the dimension of the
`(t + 1)`-st power of the image of `K[X]_{≤D}` in `K[X] ⧸ I`, which is eventually polynomial by
`Submodule.exists_hilbertPolynomial_pow`. When `σ` is finite and every variable has a positive
weight for some `k`, every such polynomial has degree at most the number of variables
(`TauCeti.MvPolynomial.degree_le_of_eventually_multiWeightHilbertFunction_nsmul_eq`), since the
monomials of multidegree at most `t • D` have all exponents at most `t` times a constant. When
`D` has positive entries, every `C` satisfies `C ≤ c • D` for some `c`, so by monotonicity
`H(I; t • D) ≤ H(I; C + t • D) ≤ H(I; (t + c) • D)`: these polynomials then have the same leading
behaviour as the polynomials `H(I; C + t • D)` from which W00 §8.2.2 reads off the normalized
multidegree `𝓗(I; D)`. Comparing leading terms in the summed exact-sequence bound is not done
here.

## Main definitions

* `TauCeti.MvPolynomial.multiWeightHilbertFunction`: the Hilbert function `H(I; D)` of an ideal.

## Main results

* `TauCeti.MvPolynomial.multiWeightHilbertFunction_sup_span_singleton_add_le`:
  `H(I + (P); D + T) + H(I; T) ≤ H(I; D + T)` for a nonzerodivisor `P` of multidegree `≤ D`.
* `TauCeti.MvPolynomial.sum_multiWeightHilbertFunction_sup_span_singleton_add_le`: its sum along
  the multidegrees `C + s • D`.
* `TauCeti.MvPolynomial.exists_hilbertPolynomial_multiWeightHilbertFunction_nsmul`: for block
  weights, `H(I; t • D)` agrees with a polynomial in `t` for all large `t`.
* `TauCeti.MvPolynomial.degree_le_of_eventually_multiWeightHilbertFunction_nsmul_eq`: such a
  polynomial has degree at most the number of variables.

## References

* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Springer (2000),
  §5.2.3, §5.2.4, Lemma 5.4, and §8.2.2, §8.2.3, Lemma 8.5 (both chapters by D. Roy).
* P. Philippon, *Lemmes de zéros dans les groupes algébriques commutatifs*, Bull. Soc. Math.
  France 114 (1986), 355–383, Lemma 3.1 and Proposition 3.3.
-/

public section

open Module

namespace TauCeti.MvPolynomial

open _root_.MvPolynomial

variable {σ κ : Type*}

variable {K : Type*} [Field K] (w : κ → σ → ℕ)

/-- The **Hilbert function** `H(I; D) = dim_K (K[X]_{≤D} + I) / I` of an ideal `I` of
`K[X]` for the multidegree defined by the weights `w`: the `Module.finrank` of the image in
`K[X] ⧸ I` of the polynomials of multidegree at most `D`. When `σ` is finite and every variable has
a positive weight for some `k`, this image is finite-dimensional and `H(I; D)` is its dimension;
otherwise the image may be infinite-dimensional, and then `H(I; D) = 0` by convention. -/
noncomputable def multiWeightHilbertFunction (I : Ideal (MvPolynomial σ K)) (D : κ → ℕ) : ℕ :=
  finrank K ((multiWeightFiltration K w D).map (Ideal.Quotient.mkₐ K I).toLinearMap)

/-- The Hilbert function is the `Module.finrank` of the image in `K[X] ⧸ I` of the polynomials of
multidegree at most `D`. -/
theorem multiWeightHilbertFunction_def (I : Ideal (MvPolynomial σ K)) (D : κ → ℕ) :
    multiWeightHilbertFunction w I D =
      finrank K ((multiWeightFiltration K w D).map (Ideal.Quotient.mkₐ K I).toLinearMap) := (rfl)

variable {w}

/-- The image of the polynomials of multidegree at most `D` in `K[X] ⧸ I` is finite-dimensional
when `σ` is finite and every variable has a positive weight for some `k`. -/
theorem finiteDimensional_map_multiWeightFiltration [Finite σ] (hw : ∀ i, ∃ k, w k i ≠ 0)
    (I : Ideal (MvPolynomial σ K)) (D : κ → ℕ) :
    FiniteDimensional K ((multiWeightFiltration K w D).map (Ideal.Quotient.mkₐ K I).toLinearMap) :=
  have := finite_multiWeightFiltration (R := K) hw D
  inferInstance

/-- The Hilbert function of the zero ideal is the dimension of the space of polynomials of
multidegree at most `D`. -/
@[simp]
theorem multiWeightHilbertFunction_bot (D : κ → ℕ) :
    multiWeightHilbertFunction w (⊥ : Ideal (MvPolynomial σ K)) D =
      finrank K (multiWeightFiltration K w D) :=
  (Submodule.equivMapOfInjective _ (fun x y h ↦ by
    simpa [Ideal.Quotient.eq, sub_eq_zero] using h) _).finrank_eq.symm

/-- The Hilbert function of the unit ideal vanishes. -/
@[simp]
theorem multiWeightHilbertFunction_top (D : κ → ℕ) :
    multiWeightHilbertFunction w (⊤ : Ideal (MvPolynomial σ K)) D = 0 := by
  have : Subsingleton (MvPolynomial σ K ⧸ (⊤ : Ideal (MvPolynomial σ K))) :=
    Ideal.Quotient.subsingleton_iff.mpr rfl
  rw [multiWeightHilbertFunction, Subsingleton.elim (Submodule.map _ _) ⊥, finrank_bot]

variable [Finite σ]

/-- The Hilbert function is monotone in the multidegree, when every variable has a positive
weight for some `k`. -/
theorem multiWeightHilbertFunction_mono (hw : ∀ i, ∃ k, w k i ≠ 0) (I : Ideal (MvPolynomial σ K)) :
    Monotone (multiWeightHilbertFunction w I) := fun _ D' h ↦
  have := finiteDimensional_map_multiWeightFiltration hw I D'
  Submodule.finrank_mono (Submodule.map_mono (multiWeightFiltration_mono h))

/-- The Hilbert function is antitone in the ideal, when every variable has a positive weight for
some `k`. -/
theorem multiWeightHilbertFunction_le_of_le (hw : ∀ i, ∃ k, w k i ≠ 0)
    {I J : Ideal (MvPolynomial σ K)} (hIJ : I ≤ J) (D : κ → ℕ) :
    multiWeightHilbertFunction w J D ≤ multiWeightHilbertFunction w I D := by
  have := finiteDimensional_map_multiWeightFiltration hw I D
  rw [multiWeightHilbertFunction, multiWeightHilbertFunction,
    ← Ideal.Quotient.factorₐ_comp_mk K hIJ, AlgHom.comp_toLinearMap, Submodule.map_comp]
  exact Submodule.finrank_map_le _ _

/-- The Hilbert function of any ideal is at most the dimension of the space of polynomials of
multidegree at most `D`, when every variable has a positive weight for some `k`. -/
theorem multiWeightHilbertFunction_le_finrank (hw : ∀ i, ∃ k, w k i ≠ 0)
    (I : Ideal (MvPolynomial σ K)) (D : κ → ℕ) :
    multiWeightHilbertFunction w I D ≤ finrank K (multiWeightFiltration K w D) :=
  multiWeightHilbertFunction_bot (K := K) (w := w) D ▸
    multiWeightHilbertFunction_le_of_le hw bot_le D

/-- **Philippon's exact-sequence bound** (W00, Lemmas 5.4 and 8.5). Suppose `σ` is finite and
every variable has a positive weight for some `k`. If `P` has multidegree at most `D` and is a
nonzerodivisor modulo `I`, then for every multidegree `T`,
`H(I + (P); D + T) + H(I; T) ≤ H(I; D + T)`. -/
theorem multiWeightHilbertFunction_sup_span_singleton_add_le (hw : ∀ i, ∃ k, w k i ≠ 0)
    {I : Ideal (MvPolynomial σ K)} {P : MvPolynomial σ K}
    (hP : IsSMulRegular (MvPolynomial σ K ⧸ I) P) {D : κ → ℕ}
    (hPD : P ∈ multiWeightFiltration K w D) (T : κ → ℕ) :
    multiWeightHilbertFunction w (I ⊔ Ideal.span {P}) (D + T) +
        multiWeightHilbertFunction w I T ≤
      multiWeightHilbertFunction w I (D + T) :=
  have := finiteDimensional_map_multiWeightFiltration hw I (D + T)
  hP.finrank_map_sup_span_singleton_add_finrank_map_le fun _ hx ↦
    SetLike.mul_mem_graded hPD hx

/-- **Philippon's exact-sequence bound, summed along a ray.** Suppose `σ` is finite and every
variable has a positive weight for some `k`. If `P` has multidegree at most `D` and is a
nonzerodivisor modulo `I`, then along the multidegrees `C + s • D`,

`∑_{s < t} H(I + (P); C + (s + 1) • D) + H(I; C) ≤ H(I; C + t • D)`.

This is the sum over `s < t` of
`TauCeti.MvPolynomial.multiWeightHilbertFunction_sup_span_singleton_add_le` at `T = C + s • D`.
When `I + (P)` has dimension one less than `I`, comparing the growth in `t` of both sides is how
W00 (proof of Lemma 5.4) bounds the normalized leading form of the Hilbert–Samuel polynomial of
`I + (P)` by that of `I`. -/
theorem sum_multiWeightHilbertFunction_sup_span_singleton_add_le (hw : ∀ i, ∃ k, w k i ≠ 0)
    {I : Ideal (MvPolynomial σ K)} {P : MvPolynomial σ K}
    (hP : IsSMulRegular (MvPolynomial σ K ⧸ I) P) {D : κ → ℕ}
    (hPD : P ∈ multiWeightFiltration K w D) (C : κ → ℕ) (t : ℕ) :
    ∑ s ∈ Finset.range t, multiWeightHilbertFunction w (I ⊔ Ideal.span {P}) (C + (s + 1) • D) +
        multiWeightHilbertFunction w I C ≤
      multiWeightHilbertFunction w I (C + t • D) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := multiWeightHilbertFunction_sup_span_singleton_add_le hw hP hPD (C + t • D)
    rw [show D + (C + t • D) = C + (t + 1) • D by rw [add_smul, one_smul]; abel] at h
    rw [Finset.sum_range_succ]
    omega

section HilbertPolynomial

open Filter

omit [Finite σ] in
/-- **The Hilbert–Samuel polynomial along a ray.** For block weights (each variable has weight at
most `1`, and a nonzero weight for at most one `k`), the Hilbert function `H(I; t • D)` agrees
with a polynomial `P ∈ ℚ[X]` in `t` for all large `t`, and `P` takes integer values at the
integers. Its degree is bounded by
`TauCeti.MvPolynomial.degree_le_of_eventually_multiWeightHilbertFunction_nsmul_eq`. -/
theorem exists_hilbertPolynomial_multiWeightHilbertFunction_nsmul (hw₁ : ∀ k i, w k i ≤ 1)
    (hw : ∀ i, ∃ k, ∀ k', k' ≠ k → w k' i = 0) (I : Ideal (MvPolynomial σ K)) (D : κ → ℕ) :
    ∃ P : Polynomial ℚ, (∀ z : ℤ, ∃ m : ℤ, P.eval (z : ℚ) = m) ∧
      ∀ᶠ t : ℕ in atTop, (multiWeightHilbertFunction w I (t • D) : ℚ) = P.eval (t : ℚ) := by
  -- The image `V` of the polynomials of multidegree at most `D` in `K[X] ⧸ I`: its powers are the
  -- images of the polynomials of multidegree at most `t • D`, for `t ≥ 1`.
  set V := (multiWeightFiltration K w D).map (Ideal.Quotient.mkₐ K I).toLinearMap
  have hV (t : ℕ) : multiWeightHilbertFunction w I ((t + 1) • D) = finrank K ↥(V ^ (t + 1)) := by
    rw [multiWeightHilbertFunction_def, multiWeightFiltration_succ_nsmul K hw₁ hw,
      Submodule.map_pow]
  by_cases hfin : FiniteDimensional K V
  · obtain ⟨P, -, hint, hP⟩ := V.exists_hilbertPolynomial_pow
    refine ⟨P, hint, (hP.and (eventually_ge_atTop 1)).mono fun t ⟨ht, h1⟩ ↦ ?_⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' h1
    rw [hV, ht]
  · -- Otherwise every power `V ^ (t + 1)` contains `V`, since `1 ∈ V`, so it is
    -- infinite-dimensional and has `finrank` zero.
    refine ⟨0, fun _ ↦ ⟨0, by simp⟩, (eventually_ge_atTop 1).mono fun t h1 ↦ ?_⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' h1
    have h1V : 1 ≤ V := Submodule.one_le.2
      ⟨1, by simpa using C_mem_multiWeightFiltration (w := w) (1 : K) D, by simp⟩
    have hle : V ≤ V ^ (t + 1) := le_self_pow h1V t.succ_ne_zero
    rw [hV, finrank_of_infinite_dimensional fun h ↦ hfin (Submodule.finiteDimensional_of_le hle),
      Nat.cast_zero, Polynomial.eval_zero]

/-- **The degree of the Hilbert–Samuel polynomial along a ray.** Suppose `σ` is finite and every
variable has a positive weight for some `k`. A polynomial `P ∈ ℚ[X]` with `H(I; t • D) = P(t)`
for all large `t` has degree at most the number of variables. -/
theorem degree_le_of_eventually_multiWeightHilbertFunction_nsmul_eq
    (hw : ∀ i, ∃ k, w k i ≠ 0) (I : Ideal (MvPolynomial σ K)) (D : κ → ℕ) {P : Polynomial ℚ}
    (hP : ∀ᶠ t : ℕ in atTop, (multiWeightHilbertFunction w I (t • D) : ℚ) = P.eval (t : ℚ)) :
    P.degree ≤ Nat.card σ := by
  classical
  have := Fintype.ofFinite σ
  choose k hk using hw
  set M := ∑ i, D (k i)
  -- The monomials of multidegree at most `t • D` have every exponent at most `t * M`.
  have hbound (t : ℕ) : multiWeightHilbertFunction w I (t • D) ≤ (t * M + 1) ^ Nat.card σ := by
    let f : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ ↦ t * M
    have hle :
        multiWeightFiltration K w (t • D) ≤ restrictSupport K (Finset.Iic f : Set (σ →₀ ℕ)) := by
      rw [multiWeightFiltration_eq_restrictSupport]
      refine restrictSupport_mono K fun u hu ↦ Finset.mem_coe.2 (Finset.mem_Iic.2 fun i ↦ ?_)
      calc u i ≤ Finsupp.weight (w (k i)) u := Finsupp.le_weight _ (hk i) u
        _ ≤ t * D (k i) := by simpa using hu (k i)
        _ ≤ t * M := Nat.mul_le_mul_left _
          (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (D (k j))) (Finset.mem_univ i))
    have : Module.Finite K (restrictSupport K (Finset.Iic f : Set (σ →₀ ℕ))) :=
      .of_basis (basisRestrictSupport K _)
    calc multiWeightHilbertFunction w I (t • D) ≤ finrank K (multiWeightFiltration K w (t • D)) :=
          multiWeightHilbertFunction_le_finrank (fun i ↦ ⟨k i, hk i⟩) I _
      _ ≤ finrank K (restrictSupport K (Finset.Iic f : Set (σ →₀ ℕ))) :=
          Submodule.finrank_mono hle
      _ = (Finset.Iic f).card := by
          rw [finrank_eq_card_basis (basisRestrictSupport K _)]
          simp
      _ = ∏ i ∈ f.support, (Finset.Iic (f i)).card := Finsupp.card_Iic f
      _ ≤ ∏ i, (Finset.Iic (f i)).card :=
          Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _) fun _ _ _ ↦ by simp
      _ = (t * M + 1) ^ Nat.card σ := by simp [f, Nat.card_eq_fintype_card]
  -- Compare `P` with `(M X + 1) ^ n`, which has degree at most `n = Nat.card σ`.
  let Q : Polynomial ℚ := (Polynomial.C (M : ℚ) * Polynomial.X + 1) ^ Nat.card σ
  have hQ : Q.degree ≤ Nat.card σ := Polynomial.degree_le_of_natDegree_le
    ((Polynomial.natDegree_pow_le_of_le _ (by compute_degree!)).trans (mul_one _).le)
  refine (Polynomial.degree_le_of_eventually_norm_eval_natCast_le (hP.mono fun t ht ↦ ?_)).trans hQ
  rw [← ht, ← Rat.norm_cast_real, ← Rat.norm_cast_real]
  simp only [Q, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one]
  push_cast
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact_mod_cast (hbound t).trans_eq (by ring)

end HilbertPolynomial

end TauCeti.MvPolynomial
