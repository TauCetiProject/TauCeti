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
public import TauCeti.RingTheory.Regular.RegularSequence
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.ComputeDegree
import TauCeti.Algebra.Polynomial.Roots
import TauCeti.Algebra.Polynomial.Taylor
import TauCeti.Data.Finsupp.Weight
import TauCeti.LinearAlgebra.Dimension.Intersection
import TauCeti.RingTheory.MvPolynomial.Homogeneous.HilbertFunction
import TauCeti.RingTheory.Regular.Finrank
import TauCeti.Topology.Algebra.Order.Polynomial

/-!
# Multidegree Hilbert functions and Philippon's upper bound

Over a field `K`, fix a family of weights `w : κ → σ → ℕ` on the variables of `K[X]`, and let
`K[X]_{≤D}` be the polynomials of multidegree at most `D : κ → ℕ`
(`TauCeti.MvPolynomial.multiWeightFiltration`). The *Hilbert function* of an ideal `I` is

`H(I; D) = dim_K (K[X]_{≤D} + I) / I`,

the dimension of the image of the polynomials of multidegree at most `D` in `K[X] ⧸ I`
(`TauCeti.MvPolynomial.multiWeightHilbertFunction`). It is defined with `Module.finrank`, so it is
`0` by convention when this image is infinite-dimensional; when `σ` is finite and every variable
has a positive weight for some `k`, the image is finite-dimensional, and the Hilbert function is
then monotone in `D` and antitone in `I`. Under the same conditions on `σ` and `w`, the basic
estimate is the exact-sequence bound at the heart of Philippon's upper bound for the degrees of
intersections, the main result of this file (stated at the end of this overview): if `P` has
multidegree at most `D` and is a nonzerodivisor modulo `I`, then for every `T`,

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
multidegree `𝓗(I; D)`.

This polynomial is unique, and is named `TauCeti.MvPolynomial.multiWeightHilbertPolynomial`
(`0` by convention when it does not exist). The comparisons of leading terms in the exact-sequence
bound below are the leading-term step of W00, Lemma 5.4; the bound for the intersection with a
hypersurface itself is not obtained here. Let `P` have multidegree at most `c • D` and be a
nonzerodivisor modulo `I`, and let `f` and `g` be the Hilbert–Samuel polynomials of `I` and
`I + (P)` along `t • D`. Taking `T = n • D` in the exact-sequence bound gives
`g(n + c) + f(n) ≤ f(n + c)` for all large `n`, so `g` is eventually at most a forward difference of
`f`. Hence, if `f` has degree at most `r + 1`, then `g` has degree at most `r`, and
`r! g_r ≤ c (r + 1)! f_{r+1}`. In particular `g = 0` or `deg g < deg f`: cutting by a
nonzerodivisor lowers the degree of the Hilbert–Samuel polynomial, and when `c = 1` and
`deg g = deg f - 1` the normalized leading coefficient does not increase. The polynomial
comparisons are
`Polynomial.coeff_le_of_eventually_eval_add_le` and
`Polynomial.eq_zero_or_natDegree_lt_of_eventually_eval_add_le`.

Iterating along a weakly regular sequence `P₁, …, Pₖ` on `K[X] ⧸ I` of polynomials of multidegree
at most `c • D`, the Hilbert–Samuel polynomial `g` of `I + (P₁, …, Pₖ)` has degree at most `r`
and `r! g_r ≤ cᵏ (r + k)! f_{r+k}` whenever `deg f ≤ r + k`. Enlarging the ideal only lowers the
Hilbert function, so these bounds pass to every ideal containing `I + (P₁, …, Pₖ)` (W00,
Exercise 8.3). Philippon's upper bound (W00, Theorem 8.4) follows when `K` is infinite: for a
subspace `F` of polynomials of multidegree at most `c • D`, the sequence `Pᵢ` can be chosen in `F`
so that it cannot be prolonged, that is, `I + (F)` lies in an associated prime of
`K[X] ⧸ (I + (P₁, …, Pₖ))` when it is proper, and the bounds then hold for `I + (F)`. In W00 `I` is
a complete intersection, so `I + (P₁, …, Pₖ)` is unmixed and `k` is the difference of the ranks of
`I + (F)` and `I`; that step uses dimension theory and is taken in
`TauCeti.RingTheory.MvPolynomial.Ideal.Philippon`, which bounds `g` in terms of
`dim K[X] ⧸ (I + (F))`.

For finitely many ideals `J i`, reduction modulo the `J i` embeds the image of `K[X]_{≤T}`
modulo `⨅ i, J i` into the product of its images modulo the `J i`, so
`H(⨅ i, J i; T) ≤ ∑ i, H(J i; T)` with no further hypotheses. Now suppose `σ` is finite and every
variable has a positive weight for some `k`, so that these images are finite-dimensional. If the
`J i` are pairwise comaximal, Chinese remainder elements of multidegree at most `C` show that every
family of images is reached from `K[X]_{≤T+C}`, so `∑ i, H(J i; T) ≤ H(⨅ i, J i; T + C)`. If
moreover the weights are block weights, then the Hilbert–Samuel polynomial of `⨅ i, J i` along
`t • D` has the degree of `∑ i, f_{J i}` for arbitrary ideals and `D`, since also
`H(J i; T) ≤ H(⨅ i, J i; T)`; and, when `κ` is finite, the `J i` are pairwise comaximal and `D`
has positive entries, it has the leading coefficient of `∑ i, f_{J i}`. This is the step from one
coset to a finite union of cosets in W00, Lemma 5.10.

## Main definitions

* `TauCeti.MvPolynomial.multiWeightHilbertFunction`: the Hilbert function `H(I; D)` of an ideal.
* `TauCeti.MvPolynomial.multiWeightHilbertPolynomial`: the Hilbert–Samuel polynomial of `I` along
  the ray `t • D`.

## Main results

* `TauCeti.MvPolynomial.multiWeightHilbertFunction_comap`: the Hilbert function of a preimage
  along an algebra map preserving the filtrations.
* `TauCeti.MvPolynomial.multiWeightHilbertFunction_iInf_le_sum`,
  `TauCeti.MvPolynomial.exists_sum_multiWeightHilbertFunction_le_iInf`: the Hilbert function of an
  intersection of finitely many ideals is at most the sum of theirs and, for finite `σ`, weights in
  which every variable has a positive weight, and pairwise comaximal ideals, at least that sum up to
  a bounded shift of the multidegree.
* `TauCeti.MvPolynomial.natDegree_multiWeightHilbertPolynomial_iInf`,
  `TauCeti.MvPolynomial.leadingCoeff_multiWeightHilbertPolynomial_iInf`: hence, for finite `σ` and
  block weights in which every variable has a positive weight, the Hilbert–Samuel polynomial of the
  intersection has the degree of the sum of theirs and, for finite `κ`, pairwise comaximal ideals
  and `D` with positive entries, its leading coefficient.
* `TauCeti.MvPolynomial.multiWeightHilbertFunction_sup_span_singleton_add_le`:
  `H(I + (P); D + T) + H(I; T) ≤ H(I; D + T)` for a nonzerodivisor `P` of multidegree `≤ D`.
* `TauCeti.MvPolynomial.sum_multiWeightHilbertFunction_sup_span_singleton_add_le`: its sum along
  the multidegrees `C + s • D`.
* `TauCeti.MvPolynomial.exists_hilbertPolynomial_multiWeightHilbertFunction_nsmul`: for block
  weights, `H(I; t • D)` agrees with a polynomial in `t` for all large `t`.
* `TauCeti.MvPolynomial.degree_le_of_eventually_multiWeightHilbertFunction_nsmul_eq`: such a
  polynomial has degree at most the number of variables.
* `TauCeti.MvPolynomial.multiWeightHilbertPolynomial_eq_of_eventually`,
  `TauCeti.MvPolynomial.eventually_multiWeightHilbertFunction_nsmul_eq`: uniqueness of the
  Hilbert–Samuel polynomial along a ray, and its agreement with `H(I; t • D)` for block weights.
* `TauCeti.MvPolynomial.eventually_multiWeightHilbertFunction_nsmul_eq_of_exists`,
  `TauCeti.MvPolynomial.multiWeightHilbertPolynomial_of_not_exists`: its characterization for
  arbitrary weights, as the eventual polynomial whenever one exists and `0` otherwise.
* `TauCeti.MvPolynomial.natDegree_multiWeightHilbertPolynomial_sup_span_singleton_le`,
  `TauCeti.MvPolynomial.factorial_mul_coeff_multiWeightHilbertPolynomial_sup_span_singleton_le`:
  for a nonzerodivisor `P` of multidegree at most `c • D`, if `deg f ≤ r + 1`, then `deg g ≤ r` and
  `r! g_r ≤ c (r + 1)! f_{r+1}`.
* `TauCeti.MvPolynomial.multiWeightHilbertPolynomial_sup_span_singleton_eq_zero_or_natDegree_lt`:
  `g = 0` or `deg g < deg f`.
* `TauCeti.MvPolynomial.natDegree_multiWeightHilbertPolynomial_le_of_mul_le`,
  `TauCeti.MvPolynomial.mul_coeff_multiWeightHilbertPolynomial_le_of_mul_le`: a shifted bound
  `a H(J; T) ≤ H(I; T + c • D)` with `a > 0` gives the degree bound along the ray and
  `a (f_J)_r ≤ (f_I)_r` when `deg f_I ≤ r`.
* `TauCeti.MvPolynomial.natDegree_multiWeightHilbertPolynomial_le_of_le`,
  `TauCeti.MvPolynomial.coeff_multiWeightHilbertPolynomial_le_of_le`: for `I ≤ J` and
  `deg f_I ≤ r`, `deg f_J ≤ r` and `(f_J)_r ≤ (f_I)_r`.
* `TauCeti.MvPolynomial.natDegree_multiWeightHilbertPolynomial_sup_ofList_le`,
  `TauCeti.MvPolynomial.factorial_mul_coeff_multiWeightHilbertPolynomial_sup_ofList_le`: along a
  weakly regular sequence of length `k` in multidegree `≤ c • D`, if `deg f ≤ r + k`, then
  `deg g ≤ r` and `r! g_r ≤ cᵏ (r + k)! f_{r+k}`.
* `TauCeti.MvPolynomial.natDegree_multiWeightHilbertPolynomial_ofList_le`: for `D` with positive
  entries, the Hilbert–Samuel polynomial of an ideal generated by a weakly regular sequence of
  length `s` has degree at most `n - s`.
* `TauCeti.MvPolynomial.exists_isWeaklyRegular_multiWeightHilbertPolynomial_sup_span_le`:
  Philippon's upper bound for `I + (F)` over an infinite field.

## References

* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Springer (2000),
  §5.2.3, §5.2.4, Lemmas 5.4 and 5.10, and §8.2.2, §8.2.3, Lemma 8.5, Theorem 8.4, Exercise 8.3
  (both chapters by D. Roy).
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

/-- **Hilbert functions under a change of rings.** Let `Ψ : K[X] → K[Y]` be a `K`-algebra map
taking the polynomials of multidegree at most `D` for the weights `w` onto those of multidegree at
most `D` for the weights `w'`. Then the preimage of an ideal `J` of `K[Y]` has the same Hilbert
function at `D` as `J`. -/
theorem multiWeightHilbertFunction_comap {τ : Type*} {w' : κ → τ → ℕ}
    (Ψ : MvPolynomial σ K →ₐ[K] MvPolynomial τ K) (J : Ideal (MvPolynomial τ K)) {D : κ → ℕ}
    (hΨ : (multiWeightFiltration K w D).map Ψ.toLinearMap = multiWeightFiltration K w' D) :
    multiWeightHilbertFunction w (J.comap (Ψ : MvPolynomial σ K →+* MvPolynomial τ K)) D =
      multiWeightHilbertFunction w' J D := by
  -- `Ψ` induces an injective map of quotients, which carries the image of the filtration of `K[X]`
  -- onto that of `K[Y]`.
  rw [multiWeightHilbertFunction, multiWeightHilbertFunction, ← hΨ, ← Submodule.map_comp,
    ← AlgHom.comp_toLinearMap, ← Ideal.quotient_map_comp_mkₐ J Ψ le_rfl, AlgHom.comp_toLinearMap,
    Submodule.map_comp]
  exact (Submodule.equivMapOfInjective _ Ideal.quotientMap_injective _).finrank_eq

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

omit [Finite σ] in
/-- Reduction modulo each of the ideals `J i` is injective on the quotient by `⨅ i, J i`. -/
private theorem injective_pi_factorₐ_iInf {ι : Type*} (J : ι → Ideal (MvPolynomial σ K)) :
    Function.Injective (LinearMap.pi fun i ↦ (Ideal.Quotient.factorₐ K (iInf_le J i)).toLinearMap :
      (MvPolynomial σ K ⧸ ⨅ i, J i) →ₗ[K] ∀ i, MvPolynomial σ K ⧸ J i) := by
  convert Ideal.quotientInfToPiQuotient_inj J using 1
  ext x i
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp [Ideal.quotientInfToPiQuotient_mk']

omit [Finite σ] in
/-- **The Hilbert function of an intersection is at most the sum.** For finitely many ideals
`J i`, `H(⨅ i, J i; T) ≤ ∑ i, H(J i; T)`. Here a Hilbert function is `0` by convention when the
image of the polynomials of multidegree at most `T` is infinite-dimensional. -/
theorem multiWeightHilbertFunction_iInf_le_sum {ι : Type*} [Fintype ι]
    (J : ι → Ideal (MvPolynomial σ K)) (T : κ → ℕ) :
    multiWeightHilbertFunction w (⨅ i, J i) T ≤ ∑ i, multiWeightHilbertFunction w (J i) T := by
  -- Reduction modulo the `J i` embeds the image `V` of the polynomials of multidegree at most
  -- `T` modulo `⨅ i, J i` into the product of their images modulo the `J i`. When one of these
  -- images is infinite-dimensional, so is `V`, which maps onto it, and both sides vanish.
  set V := (multiWeightFiltration K w T).map (Ideal.Quotient.mkₐ K (⨅ i, J i)).toLinearMap
  -- The reductions modulo the `J i` of the image `V`, with no common kernel.
  let f (i : ι) : V →ₗ[K] MvPolynomial σ K ⧸ J i :=
    (Ideal.Quotient.factorₐ K (iInf_le J i)).toLinearMap.comp V.subtype
  have hker : (⨅ i, LinearMap.ker (f i)) = ⊥ := by
    rw [← LinearMap.ker_pi, ← LinearMap.pi_comp, LinearMap.ker_eq_bot, LinearMap.coe_comp,
      Submodule.coe_subtype]
    exact (injective_pi_factorₐ_iInf J).comp Subtype.val_injective
  have hrange (i : ι) : LinearMap.range (f i) =
      (multiWeightFiltration K w T).map (Ideal.Quotient.mkₐ K (J i)).toLinearMap := by
    rw [LinearMap.range_comp, Submodule.range_subtype, ← Submodule.map_comp,
      ← AlgHom.comp_toLinearMap, Ideal.Quotient.factorₐ_comp_mk]
  have h := LinearMap.finrank_le_finrank_iInf_ker_add_sum_finrank_range f
  rw [hker, finrank_bot, zero_add] at h
  rw [multiWeightHilbertFunction_def]
  refine h.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [hrange, multiWeightHilbertFunction_def]

/-- **The Hilbert function of an intersection of comaximal ideals is at least the sum, up to a
shift.** Suppose `σ` is finite and every variable has a positive weight for some `k`. For finitely
many pairwise comaximal ideals `J i` there is a multidegree `C` with
`∑ i, H(J i; T) ≤ H(⨅ i, J i; T + C)` for every `T`. -/
theorem exists_sum_multiWeightHilbertFunction_le_iInf (hw : ∀ i, ∃ k, w k i ≠ 0) {ι : Type*}
    [Fintype ι] {J : ι → Ideal (MvPolynomial σ K)} (hJ : Pairwise (Function.onFun IsCoprime J)) :
    ∃ C : κ → ℕ, ∀ T : κ → ℕ,
      ∑ i, multiWeightHilbertFunction w (J i) T ≤
        multiWeightHilbertFunction w (⨅ i, J i) (T + C) := by
  classical
  -- Chinese remainder elements: `e i ≡ 1 mod J i` and `e i ∈ J j` for `j ≠ i`. If `C` bounds
  -- their multidegrees, then for polynomials `f i` of multidegree at most `T`, `∑ i, e i f i` has
  -- multidegree at most `T + C` and reduces to `f i` modulo each `J i`.
  choose e he using fun i ↦ Ideal.pi_quotient_surjective hJ
    (Pi.single i 1 : ∀ j, MvPolynomial σ K ⧸ J j)
  choose C hC using fun i ↦ MvPolynomial.exists_mem_multiWeightFiltration (R := K) w (e i)
  refine ⟨∑ i, C i, fun T ↦ ?_⟩
  have := fun i ↦ finiteDimensional_map_multiWeightFiltration hw (J i) T
  have := finiteDimensional_map_multiWeightFiltration hw (⨅ i, J i) (T + ∑ i, C i)
  set W := (multiWeightFiltration K w (T + ∑ i, C i)).map
    (Ideal.Quotient.mkₐ K (⨅ i, J i)).toLinearMap with hW
  let V (i : ι) := (multiWeightFiltration K w T).map (Ideal.Quotient.mkₐ K (J i)).toLinearMap
  -- Reduction modulo every `J i` is injective on `W`.
  let ρ : W →ₗ[K] ∀ i, MvPolynomial σ K ⧸ J i :=
    (LinearMap.pi fun i ↦ (Ideal.Quotient.factorₐ K (iInf_le J i)).toLinearMap).domRestrict W
  have hρ : Function.Injective ρ := (injective_pi_factorₐ_iInf J).comp Subtype.val_injective
  let τ : (∀ i, V i) →ₗ[K] ∀ i, MvPolynomial σ K ⧸ J i := LinearMap.piMap fun i ↦ (V i).subtype
  have hτ : Function.Injective τ := fun x y h ↦ funext fun i ↦ Subtype.ext (congrFun h i)
  -- Every family of reductions of polynomials `f i` of multidegree at most `T` is the reduction
  -- of `∑ i, e i * f i`, of multidegree at most `T + ∑ i, C i`.
  have hle : LinearMap.range τ ≤ LinearMap.range ρ := by
    rintro _ ⟨v, rfl⟩
    choose f hf hfv using fun i ↦ (v i).property
    have hmem : ∑ i, e i * f i ∈ multiWeightFiltration K w (T + ∑ i, C i) :=
      Submodule.sum_mem _ fun i _ ↦ by
        have hCi : T + C i ≤ T + ∑ j, C j := by
          gcongr
          exact Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ i)
        rw [mul_comm]
        exact multiWeightFiltration_mono hCi (SetLike.mul_mem_graded (hf i) (hC i))
    refine ⟨⟨_, ∑ i, e i * f i, hmem, rfl⟩, funext fun i ↦ ?_⟩
    have : Ideal.Quotient.mk (J i) (∑ j, e j * f j) = Ideal.Quotient.mk (J i) (f i) := by
      simp only [map_sum, map_mul, he]
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [Pi.single_eq_of_ne' hj, zero_mul]) (by simp),
        Pi.single_eq_same, one_mul]
    simpa [ρ, τ, ← hfv i] using this
  have := fun i ↦ Module.Free.of_divisionRing K (V i)
  calc ∑ i, multiWeightHilbertFunction w (J i) T = ∑ i, finrank K (V i) := by
        simp only [multiWeightHilbertFunction_def, V]
    _ = finrank K (∀ i, V i) := (Module.finrank_pi_fintype K).symm
    _ = finrank K (LinearMap.range τ) := (LinearMap.finrank_range_of_inj hτ).symm
    _ ≤ finrank K (LinearMap.range ρ) := Submodule.finrank_mono hle
    _ = finrank K W := LinearMap.finrank_range_of_inj hρ
    _ = multiWeightHilbertFunction w (⨅ i, J i) (T + ∑ i, C i) := by
        rw [hW, multiWeightHilbertFunction_def]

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
  have hbound (t : ℕ) : multiWeightHilbertFunction w I (t • D) ≤ (t * M + 1) ^ Nat.card σ :=
    (multiWeightHilbertFunction_le_finrank (fun i ↦ ⟨k i, hk i⟩) I _).trans
      (finrank_multiWeightFiltration_nsmul_le K k hk D t)
  -- Compare `P` with `(M X + 1) ^ n`, which has degree at most `n = Nat.card σ`.
  let Q : Polynomial ℚ := (Polynomial.C (M : ℚ) * Polynomial.X + 1) ^ Nat.card σ
  have hQ : Q.natDegree ≤ Nat.card σ :=
    (Polynomial.natDegree_pow_le_of_le _ (by compute_degree!)).trans (mul_one _).le
  refine Polynomial.degree_le_of_natDegree_le
    (Polynomial.natDegree_le_of_eventually_eval_le hQ
      (hP.mono fun t ht ↦ ht ▸ Nat.cast_nonneg _) (hP.mono fun t ht ↦ ?_))
  rw [← ht]
  simp only [Q, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one]
  exact_mod_cast (hbound t).trans_eq (by ring)

variable (w) in
/-- **The Hilbert–Samuel polynomial along a ray**: the polynomial `P ∈ ℚ[X]` with
`H(I; t • D) = P(t)` for all large `t`. Such a polynomial is unique, and it exists for block
weights (`TauCeti.MvPolynomial.exists_hilbertPolynomial_multiWeightHilbertFunction_nsmul`); when
no such polynomial exists, this is `0` by convention. -/
noncomputable def multiWeightHilbertPolynomial (I : Ideal (MvPolynomial σ K)) (D : κ → ℕ) :
    Polynomial ℚ :=
  open Classical in
  if h : ∃ P : Polynomial ℚ, ∀ᶠ t : ℕ in atTop,
      (multiWeightHilbertFunction w I (t • D) : ℚ) = P.eval (t : ℚ) then h.choose else 0

omit [Finite σ] in
/-- **Uniqueness of the Hilbert–Samuel polynomial along a ray**: a polynomial whose values at all
large `t` are the Hilbert function `H(I; t • D)` is `multiWeightHilbertPolynomial w I D`. -/
theorem multiWeightHilbertPolynomial_eq_of_eventually {I : Ideal (MvPolynomial σ K)} {D : κ → ℕ}
    {P : Polynomial ℚ}
    (hP : ∀ᶠ t : ℕ in atTop, (multiWeightHilbertFunction w I (t • D) : ℚ) = P.eval (t : ℚ)) :
    multiWeightHilbertPolynomial w I D = P := by
  have h : ∃ P : Polynomial ℚ, ∀ᶠ t : ℕ in atTop,
      (multiWeightHilbertFunction w I (t • D) : ℚ) = P.eval (t : ℚ) := ⟨P, hP⟩
  rw [multiWeightHilbertPolynomial, dite_eq_left_of_eq_true (eq_true h)]
  exact Polynomial.eq_of_eventually_eval_natCast_eq
    ((h.choose_spec.and hP).mono fun _ ht ↦ ht.1.symm.trans ht.2)

omit [Finite σ] in
/-- Whenever some polynomial agrees with the Hilbert function `H(I; t • D)` at all large `t`, so
does the Hilbert–Samuel polynomial `multiWeightHilbertPolynomial w I D`. -/
theorem eventually_multiWeightHilbertFunction_nsmul_eq_of_exists {I : Ideal (MvPolynomial σ K)}
    {D : κ → ℕ} (h : ∃ P : Polynomial ℚ, ∀ᶠ t : ℕ in atTop,
      (multiWeightHilbertFunction w I (t • D) : ℚ) = P.eval (t : ℚ)) :
    ∀ᶠ t : ℕ in atTop, (multiWeightHilbertFunction w I (t • D) : ℚ) =
      (multiWeightHilbertPolynomial w I D).eval (t : ℚ) := by
  obtain ⟨P, hP⟩ := h
  rwa [multiWeightHilbertPolynomial_eq_of_eventually hP]

omit [Finite σ] in
/-- When no polynomial agrees with the Hilbert function `H(I; t • D)` at all large `t`, the
Hilbert–Samuel polynomial `multiWeightHilbertPolynomial w I D` is `0` by convention. -/
theorem multiWeightHilbertPolynomial_of_not_exists {I : Ideal (MvPolynomial σ K)} {D : κ → ℕ}
    (h : ¬∃ P : Polynomial ℚ, ∀ᶠ t : ℕ in atTop,
      (multiWeightHilbertFunction w I (t • D) : ℚ) = P.eval (t : ℚ)) :
    multiWeightHilbertPolynomial w I D = 0 := by
  rw [multiWeightHilbertPolynomial, dite_eq_right_of_eq_false (eq_false h)]

omit [Finite σ] in
/-- The Hilbert–Samuel polynomial of the unit ideal along any ray is `0`. -/
@[simp]
theorem multiWeightHilbertPolynomial_top (D : κ → ℕ) :
    multiWeightHilbertPolynomial w (⊤ : Ideal (MvPolynomial σ K)) D = 0 :=
  multiWeightHilbertPolynomial_eq_of_eventually (Eventually.of_forall fun t ↦ by simp)

omit [Finite σ] in
/-- For block weights, the Hilbert function `H(I; t • D)` agrees with the Hilbert–Samuel polynomial
`multiWeightHilbertPolynomial w I D` at all large `t`. -/
theorem eventually_multiWeightHilbertFunction_nsmul_eq (hw₁ : ∀ k i, w k i ≤ 1)
    (hw : ∀ i, ∃ k, ∀ k', k' ≠ k → w k' i = 0) (I : Ideal (MvPolynomial σ K)) (D : κ → ℕ) :
    ∀ᶠ t : ℕ in atTop, (multiWeightHilbertFunction w I (t • D) : ℚ) =
      (multiWeightHilbertPolynomial w I D).eval (t : ℚ) := by
  obtain ⟨P, -, hP⟩ := exists_hilbertPolynomial_multiWeightHilbertFunction_nsmul hw₁ hw I D
  exact eventually_multiWeightHilbertFunction_nsmul_eq_of_exists ⟨P, hP⟩

/-- The Hilbert–Samuel polynomial along a ray has degree at most the number of variables, when `σ`
is finite and every variable has a positive weight for some `k`. -/
theorem natDegree_multiWeightHilbertPolynomial_le (hw : ∀ i, ∃ k, w k i ≠ 0)
    (I : Ideal (MvPolynomial σ K)) (D : κ → ℕ) :
    (multiWeightHilbertPolynomial w I D).natDegree ≤ Nat.card σ := by
  by_cases h : ∃ P : Polynomial ℚ, ∀ᶠ t : ℕ in atTop,
      (multiWeightHilbertFunction w I (t • D) : ℚ) = P.eval (t : ℚ)
  · exact Polynomial.natDegree_le_iff_degree_le.2
      (degree_le_of_eventually_multiWeightHilbertFunction_nsmul_eq hw I D
        (eventually_multiWeightHilbertFunction_nsmul_eq_of_exists h))
  · simp [multiWeightHilbertPolynomial_of_not_exists h]

omit [Finite σ] in
/-- The Hilbert–Samuel polynomial along a ray has a nonnegative leading coefficient, since its
values at all large `t` are dimensions. -/
theorem leadingCoeff_multiWeightHilbertPolynomial_nonneg (I : Ideal (MvPolynomial σ K))
    (D : κ → ℕ) : 0 ≤ (multiWeightHilbertPolynomial w I D).leadingCoeff := by
  by_cases h : ∃ P : Polynomial ℚ, ∀ᶠ t : ℕ in atTop,
      (multiWeightHilbertFunction w I (t • D) : ℚ) = P.eval (t : ℚ)
  · exact Polynomial.coeff_nonneg_of_eventually_eval_natCast_nonneg le_rfl
      ((eventually_multiWeightHilbertFunction_nsmul_eq_of_exists h).mono fun t ht ↦ by
        rw [← ht]; positivity)
  · simp [multiWeightHilbertPolynomial_of_not_exists h]

omit [Finite σ] in
/-- The Hilbert–Samuel polynomial along a ray is eventually nonnegative at the natural numbers,
for block weights. -/
private theorem eventually_eval_multiWeightHilbertPolynomial_nonneg (hw₁ : ∀ k i, w k i ≤ 1)
    (hw : ∀ i, ∃ k, ∀ k', k' ≠ k → w k' i = 0) (I : Ideal (MvPolynomial σ K)) (D : κ → ℕ) :
    ∀ᶠ t : ℕ in atTop, 0 ≤ (multiWeightHilbertPolynomial w I D).eval (t : ℚ) :=
  (eventually_multiWeightHilbertFunction_nsmul_eq hw₁ hw I D).mono fun t ht ↦ by
    rw [← ht]; positivity

/-- Philippon's exact-sequence bound, read on the Hilbert–Samuel polynomials `g` of `I + (P)` and
`f` of `I` along the ray `t • D`, for `P` of multidegree at most `c • D`:
`g(n + c) + f(n) ≤ f(n + c)` for all large `n`. -/
private theorem eventually_eval_multiWeightHilbertPolynomial_sup_span_singleton_add_le
    (hw₁ : ∀ k i, w k i ≤ 1) (hw : ∀ i, ∃ k, ∀ k', k' ≠ k → w k' i = 0)
    (hpos : ∀ i, ∃ k, w k i ≠ 0) {I : Ideal (MvPolynomial σ K)} {P : MvPolynomial σ K}
    (hP : IsSMulRegular (MvPolynomial σ K ⧸ I) P) {c : ℕ} {D : κ → ℕ}
    (hPD : P ∈ multiWeightFiltration K w (c • D)) :
    ∀ᶠ n : ℕ in atTop,
      (multiWeightHilbertPolynomial w (I ⊔ Ideal.span {P}) D).eval ((n + c : ℕ) : ℚ) +
          (multiWeightHilbertPolynomial w I D).eval (n : ℚ) ≤
        (multiWeightHilbertPolynomial w I D).eval ((n + c : ℕ) : ℚ) := by
  have hI := eventually_multiWeightHilbertFunction_nsmul_eq hw₁ hw I D
  have hJ := eventually_multiWeightHilbertFunction_nsmul_eq hw₁ hw (I ⊔ Ideal.span {P}) D
  filter_upwards [hI, (tendsto_add_atTop_nat c).eventually hI,
    (tendsto_add_atTop_nat c).eventually hJ] with n h₁ h₂ h₃
  rw [← h₁, ← h₂, ← h₃]
  have h := multiWeightHilbertFunction_sup_span_singleton_add_le hpos hP hPD (n • D)
  rw [← add_smul, add_comm c n] at h
  exact_mod_cast h

/-- **Degree drop of the Hilbert–Samuel polynomial under a nonzerodivisor.** Suppose `σ` is finite
and the weights are block weights in which every variable has a positive weight. If `P` has
multidegree at most `c • D` and is a nonzerodivisor modulo `I`, and the Hilbert–Samuel polynomial
of `I` along the ray `t • D` has degree at most `r + 1`, then that of `I + (P)` has degree at most
`r`. -/
theorem natDegree_multiWeightHilbertPolynomial_sup_span_singleton_le (hw₁ : ∀ k i, w k i ≤ 1)
    (hw : ∀ i, ∃ k, ∀ k', k' ≠ k → w k' i = 0) (hpos : ∀ i, ∃ k, w k i ≠ 0)
    {I : Ideal (MvPolynomial σ K)} {P : MvPolynomial σ K}
    (hP : IsSMulRegular (MvPolynomial σ K ⧸ I) P) {c : ℕ} {D : κ → ℕ}
    (hPD : P ∈ multiWeightFiltration K w (c • D)) {r : ℕ}
    (hr : (multiWeightHilbertPolynomial w I D).natDegree ≤ r + 1) :
    (multiWeightHilbertPolynomial w (I ⊔ Ideal.span {P}) D).natDegree ≤ r :=
  Polynomial.natDegree_le_of_eventually_eval_add_le hr
    (eventually_eval_multiWeightHilbertPolynomial_nonneg hw₁ hw _ D)
    (eventually_eval_multiWeightHilbertPolynomial_sup_span_singleton_add_le hw₁ hw hpos hP hPD)

/-- **Philippon's upper bound for leading coefficients.** Suppose `σ` is
finite and the weights are block weights in which every variable has a positive weight. If `P` has
multidegree at most `c • D` and is a nonzerodivisor modulo `I`, and the Hilbert–Samuel polynomial
`f` of `I` along the ray `t • D` has degree at most `r + 1`, then the Hilbert–Samuel polynomial `g`
of `I + (P)` satisfies

`r! g_r ≤ c (r + 1)! f_{r+1}`.

Since `g` has degree at most `r`
(`TauCeti.MvPolynomial.natDegree_multiWeightHilbertPolynomial_sup_span_singleton_le`), the left
side is `r!` times the coefficient of `t^r` in `g`, which is its normalized leading coefficient
when `deg g = r` and `0` otherwise. When `f` has degree `r + 1`, the right side is `c` times the
normalized leading coefficient `(r + 1)! f_{r+1}` of `f`. This is the
comparison of leading terms used in W00 (proof of Lemma 5.4), for `c = 1`. -/
theorem factorial_mul_coeff_multiWeightHilbertPolynomial_sup_span_singleton_le
    (hw₁ : ∀ k i, w k i ≤ 1) (hw : ∀ i, ∃ k, ∀ k', k' ≠ k → w k' i = 0)
    (hpos : ∀ i, ∃ k, w k i ≠ 0) {I : Ideal (MvPolynomial σ K)} {P : MvPolynomial σ K}
    (hP : IsSMulRegular (MvPolynomial σ K ⧸ I) P) {c : ℕ} {D : κ → ℕ}
    (hPD : P ∈ multiWeightFiltration K w (c • D)) {r : ℕ}
    (hr : (multiWeightHilbertPolynomial w I D).natDegree ≤ r + 1) :
    (r.factorial : ℚ) * (multiWeightHilbertPolynomial w (I ⊔ Ideal.span {P}) D).coeff r ≤
      c * (r + 1).factorial * (multiWeightHilbertPolynomial w I D).coeff (r + 1) := by
  have h := Polynomial.coeff_le_of_eventually_eval_add_le hr
    (eventually_eval_multiWeightHilbertPolynomial_nonneg hw₁ hw _ D)
    (eventually_eval_multiWeightHilbertPolynomial_sup_span_singleton_add_le hw₁ hw hpos hP hPD)
  calc (r.factorial : ℚ) * (multiWeightHilbertPolynomial w (I ⊔ Ideal.span {P}) D).coeff r
      ≤ r.factorial * (c * (r + 1) * (multiWeightHilbertPolynomial w I D).coeff (r + 1)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = c * (r + 1).factorial * (multiWeightHilbertPolynomial w I D).coeff (r + 1) := by
        push_cast [Nat.factorial_succ]
        ring

/-- **Cutting by a nonzerodivisor lowers the degree of the Hilbert–Samuel polynomial.** Suppose
`σ` is finite and the weights are block weights in which every variable has a positive weight. If
`P` has multidegree at most `c • D` and is a nonzerodivisor modulo `I`, then the Hilbert–Samuel
polynomial of `I + (P)` along the ray `t • D` is `0` or has smaller degree than that of `I`. -/
theorem multiWeightHilbertPolynomial_sup_span_singleton_eq_zero_or_natDegree_lt
    (hw₁ : ∀ k i, w k i ≤ 1) (hw : ∀ i, ∃ k, ∀ k', k' ≠ k → w k' i = 0)
    (hpos : ∀ i, ∃ k, w k i ≠ 0) {I : Ideal (MvPolynomial σ K)} {P : MvPolynomial σ K}
    (hP : IsSMulRegular (MvPolynomial σ K ⧸ I) P) {c : ℕ} {D : κ → ℕ}
    (hPD : P ∈ multiWeightFiltration K w (c • D)) :
    multiWeightHilbertPolynomial w (I ⊔ Ideal.span {P}) D = 0 ∨
      (multiWeightHilbertPolynomial w (I ⊔ Ideal.span {P}) D).natDegree <
        (multiWeightHilbertPolynomial w I D).natDegree :=
  Polynomial.eq_zero_or_natDegree_lt_of_eventually_eval_add_le
    (eventually_eval_multiWeightHilbertPolynomial_nonneg hw₁ hw _ D)
    (eventually_eval_multiWeightHilbertPolynomial_sup_span_singleton_add_le hw₁ hw hpos hP hPD)

/-- The Hilbert–Samuel polynomials along a ray are eventually antitone in the ideal, for block
weights in which every variable has a positive weight. -/
private theorem eventually_eval_multiWeightHilbertPolynomial_le_of_le (hw₁ : ∀ k i, w k i ≤ 1)
    (hw : ∀ i, ∃ k, ∀ k', k' ≠ k → w k' i = 0) (hpos : ∀ i, ∃ k, w k i ≠ 0)
    {I J : Ideal (MvPolynomial σ K)} (hIJ : I ≤ J) (D : κ → ℕ) :
    ∀ᶠ t : ℕ in atTop, (multiWeightHilbertPolynomial w J D).eval (t : ℚ) ≤
      (multiWeightHilbertPolynomial w I D).eval (t : ℚ) := by
  filter_upwards [eventually_multiWeightHilbertFunction_nsmul_eq hw₁ hw I D,
    eventually_multiWeightHilbertFunction_nsmul_eq hw₁ hw J D] with t hI hJ
  rw [← hI, ← hJ]
  exact_mod_cast multiWeightHilbertFunction_le_of_le hpos hIJ _

/-- **Enlarging the ideal does not raise the degree of the Hilbert–Samuel polynomial.** Suppose
`σ` is finite and the weights are block weights in which every variable has a positive weight. If
`I ≤ J` and the Hilbert–Samuel polynomial of `I` along the ray `t • D` has degree at most `r`, so
does that of `J`. -/
theorem natDegree_multiWeightHilbertPolynomial_le_of_le (hw₁ : ∀ k i, w k i ≤ 1)
    (hw : ∀ i, ∃ k, ∀ k', k' ≠ k → w k' i = 0) (hpos : ∀ i, ∃ k, w k i ≠ 0)
    {I J : Ideal (MvPolynomial σ K)} (hIJ : I ≤ J) {D : κ → ℕ} {r : ℕ}
    (hr : (multiWeightHilbertPolynomial w I D).natDegree ≤ r) :
    (multiWeightHilbertPolynomial w J D).natDegree ≤ r :=
  Polynomial.natDegree_le_of_eventually_eval_le hr
    (eventually_eval_multiWeightHilbertPolynomial_nonneg hw₁ hw J D)
    (eventually_eval_multiWeightHilbertPolynomial_le_of_le hw₁ hw hpos hIJ D)

/-- **Enlarging the ideal does not raise the normalized degree** (W00, Exercise 8.3). Suppose `σ`
is finite and the weights are block weights in which every variable has a positive weight. If
`I ≤ J` and the Hilbert–Samuel polynomial `f` of `I` along the ray `t • D` has degree at most `r`,
then the coefficient of `t^r` in the Hilbert–Samuel polynomial `g` of `J` satisfies `g_r ≤ f_r`.
When `f` and `g` both have degree `r`, this compares their normalized leading coefficients. -/
theorem coeff_multiWeightHilbertPolynomial_le_of_le (hw₁ : ∀ k i, w k i ≤ 1)
    (hw : ∀ i, ∃ k, ∀ k', k' ≠ k → w k' i = 0) (hpos : ∀ i, ∃ k, w k i ≠ 0)
    {I J : Ideal (MvPolynomial σ K)} (hIJ : I ≤ J) {D : κ → ℕ} {r : ℕ}
    (hr : (multiWeightHilbertPolynomial w I D).natDegree ≤ r) :
    (multiWeightHilbertPolynomial w J D).coeff r ≤ (multiWeightHilbertPolynomial w I D).coeff r :=
  Polynomial.coeff_le_of_eventually_eval_le hr
    (eventually_eval_multiWeightHilbertPolynomial_nonneg hw₁ hw J D)
    (eventually_eval_multiWeightHilbertPolynomial_le_of_le hw₁ hw hpos hIJ D)

omit [Finite σ] in
/-- A Hilbert-function comparison `a H(J; T) ≤ H(I; T + c • D)` for all `T`, read on the
Hilbert–Samuel polynomials `f` of `I` and `g` of `J` along the ray `t • D`, for block weights: for
all large `n`, `a g(n)` is nonnegative and at most `f(n + c)`. -/
private theorem eventually_mul_eval_multiWeightHilbertPolynomial_le_of_mul_le
    (hw₁ : ∀ k i, w k i ≤ 1) (hw : ∀ i, ∃ k, ∀ k', k' ≠ k → w k' i = 0)
    {I J : Ideal (MvPolynomial σ K)} {a c : ℕ} {D : κ → ℕ}
    (h : ∀ T, a * multiWeightHilbertFunction w J T ≤ multiWeightHilbertFunction w I (T + c • D)) :
    (∀ᶠ n : ℕ in atTop,
        0 ≤ (Polynomial.C (a : ℚ) * multiWeightHilbertPolynomial w J D).eval (n : ℚ)) ∧
      ∀ᶠ n : ℕ in atTop, (Polynomial.C (a : ℚ) * multiWeightHilbertPolynomial w J D).eval (n : ℚ) ≤
        (Polynomial.taylor (c : ℚ) (multiWeightHilbertPolynomial w I D)).eval (n : ℚ) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [eventually_multiWeightHilbertFunction_nsmul_eq hw₁ hw J D] with n hn
    rw [Polynomial.eval_C_mul, ← hn]
    positivity
  · filter_upwards [eventually_multiWeightHilbertFunction_nsmul_eq hw₁ hw J D,
      (tendsto_add_atTop_nat c).eventually
        (eventually_multiWeightHilbertFunction_nsmul_eq hw₁ hw I D)] with n hJ hI
    rw [Polynomial.eval_C_mul, Polynomial.taylor_eval, ← hJ, ← Nat.cast_add, ← hI, add_smul]
    exact_mod_cast h (n • D)

omit [Finite σ] in
/-- **Degree bound from a shifted Hilbert-function comparison.** For block weights, suppose that
`a H(J; T) ≤ H(I; T + c • D)` for every multidegree `T`, with `a ≠ 0`. If the Hilbert–Samuel
polynomial of `I` along the ray `t • D` has degree at most `r`, so does that of `J`. -/
theorem natDegree_multiWeightHilbertPolynomial_le_of_mul_le (hw₁ : ∀ k i, w k i ≤ 1)
    (hw : ∀ i, ∃ k, ∀ k', k' ≠ k → w k' i = 0) {I J : Ideal (MvPolynomial σ K)} {a c : ℕ}
    (ha : a ≠ 0) {D : κ → ℕ}
    (h : ∀ T, a * multiWeightHilbertFunction w J T ≤ multiWeightHilbertFunction w I (T + c • D))
    {r : ℕ} (hr : (multiWeightHilbertPolynomial w I D).natDegree ≤ r) :
    (multiWeightHilbertPolynomial w J D).natDegree ≤ r := by
  rw [← Polynomial.natDegree_C_mul (a := (a : ℚ)) (by exact_mod_cast ha)]
  obtain ⟨h₀, h⟩ := eventually_mul_eval_multiWeightHilbertPolynomial_le_of_mul_le hw₁ hw h
  exact Polynomial.natDegree_le_of_eventually_eval_le
    ((Polynomial.natDegree_taylor _ _).trans_le hr) h₀ h

omit [Finite σ] in
/-- **Coefficient bound from a shifted Hilbert-function comparison.** For block weights, suppose
that `a H(J; T) ≤ H(I; T + c • D)` for every multidegree `T`. If the Hilbert–Samuel polynomial `f`
of `I` along the ray `t • D` has degree at most `r`, then the Hilbert–Samuel polynomial `g` of `J`
satisfies `a g_r ≤ f_r`. When `f` and `g` both have degree `r`, this compares their normalized
leading coefficients. -/
theorem mul_coeff_multiWeightHilbertPolynomial_le_of_mul_le (hw₁ : ∀ k i, w k i ≤ 1)
    (hw : ∀ i, ∃ k, ∀ k', k' ≠ k → w k' i = 0) {I J : Ideal (MvPolynomial σ K)} {a c : ℕ}
    {D : κ → ℕ}
    (h : ∀ T, a * multiWeightHilbertFunction w J T ≤ multiWeightHilbertFunction w I (T + c • D))
    {r : ℕ} (hr : (multiWeightHilbertPolynomial w I D).natDegree ≤ r) :
    (a : ℚ) * (multiWeightHilbertPolynomial w J D).coeff r ≤
      (multiWeightHilbertPolynomial w I D).coeff r := by
  rw [← Polynomial.coeff_C_mul, ← Polynomial.coeff_taylor_eq_coeff_of_natDegree_le hr (c : ℚ)]
  obtain ⟨h₀, h⟩ := eventually_mul_eval_multiWeightHilbertPolynomial_le_of_mul_le hw₁ hw h
  exact Polynomial.coeff_le_of_eventually_eval_le
    ((Polynomial.natDegree_taylor _ _).trans_le hr) h₀ h

/-- **Degree drop along a regular sequence.** Suppose `σ` is finite and the weights are block
weights in which every variable has a positive weight. Let `P₁, …, Pₖ` be a weakly regular sequence
on `K[X] ⧸ I` of polynomials of multidegree at most `c • D`. If the Hilbert–Samuel polynomial of
`I` along the ray `t • D` has degree at most `r + k`, then that of `I + (P₁, …, Pₖ)` has degree at
most `r`. -/
theorem natDegree_multiWeightHilbertPolynomial_sup_ofList_le (hw₁ : ∀ k i, w k i ≤ 1)
    (hw : ∀ i, ∃ k, ∀ k', k' ≠ k → w k' i = 0) (hpos : ∀ i, ∃ k, w k i ≠ 0)
    {I : Ideal (MvPolynomial σ K)} {Ps : List (MvPolynomial σ K)}
    (hPs : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial σ K ⧸ I) Ps) {c : ℕ} {D : κ → ℕ}
    (hPD : ∀ P ∈ Ps, P ∈ multiWeightFiltration K w (c • D)) {r : ℕ}
    (hr : (multiWeightHilbertPolynomial w I D).natDegree ≤ r + Ps.length) :
    (multiWeightHilbertPolynomial w (I ⊔ Ideal.ofList Ps) D).natDegree ≤ r := by
  induction Ps generalizing I with
  | nil => simpa using hr
  | cons P Ps ih =>
    obtain ⟨hP, hPs⟩ := (RingTheory.Sequence.isWeaklyRegular_quotient_cons_iff I P Ps).1 hPs
    rw [Ideal.ofList_cons, ← sup_assoc]
    rw [List.length_cons, ← add_assoc] at hr
    exact ih hPs (fun Q hQ ↦ hPD Q (List.mem_cons_of_mem P hQ))
      (natDegree_multiWeightHilbertPolynomial_sup_span_singleton_le hw₁ hw hpos hP
        (hPD P List.mem_cons_self) hr)

/-- **Philippon's bound along a regular sequence.** Suppose `σ` is finite and the weights are
block weights in which every variable has a positive weight. Let `P₁, …, Pₖ` be a weakly regular
sequence on `K[X] ⧸ I` of polynomials of multidegree at most `c • D`, let `f` be the
Hilbert–Samuel polynomial of `I` along the ray `t • D`, of degree at most `r + k`, and `g` that of
`I + (P₁, …, Pₖ)`. Then

`r! g_r ≤ cᵏ (r + k)! f_{r+k}`.

For `c = 1` this is the inequality established in W00, proof of Theorem 8.4. -/
theorem factorial_mul_coeff_multiWeightHilbertPolynomial_sup_ofList_le (hw₁ : ∀ k i, w k i ≤ 1)
    (hw : ∀ i, ∃ k, ∀ k', k' ≠ k → w k' i = 0) (hpos : ∀ i, ∃ k, w k i ≠ 0)
    {I : Ideal (MvPolynomial σ K)} {Ps : List (MvPolynomial σ K)}
    (hPs : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial σ K ⧸ I) Ps) {c : ℕ} {D : κ → ℕ}
    (hPD : ∀ P ∈ Ps, P ∈ multiWeightFiltration K w (c • D)) {r : ℕ}
    (hr : (multiWeightHilbertPolynomial w I D).natDegree ≤ r + Ps.length) :
    (r.factorial : ℚ) * (multiWeightHilbertPolynomial w (I ⊔ Ideal.ofList Ps) D).coeff r ≤
      c ^ Ps.length * (r + Ps.length).factorial *
        (multiWeightHilbertPolynomial w I D).coeff (r + Ps.length) := by
  induction Ps generalizing I with
  | nil => simp
  | cons P Ps ih =>
    obtain ⟨hP, hPs⟩ := (RingTheory.Sequence.isWeaklyRegular_quotient_cons_iff I P Ps).1 hPs
    have hPD' : ∀ Q ∈ Ps, Q ∈ multiWeightFiltration K w (c • D) :=
      fun Q hQ ↦ hPD Q (List.mem_cons_of_mem P hQ)
    rw [List.length_cons, ← add_assoc] at hr ⊢
    rw [Ideal.ofList_cons, ← sup_assoc]
    -- Iterate the bound for one cut (W00, Lemma 8.5): one cut by `P`, then the induction
    -- hypothesis for the rest of the sequence.
    have h₁ := factorial_mul_coeff_multiWeightHilbertPolynomial_sup_span_singleton_le hw₁ hw hpos
      hP (hPD P List.mem_cons_self) hr
    have h₂ := ih hPs hPD' (natDegree_multiWeightHilbertPolynomial_sup_span_singleton_le hw₁ hw
      hpos hP (hPD P List.mem_cons_self) hr)
    calc (r.factorial : ℚ) *
          (multiWeightHilbertPolynomial w (I ⊔ Ideal.span {P} ⊔ Ideal.ofList Ps) D).coeff r
        ≤ c ^ Ps.length * ((r + Ps.length).factorial *
            (multiWeightHilbertPolynomial w (I ⊔ Ideal.span {P}) D).coeff (r + Ps.length)) := by
          rw [← mul_assoc]
          exact h₂
      _ ≤ c ^ Ps.length * (c * (r + Ps.length + 1).factorial *
            (multiWeightHilbertPolynomial w I D).coeff (r + Ps.length + 1)) :=
          mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = c ^ (Ps.length + 1) * (r + Ps.length + 1).factorial *
            (multiWeightHilbertPolynomial w I D).coeff (r + Ps.length + 1) := by
          ring

/-- **Degree of the Hilbert–Samuel polynomial of a complete intersection.** Suppose `σ` is finite,
the weights are block weights in which every variable has a positive weight, and `D` has positive
entries. If `Q₁, …, Q_s` is a weakly regular sequence of `K[X]`, the Hilbert–Samuel polynomial of
`(Q₁, …, Q_s)` along the ray `t • D` has degree at most `n - s`, where `n = #σ`. Every `Qᵢ` has
multidegree at most `c • D` for `c` the sum of the total degrees of the `Qᵢ`, so this is the degree
drop along a regular sequence from the bound `n` for the zero ideal. -/
theorem natDegree_multiWeightHilbertPolynomial_ofList_le (hw₁ : ∀ k i, w k i ≤ 1)
    (hw : ∀ i, ∃ k, ∀ k', k' ≠ k → w k' i = 0) (hpos : ∀ i, ∃ k, w k i ≠ 0)
    {Qs : List (MvPolynomial σ K)} (hQs : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial σ K) Qs)
    {D : κ → ℕ} (hD : ∀ k, D k ≠ 0) :
    (multiWeightHilbertPolynomial w (Ideal.ofList Qs) D).natDegree ≤ Nat.card σ - Qs.length := by
  -- Every `Qᵢ` has multidegree at most `c • D`, since `w k u ≤ deg u` for block weights.
  have hQD : ∀ Q ∈ Qs, Q ∈ multiWeightFiltration K w ((Qs.map totalDegree).sum • D) := by
    refine fun Q hQ ↦ mem_multiWeightFiltration_iff.2 fun u hu k ↦ ?_
    calc Finsupp.weight (w k) u ≤ u.degree := by
          simpa using Finsupp.weight_le_degree_nsmul u (hw₁ k)
      _ ≤ Q.totalDegree := le_totalDegree hu
      _ ≤ (Qs.map totalDegree).sum := List.le_sum_of_mem (List.mem_map_of_mem hQ)
      _ ≤ ((Qs.map totalDegree).sum • D) k :=
        Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (hD k))
  have h := natDegree_multiWeightHilbertPolynomial_sup_ofList_le hw₁ hw hpos (I := ⊥)
    (((Submodule.quotEquivOfEqBot ⊥ rfl).symm.isWeaklyRegular_congr Qs).1 hQs) hQD
    (r := Nat.card σ - Qs.length) ((natDegree_multiWeightHilbertPolynomial_le hpos ⊥ D).trans
      (by omega))
  rwa [bot_sup_eq] at h

/-- **Philippon's upper bound** (W00, Theorem 8.4, in a form free of dimension theory). Let `K` be
an infinite field, `σ` finite, and the weights block weights in which every variable has a
positive weight. Let `I` be an ideal of `K[X]`, `F` a subspace of polynomials of multidegree at
most `c • D`, and `J = I + (F)`. There is a weakly `K[X] ⧸ I`-regular sequence `P₁, …, Pₖ` in `F`
such that

* if `J` is proper, some associated prime of `K[X] ⧸ (I + (P₁, …, Pₖ))` contains `J`;
* if the Hilbert–Samuel polynomial `f` of `I` along the ray `t • D` has degree at most `r + k`,
  then the Hilbert–Samuel polynomial `g` of `J` has degree at most `r`, and
  `r! g_r ≤ cᵏ (r + k)! f_{r+k}`.

In W00 `I` is a complete intersection of rank `s₀` and `c = 1`. The ideal
`I + (P₁, …, Pₖ)` is then a complete intersection of rank `s₀ + k`, hence unmixed, so the first
item gives `k = rank J - rank I`. With `r = n - rank J` the second item becomes
`𝓗(J; D) ≤ 𝓗(I; D)` for the normalized leading coefficients `𝓗`; this form, for `D` with
positive entries, is
`TauCeti.MvPolynomial.factorial_mul_coeff_multiWeightHilbertPolynomial_ofList_sup_span_le`. -/
theorem exists_isWeaklyRegular_multiWeightHilbertPolynomial_sup_span_le [Infinite K]
    (hw₁ : ∀ k i, w k i ≤ 1) (hw : ∀ i, ∃ k, ∀ k', k' ≠ k → w k' i = 0)
    (hpos : ∀ i, ∃ k, w k i ≠ 0) (I : Ideal (MvPolynomial σ K)) {c : ℕ} {D : κ → ℕ}
    (F : Submodule K (MvPolynomial σ K)) (hF : F ≤ multiWeightFiltration K w (c • D)) :
    ∃ Ps : List (MvPolynomial σ K), (∀ P ∈ Ps, P ∈ F) ∧
      RingTheory.Sequence.IsWeaklyRegular (MvPolynomial σ K ⧸ I) Ps ∧
      (I ⊔ Ideal.span (F : Set (MvPolynomial σ K)) ≠ ⊤ →
        ∃ p ∈ associatedPrimes (MvPolynomial σ K) (MvPolynomial σ K ⧸ (I ⊔ Ideal.ofList Ps)),
          I ⊔ Ideal.span (F : Set (MvPolynomial σ K)) ≤ p) ∧
      ∀ r : ℕ, (multiWeightHilbertPolynomial w I D).natDegree ≤ r + Ps.length →
        (multiWeightHilbertPolynomial w (I ⊔ Ideal.span (F : Set (MvPolynomial σ K))) D).natDegree
            ≤ r ∧
          (r.factorial : ℚ) *
              (multiWeightHilbertPolynomial w
                (I ⊔ Ideal.span (F : Set (MvPolynomial σ K))) D).coeff r ≤
            c ^ Ps.length * (r + Ps.length).factorial *
              (multiWeightHilbertPolynomial w I D).coeff (r + Ps.length) := by
  -- Take the greedy sequence in `F`; bound `I + (Ps)` along it, then pass to `J ⊇ I + (Ps)`.
  obtain ⟨Ps, hPsF, hPs, hp⟩ := F.exists_isWeaklyRegular_quotient_sup_span_le_isAssociatedPrime I
  refine ⟨Ps, hPsF, hPs, hp, fun r hr ↦ ?_⟩
  have hPD : ∀ P ∈ Ps, P ∈ multiWeightFiltration K w (c • D) := fun P hP ↦ hF (hPsF P hP)
  have hle : I ⊔ Ideal.ofList Ps ≤ I ⊔ Ideal.span (F : Set (MvPolynomial σ K)) :=
    sup_le_sup_left (Ideal.span_mono fun P hP ↦ hPsF P hP) I
  have hdeg := natDegree_multiWeightHilbertPolynomial_sup_ofList_le hw₁ hw hpos hPs hPD hr
  exact ⟨natDegree_multiWeightHilbertPolynomial_le_of_le hw₁ hw hpos hle hdeg,
    (mul_le_mul_of_nonneg_left (coeff_multiWeightHilbertPolynomial_le_of_le hw₁ hw hpos hle hdeg)
      (by positivity)).trans
      (factorial_mul_coeff_multiWeightHilbertPolynomial_sup_ofList_le hw₁ hw hpos hPs hPD hr)⟩

omit [Finite σ] in
/-- For finitely many ideals `J i`, the Hilbert–Samuel polynomial of `⨅ i, J i` along the ray
`t • D` is at most the sum of those of the `J i` at all large `t`. -/
private theorem eventually_eval_multiWeightHilbertPolynomial_iInf_le_sum (hw₁ : ∀ k i, w k i ≤ 1)
    (hw : ∀ i, ∃ k, ∀ k', k' ≠ k → w k' i = 0) {ι : Type*} [Fintype ι]
    (J : ι → Ideal (MvPolynomial σ K)) (D : κ → ℕ) :
    ∀ᶠ t : ℕ in atTop, (multiWeightHilbertPolynomial w (⨅ i, J i) D).eval (t : ℚ) ≤
      (∑ i, multiWeightHilbertPolynomial w (J i) D).eval (t : ℚ) := by
  filter_upwards [eventually_multiWeightHilbertFunction_nsmul_eq hw₁ hw (⨅ i, J i) D,
    Filter.eventually_all.2 fun i ↦ eventually_multiWeightHilbertFunction_nsmul_eq hw₁ hw (J i) D]
    with t h₁ h₂
  rw [Polynomial.eval_finsetSum, ← h₁]
  simp_rw [← h₂]
  exact_mod_cast multiWeightHilbertFunction_iInf_le_sum J (t • D)

/-- For finitely many pairwise comaximal ideals `J i` and `D` with positive entries, there is `c`
such that the sum of the Hilbert–Samuel polynomials of the `J i` along the ray `t • D` is at most
that of `⨅ i, J i` at `t + c`, for all large `t`. -/
private theorem exists_eventually_eval_sum_le_multiWeightHilbertPolynomial_iInf [Finite κ]
    (hw₁ : ∀ k i, w k i ≤ 1) (hw : ∀ i, ∃ k, ∀ k', k' ≠ k → w k' i = 0)
    (hpos : ∀ i, ∃ k, w k i ≠ 0) {ι : Type*} [Fintype ι] {J : ι → Ideal (MvPolynomial σ K)}
    (hJ : Pairwise (Function.onFun IsCoprime J)) {D : κ → ℕ} (hD : ∀ k, D k ≠ 0) :
    ∃ c : ℕ, ∀ᶠ t : ℕ in atTop, (∑ i, multiWeightHilbertPolynomial w (J i) D).eval (t : ℚ) ≤
      (multiWeightHilbertPolynomial w (⨅ i, J i) D).eval ((t + c : ℕ) : ℚ) := by
  have := Fintype.ofFinite κ
  obtain ⟨C, hC⟩ := exists_sum_multiWeightHilbertFunction_le_iInf hpos hJ
  -- `C ≤ c • D` for `c = ∑ k, C k`, since every `D k` is positive.
  have hCD : C ≤ (∑ k, C k) • D := fun k ↦
    (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ k)).trans
      (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (hD k)))
  refine ⟨∑ k, C k, ?_⟩
  filter_upwards [Filter.eventually_all.2 fun i ↦
      eventually_multiWeightHilbertFunction_nsmul_eq hw₁ hw (J i) D,
    (tendsto_add_atTop_nat (∑ k, C k)).eventually
      (eventually_multiWeightHilbertFunction_nsmul_eq hw₁ hw (⨅ i, J i) D)] with t h₁ h₂
  rw [Polynomial.eval_finsetSum, ← h₂]
  simp_rw [← h₁]
  have h := (hC (t • D)).trans (multiWeightHilbertFunction_mono hpos _ (add_le_add_right hCD _))
  rw [← add_smul] at h
  exact_mod_cast h

/-- **Degree of the Hilbert–Samuel polynomial of an intersection.** Suppose `σ` is finite and the
weights are block weights in which every variable has a positive weight. For finitely many ideals
`J i`, the Hilbert–Samuel polynomial of `⨅ i, J i` along the ray `t • D` has the degree of the sum
of those of the `J i`. -/
theorem natDegree_multiWeightHilbertPolynomial_iInf (hw₁ : ∀ k i, w k i ≤ 1)
    (hw : ∀ i, ∃ k, ∀ k', k' ≠ k → w k' i = 0) (hpos : ∀ i, ∃ k, w k i ≠ 0) {ι : Type*}
    [Fintype ι] (J : ι → Ideal (MvPolynomial σ K)) (D : κ → ℕ) :
    (multiWeightHilbertPolynomial w (⨅ i, J i) D).natDegree =
      (∑ i, multiWeightHilbertPolynomial w (J i) D).natDegree := by
  -- By antitonicity and subadditivity, `H(J i; T) ≤ H(⨅ i, J i; T) ≤ ∑ i, H(J i; T)`.
  have hJi := Filter.eventually_all.2 fun i ↦
    eventually_multiWeightHilbertFunction_nsmul_eq hw₁ hw (J i) D
  refine le_antisymm (Polynomial.natDegree_le_of_eventually_eval_le le_rfl
    (eventually_eval_multiWeightHilbertPolynomial_nonneg hw₁ hw _ D)
    (eventually_eval_multiWeightHilbertPolynomial_iInf_le_sum hw₁ hw J D))
    (Polynomial.natDegree_le_of_eventually_eval_le
      (Polynomial.natDegree_C_mul_le (Fintype.card ι : ℚ) _) ?_ ?_)
  · filter_upwards [hJi] with t h
    rw [Polynomial.eval_finsetSum]
    simp_rw [← h]
    positivity
  · -- `∑ i, H(J i; T) ≤ #ι H(⨅ i, J i; T)`.
    filter_upwards [Filter.eventually_all.2 fun i ↦
      eventually_eval_multiWeightHilbertPolynomial_le_of_le hw₁ hw hpos (iInf_le J i) D] with t h
    rw [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ ↦ h i

/-- **Leading coefficient of the Hilbert–Samuel polynomial of an intersection of comaximal
ideals.** Suppose `σ` and `κ` are finite, the weights are block weights in which every variable has
a positive weight, and `D` has positive entries. For finitely many pairwise comaximal ideals `J i`,
the Hilbert–Samuel polynomial of `⨅ i, J i` along the ray `t • D` has the leading coefficient of
the sum of those of the `J i`. -/
theorem leadingCoeff_multiWeightHilbertPolynomial_iInf [Finite κ] (hw₁ : ∀ k i, w k i ≤ 1)
    (hw : ∀ i, ∃ k, ∀ k', k' ≠ k → w k' i = 0) (hpos : ∀ i, ∃ k, w k i ≠ 0) {ι : Type*}
    [Fintype ι] {J : ι → Ideal (MvPolynomial σ K)} (hJ : Pairwise (Function.onFun IsCoprime J))
    {D : κ → ℕ} (hD : ∀ k, D k ≠ 0) :
    (multiWeightHilbertPolynomial w (⨅ i, J i) D).leadingCoeff =
      (∑ i, multiWeightHilbertPolynomial w (J i) D).leadingCoeff :=
  Polynomial.leadingCoeff_eq_of_eventually_eval_le_of_le_eval_add
    (eventually_eval_multiWeightHilbertPolynomial_iInf_le_sum hw₁ hw J D)
    (exists_eventually_eval_sum_le_multiWeightHilbertPolynomial_iInf hw₁ hw hpos hJ hD).choose_spec

end HilbertPolynomial

end TauCeti.MvPolynomial
