/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Regular.SMul
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.RingTheory.MvPolynomial.WeightFiltration
import Mathlib.Data.Finsupp.Interval
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.Dimension.RankNullity

/-!
# Multidegree Hilbert functions and Philippon's exact-sequence bound

Fix a family of weights `w : κ → σ → ℕ` on the variables of `MvPolynomial σ R`. A polynomial has
*multidegree at most* `D : κ → ℕ` if every monomial `X^u` of its support has weight
`Finsupp.weight (w k) u ≤ D k` for every `k`; these polynomials form the submodule
`TauCeti.MvPolynomial.multiWeightFiltration R w D`, the intersection of the steps `D k` of the
weight filtrations `TauCeti.MvPolynomial.weightFiltration R (w k)`. The case of interest in zero
estimates partitions the variables into blocks `X⁽¹⁾, …, X⁽ᵏ⁾` and takes for `w k` the indicator of
the `k`-th block: then multidegree at most `D` means total degree at most `D k` in each block
`X⁽ᵏ⁾`. Multidegrees add under multiplication, and if every variable has a positive weight for some
`k`, each step is a finite module, spanned by finitely many monomials.

Over a field `K`, the *Hilbert function* of an ideal `I` is

`H(I; D) = dim_K (K[X]_{≤D} + I) / I`,

the dimension of the image of the polynomials of multidegree at most `D` in `K[X] ⧸ I`
(`TauCeti.MvPolynomial.multiWeightHilbertFunction`). It is monotone in `D` and antitone in `I`.
The main result is the exact-sequence bound at the heart of Philippon's upper bound for the
degrees of intersections: if `P` has multidegree at most `D` and is a nonzerodivisor modulo `I`,
then for every `T`,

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
bound the degree of the intersection with a hypersurface. That asymptotic step, which needs the
Hilbert–Samuel polynomial, is not taken here.

## Main definitions

* `TauCeti.MvPolynomial.multiWeightFiltration`: the polynomials of multidegree at most `D`.
* `TauCeti.MvPolynomial.multiWeightHilbertFunction`: the Hilbert function `H(I; D)` of an ideal.

## Main results

* `TauCeti.MvPolynomial.multiWeightFiltration.instGradedMonoid`: multidegrees add under products.
* `TauCeti.MvPolynomial.finite_multiWeightFiltration`: each step is a finite module when every
  variable has a positive weight.
* `IsSMulRegular.finrank_map_sup_span_singleton_add_finrank_map_le`: the exact-sequence bound for
  arbitrary subspaces `F, F'` of a `K`-algebra with `P F' ⊆ F`.
* `TauCeti.MvPolynomial.multiWeightHilbertFunction_sup_span_singleton_add_le`:
  `H(I + (P); D + T) + H(I; T) ≤ H(I; D + T)` for a nonzerodivisor `P` of multidegree `≤ D`.
* `TauCeti.MvPolynomial.sum_multiWeightHilbertFunction_sup_span_singleton_add_le`: its sum along
  the multidegrees `C + s • D`.

## References

* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Springer (2000),
  §5.2.3, §5.2.4, Lemma 5.4, and §8.2.2, §8.2.3, Lemma 8.5 (both chapters by D. Roy).
* P. Philippon, *Lemmes de zéros dans les groupes algébriques commutatifs*, Bull. Soc. Math.
  France 114 (1986), 355–383, Lemma 3.1 and Proposition 3.3.
-/

public section

open Module

namespace IsSMulRegular

open Ideal

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- **Philippon's exact-sequence bound.** Let `P` be a nonzerodivisor modulo an ideal `I` of a
`K`-algebra `A`, and let `F, F'` be subspaces of `A` with `P F' ⊆ F`. Then the dimension of the
image of `F` modulo `I + (P)` plus that of the image of `F'` modulo `I` is at most the dimension of
the image of `F` modulo `I`. -/
theorem finrank_map_sup_span_singleton_add_finrank_map_le {I : Ideal A} {P : A}
    (hP : IsSMulRegular (A ⧸ I) P) {F F' : Submodule K A} (hPF : ∀ x ∈ F', P * x ∈ F)
    [FiniteDimensional K (F.map (Quotient.mkₐ K I).toLinearMap)] :
    finrank K (F.map (Quotient.mkₐ K (I ⊔ span {P})).toLinearMap) +
        finrank K (F'.map (Quotient.mkₐ K I).toLinearMap) ≤
      finrank K (F.map (Quotient.mkₐ K I).toLinearMap) := by
  -- With `ν : A ⧸ I → A ⧸ (I + (P))` the quotient map and `U, V` the images of `F, F'` in `A ⧸ I`,
  -- rank–nullity for `ν` on `U` reduces the claim to embedding `V` into `U ⊓ ker ν`, which
  -- multiplication by `P` does.
  set π := (Quotient.mkₐ K I).toLinearMap
  set ν := (Quotient.factorₐ K (le_sup_left : I ≤ I ⊔ span {P})).toLinearMap
  set U := F.map π
  set V := F'.map π
  let μ := LinearMap.mulLeft K (Ideal.Quotient.mk I P)
  have hμ : Function.Injective μ := fun x y hxy ↦ hP <| by
    simp only [μ, LinearMap.mulLeft_apply] at hxy
    simpa only [Algebra.smul_def, Ideal.Quotient.algebraMap_eq] using hxy
  have hVU : V.map μ ≤ U ⊓ LinearMap.ker ν := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have hy' : μ (π y) = π (P * y) := by simp [π, μ]
    rw [hy', Submodule.mem_inf, LinearMap.mem_ker]
    refine ⟨⟨P * y, hPF y hy, rfl⟩, ?_⟩
    simp only [π, ν, AlgHom.toLinearMap_apply, Quotient.mkₐ_eq_mk, Quotient.factorₐ_apply,
      Quotient.factor_mk, Quotient.eq_zero_iff_mem]
    exact mul_mem_right y _ (mem_sup_right (mem_span_singleton_self P))
  have hmap : F.map (Quotient.mkₐ K (I ⊔ span {P})).toLinearMap = U.map ν := by
    rw [← Quotient.factorₐ_comp_mk K (le_sup_left : I ≤ I ⊔ span {P}), AlgHom.comp_toLinearMap,
      Submodule.map_comp]
  have h₁ := ν.finrank_map_add_finrank_inf_ker U
  have h₂ : finrank K V = finrank K (V.map μ) :=
    (Submodule.equivMapOfInjective μ hμ V).finrank_eq
  have h₃ : finrank K (V.map μ) ≤ finrank K ↥(U ⊓ LinearMap.ker ν) := Submodule.finrank_mono hVU
  rw [hmap, h₂]
  omega

end IsSMulRegular

namespace TauCeti.MvPolynomial

open _root_.MvPolynomial

variable {σ κ : Type*}

section Filtration

variable (R : Type*) [CommSemiring R] (w : κ → σ → ℕ)

/-- The polynomials of *multidegree at most* `D` for the family of weights `w`: those all of whose
monomials `X^u` have weight `Finsupp.weight (w k) u ≤ D k` for every `k`. When `w k` is the
indicator of the `k`-th block of a partition of the variables, these are the polynomials of total
degree at most `D k` in the variables of the `k`-th block, for every `k`. -/
noncomputable def multiWeightFiltration (D : κ → ℕ) : Submodule R (MvPolynomial σ R) :=
  ⨅ k, weightFiltration R (w k) (D k)

variable {R w}

theorem mem_multiWeightFiltration_iff {D : κ → ℕ} {p : MvPolynomial σ R} :
    p ∈ multiWeightFiltration R w D ↔ ∀ u ∈ p.support, ∀ k, Finsupp.weight (w k) u ≤ D k := by
  simp only [multiWeightFiltration, Submodule.mem_iInf, mem_weightFiltration_iff]
  exact ⟨fun h u hu k ↦ h k u hu, fun h k u hu ↦ h u hu k⟩

/-- The polynomials of multidegree at most `D` are those supported on the monomials of
multidegree at most `D`. -/
theorem multiWeightFiltration_eq_restrictSupport (D : κ → ℕ) :
    multiWeightFiltration R w D = restrictSupport R {u | ∀ k, Finsupp.weight (w k) u ≤ D k} :=
  Submodule.ext fun _ ↦ by
    simp only [mem_multiWeightFiltration_iff, mem_restrictSupport_iff, Set.subset_def,
      Finset.mem_coe, Set.mem_ofPred_eq]

@[simp]
theorem monomial_mem_multiWeightFiltration_iff {D : κ → ℕ} {u : σ →₀ ℕ} {r : R} :
    monomial u r ∈ multiWeightFiltration R w D ↔ (∀ k, Finsupp.weight (w k) u ≤ D k) ∨ r = 0 := by
  rw [multiWeightFiltration_eq_restrictSupport]
  exact monomial_mem_restrictSupport R

theorem C_mem_multiWeightFiltration (r : R) (D : κ → ℕ) :
    C r ∈ multiWeightFiltration R w D := by
  rw [C_apply, monomial_mem_multiWeightFiltration_iff]
  exact Or.inl fun k ↦ by simp

theorem X_mem_multiWeightFiltration (i : σ) :
    (X i : MvPolynomial σ R) ∈ multiWeightFiltration R w (fun k ↦ w k i) := by
  simp [X, Finsupp.weight_single]

theorem multiWeightFiltration_mono : Monotone (multiWeightFiltration R w) :=
  fun _ _ h ↦ iInf_mono fun k ↦ weightFiltration_mono (h k)

namespace multiWeightFiltration

/-- Multidegrees add under multiplication. -/
instance instGradedMonoid : SetLike.GradedMonoid (multiWeightFiltration R w) where
  one_mem := by simpa using C_mem_multiWeightFiltration (w := w) (1 : R) 0
  mul_mem D T p q hp hq := Submodule.mem_iInf _ |>.mpr fun k ↦
    SetLike.GradedMul.mul_mem ((Submodule.mem_iInf _).mp hp k) ((Submodule.mem_iInf _).mp hq k)

end multiWeightFiltration

/-- If every variable has a positive weight for some `k`, the polynomials of multidegree at most
`D` in finitely many variables form a finite module: only finitely many monomials have
multidegree at most `D`. -/
theorem finite_multiWeightFiltration [Finite σ] (hw : ∀ i, ∃ k, w k i ≠ 0) (D : κ → ℕ) :
    Module.Finite R (multiWeightFiltration R w D) := by
  classical
  choose k hk using hw
  let S : Set (σ →₀ ℕ) := {u | ∀ k, Finsupp.weight (w k) u ≤ D k}
  have hS : S.Finite := (Set.finite_Icc 0 (Finsupp.equivFunOnFinite.symm fun i ↦ D (k i))).subset
    fun u hu ↦ ⟨zero_le, Finsupp.le_def.mpr fun i ↦ by
      simpa using (Finsupp.le_weight (w (k i)) (hk i) u).trans (hu (k i))⟩
  have : Fintype S := hS.fintype
  rw [multiWeightFiltration_eq_restrictSupport]
  exact .of_basis (basisRestrictSupport R S)

end Filtration

section HilbertFunction

variable {K : Type*} [Field K] (w : κ → σ → ℕ)

/-- The **Hilbert function** `H(I; D) = dim_K (K[X]_{≤D} + I) / I` of an ideal `I` of
`K[X]` for the multidegree defined by the weights `w`: the dimension of the image in `K[X] ⧸ I` of
the polynomials of multidegree at most `D`. -/
noncomputable def multiWeightHilbertFunction (I : Ideal (MvPolynomial σ K)) (D : κ → ℕ) : ℕ :=
  finrank K ((multiWeightFiltration K w D).map (Ideal.Quotient.mkₐ K I).toLinearMap)

variable {w}

/-- The image of the polynomials of multidegree at most `D` in `K[X] ⧸ I` is finite-dimensional
when every variable has a positive weight for some `k`. -/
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

/-- The Hilbert function is monotone in the multidegree. -/
theorem multiWeightHilbertFunction_mono (hw : ∀ i, ∃ k, w k i ≠ 0) (I : Ideal (MvPolynomial σ K)) :
    Monotone (multiWeightHilbertFunction w I) := fun _ D' h ↦
  have := finiteDimensional_map_multiWeightFiltration hw I D'
  Submodule.finrank_mono (Submodule.map_mono (multiWeightFiltration_mono h))

/-- The Hilbert function is antitone in the ideal. -/
theorem multiWeightHilbertFunction_le_of_le (hw : ∀ i, ∃ k, w k i ≠ 0)
    {I J : Ideal (MvPolynomial σ K)} (hIJ : I ≤ J) (D : κ → ℕ) :
    multiWeightHilbertFunction w J D ≤ multiWeightHilbertFunction w I D := by
  have := finiteDimensional_map_multiWeightFiltration hw I D
  rw [multiWeightHilbertFunction, multiWeightHilbertFunction,
    ← Ideal.Quotient.factorₐ_comp_mk K hIJ, AlgHom.comp_toLinearMap, Submodule.map_comp]
  exact Submodule.finrank_map_le _ _

/-- The Hilbert function of any ideal is at most the dimension of the space of polynomials of
multidegree at most `D`. -/
theorem multiWeightHilbertFunction_le_finrank (hw : ∀ i, ∃ k, w k i ≠ 0)
    (I : Ideal (MvPolynomial σ K)) (D : κ → ℕ) :
    multiWeightHilbertFunction w I D ≤ finrank K (multiWeightFiltration K w D) :=
  multiWeightHilbertFunction_bot (K := K) (w := w) D ▸
    multiWeightHilbertFunction_le_of_le hw bot_le D

/-- **Philippon's exact-sequence bound** (W00, Lemmas 5.4 and 8.5). If `P` has multidegree at
most `D` and is a nonzerodivisor modulo `I`, then for every multidegree `T`,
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

/-- **Philippon's exact-sequence bound, summed along a ray.** If `P` has multidegree at most `D`
and is a nonzerodivisor modulo `I`, then along the multidegrees `C + s • D`,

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

end HilbertFunction

end TauCeti.MvPolynomial
