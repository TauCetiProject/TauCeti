/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.RingTheory.MvPolynomial.FirstJet
public import TauCeti.RingTheory.TrivSqZeroExt

/-!
# Double points in affine space

For finitely many points `Pᵢ : σ → R`, `TauCeti.doubleIdeal P` is the square `(⋂ᵢ 𝔪_{Pᵢ})²` of the
ideal of polynomials vanishing at all of them, `𝔪_P = ker (eval P)`. The quotient
`R[X] ⧸ doubleIdeal P` is the coordinate ring of the affine scheme of the doubled points `2Pᵢ`.

Over a field, the ideals of distinct points are pairwise coprime, so `doubleIdeal P` is the
intersection `⋂ᵢ 𝔪_{Pᵢ}²` of the squared point ideals, also when points are repeated. For distinct
points, the Chinese remainder theorem splits the quotient into the local factors
`k[X] ⧸ 𝔪_{Pᵢ}²`. For finitely many variables, each factor is the algebra of first jets
`TrivSqZeroExt k (σ → k)` (`TauCeti.ker_jetAlgebra`), so
`k[X] ⧸ doubleIdeal P ≃ₐ[k] ∏ᵢ TrivSqZeroExt k (σ → k)`, sending the class of `f` to its values
and gradients at the points. In particular values and first derivatives at distinct points can be
prescribed independently by some polynomial, and with `r` variables and `n` points the quotient
has dimension `n (r + 1)`, the length of `n` distinct double points in `r`-space. The product of
square-zero algebras keeps the nilpotents: it is not the product of the residue fields.

## Main definitions

* `TauCeti.doubleIdeal P`: the square of the ideal of the points `Pᵢ`.
* `TauCeti.doublePointQuotientEquiv`: for distinct points over a field, the quotient by
  `doubleIdeal P` is the product of the first-jet algebras at the points.

## Main results

* `TauCeti.doubleIdeal_eq_iInf`: for finitely many points over a field,
  `doubleIdeal P = ⋂ᵢ 𝔪_{Pᵢ}²`.
* `TauCeti.mem_doubleIdeal_iff`: a polynomial lies in `doubleIdeal P` exactly when its value and
  first partial derivatives vanish at every point.
* `TauCeti.exists_forall_jetAlgebra_eq`: first jets at distinct points can be prescribed
  independently.
* `TauCeti.finrank_quotient_doubleIdeal`: `n` distinct double points in `r`-space have length
  `n (r + 1)`.

## References

* J.-M. Couveignes, *Enumerating number fields*, Ann. of Math. 192 (2020), 487–497, §3.
-/

public section

namespace TauCeti

open MvPolynomial Function

variable {σ ι : Type*}

/-- The ideal of the doubled points `2Pᵢ`: the square of the ideal of polynomials vanishing at
every point `Pᵢ`. Repetitions among the points are allowed. -/
noncomputable def doubleIdeal {R : Type*} [CommSemiring R] (P : ι → σ → R) :
    Ideal (MvPolynomial σ R) :=
  (⨅ i, RingHom.ker (eval (P i))) ^ 2

theorem doubleIdeal_def {R : Type*} [CommSemiring R] (P : ι → σ → R) :
    doubleIdeal P = (⨅ i, RingHom.ker (eval (P i))) ^ 2 :=
  (rfl)

/-- Reindexing the points does not change the ideal of the doubled points. -/
theorem doubleIdeal_comp {R ι' : Type*} [CommSemiring R] (P : ι → σ → R) (e : ι' ≃ ι) :
    doubleIdeal (P ∘ e) = doubleIdeal P := by
  simp only [doubleIdeal_def, Function.comp_apply]
  rw [e.iInf_comp (g := fun i ↦ RingHom.ker (eval (P i)))]

section Field

variable {k : Type*} [Field k] {P : ι → σ → k}

variable (P) in
/-- For finitely many points over a field, the square of the ideal of the points is the intersection
of the squares of the ideals of the individual points. Repetitions among the points are allowed. -/
theorem doubleIdeal_eq_iInf [Finite ι] :
    doubleIdeal P = ⨅ i, RingHom.ker (eval (P i)) ^ 2 := by
  -- Repeated points change neither side, so the points may be indexed by their set.
  rw [doubleIdeal_def, ← iInf_range' (fun x ↦ RingHom.ker (eval x)) P,
    ← iInf_range' (fun x ↦ RingHom.ker (eval x) ^ 2) P]
  cases nonempty_fintype (Set.range P)
  have hcop {f : Set.range P → Ideal (MvPolynomial σ k)} (hf : Pairwise (IsCoprime on f)) :
      ∏ i, f i = ⨅ i, f i := by
    simpa using Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := Finset.univ) fun i _ j _ h ↦ hf h
  rw [← hcop fun x y h ↦ isCoprime_ker_eval (Subtype.coe_injective.ne h),
    ← hcop fun x y h ↦ isCoprime_ker_eval_sq (Subtype.coe_injective.ne h), Finset.prod_pow]

section JetAlgebra

variable [DecidableEq σ] [Finite σ]

variable (P) in
/-- For finitely many points over a field, the ideal of the doubled points is the intersection of
the kernels of the first jets at the points. -/
theorem doubleIdeal_eq_iInf_ker_jetAlgebra [Finite ι] :
    doubleIdeal P =
      ⨅ i, RingHom.ker (jetAlgebra (P i) : MvPolynomial σ k →+* TrivSqZeroExt k (σ → k)) := by
  simp only [doubleIdeal_eq_iInf P, ker_jetAlgebra]

/-- **Simultaneous first-jet interpolation.** At finitely many distinct points in finitely many
variables over a field, any values and gradients are the values and gradients of a single
polynomial. -/
theorem exists_forall_jetAlgebra_eq [Finite ι] (hP : Function.Injective P)
    (y : ι → TrivSqZeroExt k (σ → k)) : ∃ f : MvPolynomial σ k, ∀ i, jetAlgebra (P i) f = y i := by
  choose g hg using fun i ↦ jetAlgebra_surjective (P i) (y i)
  have hcop : Pairwise (IsCoprime on fun i ↦
      RingHom.ker (jetAlgebra (P i) : MvPolynomial σ k →+* TrivSqZeroExt k (σ → k))) :=
    fun i j h ↦ by
    simpa only [ker_jetAlgebra] using isCoprime_ker_eval_sq (hP.ne h)
  obtain ⟨f, hf⟩ := Ideal.exists_forall_sub_mem_ideal hcop g
  refine ⟨f, fun i ↦ ?_⟩
  rw [← hg i, ← sub_eq_zero, ← map_sub]
  exact hf i

/-- For finitely many distinct points in finitely many variables over a field, the coordinate ring
of the doubled points is the product of the first-jet algebras at the points: the class of `f` is
sent to the values and gradients of `f` at the points (`TauCeti.doublePointQuotientEquiv_mk`). -/
noncomputable def doublePointQuotientEquiv [Finite ι] (hP : Function.Injective P) :
    (MvPolynomial σ k ⧸ doubleIdeal P) ≃ₐ[k] (ι → TrivSqZeroExt k (σ → k)) :=
  (Ideal.quotientEquivAlgOfEq k <| by
      rw [doubleIdeal_eq_iInf_ker_jetAlgebra P]
      ext f
      simp [RingHom.mem_ker, funext_iff]).trans
    (Ideal.quotientKerAlgEquivOfSurjective
      (f := AlgHom.pi fun i ↦ jetAlgebra (P i)) <| show Surjective _ from fun y ↦ by
        obtain ⟨f, hf⟩ := exists_forall_jetAlgebra_eq hP y
        exact ⟨f, funext hf⟩)

/-- The class of `f` modulo the ideal of the doubled points corresponds to the first jets of `f`
at the points. -/
@[simp]
theorem doublePointQuotientEquiv_mk [Finite ι] (hP : Function.Injective P)
    (f : MvPolynomial σ k) :
    doublePointQuotientEquiv hP (Ideal.Quotient.mk _ f) = fun i ↦ jetAlgebra (P i) f := by
  funext i
  simp [doublePointQuotientEquiv]

end JetAlgebra

/-- For finitely many points over a field, a polynomial lies in the ideal of the doubled points
exactly when its value and all its first partial derivatives vanish at every point. -/
theorem mem_doubleIdeal_iff [Finite σ] [Finite ι] {f : MvPolynomial σ k} :
    f ∈ doubleIdeal P ↔ ∀ i, eval (P i) f = 0 ∧ ∀ j, eval (P i) (pderiv j f) = 0 := by
  classical
  simp [doubleIdeal_eq_iInf_ker_jetAlgebra P, RingHom.mem_ker, jetAlgebra_eq_zero_iff]

/-- **Length of distinct double points.** Over a field, `n` distinct doubled points in affine
`r`-space have length `n (r + 1)`: the quotient by their ideal has dimension `n (r + 1)`. -/
theorem finrank_quotient_doubleIdeal [Fintype ι] [Fintype σ] (hP : Function.Injective P) :
    Module.finrank k (MvPolynomial σ k ⧸ doubleIdeal P) =
      Fintype.card ι * (Fintype.card σ + 1) := by
  classical
  rw [(doublePointQuotientEquiv hP).toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
  simp [TrivSqZeroExt.finrank_eq_finrank_add_one]

end Field

end TauCeti
