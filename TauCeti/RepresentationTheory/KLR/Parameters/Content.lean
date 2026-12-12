/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Parameters.Specialization
public import TauCeti.RepresentationTheory.KLR.Sequence

/-!
# Fixed-content monicity of cyclotomic resolution scalars

For a sequence of content `ν` and a colour `c`, the product of the factors
`Q(c,iᵣ)(T,vᵣ)` over the strands with `iᵣ ≠ c` has degree
`∑ j ≠ c, νⱼ (-a_cj)` and a leading unit depending only on `ν` and `c`, independently of
all the dot values `vᵣ`. Equal colours are omitted from this sum since `edgeDegree A c c = 0`.
These statements hold after any specialization to a commutative coefficient ring.

With a monic cyclotomic prefix, the same content-dependent unit normalizes the product to a
monic polynomial. In particular the scalar is regular. This is the fixed-content monicity
input for the composite of the presenting maps in the cyclotomic induction resolution.
The degree formula requires a nontrivial target ring; monicity and regularity do not.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.3, Theorem 4.15 and Remark 4.20(i).
-/

public section

noncomputable section

namespace TauCeti.KLR.Parameters

open Polynomial

variable {I k S : Type*} [CommRing k] [CommRing S]
  {A : SymmetrizableDatum I} (P : Parameters A k) {ν : I →₀ ℕ}

open Classical in
/-- The leading unit of the parameter product on content `ν`, omitting colour `c`.
It does not depend on the order of the strands or on their dot values. -/
def parameterProductUnit (ν : I →₀ ℕ) (c : I) : kˣ :=
  ν.prod fun j m => (if h : c = j then 1 else P.t c j h) ^ m

variable [DecidableEq I]

/-- The content formula defining the leading unit. -/
theorem parameterProductUnit_def (ν : I →₀ ℕ) (c : I) :
    P.parameterProductUnit ν c =
      ν.prod (fun j m => (if h : c = j then 1 else P.t c j h) ^ m) := by
  unfold parameterProductUnit
  congr 1
  funext j m
  split_ifs <;> rfl

omit [DecidableEq I] in
/-- The empty parameter product has leading unit one. -/
@[simp]
theorem parameterProductUnit_zero (c : I) : P.parameterProductUnit 0 c = 1 := by
  classical
  simp [parameterProductUnit_def]

omit [DecidableEq I] in
/-- The leading unit is multiplicative under addition of contents. -/
@[simp]
theorem parameterProductUnit_add (μ ν : I →₀ ℕ) (c : I) :
    P.parameterProductUnit (μ + ν) c =
      P.parameterProductUnit μ c * P.parameterProductUnit ν c := by
  classical
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

/-- Computing the leading unit as a product over the strands of any sequence of that content. -/
theorem parameterProductUnit_eq_prod (i : Seq ν) (c : I) :
    P.parameterProductUnit ν c = ∏ r, (if h : c = i r then 1 else P.t c (i r) h) := by
  classical
  rw [parameterProductUnit_def]
  exact (i.prod_apply fun j => if h : c = j then 1 else P.t c j h).symm

variable (i : Seq ν) (c : I) (f : k →+* S) (v : Fin ν.degree → S)

private theorem isUnit_leadingCoeff_parameterFactor (j : I) (w : S) :
    IsUnit (if j = c then (1 : S[X]) else
      MvPolynomial.eval₂ (C.comp f) ![X, C w] (P.Q c j)).leadingCoeff := by
  split_ifs with h
  · simp
  · exact P.isUnit_leadingCoeff_eval₂_Q (Ne.symm h) f w

/-- The leading coefficient of the resolution's parameter product depends only on content,
even after arbitrary specialization of the dots and coefficients. -/
@[simp]
theorem leadingCoeff_prod_eval₂_Q_seq :
    (∏ r, if i r = c then 1 else
      MvPolynomial.eval₂ (C.comp f) ![X, C (v r)] (P.Q c (i r))).leadingCoeff =
        f (P.parameterProductUnit ν c) := by
  classical
  nontriviality S
  rw [leadingCoeff_prod' _ _ (IsUnit.ne_zero (IsUnit.prod_iff.mpr fun r _ =>
      P.isUnit_leadingCoeff_parameterFactor c f (i r) (v r))),
    P.parameterProductUnit_eq_prod i c, Units.coe_prod, map_prod]
  apply Finset.prod_congr rfl
  intro r _
  by_cases h : c = i r
  · simp [h]
  · simp [Ne.symm h, h, P.leadingCoeff_eval₂_Q h]

/-- Over a nontrivial ring, the degree of the parameter product is the content-weighted sum
of the first-variable degrees. -/
@[simp]
theorem natDegree_prod_eval₂_Q_seq [Nontrivial S] :
    (∏ r, if i r = c then 1 else
      MvPolynomial.eval₂ (C.comp f) ![X, C (v r)] (P.Q c (i r))).natDegree =
        ν.sum (fun j m => m * edgeDegree A c j) := by
  classical
  have hunit : (∏ r, (if i r = c then (1 : S[X]) else
      MvPolynomial.eval₂ (C.comp f) ![X, C (v r)] (P.Q c (i r))).leadingCoeff) ≠ 0 := by
    apply IsUnit.ne_zero
    apply IsUnit.prod_iff.mpr
    intro r _
    exact P.isUnit_leadingCoeff_parameterFactor c f (i r) (v r)
  have hs : ∑ r, edgeDegree A c (i r) = ν.sum (fun j m => m * edgeDegree A c j) := by
    simpa using i.sum_apply (fun j => edgeDegree A c j)
  rw [natDegree_prod' _ _ hunit, ← hs]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : i r = c
  · simp [h, edgeDegree_def]
  · simp [h]

/-- The inverse of the content-dependent leading unit makes the resolution scalar monic,
for any monic cyclotomic prefix. -/
theorem monic_normalized_mul_prod_eval₂_Q_seq {p : S[X]} (hp : p.Monic) :
    (C (f ((P.parameterProductUnit ν c)⁻¹ : kˣ)) *
      (p * ∏ r, if i r = c then 1 else
        MvPolynomial.eval₂ (C.comp f) ![X, C (v r)] (P.Q c (i r)))).Monic := by
  apply monic_C_mul_of_mul_leadingCoeff_eq_one
  rw [leadingCoeff_monic_mul hp, P.leadingCoeff_prod_eval₂_Q_seq, ← map_mul]
  simp

/-- The resolution scalar is a nonzerodivisor after every specialization of the dots and
coefficients, for any monic prefix. -/
theorem isRegular_mul_prod_eval₂_Q_seq {p : S[X]} (hp : p.Monic) :
    IsRegular (p * ∏ r, if i r = c then 1 else
      MvPolynomial.eval₂ (C.comp f) ![X, C (v r)] (P.Q c (i r))) :=
  (P.monic_normalized_mul_prod_eval₂_Q_seq i c f v hp).isRegular.of_mul_right

/-- The degree of the resolution scalar is the degree of its prefix plus the fixed-content
parameter degree. In particular a cyclotomic power prefix contributes its highest weight. -/
@[simp]
theorem natDegree_mul_prod_eval₂_Q_seq [Nontrivial S] {p : S[X]} (hp : p.Monic) :
    (p * ∏ r, if i r = c then 1 else
      MvPolynomial.eval₂ (C.comp f) ![X, C (v r)] (P.Q c (i r))).natDegree =
        p.natDegree + ν.sum (fun j m => m * edgeDegree A c j) := by
  rw [hp.natDegree_mul' ?_, P.natDegree_prod_eval₂_Q_seq]
  intro h
  have hcoeff := P.leadingCoeff_prod_eval₂_Q_seq i c f v
  rw [h, leadingCoeff_zero] at hcoeff
  exact ((P.parameterProductUnit ν c).isUnit.map f).ne_zero hcoeff.symm

end TauCeti.KLR.Parameters
