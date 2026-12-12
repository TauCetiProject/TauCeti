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
The degree formula for the parameter product alone requires a nontrivial target ring;
monicity and regularity do not.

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

/-- The leading unit on the content of a single colour. -/
@[simp]
theorem parameterProductUnit_single (j : I) (m : ℕ) (c : I) :
    P.parameterProductUnit (Finsupp.single j m) c = (if h : c = j then 1 else P.t c j h) ^ m := by
  rw [parameterProductUnit_def, Finsupp.prod_single_index (by simp)]

/-- Computing the leading unit as a product over the strands of any sequence of that content. -/
theorem parameterProductUnit_eq_prod (i : Seq ν) (c : I) :
    P.parameterProductUnit ν c = ∏ r, (if h : c = i r then 1 else P.t c (i r) h) := by
  classical
  rw [parameterProductUnit_def]
  exact (i.prod_comp fun j => if h : c = j then 1 else P.t c j h).symm

variable (i : Seq ν) (c : I) (f : k →+* S) (v : Fin ν.degree → S)

private theorem prod_ite_eq_prod_filter {M : Type*} [CommMonoid M] (g : Fin ν.degree → M) :
    (∏ r, if i r = c then 1 else g r) = ∏ r ∈ Finset.univ.filter (fun r => c ≠ i r), g r := by
  rw [Finset.prod_filter]
  exact Finset.prod_congr rfl fun r _ => by by_cases h : c = i r <;> simp [h, eq_comm]

/-- The leading coefficient of the resolution's parameter product depends only on content,
even after arbitrary specialization of the dots and coefficients. -/
@[simp]
theorem leadingCoeff_prod_eval₂_Q_seq :
    (∏ r, if i r = c then 1 else
      MvPolynomial.eval₂ (C.comp f) ![X, C (v r)] (P.Q c (i r))).leadingCoeff =
        f (P.parameterProductUnit ν c) := by
  rw [prod_ite_eq_prod_filter, P.leadingCoeff_prod_eval₂_Q _ (fun _ => c) i
      (fun r hr => (Finset.mem_filter.1 hr).2),
    P.parameterProductUnit_eq_prod i c, Finset.prod_dite]
  simp only [Finset.prod_const_one, one_mul, Units.coe_prod, map_prod, Finset.univ_eq_attach]

/-- Over a nontrivial ring, the degree of the parameter product is the content-weighted sum
of the first-variable degrees. -/
@[simp]
theorem natDegree_prod_eval₂_Q_seq [Nontrivial S] :
    (∏ r, if i r = c then 1 else
      MvPolynomial.eval₂ (C.comp f) ![X, C (v r)] (P.Q c (i r))).natDegree =
        ν.sum (fun j m => m * edgeDegree A c j) := by
  rw [prod_ite_eq_prod_filter, P.natDegree_prod_eval₂_Q _ (fun _ => c) i
      (fun r hr => (Finset.mem_filter.1 hr).2), Finset.sum_filter_of_ne fun r _ h => ?_]
  · simpa using i.sum_comp (fun j => edgeDegree A c j)
  · rintro rfl
    simp [edgeDegree_def] at h

/-- The inverse of the content-dependent leading unit makes the resolution scalar monic,
for any monic cyclotomic prefix. -/
theorem monic_normalized_mul_prod_eval₂_Q_seq {p : S[X]} (hp : p.Monic) :
    (C (f ((P.parameterProductUnit ν c)⁻¹ : kˣ)) *
      (p * ∏ r, if i r = c then 1 else
        MvPolynomial.eval₂ (C.comp f) ![X, C (v r)] (P.Q c (i r)))).Monic := by
  apply monic_C_mul_of_mul_leadingCoeff_eq_one
  rw [leadingCoeff_monic_mul hp, P.leadingCoeff_prod_eval₂_Q_seq, ← map_mul]
  simp

/-- The parameter product is a nonzerodivisor after every specialization of the dots and
coefficients. -/
theorem isRegular_prod_eval₂_Q_seq :
    IsRegular (∏ r, if i r = c then 1 else
      MvPolynomial.eval₂ (C.comp f) ![X, C (v r)] (P.Q c (i r))) := by
  simpa using (P.monic_normalized_mul_prod_eval₂_Q_seq i c f v monic_one).isRegular.of_mul_right

/-- The resolution scalar is a nonzerodivisor after every specialization of the dots and
coefficients, for any regular (for instance monic) prefix. -/
theorem isRegular_mul_prod_eval₂_Q_seq {p : S[X]} (hp : IsRegular p) :
    IsRegular (p * ∏ r, if i r = c then 1 else
      MvPolynomial.eval₂ (C.comp f) ![X, C (v r)] (P.Q c (i r))) :=
  hp.mul (P.isRegular_prod_eval₂_Q_seq i c f v)

/-- The degree of the resolution scalar is the degree of its nonzero prefix plus the
fixed-content parameter degree. In particular a cyclotomic power prefix contributes its
highest weight. -/
@[simp]
theorem natDegree_mul_prod_eval₂_Q_seq {p : S[X]} (hp : p ≠ 0) :
    (p * ∏ r, if i r = c then 1 else
      MvPolynomial.eval₂ (C.comp f) ![X, C (v r)] (P.Q c (i r))).natDegree =
        p.natDegree + ν.sum (fun j m => m * edgeDegree A c j) := by
  have : Nontrivial S := nontrivial_iff.mp (nontrivial_of_ne p 0 hp)
  rw [natDegree_mul' ?_, P.natDegree_prod_eval₂_Q_seq]
  rw [P.leadingCoeff_prod_eval₂_Q_seq]
  exact ((P.parameterProductUnit ν c).isUnit.map f).mul_left_eq_zero.not.mpr
    (leadingCoeff_ne_zero.mpr hp)

end TauCeti.KLR.Parameters
