/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.FreeCommMonoidCharacter
public import TauCeti.RepresentationTheory.KLR.Parameters.Specialization
public import TauCeti.RepresentationTheory.KLR.Sequence

/-!
# Fixed-content monicity of cyclotomic resolution scalars

For a sequence of content `ν` and a colour `c`, the product of the factors
`Q(c,iᵣ)(T,vᵣ)` over the strands with `c ≠ iᵣ` has degree
`∑ j ≠ c, νⱼ (-a_cj)` and a leading unit depending only on `ν` and `c`, independently of
all the dot values `vᵣ`. Equal colours are omitted from this sum since `edgeDegree A c c = 0`.
The leading-unit statement holds after any specialization to a commutative coefficient ring;
the degree formula holds after any specialization to a nontrivial commutative ring.

With a monic cyclotomic prefix, the same content-dependent unit normalizes the product to a
monic polynomial. Regularity of the scalar follows factorwise from
`TauCeti.KLR.Parameters.isRegular_eval₂_Q` and `IsRegular.prod`. This is the fixed-content monicity
input for the composite of the presenting maps in the cyclotomic induction resolution.
Monicity and regularity do not require a nontrivial target ring.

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
def parameterProductLeadingUnit (ν : I →₀ ℕ) (c : I) : kˣ :=
  (freeCommMonoidCharEquiv.symm (fun j => if h : c = j then 1 else P.t c j h))
    (Multiplicative.ofAdd ν)

/-- The content formula defining the leading unit. -/
theorem parameterProductLeadingUnit_def (ν : I →₀ ℕ) (c : I) [∀ j, Decidable (c = j)] :
    P.parameterProductLeadingUnit ν c =
      ν.prod (fun j m => (if h : c = j then 1 else P.t c j h) ^ m) := by
  unfold parameterProductLeadingUnit
  rw [freeCommMonoidCharEquiv_symm_apply_ofAdd]
  congr 1
  funext j m
  split_ifs <;> rfl

/-- The empty parameter product has leading unit one. -/
@[simp]
theorem parameterProductLeadingUnit_zero (c : I) : P.parameterProductLeadingUnit 0 c = 1 := by
  classical
  unfold parameterProductLeadingUnit
  exact map_one (freeCommMonoidCharEquiv.symm (fun j => if h : c = j then 1 else P.t c j h))

/-- The leading unit is multiplicative under addition of contents. -/
@[simp]
theorem parameterProductLeadingUnit_add (μ ν : I →₀ ℕ) (c : I) :
    P.parameterProductLeadingUnit (μ + ν) c =
      P.parameterProductLeadingUnit μ c * P.parameterProductLeadingUnit ν c := by
  classical
  unfold parameterProductLeadingUnit
  exact map_mul (freeCommMonoidCharEquiv.symm (fun j => if h : c = j then 1 else P.t c j h))
    (Multiplicative.ofAdd μ) (Multiplicative.ofAdd ν)

/-- The leading unit on the content of a single colour. -/
@[simp]
theorem parameterProductLeadingUnit_single (j : I) (m : ℕ) (c : I) [Decidable (c = j)] :
    P.parameterProductLeadingUnit (Finsupp.single j m) c =
      (if h : c = j then 1 else P.t c j h) ^ m := by
  classical
  rw [parameterProductLeadingUnit_def, Finsupp.prod_single_index (by simp)]
  congr 1
  split_ifs <;> rfl

/-- The omitted colour contributes nothing to the leading unit. -/
@[simp]
theorem parameterProductLeadingUnit_single_self (c : I) (m : ℕ) :
    P.parameterProductLeadingUnit (Finsupp.single c m) c = 1 := by
  classical
  simp

/-- `m` copies of a colour `j` distinct from the omitted colour `c` contribute the `m`th power
of the leading parameter unit `P.t c j h`. -/
@[simp]
theorem parameterProductLeadingUnit_single_of_ne {j c : I} (h : c ≠ j) (m : ℕ) :
    P.parameterProductLeadingUnit (Finsupp.single j m) c = P.t c j h ^ m := by
  classical
  simp [h]

/-- The leading unit commutes with changing the coefficient ring. -/
@[simp]
theorem parameterProductLeadingUnit_map (f : k →+* S) (ν : I →₀ ℕ) (c : I) :
    (P.map f).parameterProductLeadingUnit ν c =
      Units.map f.toMonoidHom (P.parameterProductLeadingUnit ν c) := by
  classical
  simp only [parameterProductLeadingUnit_def, Finsupp.prod, map_prod, map_pow, apply_dite,
    map_one, map_t]

/-- Computing the leading unit as a product over the strands of any sequence of that content. -/
theorem parameterProductLeadingUnit_eq_prod (i : Seq ν) (c : I)
    [DecidablePred fun r : Fin ν.degree => c ≠ i r] :
    P.parameterProductLeadingUnit ν c = ∏ r, (if h : c ≠ i r then P.t c (i r) h else 1) := by
  classical
  rw [parameterProductLeadingUnit_def, ← i.prod_comp fun j => if h : c = j then 1 else P.t c j h]
  refine Finset.prod_congr rfl fun r _ => ?_
  by_cases h : c = i r <;> simp [h]

variable (i : Seq ν) (c : I) [DecidablePred fun r : Fin ν.degree => c ≠ i r]
  (f : k →+* S) (v : Fin ν.degree → S)

/-- The leading coefficient of the resolution's parameter product depends only on content,
even after arbitrary specialization of the dots and coefficients. -/
theorem leadingCoeff_prod_eval₂_Q_seq :
    (∏ r ∈ Finset.univ.filter (fun r => c ≠ i r),
      MvPolynomial.eval₂ (C.comp f) ![X, C (v r)] (P.Q c (i r))).leadingCoeff =
        f (P.parameterProductLeadingUnit ν c) := by
  rw [P.leadingCoeff_prod_eval₂_Q _ (fun _ => c) i (fun r hr => (Finset.mem_filter.1 hr).2),
    P.parameterProductLeadingUnit_eq_prod i c, Finset.prod_dite]
  simp only [Finset.prod_const_one, mul_one, Units.coe_prod, map_prod, Finset.univ_eq_attach]

/-- Over a nontrivial ring, the degree of the parameter product is the content-weighted sum
of the first-variable degrees. -/
theorem natDegree_prod_eval₂_Q_seq [Nontrivial S] :
    (∏ r ∈ Finset.univ.filter (fun r => c ≠ i r),
      MvPolynomial.eval₂ (C.comp f) ![X, C (v r)] (P.Q c (i r))).natDegree =
        ν.sum (fun j m => m * edgeDegree A c j) := by
  rw [P.natDegree_prod_eval₂_Q _ (fun _ => c) i (fun r hr => (Finset.mem_filter.1 hr).2),
    Finset.sum_filter_of_ne fun r _ h => ?_]
  · simpa using i.sum_comp (fun j => edgeDegree A c j)
  · rintro rfl
    simp [edgeDegree_def] at h

/-- The inverse of the content-dependent leading unit makes the resolution scalar monic,
for any monic cyclotomic prefix. -/
theorem monic_normalized_mul_prod_eval₂_Q_seq {p : S[X]} (hp : p.Monic) :
    (C (f ((P.parameterProductLeadingUnit ν c)⁻¹ : kˣ)) *
      (p * ∏ r ∈ Finset.univ.filter (fun r => c ≠ i r),
        MvPolynomial.eval₂ (C.comp f) ![X, C (v r)] (P.Q c (i r)))).Monic := by
  apply monic_C_mul_of_mul_leadingCoeff_eq_one
  rw [leadingCoeff_monic_mul hp, P.leadingCoeff_prod_eval₂_Q_seq, ← map_mul]
  simp

/-- The degree of the resolution scalar is the degree of its nonzero prefix plus the
fixed-content parameter degree. In particular a cyclotomic prefix `X ^ (Λ c)` contributes the
colour component `Λ c`. -/
@[simp]
theorem natDegree_mul_prod_eval₂_Q_seq {p : S[X]} (hp : p ≠ 0) :
    (p * ∏ r ∈ Finset.univ.filter (fun r => c ≠ i r),
      MvPolynomial.eval₂ (C.comp f) ![X, C (v r)] (P.Q c (i r))).natDegree =
        p.natDegree + ν.sum (fun j m => m * edgeDegree A c j) := by
  have : Nontrivial S := nontrivial_iff.mp (nontrivial_of_ne p 0 hp)
  rw [natDegree_mul' ?_, P.natDegree_prod_eval₂_Q_seq]
  rw [P.leadingCoeff_prod_eval₂_Q_seq]
  exact ((P.parameterProductLeadingUnit ν c).isUnit.map f).mul_left_eq_zero.not.mpr
    (leadingCoeff_ne_zero.mpr hp)

end TauCeti.KLR.Parameters
