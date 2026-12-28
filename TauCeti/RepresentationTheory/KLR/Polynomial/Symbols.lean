/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Polynomial.Filtration

/-!
# Top components of coloured polynomial crossings

On a homogeneous input, the component of a polynomial crossing in its prescribed shifted
output degree is the crossing for the homogeneous part of the parameters. This includes
same-colour crossings and their negative degree. The identity holds even for parameters
that are not filtered: homogeneity of the input isolates exactly the required component
of the crossing factor. For filtered parameters this computes the generator symbols used
in the comparison of the degree-associated graded polynomial actions.

For filtered parameters, the same comparison holds on arbitrary filtered inputs: only
their top component contributes to the prescribed output component. This form composes
along crossing words.

The polynomial weights and the summand shifts are those of `polynomialGrade`. Coefficients
may lie in any commutative ring, including rings with zero divisors.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2–3.2.3.
-/

public section

noncomputable section

namespace TauCeti.KLR.Parameters

open _root_.MvPolynomial

variable {I σ k : Type*} [LinearOrder I] [CommRing k]
    {A : SymmetrizableDatum I} (P : Parameters A k)

private theorem crossingFactor_rename_component {τ : Type*} [DecidableEq τ]
    (c : τ → I) (a b : τ) :
    weightedHomogeneousComponent
      (fun t ↦ (2 * A.symmetrizer ((c ∘ Equiv.swap a b) t) : ℤ))
      (if c a < c b then -2 * (A.symmetrizer (c a) : ℤ) * A.cartan (c a) (c b) else 0)
      (rename ![b, a] (P.crossingFactor (c a) (c b))) =
      rename ![b, a] (P.homogeneousPart.crossingFactor (c a) (c b)) := by
  have h := weightedHomogeneousComponent_comp_weight
    (fun t ↦ 2 * A.symmetrizer ((c ∘ Equiv.swap a b) t))
    (r := Nat.castAddMonoidHom ℤ) (fun _ _ h => Nat.cast_injective h)
    (if c a < c b then 2 * A.symmetrizer (c a) * edgeDegree A (c a) (c b) else 0)
    (rename ![b, a] (P.crossingFactor (c a) (c b)))
  simp only [Function.comp_def, Nat.coe_castAddMonoidHom, Nat.cast_mul, Nat.cast_ofNat] at h
  split_ifs with hij
  · simpa [hij, natCast_edgeDegree A hij.ne, mul_assoc] using
      h.trans (P.crossingFactor_rename_homogeneousPart c a b)
  · simpa [hij] using h.trans (P.crossingFactor_rename_homogeneousPart c a b)

variable [LinearOrder σ] [Fintype σ]

/-- On a homogeneous input, the component of a crossing in its prescribed shifted degree
is the crossing with homogeneous parameters. This also covers equal colours and negative
output degrees, without assuming that the parameters are filtered. -/
theorem coe_decompose_polynomialGrade_polynomialCrossing_of_mem
    (c : σ → I) {a b : σ} (hab : a ⋖ b) {d : ℤ} {f : MvPolynomial σ k}
    (hf : f ∈ polynomialGrade A c d) :
    (DirectSum.decompose (polynomialGrade A (c ∘ Equiv.swap a b))
      (polynomialCrossing P.crossingFactor (c a) (c b) hab.ne f)
      (d - (A.symmetrizer (c a) : ℤ) * A.cartan (c a) (c b)) : MvPolynomial σ k) =
      polynomialCrossing P.homogeneousPart.crossingFactor (c a) (c b) hab.ne f := by
  by_cases hc : c a = c b
  · have he : polynomialCrossing P.crossingFactor (c a) (c b) hab.ne =
        polynomialCrossing P.homogeneousPart.crossingFactor (c a) (c b) hab.ne := by
      rw [hc, polynomialCrossing_self, polynomialCrossing_self]
    rw [he]
    exact DirectSum.decompose_of_mem_same _
      (P.isHomogeneous_homogeneousPart.polynomialCrossing_mem_polynomialGrade
        c hab hf)
  · rw [coe_decompose_polynomialGrade, polynomialCrossing_apply_of_ne _ hc,
      polynomialCrossing_apply_of_ne _ hc]
    have hrename := isWeightedHomogeneous_rename_swap_of_mem_polynomialGrade A c a b hf
    rw [polynomialShift_crossing_degree A c hab hc]
    let _ := weightedGradedAlgebra k
      (fun t ↦ (2 * A.symmetrizer ((c ∘ Equiv.swap a b) t) : ℤ))
    have hmul := DirectSum.coe_decompose_mul_add_of_right_mem
      (weightedHomogeneousSubmodule k
        (fun t ↦ (2 * A.symmetrizer ((c ∘ Equiv.swap a b) t) : ℤ)))
      (a := rename ![b, a] (P.crossingFactor (c a) (c b))) (i := if c a < c b then
        -2 * (A.symmetrizer (c a) : ℤ) * A.cartan (c a) (c b) else 0) hrename
    simp only [coe_decompose_weightedHomogeneousSubmodule] at hmul
    rw [hmul, crossingFactor_rename_component]

/-- On any filtered input, the top component of a crossing is the homogeneous-parameter
crossing applied to the top input component. Lower input terms do not contribute, even
when the crossing has negative degree. -/
theorem IsFiltered.coe_decompose_polynomialGrade_polynomialCrossing
    {P : Parameters A k} (hP : P.IsFiltered)
    (c : σ → I) {a b : σ} (hab : a ⋖ b) {d : ℤ} {f : MvPolynomial σ k}
    (hf : f ∈ polynomialFiltration A c d) :
    (DirectSum.decompose (polynomialGrade A (c ∘ Equiv.swap a b))
      (polynomialCrossing P.crossingFactor (c a) (c b) hab.ne f)
      (d - (A.symmetrizer (c a) : ℤ) * A.cartan (c a) (c b)) : MvPolynomial σ k) =
      polynomialCrossing P.homogeneousPart.crossingFactor (c a) (c b) hab.ne
        (DirectSum.decompose (polynomialGrade A c) f d : MvPolynomial σ k) := by
  let g : MvPolynomial σ k := DirectSum.decompose (polynomialGrade A c) f d
  have hg : g ∈ polynomialGrade A c d := (DirectSum.decompose (polynomialGrade A c) f d).property
  have hlower := hP.polynomialCrossing_mem_polynomialFiltration c hab
    (sub_decompose_mem_polynomialFiltration A c hf)
  have hz := coe_decompose_polynomialGrade_eq_zero_of_mem_polynomialFiltration A
    (c ∘ Equiv.swap a b) hlower (by omega :
      d - 1 - (A.symmetrizer (c a) : ℤ) * A.cartan (c a) (c b) <
        d - (A.symmetrizer (c a) : ℤ) * A.cartan (c a) (c b))
  rw [map_sub, DirectSum.decompose_sub, DirectSum.sub_apply, Submodule.coe_sub,
    sub_eq_zero] at hz
  exact hz.trans (P.coe_decompose_polynomialGrade_polynomialCrossing_of_mem c hab hg)

end TauCeti.KLR.Parameters
