/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.SquarefreeBasis
public import TauCeti.RingTheory.MvPolynomial.Lazard.Map
import TauCeti.RingTheory.MvPolynomial.GCDMonoid

/-!
# Lazard content and multiplicity reconstruction from squarefree bases

Moving the distinguished polynomial variable into the coefficient ring preserves the
squarefree-basis reconstruction under multiplicative Lazard evaluation. The scalar factor
contains the evaluated content and a unit, and the removed base exponents are the content
exponents plus a weighted sum of the basis exponents. The weights do not depend on the base
point, so invariant content and basis exponents give invariant input exponents.

Likewise the root multiplicities of an input's Lazard evaluation are weighted sums of the
basis multiplicities, with weights independent of the base point, including where ordinary
specialization is nullified. So invariant basis multiplicities give invariant input
multiplicities; zero inputs have multiplicity zero. When every basis member divides a nonzero
input, the roots of the nonzero inputs' Lazard evaluations are exactly the roots of the basis
evaluations.

## References

S. McCallum, A. Parusiński, L. Paunescu, *Validity proof of Lazard's method for CAD
construction*, Journal of Symbolic Computation 92 (2019), Sections 2 and 5.
The factorizations are `Finset.IsSquarefreeBasis.exists_eq_C_content_mul_unit_mul_prod` and
`Finset.IsSquarefreeBasis.exists_rootMultiplicity_eq_sum`;
the multiplicative evaluation is `MvPolynomial.lazardEvalHom`.
-/

public section

open MvPolynomial Polynomial

namespace Finset

variable {R : Type*} [CommRing R] {n : ℕ}
  {F B : Finset (Polynomial (MvPolynomial (Fin n) R))}

local notation "swap" =>
  (AlgEquiv.trans (AlgEquiv.symm (optionEquivLeft R (Fin n)))
    (optionEquivRight R (Fin n)))

namespace IsSquarefreeBasis

section Content

variable [NormalizedGCDMonoid (MvPolynomial (Fin n) R)]

/-- The Lazard evaluation of each input is a scalar times the product of powers
of the Lazard evaluations of its basis factors. The scalar contains the Lazard-evaluated
content and a unit, and the same factorization works at every base point. -/
theorem exists_lazardEval_eq_C_mul_prod (hB : F.IsSquarefreeBasis B)
    {f : Polynomial (MvPolynomial (Fin n) R)} (hf : f ∈ F) :
    ∃ (u : (MvPolynomial (Fin n) R)ˣ) (e : Polynomial (MvPolynomial (Fin n) R) → ℕ),
      ∀ a : Fin n → R, (swap f).lazardEval (Polynomial.C ∘ a) =
        Polynomial.C (f.content.lazardEval a * (u : MvPolynomial (Fin n) R).lazardEval a) *
          ∏ b ∈ B, (swap b).lazardEval (Polynomial.C ∘ a) ^ e b := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact ⟨1, 0, fun a ↦ Subsingleton.elim _ _⟩
  have := isDomain_of_normalizedGCDMonoid (σ := Fin n) (R := R)
  obtain ⟨u, e, hfe⟩ := hB.exists_eq_C_content_mul_unit_mul_prod hf
  refine ⟨u, e, fun a ↦ ?_⟩
  conv_lhs => rw [hfe]
  rw [map_mul, optionEquivRight_optionEquivLeft_symm_C, lazardEval_mul,
    lazardEval_map Polynomial.C Polynomial.C_injective, lazardEval_mul]
  congr 1
  simp only [map_prod, map_pow]
  simpa only [map_pow, lazardEvalHom_apply] using
    map_prod (lazardEvalHom (Polynomial.C ∘ a)) (fun b ↦ swap b ^ e b) B

/-- The removed base exponents of an input are the content exponents plus the
weighted sum of the basis exponents. The weights do not depend on the base point. -/
theorem exists_lazardExponent_eq_content_add_sum (hB : F.IsSquarefreeBasis B)
    {f : Polynomial (MvPolynomial (Fin n) R)} (hf : f ∈ F) :
    ∃ e : Polynomial (MvPolynomial (Fin n) R) → ℕ, ∀ a : Fin n → R,
      (swap f).lazardExponent (Polynomial.C ∘ a) = f.content.lazardExponent a +
        ∑ b ∈ B, e b • (swap b).lazardExponent (Polynomial.C ∘ a) := by
  rcases eq_or_ne f 0 with rfl | hf0
  · exact ⟨0, fun a ↦ by simp⟩
  rcases subsingleton_or_nontrivial R with _ | _
  · exact ⟨0, fun a ↦ by simp [Subsingleton.elim (swap f) 0, Subsingleton.elim f.content 0]⟩
  have := isDomain_of_normalizedGCDMonoid (σ := Fin n) (R := R)
  obtain ⟨u, e, hfe⟩ := hB.exists_eq_C_content_mul_unit_mul_prod hf
  refine ⟨e, fun a ↦ ?_⟩
  have hc : f.content ≠ 0 := fun h ↦ hf0 (content_eq_zero_iff.mp h)
  have hu : (u : MvPolynomial (Fin n) R).lazardExponent a = 0 :=
    lazardExponent_eq_zero_of_eval_ne_zero (u.isUnit.map (MvPolynomial.eval a)).ne_zero
  have hb : ∀ b ∈ B, swap b ≠ 0 := fun b hb ↦
    EmbeddingLike.map_ne_zero_iff.mpr (hB.isPrimitive b hb).ne_zero
  have hc' : MvPolynomial.map Polynomial.C (f.content * (u : MvPolynomial (Fin n) R)) ≠ 0 := by
    exact (map_ne_zero_iff _ (MvPolynomial.map_injective Polynomial.C
      Polynomial.C_injective)).mpr (mul_ne_zero hc u.ne_zero)
  conv_lhs => rw [hfe, map_mul, optionEquivRight_optionEquivLeft_symm_C]
  simp only [map_prod, map_pow]
  rw [lazardExponent_mul hc'
      (Finset.prod_ne_zero_iff.mpr fun b hb' ↦ pow_ne_zero _ (hb b hb')),
    lazardExponent_map Polynomial.C Polynomial.C_injective,
    lazardExponent_mul hc u.ne_zero, hu, add_zero,
    lazardExponent_prod B _ (fun b hb' ↦ pow_ne_zero _ (hb b hb'))]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun b _ ↦
    lazardExponent_pow _ _)

/-- Invariant content and basis exponents give invariant input exponents, including
zero inputs. No connectedness or nonnullification hypothesis is required. -/
theorem lazardExponent_eq (hB : F.IsSquarefreeBasis B)
    {f : Polynomial (MvPolynomial (Fin n) R)} (hf : f ∈ F) {a a' : Fin n → R}
    (hc : f.content.lazardExponent a = f.content.lazardExponent a')
    (hb : ∀ b ∈ B, (swap b).lazardExponent (Polynomial.C ∘ a) =
      (swap b).lazardExponent (Polynomial.C ∘ a')) :
    (swap f).lazardExponent (Polynomial.C ∘ a) =
      (swap f).lazardExponent (Polynomial.C ∘ a') := by
  obtain ⟨e, he⟩ := hB.exists_lazardExponent_eq_content_add_sum hf
  rw [he a, he a', hc]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun b hb' ↦ congrArg (e b • ·) (hb b hb'))

end Content

section Multiplicity

variable [IsDomain R]

/-- The multiplicities in an input's Lazard evaluation are fixed weighted sums
of the multiplicities in the basis evaluations, even on nullified ordinary fibers. -/
theorem exists_rootMultiplicity_lazardEval_eq_sum (hB : F.IsSquarefreeBasis B)
    {f : Polynomial (MvPolynomial (Fin n) R)} (hf : f ∈ F) :
    ∃ e : Polynomial (MvPolynomial (Fin n) R) → ℕ, ∀ (a : Fin n → R) (t : R),
      ((swap f).lazardEval (Polynomial.C ∘ a)).rootMultiplicity t =
        ∑ b ∈ B, e b * ((swap b).lazardEval (Polynomial.C ∘ a)).rootMultiplicity t := by
  rcases eq_or_ne f 0 with rfl | hf0
  · exact ⟨0, fun a t ↦ by simp⟩
  obtain ⟨e, he⟩ := hB.exists_rootMultiplicity_eq_sum (A := R) hf
  refine ⟨e, fun a t ↦ ?_⟩
  let φ : Polynomial (MvPolynomial (Fin n) R) →*₀ Polynomial R :=
    (lazardEvalHom (Polynomial.C ∘ a)).comp (swap).toRingHom.toMonoidWithZeroHom
  have hφ (g : Polynomial (MvPolynomial (Fin n) R)) :
      φ g = (swap g).lazardEval (Polynomial.C ∘ a) := by
    simp only [φ, MonoidWithZeroHom.comp_apply, RingHom.coe_toMonoidWithZeroHom,
      RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, AlgEquiv.coe_toRingEquiv,
      lazardEvalHom_apply]
  have hC (c : MvPolynomial (Fin n) R) : ∃ r : R, φ (Polynomial.C c) = Polynomial.C r := by
    refine ⟨c.lazardEval a, ?_⟩
    rw [hφ, optionEquivRight_optionEquivLeft_symm_C,
      lazardEval_map Polynomial.C Polynomial.C_injective]
  have hp : swap f ≠ 0 := EmbeddingLike.map_ne_zero_iff.mpr hf0
  simpa only [hφ] using he φ hC ((hφ f).symm ▸ lazardEval_ne_zero hp _) t

/-- Equal basis root multiplicities imply equal input root multiplicities after Lazard
evaluation. The base points and root coordinates may both differ. -/
theorem rootMultiplicity_lazardEval_eq (hB : F.IsSquarefreeBasis B)
    {f : Polynomial (MvPolynomial (Fin n) R)} (hf : f ∈ F)
    {a a' : Fin n → R} {t t' : R}
    (hb : ∀ b ∈ B, ((swap b).lazardEval (Polynomial.C ∘ a)).rootMultiplicity t =
      ((swap b).lazardEval (Polynomial.C ∘ a')).rootMultiplicity t') :
    ((swap f).lazardEval (Polynomial.C ∘ a)).rootMultiplicity t =
      ((swap f).lazardEval (Polynomial.C ∘ a')).rootMultiplicity t' := by
  obtain ⟨e, he⟩ := hB.exists_rootMultiplicity_lazardEval_eq_sum hf
  rw [he a t, he a' t']
  exact Finset.sum_congr rfl fun b hb' ↦ congrArg (e b * ·) (hb b hb')

/-- If every basis member divides a nonzero input, the union of the roots in `R` of the nonzero
inputs' Lazard evaluations is exactly the union of the roots of the basis evaluations. Thus a
complete basis stack also covers the input family, and every basis section is used by an input. -/
theorem exists_isRoot_lazardEval_iff (hB : F.IsSquarefreeBasis B)
    (hdvd : ∀ b ∈ B, ∃ f ∈ F, f ≠ 0 ∧ b ∣ f) (a : Fin n → R) (t : R) :
    (∃ f ∈ F, f ≠ 0 ∧ ((swap f).lazardEval (Polynomial.C ∘ a)).IsRoot t) ↔
      ∃ b ∈ B, ((swap b).lazardEval (Polynomial.C ∘ a)).IsRoot t := by
  classical
  constructor
  · rintro ⟨f, hf, hf0, ht⟩
    obtain ⟨e, he⟩ := hB.exists_rootMultiplicity_lazardEval_eq_sum hf
    have hp : swap f ≠ 0 := EmbeddingLike.map_ne_zero_iff.mpr hf0
    have hpos := (Polynomial.rootMultiplicity_pos (lazardEval_ne_zero hp _)).mpr ht
    rw [he] at hpos
    obtain ⟨b, hb, hbpos⟩ := Finset.sum_pos_iff.mp hpos
    refine ⟨b, hb, Polynomial.rootMultiplicity_pos'.mp ?_ |>.2⟩
    exact pos_of_mul_pos_right hbpos (Nat.zero_le _)
  · rintro ⟨b, hb, ht⟩
    obtain ⟨f, hf, hf0, hbf⟩ := hdvd b hb
    refine ⟨f, hf, hf0, ht.dvd ?_⟩
    simpa only [lazardEvalHom_apply] using
      _root_.map_dvd (lazardEvalHom (Polynomial.C ∘ a)) (_root_.map_dvd (swap) hbf)

end Multiplicity

end IsSquarefreeBasis

end Finset
