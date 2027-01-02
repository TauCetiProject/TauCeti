/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.CochainComplex
public import TauCeti.RingTheory.QCalculus.Framing.Reduction

/-!
# The framed `q`-de Rham complex

The `q`-derivatives `∇_s` of a `q`-framing (`TauCeti.QFraming`) of a commutative `D`-algebra `E`
commute, so they have a Koszul complex, the framed `q`-de Rham complex. If `J` is an ideal of `D`
containing `q - 1`, it reduces to the Koszul complex of the derivations `∂_s` of `E / JE`
(`TauCeti.QFraming.reducedDeriv`).

## Main definitions

* `TauCeti.QFraming.koszulComplex`: the framed `q`-de Rham complex.
* `TauCeti.QFraming.reducedKoszulComplex`: the Koszul complex of the reduced derivations, with the
  reduction map `TauCeti.QFraming.toReducedKoszulComplex`.

## Main results

* `TauCeti.QFraming.sub_one_smul_reducedKoszulComplex_eq_zero`: `q - 1` acts as zero on the Koszul
  complex of the reduced derivations.
* `TauCeti.QFraming.toReducedKoszulComplex_f_surjective`: the reduction map is surjective in every
  degree.
* `TauCeti.QFraming.toReducedKoszulComplex_span_f_apply_eq_zero_iff`: the kernel of the reduction
  modulo `q - 1` consists of the multiples of `q - 1`.

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, Example 3.12.
-/

public section

noncomputable section

universe u v w

namespace TauCeti.QFraming

variable {ι : Type w} [LinearOrder ι] {D : Type u} [CommRing D] {E : Type v} [CommRing E]
  [Algebra D E] {q : D} (F : QFraming ι E q)

/-- The **framed `q`-de Rham complex**: the Koszul complex of the `q`-derivatives `∇_s` on `E`. -/
abbrev koszulComplex : CochainComplex (ModuleCat.{max w v} D) ℤ :=
  koszulCochainComplex F.qDeriv F.pairwise_commute_qDeriv

variable {J : Ideal D} (hq : q - 1 ∈ J)

variable (J) in
/-- The Koszul complex of the reduced derivations `∂_s` of `E / JE`, for an ideal `J` of `D`
containing `q - 1`. -/
abbrev reducedKoszulComplex : CochainComplex (ModuleCat.{max w v} D) ℤ :=
  koszulCochainComplex (fun s ↦ (F.reducedDeriv J hq s : Module.End D (E ⧸ J.map (algebraMap D E))))
    (F.pairwise_commute_reducedDeriv hq)

variable (J) in
/-- The reduction of the framed `q`-de Rham complex modulo an ideal `J` of `D` containing
`q - 1`. -/
def toReducedKoszulComplex : F.koszulComplex ⟶ F.reducedKoszulComplex J hq :=
  koszulCochainComplexMap (Ideal.Quotient.mkₐ D (J.map (algebraMap D E))).toLinearMap
    fun s ↦ LinearMap.ext fun f ↦ (F.reducedDeriv_mk hq s f).symm

/-- The reduction map reduces every coefficient. -/
@[simp]
theorem toReducedKoszulComplex_f_apply_val {n : ℤ} (ω : F.koszulComplex.X n) :
    Subtype.val ((F.toReducedKoszulComplex J hq).f n ω) =
      Ideal.Quotient.mk (J.map (algebraMap D E)) ∘ Subtype.val ω :=
  koszulCochainComplexMap_f_apply_val _ _ n ω

/-- The reduction map is surjective in every degree. -/
theorem toReducedKoszulComplex_f_surjective (n : ℤ) :
    Function.Surjective ((F.toReducedKoszulComplex J hq).f n) :=
  koszulCochainComplexMap_f_surjective _ _ Ideal.Quotient.mk_surjective n

/-- `q - 1` acts as zero on the Koszul complex of the reduced derivations. -/
theorem sub_one_smul_reducedKoszulComplex_eq_zero {n : ℤ} (ω : (F.reducedKoszulComplex J hq).X n) :
    (q - 1) • ω = 0 :=
  koszulCochainsInt_ext fun I _ ↦ by
    have h : algebraMap D (E ⧸ J.map (algebraMap D E)) (q - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hq)
    exact (Algebra.smul_def _ (Subtype.val ω I)).trans (by rw [h, zero_mul])

/-- The kernel of the reduction modulo `q - 1` consists of the multiples of `q - 1`. -/
theorem toReducedKoszulComplex_span_f_apply_eq_zero_iff {n : ℤ} {ω : F.koszulComplex.X n} :
    (F.toReducedKoszulComplex _ (Ideal.mem_span_singleton_self (q - 1))).f n ω = 0 ↔
      ∃ ν, (q - 1) • ν = ω :=
  koszulCochainComplexMap_f_apply_eq_zero_iff fun f ↦ by
    rw [AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
    simp only [dvd_def, Algebra.smul_def, eq_comm]

end TauCeti.QFraming
