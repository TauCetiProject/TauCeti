/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Regular.RegularSequence
public import TauCeti.RingTheory.Prismatic.Orientation
public import TauCeti.RingTheory.Prismatic.Transversal
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Quotient
import TauCeti.RingTheory.DeltaRing.Distinguished.Regular
import TauCeti.RingTheory.Ideal.Quotient.Regular
import TauCeti.RingTheory.Regular.Pair
import TauCeti.RingTheory.Regular.PrimePair

/-!
# Regular sequences in a transversal prism

Let `(A, I)` be a prism and `d ∈ A` a distinguished element such that `(p, d)` is a regular
sequence. Then `(φ^r(d), φ^s(d))` is a regular sequence for all `r ≠ s` (Anschütz and Le Bras,
Lemma 2.1.7). The source takes `d ∈ I`, which is not needed. That `(p, φ^r(d))` is a regular
sequence for every `r`, the other half of the lemma, holds for every Frobenius lift and is
`TauCeti.DeltaRing.IsFrobeniusLift.isRegular_natCast_pow_apply`.

If `d` is an orientation of `(A, I)`, the hypothesis that `(p, d)` is a regular sequence says that
the prism is transversal, that is, `p` is a nonzerodivisor on `A / I`, and that `A` is nonzero
(`TauCeti.Prism.Orientation.isTransversal_and_nontrivial_iff_isRegular`).

Every transversal prism satisfies the corresponding statement for ideals: for `r ≠ s`, an element
multiplying `φ^r(I) A` into `φ^s(I) A` lies in `φ^s(I) A`. Indeed `p ∈ φ^r(I) A + φ^s(I) A`, so
such an element is multiplied into `φ^s(I) A` by `p`, and `p` is a nonzerodivisor on
`A / φ^s(I) A`.

## Main results

* `TauCeti.Prism.isRegular_frobenius_pow_frobenius_pow`: if `d` is distinguished and `(p, d)` is a
  regular sequence, then so is `(φ^r(d), φ^s(d))` for `r ≠ s`.
* `TauCeti.Prism.Orientation.isTransversal_iff_isWeaklyRegular`: a prism oriented by `d` is
  transversal exactly when `(p, d)` is a weakly regular sequence.
* `TauCeti.Prism.Orientation.isTransversal_and_nontrivial_iff_isRegular`: a prism oriented by `d` is
  transversal on a nonzero ring exactly when `(p, d)` is a regular sequence.
* `TauCeti.Prism.IsTransversal.colon_frobeniusIdeal`: `(φ^s(I) A : φ^r(I) A) = φ^s(I) A` for
  `r ≠ s`.

## References

* J. Anschütz and A.-C. Le Bras, *Prismatic Dieudonné theory*, arXiv:1907.10525, Lemma 2.1.7.
-/

public section

namespace TauCeti.Prism

open DeltaRing Ideal Prismatic.BKTwist RingTheory.Sequence

variable {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B] [DeltaRing p B] {P : Prism p B}

/-- A prism oriented by `d` is transversal exactly when `(p, d)` is a weakly regular sequence. -/
theorem Orientation.isTransversal_iff_isWeaklyRegular (d : Orientation P) :
    P.IsTransversal ↔ IsWeaklyRegular B [(p : B), d.gen] := by
  have hquot := P.isTransversal_iff_isSMulRegular
  rw [d.ideal_eq] at hquot
  refine ⟨fun h ↦ isWeaklyRegular_pair_of_dvd_mul_left h.isLeftRegular_natCast.isSMulRegular
    fun _ ↦ dvd_of_dvd_mul_of_isSMulRegular_quotient d.isRegular.left (hquot.mp h), fun h ↦ ?_⟩
  have hswap := h.isSMulRegular_quotient_pow_smul_top 1
  rw [pow_one, smul_eq_mul, mul_top] at hswap
  exact hquot.mpr hswap

/-- A prism oriented by `d` is transversal, and its ring is nonzero, exactly when `(p, d)` is a
regular sequence. -/
theorem Orientation.isTransversal_and_nontrivial_iff_isRegular (d : Orientation P) :
    P.IsTransversal ∧ Nontrivial B ↔ RingTheory.Sequence.IsRegular B [(p : B), d.gen] := by
  rw [d.isTransversal_iff_isWeaklyRegular]
  refine ⟨fun ⟨h, _⟩ ↦ ?_, fun h ↦ ⟨h.toIsWeaklyRegular, h.nontrivial⟩⟩
  refine (isRegular_iff_isWeaklyRegular_of_subset_jacobson_annihilator ?_).mpr h
  simpa using ⟨ringJacobson_le_jacobson P.natCast_mem_jacobson,
    ringJacobson_le_jacobson (P.ideal_le_jacobson d.gen_mem)⟩

/-- Let `d` be a distinguished element of the ring of a prism such that `(p, d)` is a regular
sequence. Then `(φ^r(d), φ^s(d))` is a regular sequence for all `r ≠ s` (Anschütz and Le Bras,
Lemma 2.1.7). -/
theorem isRegular_frobenius_pow_frobenius_pow (P : Prism p B) {d : B} (hd : IsDistinguished p d)
    (h : RingTheory.Sequence.IsRegular B [(p : B), d]) {r s : ℕ} (hrs : r ≠ s) :
    RingTheory.Sequence.IsRegular B [(frobenius p B ^ r) d, (frobenius p B ^ s) d] :=
  have := (P.isDerivedComplete.of_le le_sup_left).isHausdorff_span_singleton_of_isSMulRegular
    ((isWeaklyRegular_cons_iff _ _ _).mp h.toIsWeaklyRegular).1
  hd.isRegular_frobenius_pow_frobenius_pow P.natCast_mem_jacobson h hrs

/-- For a transversal prism `(A, I)` and `r ≠ s`, an element multiplying `φ^r(I) A` into
`φ^s(I) A` lies in `φ^s(I) A`. -/
theorem IsTransversal.colon_frobeniusIdeal (hP : P.IsTransversal) {r s : ℕ} (hrs : r ≠ s) :
    (frobeniusIdeal (frobenius p B) P.ideal s).colon
      (frobeniusIdeal (frobenius p B) P.ideal r : Set B) =
        frobeniusIdeal (frobenius p B) P.ideal s := by
  refine le_antisymm (fun x hx ↦ ?_) fun x hx ↦
    Submodule.mem_colon.mpr fun y _ ↦ mul_mem_right y _ hx
  have hreg := hP.isLeftRegular_natCast_quotient_frobeniusIdeal s
  rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.isLeftRegular_mk_iff] at hreg
  have hmem := natCast_mem_map_frobenius_pow_sup_map_frobenius_pow P.natCast_mem_jacobson
    P.natCast_mem_sup hrs
  rw [← frobeniusIdeal_def, ← frobeniusIdeal_def] at hmem
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hmem
  refine hreg x ?_
  rw [← hyz, add_mul, mul_comm y]
  exact add_mem (Submodule.mem_colon.mp hx y hy) (mul_mem_right _ _ hz)

end TauCeti.Prism
