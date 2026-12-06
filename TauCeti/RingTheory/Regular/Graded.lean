/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.Regular.Flat
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Ideal

/-!
# Homogeneous regular sequences are detected at the irrelevant ideal

Let `A` be a commutative graded ring and let `p` be a prime ideal of `A` containing every proper
homogeneous ideal. The basic example is a graded algebra over a field whose degree-zero part is
the field, with `p` its irrelevant ideal, the ideal of the origin: for instance a polynomial ring
graded by degree. A sequence `r₁, …, rₙ` of homogeneous elements of `A` is then weakly regular on
`A` exactly when its image in the local ring `A_p` is weakly regular
(`RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff_of_isHomogeneous`). This is how
regularity of a homogeneous sequence in a polynomial ring is deduced from regularity in the
Cohen–Macaulay local ring at the origin.

Localization is flat, so one direction holds for every sequence. For the other, suppose that `r` is
homogeneous and that `r * y` lies in a homogeneous ideal `J` with `y ∉ J`. Some homogeneous
component `z` of `y` still has `r * z ∈ J` and `z ∉ J`. The colon ideal `J : z` is then a proper
homogeneous ideal (`Ideal.IsHomogeneous.colon_singleton`), hence lies in `p`, so the image of `z`
in `A_p` does not lie in `J A_p`, and `r` is a zero divisor modulo `J A_p` as well
(`Ideal.IsHomogeneous.isSMulRegular_quotient_of_isLocalization`).

## Main results

* `Ideal.IsHomogeneous.isSMulRegular_quotient_of_isLocalization`: a homogeneous element that is a
  nonzerodivisor modulo `J A_p`, for a homogeneous ideal `J`, is a nonzerodivisor modulo `J`.
* `RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff_of_isHomogeneous`: a homogeneous sequence
  is weakly regular on `A` exactly when its image is weakly regular on `A_p`.

## References

* W. Bruns and J. Herzog, *Cohen–Macaulay Rings*, Cambridge Studies in Advanced Mathematics 39,
  Cambridge University Press, 1993, §1.5.
-/

public section

open Ideal

variable {ι σ A : Type*} [CommRing A] [DecidableEq ι] [AddLeftCancelMonoid ι] [SetLike σ A]
  [AddSubmonoidClass σ A] {𝒜 : ι → σ} [GradedRing 𝒜] {p : Ideal A} [p.IsPrime]

namespace Ideal.IsHomogeneous

variable {S : Type*} [CommRing S] [Algebra A S] [IsLocalization.AtPrime S p]

/-- **Zero divisors modulo a homogeneous ideal survive localization at the irrelevant ideal.** Let
`p` be a prime containing every proper homogeneous ideal of the graded ring `A`, `J` a homogeneous
ideal and `r` a homogeneous element. If the image of `r` in `A_p` is a nonzerodivisor modulo
`J A_p`, then `r` is a nonzerodivisor modulo `J`. -/
theorem isSMulRegular_quotient_of_isLocalization {J : Ideal A} (hJ : J.IsHomogeneous 𝒜)
    (hp : ∀ I : Ideal A, I.IsHomogeneous 𝒜 → I ≠ ⊤ → I ≤ p) {r : A}
    (hr : SetLike.IsHomogeneousElem 𝒜 r)
    (h : IsSMulRegular (S ⧸ J.map (algebraMap A S)) (algebraMap A S r)) :
    IsSMulRegular (A ⧸ J) r := by
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem] at h ⊢
  intro y hy
  obtain ⟨e, he⟩ := hr
  rw [hJ.mem_iff]
  intro i
  -- the homogeneous component `z` of degree `i` of `y` still has `r * z ∈ J`
  set z := (DirectSum.decompose 𝒜 y i : A)
  have hz : r * z ∈ J := by
    rw [← DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 he]
    exact hJ _ hy
  -- so the image of `z` lies in `J A_p`, and `s * z ∈ J` for some `s ∉ p`
  obtain ⟨⟨a, s⟩, hs⟩ := (IsLocalization.mem_map_algebraMap_iff p.primeCompl S).1 <|
    h (algebraMap A S z) (by rw [smul_eq_mul, ← map_mul]; exact mem_map_of_mem _ hz)
  rw [← map_mul, IsLocalization.eq_iff_exists p.primeCompl S] at hs
  obtain ⟨c, hc⟩ := hs
  have hcs : (c * s : A) ∈ J.colon {z} := by
    rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_assoc, mul_comm (s : A), hc]
    exact J.mul_mem_left _ a.property
  -- the colon ideal `J : z` is homogeneous and meets the complement of `p`, so it is everything
  by_contra hzJ
  refine (p.primeCompl.mul_mem c.property s.property)
    (hp _ (hJ.colon_singleton ⟨i, SetLike.coe_mem _⟩) (fun htop ↦ hzJ ?_) hcs)
  simpa using (htop ▸ Submodule.mem_top : (1 : A) ∈ J.colon {z})

end Ideal.IsHomogeneous

namespace RingTheory.Sequence

variable (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.AtPrime S p]

/-- **Homogeneous regular sequences are detected at the irrelevant ideal.** Let `p` be a prime
containing every proper homogeneous ideal of the graded ring `A`, such as the irrelevant ideal of
a polynomial ring over a field. A sequence of homogeneous elements of `A` is weakly regular on `A`
exactly when its image in `A_p` is weakly regular on `A_p`. -/
theorem isWeaklyRegular_map_algebraMap_iff_of_isHomogeneous
    (hp : ∀ I : Ideal A, I.IsHomogeneous 𝒜 → I ≠ ⊤ → I ≤ p) {rs : List A}
    (hrs : ∀ r ∈ rs, SetLike.IsHomogeneousElem 𝒜 r) :
    IsWeaklyRegular S (rs.map (algebraMap A S)) ↔ IsWeaklyRegular A rs := by
  refine ⟨fun h ↦ ⟨fun i hi ↦ ?_⟩, fun h ↦ h.of_isLocalization S p.primeCompl⟩
  have hreg := h.regular_mod_prev i (by simpa using hi)
  rw [List.getElem_map, ← List.map_take, ← map_ofList, smul_eq_mul, mul_top] at hreg
  rw [smul_eq_mul, mul_top]
  exact (homogeneous_span 𝒜 _ fun x hx ↦ hrs x (List.mem_of_mem_take hx))
    |>.isSMulRegular_quotient_of_isLocalization hp (hrs _ (List.getElem_mem hi)) hreg

end RingTheory.Sequence
