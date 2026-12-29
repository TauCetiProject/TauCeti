/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PicardGroup

/-!
# Invertible submodules contain the conductor

Let `A` be an algebra over a commutative ring `R` and `𝔠` an ideal of `A` contained in the image
of `R`, for instance the conductor of an order `R` in its normalization `A`. Every invertible
`R`-submodule `I` of `A` contains `𝔠`: invertibility gives `A I = A`, hence
`𝔠 = 𝔠 A = 𝔠 A I ⊆ 𝔠 I ⊆ R I = I`.

Mathlib identifies the relative Picard group `Pic(A/R)`, the kernel of `Pic R → Pic A`, with the
invertible `R`-submodules of `A` modulo the principal ones (`Submodule.range_unitsToPic`). When
`A ⧸ 𝔠` is finite, only finitely many `R`-submodules of `A` contain `𝔠`, so `Pic(A/R)` is finite.
For an order in a number field or in a finite étale `ℚ`-algebra, with `A` its maximal order, this
is the finiteness of the kernel of `Pic R → Pic A` in the conductor exact sequence, obtained here
without computing that kernel.

## Main results

* `Submodule.restrictScalars_le_of_isUnit`: an ideal of `A` contained in the image of `R` lies in
  every invertible `R`-submodule of `A`.
* `CommRing.finite_relPic_of_finite_quotient`: if such an ideal has finite quotient, the
  relative Picard group `Pic(A/R)` is finite.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter I, §12 (orders, the conductor and the Picard
  group).
-/

public section

namespace Submodule

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- An ideal `𝔠` of `A` contained in the image of `R`, such as the conductor of `R` in `A`, lies in
every invertible `R`-submodule `I` of `A`: `𝔠 = 𝔠 A = 𝔠 A I ⊆ 𝔠 I ⊆ I`. -/
theorem restrictScalars_le_of_isUnit {𝔠 : Ideal A} (h𝔠 : 𝔠.restrictScalars R ≤ 1)
    {I : Submodule R A} (hI : IsUnit I) : 𝔠.restrictScalars R ≤ I := by
  obtain ⟨u, rfl⟩ := hI
  have hc : 𝔠.restrictScalars R * ⊤ = 𝔠.restrictScalars R :=
    le_antisymm (mul_le.2 fun x hx y _ ↦ 𝔠.mul_mem_right y hx)
      fun x hx ↦ by simpa using mul_mem_mul hx (mem_top (x := 1))
  calc 𝔠.restrictScalars R = 𝔠.restrictScalars R * ⊤ * u := by
        rw [mul_assoc, top_mul_eq_top_of_mul_eq_one u.inv_mul, hc]
    _ = 𝔠.restrictScalars R * u := by rw [hc]
    _ ≤ 1 * u := mul_le_mul_left h𝔠 _
    _ = u := one_mul _

end Submodule

namespace CommRing

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- **Finiteness of the relative Picard group.** If an ideal `𝔠` of a faithful `R`-algebra `A`
is contained in the image of `R` and has finite quotient `A ⧸ 𝔠`, then the kernel `Pic(A/R)` of
`Pic R → Pic A` is finite. -/
theorem finite_relPic_of_finite_quotient [FaithfulSMul R A] {𝔠 : Ideal A}
    (h𝔠 : 𝔠.restrictScalars R ≤ 1) [Finite (A ⧸ 𝔠)] : Finite (relPic R A) := by
  -- Only finitely many `R`-submodules contain `𝔠`, as they correspond to submodules of `A ⧸ 𝔠`.
  have : Finite (A ⧸ 𝔠.restrictScalars R) :=
    .of_equiv _ (Submodule.Quotient.restrictScalarsEquiv R 𝔠).symm.toEquiv
  have : Finite (Submodule R (A ⧸ 𝔠.restrictScalars R)) :=
    .of_injective _ SetLike.coe_injective
  have hfin : (Set.Ici (𝔠.restrictScalars R)).Finite :=
    Set.finite_coe_iff.1 (.of_equiv _ (Submodule.comapMkQRelIso _).toEquiv)
  have hU : {I : (Submodule R A)ˣ | 𝔠.restrictScalars R ≤ I}.Finite :=
    hfin.preimage fun _ _ _ _ ↦ Units.ext
  rw [← Submodule.range_unitsToPic]
  refine ((hU.image (Submodule.unitsToPic R A)).subset ?_).to_subtype
  rintro _ ⟨I, rfl⟩
  exact ⟨I, Submodule.restrictScalars_le_of_isUnit h𝔠 I.isUnit, rfl⟩

end CommRing
