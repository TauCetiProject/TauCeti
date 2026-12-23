/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Finiteness.Ideal
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.BoundedTorsion
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Quotient
import TauCeti.RingTheory.Ideal.Dual

/-!
# Classical completeness of rings derived complete for a projective ideal

Let `I` be a finitely generated projective ideal of a commutative ring `R`, such as an invertible
ideal. If `R` is derived `I`-complete, it is classically `I`-adically complete: functionals on `I`
carry `K = ⋂ₙ Iⁿ` into itself, so `K = I K`, and `K = 0` by derived Nakayama.

If moreover the `r`-power torsion of `R ⧸ I` is bounded, so is that of every `R ⧸ I ^ n`. Hence
`R ⧸ I ^ n` is classically `(r)`-adically complete, and if `R` is derived `(r, I)`-complete, it is
classically `(r, I)`-adically complete.

## Main results

* `TauCeti.IsDerivedComplete.isAdicComplete_of_projective`: a ring derived complete for a finitely
  generated projective ideal is classically complete for it.
* `TauCeti.IsDerivedComplete.isAdicComplete_span_singleton_quotient_pow`: `R ⧸ I ^ n` is classically
  `(r)`-adically complete if `R` is derived `(r)`-complete and `R ⧸ I` has bounded `r`-power
  torsion.
* `TauCeti.IsDerivedComplete.isAdicComplete_span_singleton_sup`: a derived `(r, I)`-complete ring is
  classically `(r, I)`-adically complete if `R ⧸ I` has bounded `r`-power torsion.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Lemma 3.7. The theorem for `(r, I)` abstracts the proof of part (1), with functionals on the
  projective ideal `I` in place of a local generator.
-/

public section

namespace TauCeti.IsDerivedComplete

variable {R : Type*} [CommRing R] {I : Ideal R} {r : R} {k : ℕ}

/-- A ring that is derived complete for a finitely generated projective ideal `I` is `I`-adically
Hausdorff. -/
theorem isHausdorff_of_projective (hR : IsDerivedComplete I R) (hI : I.FG) [Module.Projective R I] :
    IsHausdorff I R := by
  rw [← AdicCompletion.of_injective_iff, ← LinearMap.ker_eq_bot]
  -- The kernel `K = ⋂ₙ Iⁿ` of `R → R̂` is derived `I`-complete, since `R` and `R̂` are.
  have hmem (x : R) : x ∈ (AdicCompletion.of I R).ker ↔ ∀ n, x ∈ I ^ n := by
    simp only [AdicCompletion.ker_of, Submodule.mem_iInf, smul_eq_mul, Ideal.mul_top]
  have hcompl : IsAdicComplete I (AdicCompletion I R) := AdicCompletion.isAdicComplete hI
  have hK : IsDerivedComplete I (AdicCompletion.of I R).ker := hR.ker .of_isAdicComplete _
  -- Functionals on `I` carry `K` into `K`, so `K = I K`.
  have hle : (AdicCompletion.of I R).ker ≤ I * (AdicCompletion.of I R).ker := fun x hx ↦ by
    have hxI : x ∈ I := by simpa using (hmem x).1 hx 1
    refine (I.forall_dual_apply_mem_iff_mem_mul (y := ⟨x, hxI⟩)).1 fun φ ↦ (hmem _).2 fun n ↦ ?_
    exact I.apply_mem_of_mem_mul φ (by simpa only [pow_succ'] using (hmem x).1 hx (n + 1))
  have := hK.subsingleton_of_smul_top_eq_top hI <| top_unique fun z _ ↦
    (Submodule.mem_smul_top_iff I _ z).2 (hle z.property)
  exact Submodule.eq_bot_of_subsingleton

/-- A ring that is derived complete for a finitely generated projective ideal `I` is classically
`I`-adically complete. -/
theorem isAdicComplete_of_projective (hR : IsDerivedComplete I R) (hI : I.FG)
    [Module.Projective R I] : IsAdicComplete I R :=
  (isAdicComplete_iff_isDerivedComplete_and_isHausdorff hI).2 ⟨hR, hR.isHausdorff_of_projective hI⟩

/-- Let `R` be derived `(r)`-complete, and `I` a finitely generated projective ideal such that
`r ^ k` kills the `r`-power torsion of `R ⧸ I`. Then `R ⧸ I ^ n` is classically `(r)`-adically
complete for every `n`. -/
theorem isAdicComplete_span_singleton_quotient_pow (hR : IsDerivedComplete (Ideal.span {r}) R)
    (hI : I.FG) [Module.Projective R I] (ht : ∀ m x, r ^ m * x ∈ I → r ^ k * x ∈ I) (n : ℕ) :
    IsAdicComplete (Ideal.span {r}) (R ⧸ I ^ n) := by
  refine (hR.quotient_of_fg hR hI.pow).isAdicComplete_span_singleton_of_bounded_torsion
    (k := k * n) fun x hx ↦ ?_
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, smul_eq_mul] at hx ⊢
  rw [pow_mul]
  exact I.pow_mul_mem_pow_of_forall_mul_mem (ht _) n hx

/-- **Classical completeness from bounded torsion.** Let `I` be a finitely generated projective
ideal of `R` such that `r ^ k` kills the `r`-power torsion of `R ⧸ I`. If `R` is derived
`(r, I)`-complete, then it is classically `(r, I)`-adically complete. -/
theorem isAdicComplete_span_singleton_sup (hR : IsDerivedComplete (Ideal.span {r} ⊔ I) R)
    (hI : I.FG) [Module.Projective R I] (ht : ∀ m x, r ^ m * x ∈ I → r ^ k * x ∈ I) :
    IsAdicComplete (Ideal.span {r} ⊔ I) R := by
  refine (isAdicComplete_iff_isDerivedComplete_and_isHausdorff
    ((Submodule.fg_span_singleton r).sup hI)).2 ⟨hR, ⟨fun x hx ↦ ?_⟩⟩
  have hx' (n : ℕ) : x ∈ (Ideal.span {r} ⊔ I) ^ n := by simpa [SModEq.zero] using hx n
  -- Modulo `I ^ n`, `x` is divisible by all powers of `r`, so `x ∈ I ^ n`.
  have hI' := (hR.of_le le_sup_right).isHausdorff_of_projective hI
  refine hI'.haus x fun n ↦ ?_
  have hr := (hR.of_le le_sup_left).isAdicComplete_span_singleton_quotient_pow hI ht n
  have h0 : (I ^ n).mkQ x = 0 := hr.toIsHausdorff.haus _ fun m ↦ by
    obtain ⟨y, hy, z, hz, rfl⟩ :=
      Submodule.mem_sup.1 (Ideal.sup_pow_add_le_pow_sup_pow (hx' (m + n)))
    have hz' : (I ^ n).mkQ z = 0 := (Submodule.Quotient.mk_eq_zero _).2 hz
    rw [SModEq.zero, map_add, hz', add_zero]
    exact Submodule.smul_top_le_comap_smul_top _ _ (by simpa using hy)
  simpa [SModEq.zero] using (Submodule.Quotient.mk_eq_zero _).1 h0

end TauCeti.IsDerivedComplete
