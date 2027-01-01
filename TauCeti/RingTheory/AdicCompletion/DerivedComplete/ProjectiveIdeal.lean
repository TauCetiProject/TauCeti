/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module.Basic
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Finiteness.Ideal
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.BoundedTorsion
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Quotient
import TauCeti.RingTheory.Ideal.Dual

/-!
# Classical completeness for a projective ideal

Let `I` be a finitely generated projective ideal of a commutative ring `R`, such as an invertible
ideal, and `M` a module with `M ⊗ I → M` injective, for instance `M = R`. If `M` is derived
`I`-complete, it is classically `I`-adically complete: functionals on `I` carry `K = ⋂ₙ Iⁿ M` into
itself, so `K = I K`, and `K = 0` by derived Nakayama.

If moreover the `r`-power torsion of `M ⧸ I M` is bounded, so is that of every `M ⧸ I ^ n M`. Hence
`M ⧸ I ^ n M` is classically `(r)`-adically complete if `M` is derived `(r)`-complete, and `M` is
classically `(r, I)`-adically complete if it is derived `(r, I)`-complete.

## Main results

* `TauCeti.IsDerivedComplete.isAdicComplete_of_lTensor_subtype_injective`: a module derived
  complete for `I`, with `M ⊗ I → M` injective, is classically complete for `I`.
* `TauCeti.IsDerivedComplete.isAdicComplete_span_singleton_quotient_pow_smul_top`: `M ⧸ I ^ n M` is
  classically `(r)`-adically complete if `M` is derived `(r)`-complete and `M ⧸ I M` has bounded
  `r`-power torsion.
* `TauCeti.IsDerivedComplete.isAdicComplete_span_singleton_sup_of_lTensor_subtype_injective`: a
  derived `(r, I)`-complete module is classically `(r, I)`-adically complete if `M ⧸ I M` has
  bounded `r`-power torsion.
* `TauCeti.IsDerivedComplete.isAdicComplete_of_projective`,
  `TauCeti.IsDerivedComplete.isAdicComplete_span_singleton_quotient_pow`,
  `TauCeti.IsDerivedComplete.isAdicComplete_span_singleton_sup`: the case `M = R`.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Lemma 3.7. The theorems for `(r, I)` abstract the proofs of parts (1) and (2), with functionals on
  the projective ideal `I` in place of a local generator.
-/

public section

namespace TauCeti.IsDerivedComplete

/-! ### Modules -/

section Module

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {I : Ideal R} {r : R} {k : ℕ}

/-- Let `I` be a finitely generated projective ideal and `M` a derived `I`-complete module with
`M ⊗ I → M` injective. Then `M` is `I`-adically Hausdorff. -/
theorem isHausdorff_of_lTensor_subtype_injective (hM : IsDerivedComplete I M) (hI : I.FG)
    [Module.Projective R I] (hinj : Function.Injective (I.subtype.lTensor M)) :
    IsHausdorff I M := by
  rw [← AdicCompletion.of_injective_iff, ← LinearMap.ker_eq_bot]
  -- The kernel `K = ⋂ₙ Iⁿ M` of the completion map of `M` is derived `I`-complete.
  have hmem (x : M) : x ∈ (AdicCompletion.of I M).ker ↔ ∀ n, x ∈ I ^ n • (⊤ : Submodule R M) := by
    simp only [AdicCompletion.ker_of, Submodule.mem_iInf]
  have hcompl : IsAdicComplete I (AdicCompletion I M) := AdicCompletion.isAdicComplete hI
  have hK : IsDerivedComplete I (AdicCompletion.of I M).ker := hM.ker .of_isAdicComplete _
  -- Functionals on `I` carry `K` into `K`, so `K = I K`.
  have hle : (AdicCompletion.of I M).ker ≤ I • (AdicCompletion.of I M).ker := fun x hx ↦ by
    have hx' (n : ℕ) : x ∈ I • I ^ n • (⊤ : Submodule R M) := by
      rw [← Submodule.mul_smul, ← pow_succ']
      exact (hmem x).1 hx (n + 1)
    obtain ⟨t, rfl, -⟩ := Ideal.exists_tensorComponent_subtype_eq_of_mem_smul (hx' 0)
    refine Ideal.tensorComponent_subtype_mem_smul fun φ ↦ (hmem _).2 fun n ↦ ?_
    obtain ⟨s, hs, hsn⟩ := Ideal.exists_tensorComponent_subtype_eq_of_mem_smul (hx' n)
    obtain rfl : s = t := Ideal.tensorComponent_subtype_injective_iff.2 hinj hs
    exact hsn φ
  have := hK.subsingleton_of_smul_top_eq_top hI <| top_unique fun z _ ↦
    (Submodule.mem_smul_top_iff I _ z).2 (hle z.property)
  exact Submodule.eq_bot_of_subsingleton

/-- Let `I` be a finitely generated projective ideal and `M` a derived `I`-complete module with
`M ⊗ I → M` injective. Then `M` is classically `I`-adically complete. -/
theorem isAdicComplete_of_lTensor_subtype_injective (hM : IsDerivedComplete I M) (hI : I.FG)
    [Module.Projective R I] (hinj : Function.Injective (I.subtype.lTensor M)) :
    IsAdicComplete I M :=
  (isAdicComplete_iff_isDerivedComplete_and_isHausdorff hI).2
    ⟨hM, hM.isHausdorff_of_lTensor_subtype_injective hI hinj⟩

/-- Let `I` be a finitely generated projective ideal and `M` a derived `(r)`-complete module with
`M ⊗ I → M` injective, such that `r ^ k` kills the `r`-power torsion of `M ⧸ I M`. Then
`M ⧸ I ^ n M` is classically `(r)`-adically complete for every `n`. -/
theorem isAdicComplete_span_singleton_quotient_pow_smul_top
    (hM : IsDerivedComplete (Ideal.span {r}) M) (hI : I.FG) [Module.Projective R I]
    (hinj : Function.Injective (I.subtype.lTensor M))
    (ht : ∀ m (x : M), r ^ m • x ∈ I • (⊤ : Submodule R M) →
      r ^ k • x ∈ I • (⊤ : Submodule R M)) (n : ℕ) :
    IsAdicComplete (Ideal.span {r}) (M ⧸ I ^ n • (⊤ : Submodule R M)) := by
  refine (hM.quotient_smul_top hI.pow).isAdicComplete_span_singleton_of_bounded_torsion
    (k := k * n) fun x hx ↦ ?_
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx ⊢
  rw [pow_mul]
  exact Ideal.pow_smul_mem_pow_smul_top_of_forall_smul_mem hinj (ht _) n hx

/-- **Classical completeness from bounded torsion.** Let `I` be a finitely generated projective
ideal and `M` a derived `(r, I)`-complete module with `M ⊗ I → M` injective, such that `r ^ k` kills
the `r`-power torsion of `M ⧸ I M`. Then `M` is classically `(r, I)`-adically complete. -/
theorem isAdicComplete_span_singleton_sup_of_lTensor_subtype_injective
    (hM : IsDerivedComplete (Ideal.span {r} ⊔ I) M) (hI : I.FG) [Module.Projective R I]
    (hinj : Function.Injective (I.subtype.lTensor M))
    (ht : ∀ m (x : M), r ^ m • x ∈ I • (⊤ : Submodule R M) →
      r ^ k • x ∈ I • (⊤ : Submodule R M)) :
    IsAdicComplete (Ideal.span {r} ⊔ I) M := by
  refine (isAdicComplete_iff_isDerivedComplete_and_isHausdorff
    ((Submodule.fg_span_singleton r).sup hI)).2 ⟨hM, ⟨fun x hx ↦ ?_⟩⟩
  -- Modulo `I ^ n M`, `x` is divisible by all powers of `r`, so `x ∈ I ^ n M`.
  refine ((hM.of_le le_sup_right).isHausdorff_of_lTensor_subtype_injective hI hinj).haus x
    fun n ↦ ?_
  have hr := (hM.of_le le_sup_left).isAdicComplete_span_singleton_quotient_pow_smul_top hI hinj ht n
  rw [SModEq.zero, ← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
  refine hr.toIsHausdorff.haus _ fun m ↦ ?_
  have hx' := Submodule.smul_mono_left (N := (⊤ : Submodule R M))
    (Ideal.sup_pow_add_le_pow_sup_pow (I := Ideal.span {r}) (J := I) (m := n) (n := m))
    (SModEq.zero.1 (hx (m + n)))
  rw [Submodule.sup_smul] at hx'
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx'
  have hz' : (I ^ n • (⊤ : Submodule R M)).mkQ z = 0 := (Submodule.Quotient.mk_eq_zero _).2 hz
  rw [SModEq.zero, map_add, hz', add_zero]
  exact Submodule.smul_top_le_comap_smul_top _ _ hy

end Module

/-! ### Rings -/

variable {R : Type*} [CommRing R] {I : Ideal R} {r : R} {k : ℕ}

/-- A ring that is derived complete for a finitely generated projective ideal `I` is `I`-adically
Hausdorff. -/
theorem isHausdorff_of_projective (hR : IsDerivedComplete I R) (hI : I.FG) [Module.Projective R I] :
    IsHausdorff I R :=
  hR.isHausdorff_of_lTensor_subtype_injective hI
    (Module.Flat.lTensor_preserves_injective_linearMap _ I.injective_subtype)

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
  have := hR.isAdicComplete_span_singleton_quotient_pow_smul_top hI
    (Module.Flat.lTensor_preserves_injective_linearMap _ I.injective_subtype)
    (by simpa only [smul_eq_mul, Ideal.mul_top] using ht) n
  rwa [smul_eq_mul, Ideal.mul_top] at this

/-- **Classical completeness from bounded torsion.** Let `I` be a finitely generated projective
ideal of `R` such that `r ^ k` kills the `r`-power torsion of `R ⧸ I`. If `R` is derived
`(r, I)`-complete, then it is classically `(r, I)`-adically complete. -/
theorem isAdicComplete_span_singleton_sup (hR : IsDerivedComplete (Ideal.span {r} ⊔ I) R)
    (hI : I.FG) [Module.Projective R I] (ht : ∀ m x, r ^ m * x ∈ I → r ^ k * x ∈ I) :
    IsAdicComplete (Ideal.span {r} ⊔ I) R :=
  hR.isAdicComplete_span_singleton_sup_of_lTensor_subtype_injective hI
    (Module.Flat.lTensor_preserves_injective_linearMap _ I.injective_subtype)
    (by simpa only [smul_eq_mul, Ideal.mul_top] using ht)

end TauCeti.IsDerivedComplete
