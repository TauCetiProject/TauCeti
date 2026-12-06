/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Exactness
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.RingTheory.DividedPowers.RationalPreEnvelope.Envelope

/-!
# Comparison of divided power algebras with the rational pre-envelope

Let `T` be a commutative ring, `J ⊆ T` a subset, and `D` a `T`-algebra carrying divided powers
`γ : DividedPowers I` on an ideal `I` containing the image of `J`. For any `T`-algebra map
`f : D →ₐ[T] T ⊗[ℤ] ℚ`, the factorial identity `n ! * γ.dpow n (algebraMap T D x) = x ^ n`
forces `f (γ.dpow n (algebraMap T D x)) = (x ^ n) ⊗ₜ[ℤ] (n ! : ℚ)⁻¹`
(`TauCeti.rationalPDPreEnvelope.map_dpow_eq_tmul`).

When `D` is generated as a `T`-algebra by the divided powers `γ.dpow n (algebraMap T D x)` for
`x ∈ J`, the range of `f` is `TauCeti.rationalPDPreEnvelope T J`
(`TauCeti.rationalPDPreEnvelope.range_eq_of_adjoin_dpow`), inducing a `T`-algebra isomorphism
`D ⧸ RingHom.ker f.toRingHom ≃ₐ[T] rationalPDPreEnvelope T J`
(`TauCeti.rationalPDPreEnvelope.quotientKerAlgEquiv`) and a surjection on `p`-adic completions
(`TauCeti.rationalPDPreEnvelope.surjective_adicCompletionMap_of_adjoin_dpow`).

Finally, if `(p : T) = 0` for `p ≠ 0`, then `T ⊗[ℤ] ℚ`, `rationalPDPreEnvelope T J`, and
`completedPDEnvelope p J` are subsingletons (`subsingleton_of_natCast_eq_zero`), showing in
particular that `completedPDEnvelope p (∅ : Set (S ⧸ Ideal.span {(p : S)}))` is trivial even when
`S ⧸ Ideal.span {(p : S)}` is nontrivial.

## References

* P. Berthelot and A. Ogus, *Notes on crystalline cohomology*, Princeton Univ. Press (1978), §3.
* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/PadicComparison/Crystalline/DividedPowerEnvelope.lean`.
-/

public section

open scoped Nat TensorProduct

namespace TauCeti

section TorsionVanishing

variable {p : ℕ} {S T : Type*} [CommRing S] [CommRing T] {J : Set T}

/-- If `p ≠ 0` maps to `0` in `T`, then `rationalPDPreEnvelope T J` is a subsingleton. -/
theorem rationalPDPreEnvelope.subsingleton_of_natCast_eq_zero (hp : p ≠ 0) (h0 : (p : T) = 0) :
    Subsingleton (rationalPDPreEnvelope T J) := by
  have h1 : (1 : T ⊗[ℤ] ℚ) = 0 := by
    have hq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp
    calc
      (1 : T ⊗[ℤ] ℚ) = (1 : T) ⊗ₜ[ℤ] ((p : ℚ) * (p : ℚ)⁻¹) := by
        rw [mul_inv_cancel₀ hq]; rfl
      _ = ((p : ℤ) • (1 : T)) ⊗ₜ[ℤ] (p : ℚ)⁻¹ := by
        rw [← Int.cast_natCast (R := ℚ) p, ← zsmul_eq_mul, ← TensorProduct.smul_tmul]
      _ = (0 : T) ⊗ₜ[ℤ] (p : ℚ)⁻¹ := by
        rw [zsmul_eq_mul, mul_one, Int.cast_natCast, h0]
      _ = 0 := TensorProduct.zero_tmul _ _
  have _ : Subsingleton (T ⊗[ℤ] ℚ) := subsingleton_of_zero_eq_one h1.symm
  exact inferInstance

/-- If `p ≠ 0` maps to `0` in `T`, then `completedPDEnvelope p J` is a subsingleton. -/
theorem completedPDEnvelope.subsingleton_of_natCast_eq_zero (hp : p ≠ 0) (h0 : (p : T) = 0) :
    Subsingleton (completedPDEnvelope p J) := by
  have _ : Subsingleton (rationalPDPreEnvelope T J) :=
    rationalPDPreEnvelope.subsingleton_of_natCast_eq_zero hp h0
  exact subsingleton_of_zero_eq_one (map_zero _ |>.symm.trans (congrArg
    (algebraMap (rationalPDPreEnvelope T J) (completedPDEnvelope p J))
    (Subsingleton.elim 0 1) |>.trans (map_one _)))

/-- For `p ≠ 0`, the completed divided power envelope of the empty set in `S ⧸ (p)` is trivial. -/
theorem completedPDEnvelope.subsingleton_quotient_span_natCast (hp : p ≠ 0) :
    Subsingleton (completedPDEnvelope p (∅ : Set (S ⧸ Ideal.span {(p : S)}))) :=
  completedPDEnvelope.subsingleton_of_natCast_eq_zero hp <| by
    rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : S)})), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl

end TorsionVanishing

section DividedPowerComparison

variable {T D : Type*} [CommRing T] [CommRing D] [Algebra T D] {J : Set T} {I : Ideal D}

/-- Any `T`-algebra map `f : D →ₐ[T] T ⊗[ℤ] ℚ` sends `γ.dpow n (algebraMap T D x)` to
`(x ^ n) ⊗ₜ[ℤ] (n ! : ℚ)⁻¹`. -/
theorem rationalPDPreEnvelope.map_dpow_eq_tmul (γ : DividedPowers I)
    (f : D →ₐ[T] T ⊗[ℤ] ℚ) {x : T} (hx : algebraMap T D x ∈ I) (n : ℕ) :
    f (γ.dpow n (algebraMap T D x)) = (x ^ n) ⊗ₜ[ℤ] (n ! : ℚ)⁻¹ := by
  have hfac : ((n ! : ℕ) : D) * γ.dpow n (algebraMap T D x) = (algebraMap T D x) ^ n :=
    γ.factorial_mul_dpow_eq_pow hx
  have hf : ((n ! : ℕ) : T ⊗[ℤ] ℚ) * f (γ.dpow n (algebraMap T D x)) =
      (x ^ n) ⊗ₜ[ℤ] (1 : ℚ) := by
    have h1 := congrArg f hfac
    rw [map_mul, map_natCast, map_pow, f.commutes] at h1
    simpa only [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      Algebra.TensorProduct.tmul_pow, one_pow] using h1
  have hq : (n ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  calc
    f (γ.dpow n (algebraMap T D x))
        = (1 ⊗ₜ[ℤ] (n ! : ℚ)⁻¹) * (((n ! : ℕ) : T ⊗[ℤ] ℚ) * f (γ.dpow n (algebraMap T D x))) := by
          rw [← mul_assoc]
          have hinv : ((1 : T) ⊗ₜ[ℤ] (n ! : ℚ)⁻¹) * ((n ! : ℕ) : T ⊗[ℤ] ℚ) = 1 := by
            rw [← map_natCast (Algebra.TensorProduct.includeRight (R := ℤ) (A := T) (B := ℚ)),
              Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
              mul_one, inv_mul_cancel₀ hq]
            rfl
          rw [hinv, one_mul]
    _ = (1 ⊗ₜ[ℤ] (n ! : ℚ)⁻¹) * ((x ^ n) ⊗ₜ[ℤ] (1 : ℚ)) := by rw [hf]
    _ = (x ^ n) ⊗ₜ[ℤ] (n ! : ℚ)⁻¹ := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

/-- If `D` is generated over `T` by the divided powers `γ.dpow n (algebraMap T D x)` for `x ∈ J`,
then the range of any `T`-algebra map `f : D →ₐ[T] T ⊗[ℤ] ℚ` equals `rationalPDPreEnvelope T J`. -/
theorem rationalPDPreEnvelope.range_eq_of_adjoin_dpow (γ : DividedPowers I)
    (f : D →ₐ[T] T ⊗[ℤ] ℚ) (hJ : ∀ x ∈ J, algebraMap T D x ∈ I)
    (hgen : Algebra.adjoin T
      {d : D | ∃ x ∈ J, ∃ n : ℕ, d = γ.dpow n (algebraMap T D x)} = ⊤) :
    f.range = rationalPDPreEnvelope T J := by
  apply le_antisymm
  · rintro _ ⟨d, rfl⟩
    rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    have hd : d ∈ Algebra.adjoin T
        {d : D | ∃ x ∈ J, ∃ n : ℕ, d = γ.dpow n (algebraMap T D x)} :=
      hgen.symm ▸ Algebra.mem_top
    induction hd using Algebra.adjoin_induction with
    | mem _ h =>
      rcases h with ⟨x, hx, n, rfl⟩
      rw [rationalPDPreEnvelope.map_dpow_eq_tmul γ f (hJ x hx) n]
      exact rationalPDPreEnvelope.tmul_factorial_inv_mem hx n
    | algebraMap r =>
      rw [f.commutes]
      exact algebraMap_mem _ r
    | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact add_mem ih₁ ih₂
    | mul _ _ _ _ ih₁ ih₂ => rw [map_mul]; exact mul_mem ih₁ ih₂
  · rw [rationalPDPreEnvelope.le_iff]
    intro x hx n
    exact ⟨γ.dpow n (algebraMap T D x), rationalPDPreEnvelope.map_dpow_eq_tmul γ f (hJ x hx) n⟩

/-- When `D` is generated over `T` by the divided powers of `J`, any `T`-algebra map
`f : D →ₐ[T] T ⊗[ℤ] ℚ` induces a `T`-algebra isomorphism
`D ⧸ RingHom.ker f.toRingHom ≃ₐ[T] rationalPDPreEnvelope T J`. -/
noncomputable def rationalPDPreEnvelope.quotientKerAlgEquiv (γ : DividedPowers I)
    (f : D →ₐ[T] T ⊗[ℤ] ℚ) (hJ : ∀ x ∈ J, algebraMap T D x ∈ I)
    (hgen : Algebra.adjoin T
      {d : D | ∃ x ∈ J, ∃ n : ℕ, d = γ.dpow n (algebraMap T D x)} = ⊤) :
    (D ⧸ (RingHom.ker f.rangeRestrict)) ≃ₐ[T] rationalPDPreEnvelope T J :=
  (Ideal.quotientKerAlgEquivOfSurjective (f := f.rangeRestrict) f.rangeRestrict_surjective).trans
    (Subalgebra.equivOfEq f.range (rationalPDPreEnvelope T J)
      (rationalPDPreEnvelope.range_eq_of_adjoin_dpow γ f hJ hgen))

@[simp]
theorem rationalPDPreEnvelope.quotientKerAlgEquiv_mk (γ : DividedPowers I)
    (f : D →ₐ[T] T ⊗[ℤ] ℚ) (hJ : ∀ x ∈ J, algebraMap T D x ∈ I)
    (hgen : Algebra.adjoin T
      {d : D | ∃ x ∈ J, ∃ n : ℕ, d = γ.dpow n (algebraMap T D x)} = ⊤) (d : D) :
    ((rationalPDPreEnvelope.quotientKerAlgEquiv γ f hJ hgen
      (Ideal.Quotient.mk (RingHom.ker f.rangeRestrict) d) :
        rationalPDPreEnvelope T J) : T ⊗[ℤ] ℚ) =
      f d := by
  simp [quotientKerAlgEquiv]

/-- Under the generation hypothesis, the induced map from the `p`-adic completion of `D` to the
`p`-adic completion of `rationalPDPreEnvelope T J` is surjective. -/
theorem rationalPDPreEnvelope.surjective_adicCompletionMap_of_adjoin_dpow (p : ℕ)
    (γ : DividedPowers I) (f : D →ₐ[T] T ⊗[ℤ] ℚ) (hJ : ∀ x ∈ J, algebraMap T D x ∈ I)
    (hgen : Algebra.adjoin T
      {d : D | ∃ x ∈ J, ∃ n : ℕ, d = γ.dpow n (algebraMap T D x)} = ⊤) :
    Function.Surjective (AdicCompletion.map (Ideal.span {(p : T)})
      (M := D) (N := rationalPDPreEnvelope T J)
      { toFun := (Subalgebra.equivOfEq f.range (rationalPDPreEnvelope T J)
          (rationalPDPreEnvelope.range_eq_of_adjoin_dpow γ f hJ hgen)).toAlgHom.comp
          f.rangeRestrict
        map_add' := map_add _
        map_smul' := map_smul _ }) := by
  refine AdicCompletion.map_surjective (Ideal.span {(p : T)}) ?_
  exact (Subalgebra.equivOfEq f.range (rationalPDPreEnvelope T J)
    (rationalPDPreEnvelope.range_eq_of_adjoin_dpow γ f hJ hgen)).surjective.comp
    f.rangeRestrict_surjective

end DividedPowerComparison

end TauCeti
