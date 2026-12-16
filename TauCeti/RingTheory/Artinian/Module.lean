/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Artinian.Module

/-!
# Artinian modules embed into finite powers of a separating module

This file also records that an injective linear map from an Artinian module `M` to a module
isomorphic to `M` is bijective (`IsArtinian.bijective_of_injective_of_linearEquiv`), the
two-module form of Mathlib's `IsArtinian.bijective_of_injective_endomorphism`, and that an
injective linear endomorphism preserving an Artinian submodule `N` stays injective on the quotient
by `N` (`Submodule.injective_mapQ_of_injective`). In a commutative Artinian ring, the chain
`sⁿR` stabilizes at a positive exponent: `s ^ (n + 2) * y = s ^ (n + 1)` for some `n` and `y`
(`TauCeti.IsArtinianRing.exists_pow_add_two_mul_eq_pow_succ`).

If a family of linear maps detects every nonzero element of an Artinian module, then a finite
subfamily has trivial joint kernel (`LinearMap.exists_finset_ker_pi_eq_bot`). The descending
chain condition ensures that a finite intersection realizes the infimum of all the kernels.
In particular, if the maps from `M` to `E` separate points, then `M` embeds into a finite power
`Eⁿ` (`IsArtinian.exists_injective_linearMap_pi`).

For an injective cogenerator `E`, for instance the injective hull of the residue field of a local
ring, this embedding of an Artinian module into a finite sum of copies of `E` is the first step of
Matlis duality for Artinian modules.

## References

* The Stacks Project, Lemma 47.7.6, Tag 08Z7.
* W. Bruns, J. Herzog, *Cohen–Macaulay rings*, Section 3.2.
-/

public section

namespace LinearMap

/-- If every nonzero vector in an Artinian module has nonzero image under some `f i`, then
finitely many of the maps have trivial joint kernel. The codomains may vary with `i`. -/
theorem exists_finset_ker_pi_eq_bot {R H ι : Type*} [Semiring R] [AddCommMonoid H]
    [Module R H] [IsArtinian R H] {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
    [∀ i, Module R (M i)] (f : ∀ i, H →ₗ[R] M i) (h : ∀ x ≠ 0, ∃ i, f i x ≠ 0) :
    ∃ t : Finset ι, ker (pi fun i : t ↦ f i) = ⊥ := by
  have hker : ⨅ i, ker (f i) = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_
    by_contra hx₀
    obtain ⟨i, hi⟩ := h x hx₀
    exact hi (mem_ker.mp ((Submodule.mem_iInf _).mp hx i))
  obtain ⟨t, ht⟩ := Finset.exists_inf_eq_iInf fun i ↦ ker (f i)
  refine ⟨t, ?_⟩
  rw [ker_pi]
  simpa only [Finset.inf_eq_iInf, iInf_subtype] using ht.trans hker

end LinearMap

/-- **An Artinian module embeds into a finite power of a module separating its points.** If every
nonzero element of an Artinian module `M` is detected by a linear map to `E`, then there is an
injective linear map `M → Eⁿ` for some `n`. -/
theorem IsArtinian.exists_injective_linearMap_pi {R : Type*} [Semiring R] {M E : Type*}
    [AddCommGroup M] [Module R M] [AddCommMonoid E] [Module R E] [IsArtinian R M]
    (h : ∀ m : M, m ≠ 0 → ∃ f : M →ₗ[R] E, f m ≠ 0) :
    ∃ (n : ℕ) (g : M →ₗ[R] Fin n → E), Function.Injective g := by
  obtain ⟨t, ht⟩ := LinearMap.exists_finset_ker_pi_eq_bot (fun f : M →ₗ[R] E ↦ f) h
  let e := LinearEquiv.funCongrLeft R E (Fintype.equivFin t).symm
  exact ⟨_, e.toLinearMap.comp (LinearMap.pi fun f : t ↦ f.val),
    e.injective.comp ((injective_iff_map_eq_zero _).mpr (LinearMap.ker_eq_bot'.mp ht))⟩

section

variable {R : Type*} [Ring R] {M E : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup E] [Module R E]

/-- **An injective linear map between isomorphic Artinian modules is bijective.** If `M` is
Artinian and `e : M ≃ N`, then every injective linear map `f : M → N` is bijective: `e⁻¹ ∘ f` is an
injective, hence bijective, endomorphism of `M`. -/
theorem IsArtinian.bijective_of_injective_of_linearEquiv [IsArtinian R M] (e : M ≃ₗ[R] E)
    (f : M →ₗ[R] E) (hf : Function.Injective f) : Function.Bijective f := by
  have h := IsArtinian.bijective_of_injective_endomorphism (e.symm.toLinearMap ∘ₗ f)
    (e.symm.injective.comp hf)
  refine ⟨hf, fun x ↦ ?_⟩
  obtain ⟨m, hm⟩ := h.2 (e.symm x)
  exact ⟨m, e.symm.injective hm⟩

end

section Quotient

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- An injective linear endomorphism preserving an Artinian submodule `N` induces an injective
endomorphism of the quotient by `N`. -/
theorem Submodule.injective_mapQ_of_injective (N : Submodule R M) [IsArtinian R N]
    (f : Module.End R M) (hf : N ≤ N.comap f) (hinj : Function.Injective f) :
    Function.Injective (N.mapQ N f hf) := by
  have hN : Function.Surjective (f.restrict hf) :=
    IsArtinian.surjective_of_injective_endomorphism _
      ((f.injective_restrict_iff hf).mpr (by simp [LinearMap.ker_eq_bot.mpr hinj]))
  refine (injective_iff_map_eq_zero _).mpr fun x ↦ ?_
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    intro hx
    rw [mapQ_apply, Quotient.mk_eq_zero] at hx
    obtain ⟨y, hy⟩ := hN ⟨f x, hx⟩
    have hxy : (y : M) = x :=
      hinj (by simpa [LinearMap.restrict_apply] using congrArg Subtype.val hy)
    exact (Quotient.mk_eq_zero N).mpr (hxy ▸ y.property)

end Quotient

namespace TauCeti

/-- In a commutative Artinian ring the chain `sⁿR` stabilizes at a positive exponent:
`s ^ (n + 2) * y = s ^ (n + 1)` for some `n` and `y`. -/
theorem IsArtinianRing.exists_pow_add_two_mul_eq_pow_succ {R : Type*} [CommSemiring R]
    [IsArtinianRing R] (s : R) : ∃ (n : ℕ) (y : R), s ^ (n + 2) * y = s ^ (n + 1) := by
  obtain ⟨n, y, hy⟩ := IsArtinian.exists_pow_succ_smul_dvd s (1 : R)
  rw [smul_eq_mul, smul_eq_mul, mul_one] at hy
  exact ⟨n, y, by rw [pow_succ' s (n + 1), mul_assoc, hy, pow_succ']⟩

end TauCeti
