/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Regular.IsSMulRegular

/-!
# Artinian modules embed into finite powers of a separating module

This file also records that an injective linear map from an Artinian module `M` to a module
isomorphic to `M` is bijective (`IsArtinian.bijective_of_injective_of_linearEquiv`), the
two-module form of Mathlib's `IsArtinian.bijective_of_injective_endomorphism`, and that an
injective linear endomorphism preserving an Artinian submodule `N` stays injective on the quotient
by `N` (`Submodule.injective_mapQ_of_injective`), which specialized to a central scalar gives
`IsSMulRegular.quotient_of_isArtinian`.

If the linear maps from an Artinian module `M` to a module `E` separate the points of `M`, then
finitely many of them already do: `M` embeds into a finite power `Eⁿ`. The descending chain
condition provides a family of maps whose common kernel is minimal among the common kernels of
finite families, and a nonzero element of that kernel would be detected by one more map.

For an injective cogenerator `E`, for instance the injective hull of the residue field of a local
ring, this embedding of an Artinian module into a finite sum of copies of `E` is the first step of
Matlis duality for Artinian modules.

## References

* The Stacks Project, Lemma 47.7.6, Tag 08Z7.
* W. Bruns, J. Herzog, *Cohen–Macaulay rings*, Section 3.2.
-/

public section

section

variable {R : Type*} [Ring R] {M E : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup E] [Module R E]

/-- **An Artinian module embeds into a finite power of a module separating its points.** If every
nonzero element of an Artinian module `M` is detected by a linear map to `E`, then there is an
injective linear map `M → Eⁿ` for some `n`. -/
theorem IsArtinian.exists_injective_linearMap_pi [IsArtinian R M]
    (h : ∀ m : M, m ≠ 0 → ∃ f : M →ₗ[R] E, f m ≠ 0) :
    ∃ (n : ℕ) (g : M →ₗ[R] Fin n → E), Function.Injective g := by
  -- A finite family of maps whose common kernel is minimal.
  obtain ⟨_, ⟨⟨n, f⟩, rfl⟩, hmin⟩ := IsArtinian.set_has_minimal
    (Set.range fun f : Σ n, Fin n → M →ₗ[R] E ↦ LinearMap.ker (LinearMap.pi f.2))
    ⟨_, ⟨⟨0, Fin.elim0⟩, rfl⟩⟩
  refine ⟨n, LinearMap.pi f, LinearMap.ker_eq_bot.mp ?_⟩
  by_contra hne
  obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨φ, hφ⟩ := h m hm0
  -- Adjoining a map detecting `m` would shrink the common kernel.
  refine hmin _ ⟨⟨n + 1, Fin.cons φ f⟩, rfl⟩ (lt_of_le_of_ne (fun x hx ↦ ?_) fun heq ↦ hφ ?_)
  · ext i
    simpa using congr_fun (LinearMap.mem_ker.mp hx) i.succ
  · beta_reduce at heq
    rw [← heq] at hm
    simpa using congr_fun (LinearMap.mem_ker.mp hm) 0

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

/-- A central scalar that is regular on `M` stays regular on the quotient by an Artinian
submodule. -/
theorem IsSMulRegular.quotient_of_isArtinian {a : R} (h : IsSMulRegular M a)
    (hcentral : a ∈ Set.center R) (N : Submodule R M) [IsArtinian R N] :
    IsSMulRegular (M ⧸ N) a := by
  have hf : N ≤ N.comap (Module.End.smulLeft a hcentral) := fun x hx ↦ N.smul_mem a hx
  -- `IsSMulRegular M a` unfolds to injectivity of `a • ·`, which is `⇑(smulLeft a hcentral)`.
  have hinj := N.injective_mapQ_of_injective _ hf h
  refine fun x y hxy ↦ hinj ?_
  induction x using Submodule.Quotient.induction_on
  induction y using Submodule.Quotient.induction_on
  simpa [Submodule.mapQ_apply, Module.End.smulLeft_apply, ← Submodule.Quotient.mk_smul] using hxy

end Quotient
