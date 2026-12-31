/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import TauCeti.RepresentationTheory.GaloisGerb.Biproducts
public import TauCeti.RepresentationTheory.GaloisGerb.Cokernel
public import TauCeti.RepresentationTheory.GaloisGerb.Kernel
import TauCeti.RepresentationTheory.GaloisGerb.MonoEpi

/-!
# Gerb representations form an abelian category

For a group extension and a Galois action on the weight group as in
`GroupExtension.GerbRep`, `GroupExtension.GerbRep.instAbelian` gives the abelian
category structure. For a monomorphism, `GroupExtension.GerbRep.nonempty_normalMono`
gives normality. For an epimorphism, `GroupExtension.GerbRep.nonempty_normalEpi`
gives the dual result.

## References

* R. Kottwitz, *B(G) for all local and global fields*, §§2.3–2.4 (algebraic cocycles).
* Mathlib's `CategoryTheory.Abelian`, `CategoryTheory.Limits.IsKernel.isoKernel` and
  `CategoryTheory.Limits.IsCokernel.cokernelIso`.
-/

public section

open CategoryTheory CategoryTheory.Limits TauCeti

namespace GroupExtension.GerbRep

universe f k x e v

variable {F : Type f} {K : Type k} {X : Type x} {E : Type e}
    [Field F] [Field K] [Algebra F K] [AddCommGroup X] [Group E]
    {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
    [DecidableEq X] {rho : Representation ℤ (K ≃ₐ[F] K) X}
    {V W : GerbRep.{f, k, x, e, v} S rho} (f : V ⟶ W)

/-- A monomorphism is normal via its quotient projection. -/
-- Keep the identification with this specific kernel together with its universal property.
theorem nonempty_normalMono [Mono f] : Nonempty (NormalMono f) := by
  let := MulSemiringAction.compHom K S.rightHom
  let c := kernelLift (cokernelπ f) f (cokernelπ_apply_hom f)
  have hc : Function.Bijective c.hom.hom := by
    have h := kernelLift_ι_apply (cokernelπ f) f (cokernelπ_apply_hom f)
    constructor
    · intro x y he
      apply (mono_iff_injective f).mp inferInstance
      rw [← h x, ← h y]
      exact congrArg (kernelι (cokernelπ f)).hom.hom he
    · intro y
      obtain ⟨x, hx⟩ := (cokernelπ_apply_eq_zero_iff f _).mp (apply_kernelι (cokernelπ f) y)
      exact ⟨x, kernelι_injective _ ((h x).trans hx)⟩
  let u := LinearEquiv.ofBijective c.hom.hom hc
  let j := gradedIsoOfSymm (A := V) (B := kernel (cokernelπ f)) u c.hom.comm
    (LinearMap.IsHomogeneous.linearEquiv_symm (e := u) c.isHomogeneous)
  have hj : j.hom = c := by
    apply hom_ext
    apply EquivariantModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    dsimp only [j]
    rw [gradedIsoOfSymm_hom_hom_hom (A := V) (B := kernel (cokernelπ f)) u c.hom.comm
      (LinearMap.IsHomogeneous.linearEquiv_symm (e := u) c.isHomogeneous)]
    exact LinearEquiv.ofBijective_apply c.hom.hom (hf := hc) x
  exact ⟨⟨_, cokernelπ f, comp_cokernelπ f, IsKernel.isoKernel _ f
    (isLimitKernelFork (cokernelπ f)) j (by rw [hj]; exact kernelLift_ι _ _ _)⟩⟩

/-- An epimorphism is normal via its kernel inclusion. -/
-- Keep the identification with this specific quotient together with its universal property.
theorem nonempty_normalEpi [Epi f] : Nonempty (NormalEpi f) := by
  let := MulSemiringAction.compHom K S.rightHom
  let c := cokernelDesc (kernelι f) f (apply_kernelι f)
  have hc : Function.Bijective c.hom.hom := by
    have h := cokernelπ_desc_apply (kernelι f) f (apply_kernelι f)
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro y hy
      obtain ⟨x, rfl⟩ := cokernelπ_surjective (kernelι f) y
      obtain ⟨z, rfl⟩ := (apply_eq_zero_iff_exists_kernelι f x).mp ((h x).symm.trans hy)
      exact cokernelπ_apply_hom _ _
    · intro y
      obtain ⟨x, rfl⟩ := (epi_iff_surjective f).mp inferInstance y
      exact ⟨_, h x⟩
  let u := LinearEquiv.ofBijective c.hom.hom hc
  let j := gradedIsoOfSymm (A := cokernel (kernelι f)) (B := W) u c.hom.comm
    (LinearMap.IsHomogeneous.linearEquiv_symm (e := u) c.isHomogeneous)
  have hj : j.hom = c := by
    apply hom_ext
    apply EquivariantModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    dsimp only [j]
    rw [gradedIsoOfSymm_hom_hom_hom (A := cokernel (kernelι f)) (B := W) u c.hom.comm
      (LinearMap.IsHomogeneous.linearEquiv_symm (e := u) c.isHomogeneous)]
    exact LinearEquiv.ofBijective_apply c.hom.hom (hf := hc) x
  exact ⟨⟨_, kernelι f, kernelι_comp f, IsCokernel.cokernelIso _ f
    (cokernelIsColimit (kernelι f)) j (by rw [hj]; exact cokernelπ_desc _ _ _)⟩⟩

/-- Gerb representations form an abelian category. -/
instance instAbelian : Abelian (GerbRep.{f, k, x, e, v} S rho) where
  normalMonoOfMono := fun f ↦ nonempty_normalMono f
  normalEpiOfEpi := fun f ↦ nonempty_normalEpi f

end GroupExtension.GerbRep

