/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GaloisGerb.Category
import TauCeti.RepresentationTheory.GaloisGerb.Cokernel
import TauCeti.RepresentationTheory.GaloisGerb.Kernel
import TauCeti.RepresentationTheory.GaloisGerb.Linear

/-!
# Monomorphisms and epimorphisms of gerb representations

For a morphism of gerb representations, `GroupExtension.GerbRep.mono_iff_injective`
and `GroupExtension.GerbRep.epi_iff_surjective` characterize monomorphisms and
epimorphisms by injectivity and surjectivity of the underlying linear map.

## References

* R. Kottwitz, *B(G) for all local and global fields*, §§2.3–2.4 (algebraic cocycles).
* The corresponding criteria for equivariant modules are
  `TauCeti.EquivariantModuleCat.mono_iff_injective` and
  `TauCeti.EquivariantModuleCat.epi_iff_surjective`.
-/

public section

open CategoryTheory TauCeti

namespace GroupExtension.GerbRep

universe f k x e v

variable {F : Type f} {K : Type k} {X : Type x} {E : Type e}
    [Field F] [Field K] [Algebra F K] [AddCommGroup X] [Group E]
    {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
    [DecidableEq X] {rho : Representation ℤ (K ≃ₐ[F] K) X}
    {V W : GerbRep.{f, k, x, e, v} S rho} (f : V ⟶ W)

/-- A morphism of gerb representations is monic exactly when it is injective on vectors. -/
-- Use this criterion explicitly to retain categorical cancellation in simp goals.
theorem mono_iff_injective :
    letI := MulSemiringAction.compHom K S.rightHom
    Mono f ↔ Function.Injective f.hom.hom := by
  let := MulSemiringAction.compHom K S.rightHom
  constructor
  · intro hf
    have hι : kernelι f = 0 := by
      apply Limits.zero_of_comp_mono f
      apply hom_ext
      apply EquivariantModuleCat.hom_ext
      apply LinearMap.ext
      intro v
      simp
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    obtain ⟨w, rfl⟩ := (apply_eq_zero_iff_exists_kernelι f v).mp hv
    simp [hι]
  · intro h
    apply (forgetToEquivariant S rho).mono_of_mono_map
    rw [forgetToEquivariant_map]
    exact (EquivariantModuleCat.mono_iff_injective f.hom).mpr h

/-- A morphism of gerb representations is epic exactly when it is surjective on vectors. -/
-- Use this criterion explicitly to retain categorical cancellation in simp goals.
theorem epi_iff_surjective :
    letI := MulSemiringAction.compHom K S.rightHom
    Epi f ↔ Function.Surjective f.hom.hom := by
  let := MulSemiringAction.compHom K S.rightHom
  constructor
  · intro hf
    have hπ : cokernelπ f = 0 := by
      apply Limits.zero_of_epi_comp f
      apply hom_ext
      apply EquivariantModuleCat.hom_ext
      apply LinearMap.ext
      intro v
      simp
    intro w
    apply (LinearMap.mem_range (f := f.hom.hom) (x := w)).mp
    rw [← cokernelπ_apply_eq_zero_iff, hπ]
    simp
  · intro h
    apply (forgetToEquivariant S rho).epi_of_epi_map
    rw [forgetToEquivariant_map]
    exact (EquivariantModuleCat.epi_iff_surjective f.hom).mpr h

end GroupExtension.GerbRep
