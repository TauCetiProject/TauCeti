/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GaloisGerb.Linear
public import TauCeti.Algebra.Module.GradedModule.Quotient

/-!
# Kernels of morphisms of gerb representations

The action restricts to the linear kernel. Its weight spaces are the intersections
with the source weight spaces. A morphism `g` whose composite with `f` vanishes
factors uniquely through `kernelι f` by `kernelLift`, `kernelLift_ι` and `kernelLift_unique`.
The identity `kernelι_comp` makes the inclusion a kernel fork. For every morphism of
gerb representations, `isLimitKernelFork` exhibits this fork as a limit, giving
`HasKernels` for the category.

## References

* R. Kottwitz, *B(G) for all local and global fields*, §2.
* Compare `TauCeti.GradedModuleCat.kernelIsLimit` for graded modules.
-/

public section

open CategoryTheory TauCeti

namespace GroupExtension.GerbRep

universe f k x e v

variable {F : Type f} {K : Type k} {X : Type x} {E : Type e}
    [Field F] [Field K] [Algebra F K] [AddCommGroup X] [Group E]
    {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
    [DecidableEq X] {rho : Representation ℤ (K ≃ₐ[F] K) X}
    {V W U : GerbRep.{f, k, x, e, v} S rho} (f : V ⟶ W)

noncomputable section

/-- The linear kernel with the restricted action and grading. -/
@[expose] def kernel : GerbRep.{f, k, x, e, v} S rho :=
  letI := MulSemiringAction.compHom K S.rightHom
  { toEquivariant := V.toEquivariant.submodule (LinearMap.ker f.hom.hom) f.hom.smul_mem_ker
    finite := inferInstanceAs (Module.Finite K (LinearMap.ker f.hom.hom))
    grading := V.grading.ker f.isHomogeneous
    inl_smul := fun i d v hv ↦ Subtype.ext (V.inl_smul i d v.val
      ((V.grading.mem_ker_piece f.isHomogeneous).mp hv))
    smul_mem := fun a i v hv ↦ (V.grading.mem_ker_piece f.isHomogeneous).mpr
      (V.smul_mem a i v.val ((V.grading.mem_ker_piece f.isHomogeneous).mp hv)) }

/-- The inclusion of the kernel into the source. -/
def kernelι : kernel f ⟶ V :=
  letI := MulSemiringAction.compHom K S.rightHom
  ⟨V.toEquivariant.subtype (LinearMap.ker f.hom.hom) f.hom.smul_mem_ker, fun i v hv ↦
    (congrArg (fun x : V.toEquivariant ↦ x ∈ V.grading.piece i)
      (V.toEquivariant.subtype_hom_apply _ f.hom.smul_mem_ker v)).mpr
        ((V.grading.mem_ker_piece f.isHomogeneous).mp hv)⟩

/-- The kernel inclusion sends a vector to its value in the source. -/
theorem kernelι_apply (v : (kernel f).toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    (kernelι f).hom.hom v = (v : LinearMap.ker f.hom.hom).val :=
  letI := MulSemiringAction.compHom K S.rightHom
  V.toEquivariant.subtype_hom_apply _ f.hom.smul_mem_ker v

/-- A vector in the kernel has the same weights as its image in the source. -/
@[simp]
theorem mem_kernel_piece_iff (i : X) (v : (kernel f).toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    v ∈ (kernel f).grading.piece i ↔ (kernelι f).hom.hom v ∈ V.grading.piece i := by
  let := MulSemiringAction.compHom K S.rightHom
  rw [kernelι_apply]
  exact V.grading.mem_ker_piece f.isHomogeneous

/-- The morphism vanishes on the image of the kernel inclusion. -/
@[simp]
theorem apply_kernelι (v : (kernel f).toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    f.hom.hom ((kernelι f).hom.hom v) = 0 := by
  let := MulSemiringAction.compHom K S.rightHom
  rw [kernelι_apply]
  exact LinearMap.mem_ker.mp (v : LinearMap.ker f.hom.hom).property

/-- The kernel inclusion is injective on vectors. -/
theorem kernelι_injective :
    letI := MulSemiringAction.compHom K S.rightHom
    Function.Injective (kernelι f).hom.hom :=
  letI := MulSemiringAction.compHom K S.rightHom
  V.toEquivariant.subtype_hom_injective _ f.hom.smul_mem_ker

/-- The inclusion of a kernel is a monomorphism. -/
instance : Mono (kernelι f) := by
  let := MulSemiringAction.compHom K S.rightHom
  exact (forgetToEquivariant S rho).mono_of_mono_map (f := kernelι f)
    (inferInstanceAs (Mono (V.toEquivariant.subtype (LinearMap.ker f.hom.hom)
      f.hom.smul_mem_ker)))

/-- The image of the inclusion consists exactly of the vectors killed by the morphism. -/
theorem apply_eq_zero_iff_exists_kernelι (v : V.toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    f.hom.hom v = 0 ↔ ∃ w, (kernelι f).hom.hom w = v := by
  let := MulSemiringAction.compHom K S.rightHom
  constructor
  · intro hv
    exact ⟨⟨v, LinearMap.mem_ker.mpr hv⟩, kernelι_apply f _⟩
  · rintro ⟨w, rfl⟩
    exact apply_kernelι f w

variable (g : U ⟶ V)

/-- Corestrict a morphism annihilated by `f` to the kernel. -/
def kernelLift (h : letI := MulSemiringAction.compHom K S.rightHom
    ∀ u, f.hom.hom (g.hom.hom u) = 0) : U ⟶ kernel f :=
  letI := MulSemiringAction.compHom K S.rightHom
  ⟨EquivariantModuleCat.codRestrict (LinearMap.ker f.hom.hom) f.hom.smul_mem_ker g.hom
    (fun u ↦ LinearMap.mem_ker.mpr (h u)), fun i u hu ↦
    (V.grading.mem_ker_piece f.isHomogeneous).mpr <|
      (congrArg (fun x : V.toEquivariant ↦ x ∈ V.grading.piece i)
        (EquivariantModuleCat.codRestrict_hom_apply _ f.hom.smul_mem_ker g.hom
          (fun y ↦ LinearMap.mem_ker.mpr (h y)) u)).mpr (g.mapsTo i hu)⟩

variable (h : letI := MulSemiringAction.compHom K S.rightHom
    ∀ u, f.hom.hom (g.hom.hom u) = 0)

/-- Composing the lift with the inclusion recovers the original morphism. -/
@[reassoc (attr := simp)]
theorem kernelLift_ι : kernelLift f g h ≫ kernelι f = g := by
  let := MulSemiringAction.compHom K S.rightHom
  exact hom_ext (EquivariantModuleCat.codRestrict_subtype _ f.hom.smul_mem_ker g.hom
    (fun u ↦ LinearMap.mem_ker.mpr (h u)))

/-- After inclusion, the lift has the same value as the original map. -/
@[simp]
theorem kernelLift_ι_apply (u : U.toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    (kernelι f).hom.hom ((kernelLift f g h).hom.hom u) = g.hom.hom u := by
  let := MulSemiringAction.compHom K S.rightHom
  exact congrArg (fun m : U ⟶ V ↦ m.hom.hom u) (kernelLift_ι f g h)

/-- The inclusion determines the factorization uniquely. -/
theorem kernelLift_unique (l : U ⟶ kernel f) (hl : l ≫ kernelι f = g) :
    l = kernelLift f g h :=
  (cancel_mono (kernelι f)).mp (hl.trans (kernelLift_ι f g h).symm)

open CategoryTheory.Limits

/-- The kernel inclusion followed by the original morphism is zero. -/
@[reassoc (attr := simp)]
theorem kernelι_comp : kernelι f ≫ f = 0 := by
  let := MulSemiringAction.compHom K S.rightHom
  apply hom_ext
  rw [comp_hom, zero_hom]
  apply EquivariantModuleCat.hom_ext
  rw [EquivariantModuleCat.comp_hom, EquivariantModuleCat.zero_hom]
  exact LinearMap.ext (apply_kernelι f)

/-- The inclusion of the graded kernel is a categorical kernel of `f`. -/
def isLimitKernelFork : IsLimit (KernelFork.ofι (kernelι f) (kernelι_comp f)) := by
  letI := MulSemiringAction.compHom K S.rightHom
  refine KernelFork.IsLimit.ofι _ _ (fun g hg ↦ kernelLift f g ?_)
    (fun g _ ↦ kernelLift_ι f g _) (fun g _ ↦ kernelLift_unique f g _)
  intro u
  simpa only [comp_hom, zero_hom, EquivariantModuleCat.comp_hom,
    EquivariantModuleCat.zero_hom, LinearMap.comp_apply, LinearMap.zero_apply] using
    congrArg (fun m ↦ m.hom.hom u) hg

/-- The category of gerb representations has kernels. -/
instance : HasKernels (GerbRep.{f, k, x, e, v} S rho) where
  has_limit f := HasLimit.mk ⟨_, isLimitKernelFork f⟩

end

end GroupExtension.GerbRep
