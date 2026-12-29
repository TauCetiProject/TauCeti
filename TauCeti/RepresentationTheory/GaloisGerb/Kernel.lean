/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GaloisGerb.Category
public import TauCeti.Algebra.Module.GradedModule.Quotient

/-!
# Kernels of morphisms of gerb representations

The action restricts to the linear kernel. Its weight spaces are the intersections
with the source weight spaces. We express vanishing on underlying vectors.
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

/-- A morphism preserves weights, so its underlying linear map has degree zero. -/
theorem isHomogeneous :
    letI := MulSemiringAction.compHom K S.rightHom
    LinearMap.IsHomogeneous f.hom.hom V.grading.piece W.grading.piece 0 := by
  let := MulSemiringAction.compHom K S.rightHom
  apply LinearMap.isHomogeneous_def.2
  intro i v hv
  simp only [add_zero]
  exact f.mapsTo i hv

/-- The linear kernel with the restricted action and grading. -/
@[expose] def kernel (f : V ⟶ W) : GerbRep.{f, k, x, e, v} S rho :=
  letI := MulSemiringAction.compHom K S.rightHom
  let L := LinearMap.ker f.hom.hom
  letI : SMul E L := ⟨fun a v ↦ ⟨a • v.val, by
    rw [LinearMap.mem_ker, f.hom.comm, LinearMap.mem_ker.mp v.property, smul_zero]⟩⟩
  letI : DistribMulAction E L :=
    Function.Injective.distribMulAction L.subtype.toAddMonoidHom Subtype.val_injective
      (fun _ _ ↦ rfl)
  letI : SMulDistribClass E K L :=
    ⟨fun a r v ↦ Subtype.ext (smul_distrib_smul a r v.val)⟩
  { toEquivariant := EquivariantModuleCat.of K E L
    finite := inferInstanceAs (Module.Finite K L)
    grading := V.grading.ker (isHomogeneous f)
    inl_smul := fun i d v hv ↦ Subtype.ext (V.inl_smul i d v.val
      ((V.grading.mem_ker_piece (isHomogeneous f)).mp hv))
    smul_mem := fun a i v hv ↦ (V.grading.mem_ker_piece (isHomogeneous f)).mpr
      (V.smul_mem a i v.val ((V.grading.mem_ker_piece (isHomogeneous f)).mp hv)) }

/-- The inclusion of the kernel into the source. -/
@[expose] def kernelι : kernel f ⟶ V :=
  letI := MulSemiringAction.compHom K S.rightHom
  ⟨⟨(LinearMap.ker f.hom.hom).subtype, fun _ _ ↦ rfl⟩,
    fun _ _ hv ↦ (V.grading.mem_ker_piece (isHomogeneous f)).mp hv⟩

@[simp]
theorem kernelι_apply (v : (kernel f).toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    (kernelι f).hom.hom v = (v : LinearMap.ker f.hom.hom).val := (rfl)

/-- A vector in the kernel has the same weights as its image in the source. -/
theorem mem_kernel_piece_iff (i : X) (v : (kernel f).toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    v ∈ (kernel f).grading.piece i ↔ (kernelι f).hom.hom v ∈ V.grading.piece i :=
  letI := MulSemiringAction.compHom K S.rightHom
  V.grading.mem_ker_piece (isHomogeneous f)

theorem apply_kernelι (v : (kernel f).toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    f.hom.hom ((kernelι f).hom.hom v) = 0 :=
  letI := MulSemiringAction.compHom K S.rightHom
  LinearMap.mem_ker.mp (v : LinearMap.ker f.hom.hom).property

variable (g : U ⟶ V)

/-- Corestrict a morphism annihilated by `f` to the kernel. -/
@[expose] def kernelLift (h : letI := MulSemiringAction.compHom K S.rightHom
    ∀ u, f.hom.hom (g.hom.hom u) = 0) : U ⟶ kernel f :=
  letI := MulSemiringAction.compHom K S.rightHom
  ⟨⟨g.hom.hom.codRestrict (LinearMap.ker f.hom.hom) (fun u ↦ LinearMap.mem_ker.mpr (h u)),
    fun a u ↦ Subtype.ext (g.hom.comm a u)⟩,
    fun i _ hu ↦ (V.grading.mem_ker_piece (isHomogeneous f)).mpr (g.mapsTo i hu)⟩

variable (h : letI := MulSemiringAction.compHom K S.rightHom
    ∀ u, f.hom.hom (g.hom.hom u) = 0)

@[simp]
theorem kernelLift_ι : kernelLift f g h ≫ kernelι f = g := by
  let := MulSemiringAction.compHom K S.rightHom
  apply hom_ext
  apply EquivariantModuleCat.hom_ext
  rfl

/-- The inclusion determines the factorization uniquely. -/
theorem kernelLift_unique (l : U ⟶ kernel f) (hl : l ≫ kernelι f = g) :
    l = kernelLift f g h := by
  let := MulSemiringAction.compHom K S.rightHom
  apply hom_ext
  apply EquivariantModuleCat.hom_ext
  apply LinearMap.ext
  intro u
  exact Subtype.ext (congrArg (fun m : U ⟶ V ↦ m.hom.hom u) hl)

end

end GroupExtension.GerbRep
