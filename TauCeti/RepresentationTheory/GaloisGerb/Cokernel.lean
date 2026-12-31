/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import TauCeti.Algebra.Module.GradedModule.Quotient
public import TauCeti.RepresentationTheory.GaloisGerb.Linear
public import TauCeti.RepresentationTheory.Semilinear.Schur
import Mathlib.CategoryTheory.Functor.EpiMono

/-!
# Cokernels of morphisms of gerb representations

For a morphism `f` of gerb representations, `cokernel f` carries the quotient action
and the images of the weight spaces. The projection `cokernelπ f` is epic.
A morphism `g` with pointwise zero composite descends uniquely along the projection
by `cokernelDesc`, `cokernelπ_desc` and `cokernelDesc_unique`.
`cokernelIsColimit` exhibits the projection as a categorical cokernel and supplies
the `HasCokernels` instance.

## References

* R. Kottwitz, *B(G) for all local and global fields*, §§2.3–2.4 (algebraic cocycles).
* The dual construction is `GroupExtension.GerbRep.kernel`. The quotient uses
  `TauCeti.EquivariantModuleCat.quotient` and `TauCeti.InternalGrading.quotient`.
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

-- Expose the carrier so that quotient representatives can be used in the projection API.
/-- The quotient by the image, graded by the images of the weight spaces. -/
@[expose] def cokernel : GerbRep.{f, k, x, e, v} S rho :=
  letI := MulSemiringAction.compHom K S.rightHom
  let L := LinearMap.range f.hom.hom
  have hL := f.isHomogeneous.isHomogeneous_range
  { toEquivariant := W.toEquivariant.quotient L
      (fun a _ ↦ LinearMap.smul_mem_range_of_equivariant f.hom.hom f.hom.comm a)
    finite := inferInstanceAs (Module.Finite K (W.toEquivariant ⧸ L))
    grading := W.grading.quotient L hL
    inl_smul := by
      intro i d y hy
      obtain ⟨w, hw, rfl⟩ := (W.grading.mem_quotient_piece_iff L hL).mp hy
      rw [EquivariantModuleCat.quotient_smul_mk, W.inl_smul i d w hw]
      exact Submodule.Quotient.mk_smul (p := L) (d (.ofAdd i) : K) w
    smul_mem := by
      intro a i y hy
      obtain ⟨w, hw, rfl⟩ := (W.grading.mem_quotient_piece_iff L hL).mp hy
      rw [EquivariantModuleCat.quotient_smul_mk]
      exact W.grading.mk_mem_quotient_piece L hL (W.smul_mem a i w hw) }

/-- The projection to the cokernel preserves the weights. -/
def cokernelπ : W ⟶ cokernel f :=
  letI := MulSemiringAction.compHom K S.rightHom
  ⟨W.toEquivariant.mkQ (LinearMap.range f.hom.hom)
    (fun a _ ↦ LinearMap.smul_mem_range_of_equivariant f.hom.hom f.hom.comm a), by
    intro i w hw
    have he := W.toEquivariant.mkQ_hom_apply (LinearMap.range f.hom.hom)
      (fun a _ ↦ LinearMap.smul_mem_range_of_equivariant f.hom.hom f.hom.comm a) w
    exact (congrArg (fun z ↦
      z ∈ (W.grading.quotient _ f.isHomogeneous.isHomogeneous_range).piece i) he).mpr
      (W.grading.mk_mem_quotient_piece _ f.isHomogeneous.isHomogeneous_range hw)⟩

/-- The projection sends a vector to its class. -/
-- Keep the projection in simp normal form for vanishing and descent.
theorem cokernelπ_apply (w : W.toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    (cokernelπ f).hom.hom w = Submodule.Quotient.mk (p := LinearMap.range f.hom.hom) w := by
  let := MulSemiringAction.compHom K S.rightHom
  exact W.toEquivariant.mkQ_hom_apply (LinearMap.range f.hom.hom)
    (fun a _ ↦ LinearMap.smul_mem_range_of_equivariant f.hom.hom f.hom.comm a) w

/-- The weight spaces of the quotient are the images of the weight spaces of the target. -/
theorem mem_cokernel_piece_iff (i : X) (y : (cokernel f).toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    y ∈ (cokernel f).grading.piece i ↔ ∃ w ∈ W.grading.piece i, (cokernelπ f).hom.hom w = y := by
  let := MulSemiringAction.compHom K S.rightHom
  simp only [cokernelπ_apply]
  exact W.grading.mem_quotient_piece_iff _ f.isHomogeneous.isHomogeneous_range

/-- The projection kills exactly the image of the given morphism. -/
@[simp]
theorem cokernelπ_apply_eq_zero_iff (w : W.toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    (cokernelπ f).hom.hom w = 0 ↔ w ∈ LinearMap.range f.hom.hom := by
  let := MulSemiringAction.compHom K S.rightHom
  rw [cokernelπ_apply]
  exact Submodule.Quotient.mk_eq_zero (p := LinearMap.range f.hom.hom)

/-- The projection kills the given morphism on vectors. -/
@[simp]
theorem cokernelπ_apply_hom (v : V.toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    (cokernelπ f).hom.hom (f.hom.hom v) = 0 := by
  let := MulSemiringAction.compHom K S.rightHom
  exact (cokernelπ_apply_eq_zero_iff f _).mpr (LinearMap.mem_range_self f.hom.hom v)

/-- The projection is surjective on vectors. -/
theorem cokernelπ_surjective :
    letI := MulSemiringAction.compHom K S.rightHom
    Function.Surjective (cokernelπ f).hom.hom :=
  letI := MulSemiringAction.compHom K S.rightHom
  W.toEquivariant.mkQ_hom_surjective (LinearMap.range f.hom.hom)
    (fun a _ ↦ LinearMap.smul_mem_range_of_equivariant f.hom.hom f.hom.comm a)

/-- The projection is an epimorphism. -/
instance : Epi (cokernelπ f) := by
  let := MulSemiringAction.compHom K S.rightHom
  exact (forgetToEquivariant S rho).epi_of_epi_map (f := cokernelπ f)
    (inferInstanceAs (Epi (W.toEquivariant.mkQ (LinearMap.range f.hom.hom)
      (fun a _ ↦ LinearMap.smul_mem_range_of_equivariant f.hom.hom f.hom.comm a))))

variable (g : W ⟶ U)

/-- Descend a morphism that vanishes on the image of `f`. -/
def cokernelDesc (h : letI := MulSemiringAction.compHom K S.rightHom
    ∀ v, g.hom.hom (f.hom.hom v) = 0) : cokernel f ⟶ U := by
  let := MulSemiringAction.compHom K S.rightHom
  have hle : LinearMap.range f.hom.hom ≤ LinearMap.ker g.hom.hom :=
    LinearMap.range_le_ker_iff.mpr (LinearMap.ext h)
  refine ⟨EquivariantModuleCat.liftQ (LinearMap.range f.hom.hom)
    (fun a _ ↦ LinearMap.smul_mem_range_of_equivariant f.hom.hom f.hom.comm a) g.hom hle, ?_⟩
  intro i y hy
  obtain ⟨w, hw, rfl⟩ := (mem_cokernel_piece_iff f i y).mp hy
  rw [cokernelπ_apply]
  exact (congrArg (fun z ↦ z ∈ U.grading.piece i)
    (EquivariantModuleCat.liftQ_hom_mk (LinearMap.range f.hom.hom)
      (fun a _ ↦ LinearMap.smul_mem_range_of_equivariant f.hom.hom f.hom.comm a)
      g.hom hle w)).mpr (g.mapsTo i hw)

variable (h : letI := MulSemiringAction.compHom K S.rightHom
    ∀ v, g.hom.hom (f.hom.hom v) = 0)

/-- Precomposition with the projection recovers the original morphism. -/
@[reassoc (attr := simp)]
theorem cokernelπ_desc : cokernelπ f ≫ cokernelDesc f g h = g := by
  let := MulSemiringAction.compHom K S.rightHom
  exact hom_ext (EquivariantModuleCat.mkQ_liftQ (LinearMap.range f.hom.hom)
    (fun a _ ↦ LinearMap.smul_mem_range_of_equivariant f.hom.hom f.hom.comm a)
    g.hom (LinearMap.range_le_ker_iff.mpr (LinearMap.ext h)))

/-- The descended morphism evaluates on a class by applying the original morphism. -/
@[simp]
theorem cokernelπ_desc_apply (w : W.toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    (cokernelDesc f g h).hom.hom ((cokernelπ f).hom.hom w) = g.hom.hom w := by
  let := MulSemiringAction.compHom K S.rightHom
  exact congrArg (fun m : W ⟶ U ↦ m.hom.hom w) (cokernelπ_desc f g h)

/-- The projection determines the descended morphism uniquely. -/
theorem cokernelDesc_unique (l : cokernel f ⟶ U) (hl : cokernelπ f ≫ l = g) :
    l = cokernelDesc f g h :=
  (cancel_epi (cokernelπ f)).mp (hl.trans (cokernelπ_desc f g h).symm)

open CategoryTheory.Limits

/-- The projection kills the morphism defining the quotient. -/
@[reassoc (attr := simp)]
theorem comp_cokernelπ : f ≫ cokernelπ f = 0 := by
  let := MulSemiringAction.compHom K S.rightHom
  ext v
  simp only [comp_hom, zero_hom, EquivariantModuleCat.comp_hom, EquivariantModuleCat.zero_hom,
    LinearMap.comp_apply, LinearMap.zero_apply, cokernelπ_apply_hom]

/-- The graded quotient projection is a categorical cokernel of `f`. -/
def cokernelIsColimit : IsColimit (CokernelCofork.ofπ (cokernelπ f) (comp_cokernelπ f)) := by
  let := MulSemiringAction.compHom K S.rightHom
  refine CokernelCofork.IsColimit.ofπ' _ _ ?_
  intro A k hk
  have h : ∀ v, k.hom.hom (f.hom.hom v) = 0 := by
    intro v
    simpa only [comp_hom, zero_hom, EquivariantModuleCat.comp_hom, EquivariantModuleCat.zero_hom,
      LinearMap.comp_apply, LinearMap.zero_apply] using congrArg (fun m : V ⟶ A ↦ m.hom.hom v) hk
  exact ⟨cokernelDesc f k h, cokernelπ_desc f k h⟩

/-- Every morphism of gerb representations has a cokernel. -/
instance : HasCokernels (GerbRep.{f, k, x, e, v} S rho) where
  has_colimit f := ⟨⟨_, cokernelIsColimit f⟩⟩

end

end GroupExtension.GerbRep
