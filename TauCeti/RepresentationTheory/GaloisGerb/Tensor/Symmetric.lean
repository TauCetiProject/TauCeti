/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import TauCeti.RepresentationTheory.GaloisGerb.Tensor.Braiding
public import TauCeti.RepresentationTheory.GaloisGerb.Tensor.Monoidal

/-!
# Symmetric tensor product of gerb representations

The graded swap gives the symmetry. The underlying vector space functor is braided,
so reversing the order of factors in a pairing agrees with the ordinary tensor flip.
We use Mathlib's `BraidedCategory.ofFaithful` to check coherence after forgetting.
-/

public section

noncomputable section

open CategoryTheory TauCeti Functor.LaxMonoidal
open scoped MonoidalCategory TensorProduct

namespace GroupExtension.GerbRep

universe f k x e

variable {F : Type f} {K : Type k} {X : Type x} {E : Type e}
    [Field F] [Field K] [Algebra F K] [AddCommGroup X] [Group E]
    {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
    [DecidableEq X] {ρ : Representation ℤ (K ≃ₐ[F] K) X}
    (V W : GerbRep.{f, k, x, e, k} S ρ)

/-- The tensor comparison intertwines the graded swap with the ordinary tensor flip. -/
theorem forgetToEquivariant_comp_forget_map_braiding :
    letI := MulSemiringAction.compHom K S.rightHom
    let G := forgetToEquivariant S ρ ⋙ EquivariantModuleCat.forget K E
    μ G V W ≫ G.map (braiding V W).hom = (β_ (G.obj V) (G.obj W)).hom ≫ μ G W V := by
  let := MulSemiringAction.compHom K S.rightHom
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro v w
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [ModuleCat.MonoidalCategory.braiding_hom_apply]
  -- The composite forgetful functor retains the underlying linear map.
  erw [forgetToEquivariant_comp_forget_μ_tmul V W v w]
  exact (braiding_hom_tmul V W v w).trans (forgetToEquivariant_comp_forget_μ_tmul W V w v).symm

instance : BraidedCategory (GerbRep.{f, k, x, e, k} S ρ) :=
  letI := MulSemiringAction.compHom K S.rightHom
  .ofFaithful (forgetToEquivariant S ρ ⋙ EquivariantModuleCat.forget K E) braiding
    forgetToEquivariant_comp_forget_map_braiding

instance : SymmetricCategory (GerbRep.{f, k, x, e, k} S ρ) where
  symmetry := braiding_hom_comp_braiding_hom

/-- The categorical braiding is the graded swap. -/
theorem braiding_eq : β_ V W = braiding V W := (rfl)

-- Simplify on vectors only, leaving categorical expressions for the coherence lemmas.
@[simp↓] theorem monoidal_braiding_hom_tmul (v : V.toEquivariant) (w : W.toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    (β_ V W).hom.hom.hom (SemilinearTensor.tmul K v w) = SemilinearTensor.tmul K w v :=
  braiding_hom_tmul V W v w

@[simp↓] theorem monoidal_braiding_inv_tmul (w : W.toEquivariant) (v : V.toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    (β_ V W).inv.hom.hom (SemilinearTensor.tmul K w v) = SemilinearTensor.tmul K v w :=
  braiding_inv_tmul V W w v

/-- The underlying vector space functor preserves the braiding. -/
instance :
    letI := MulSemiringAction.compHom K S.rightHom
    (forgetToEquivariant.{f, k, x, e, k} S ρ ⋙ EquivariantModuleCat.forget K E).Braided where
  braided := forgetToEquivariant_comp_forget_map_braiding

end GroupExtension.GerbRep
