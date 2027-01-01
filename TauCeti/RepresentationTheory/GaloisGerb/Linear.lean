/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import TauCeti.Algebra.Category.EquivariantModuleCat.Finite
public import TauCeti.LinearAlgebra.Graded.LinearMap
public import TauCeti.RepresentationTheory.GaloisGerb.Category

/-!
# Linear structure on representations of a Galois gerb

The weight-preserving maps form a subspace of the equivariant maps over the base field.
This makes gerb representations a linear category over the base field, with a linear
forgetful functor. When the extension is finite, morphism spaces are finite-dimensional
over the base field (`GroupExtension.GerbRep.finite_hom`).
-/

public section

open CategoryTheory TauCeti

namespace GroupExtension.GerbRep

universe f k x e v

variable {F : Type f} {K : Type k} {X : Type x} {E : Type e}
    [Field F] [Field K] [Algebra F K] [AddCommGroup X] [Group E]
    {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
    [DecidableEq X] {rho : Representation ℤ (K ≃ₐ[F] K) X}

variable (V W : GerbRep.{f, k, x, e, v} S rho)

/-- The subspace of equivariant maps preserving each weight. -/
def homSubmodule :
    letI := MulSemiringAction.compHom K S.rightHom
    letI : SMulCommClass E F K := SMul.comp.smulCommClass S.rightHom
    Submodule F (V.toEquivariant ⟶ W.toEquivariant) := by
  letI := MulSemiringAction.compHom K S.rightHom
  letI : SMulCommClass E F K := SMul.comp.smulCommClass S.rightHom
  let p : (V.toEquivariant ⟶ W.toEquivariant) →ₛₗ[algebraMap F K]
      (V.toEquivariant →ₗ[K] W.toEquivariant) :=
    { toFun := fun g ↦ g.hom
      map_add' := EquivariantModuleCat.add_hom
      map_smul' := fun c g ↦ LinearMap.ext fun t ↦ by
        rw [EquivariantModuleCat.smul_hom_apply, LinearMap.smul_apply] }
  exact (LinearMap.homogeneousSubmodule (R := K) (S := K)
    V.grading.piece W.grading.piece 0).comap p

/-- Membership means that the underlying linear map preserves every weight space. -/
@[simp] theorem mem_homSubmodule (g : V.toEquivariant ⟶ W.toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    g ∈ homSubmodule V W ↔ ∀ i, Set.MapsTo g.hom (V.grading.piece i) (W.grading.piece i) := by
  let := MulSemiringAction.compHom K S.rightHom
  let : SMulCommClass E F K := SMul.comp.smulCommClass S.rightHom
  rw [homSubmodule, Submodule.mem_comap, LinearMap.mem_homogeneousSubmodule,
    LinearMap.isHomogeneous_def]
  constructor
  · intro h i t ht
    have hi := h i t ht
    rw [add_zero] at hi
    exact hi
  · intro h i t ht
    rw [add_zero]
    exact h i ht

-- Keep the transport local. Only the linear identification belongs to the public API.
local notation "homSubmoduleEquiv" V:max W:max =>
  (@_root_.Equiv.mk (V ⟶ W) (homSubmodule V W)
    (fun g ↦ Subtype.mk (Hom.hom g)
      (Iff.mpr (mem_homSubmodule V W (Hom.hom g)) (Hom.mapsTo g)))
    (fun g ↦ Hom.mk (Subtype.val g)
      (Iff.mp (mem_homSubmodule V W (Subtype.val g)) (Subtype.property g)))
    (fun _ ↦ Eq.refl _) (fun _ ↦ Eq.refl _))

/-- The additive group on each morphism space comes from the weight-preserving subspace. -/
instance : AddCommGroup (V ⟶ W) :=
  (homSubmoduleEquiv V W).addCommGroup

variable {V W} in
/-- Forgetting weights preserves addition. -/
@[simp] theorem add_hom (g g' : V ⟶ W) :
    (g + g').hom = g.hom + g'.hom := (rfl)

variable {V W} in
/-- Forgetting weights preserves finite sums. -/
@[simp] theorem sum_hom {ι : Type*} (g : ι → (V ⟶ W)) (s : Finset ι) :
    (∑ i ∈ s, g i).hom = ∑ i ∈ s, (g i).hom := by
  simpa only [AddMonoidHom.mk'_apply] using
    map_sum (AddMonoidHom.mk' (fun g : V ⟶ W ↦ g.hom) add_hom) g s

/-- Composition of gerb morphisms distributes over addition in both arguments. -/
instance : Preadditive (GerbRep.{f, k, x, e, v} S rho) where
  add_comp _ _ _ g h j := by
    apply hom_ext
    simp only [comp_hom, add_hom, Preadditive.add_comp]
  comp_add _ _ _ g h j := by
    apply hom_ext
    simp only [comp_hom, add_hom, Preadditive.comp_add]

/-- The base field acts on the subspace of weight-preserving morphisms. -/
instance : Module F (V ⟶ W) :=
  (homSubmoduleEquiv V W).addEquiv.module F

variable {V W} in
/-- Forgetting weights preserves multiplication by a base scalar. -/
@[simp] theorem smul_hom (c : F) (g : V ⟶ W) :
    letI := MulSemiringAction.compHom K S.rightHom
    letI : SMulCommClass E F K := SMul.comp.smulCommClass S.rightHom
    (c • g).hom = c • g.hom := (rfl)

/-- Composition of gerb morphisms is `F`-linear in each argument. -/
instance : Linear F (GerbRep.{f, k, x, e, v} S rho) where
  smul_comp _ _ _ c g h := by
    let := MulSemiringAction.compHom K S.rightHom
    let : SMulCommClass E F K := SMul.comp.smulCommClass S.rightHom
    apply hom_ext
    simp only [comp_hom, smul_hom, Linear.smul_comp]
  comp_smul _ _ _ g c h := by
    let := MulSemiringAction.compHom K S.rightHom
    let : SMulCommClass E F K := SMul.comp.smulCommClass S.rightHom
    apply hom_ext
    simp only [comp_hom, smul_hom, Linear.comp_smul]

/-- The identification with the subspace of weight-preserving maps is linear. -/
def homLinearEquiv : (V ⟶ W) ≃ₗ[F] homSubmodule V W :=
  (homSubmoduleEquiv V W).addEquiv.linearEquiv F

/-- The linear equivalence has the same underlying map as the original morphism. -/
@[simp] theorem homLinearEquiv_apply (g : V ⟶ W) :
    (homLinearEquiv V W g).val = g.hom := (rfl)

/-- The inverse linear equivalence bundles the given equivariant map. -/
@[simp] theorem homLinearEquiv_symm_apply_hom (g : homSubmodule V W) :
    ((homLinearEquiv V W).symm g).hom = g.val := (rfl)

variable {V W}

/-- Forgetting weights preserves the zero morphism. -/
@[simp] theorem zero_hom : (0 : V ⟶ W).hom = 0 := (rfl)

/-- Negation acts on the underlying equivariant map. -/
@[simp] theorem neg_hom (g : V ⟶ W) : (-g).hom = -g.hom := (rfl)

/-- Subtraction acts on the underlying equivariant maps. -/
@[simp] theorem sub_hom (g g' : V ⟶ W) :
    (g - g').hom = g.hom - g'.hom := (rfl)

/-- Natural multiples act on the underlying equivariant map. -/
@[simp] theorem nsmul_hom (n : ℕ) (g : V ⟶ W) : (n • g).hom = n • g.hom := (rfl)

/-- Integer multiples act on the underlying equivariant map. -/
@[simp] theorem zsmul_hom (n : ℤ) (g : V ⟶ W) : (n • g).hom = n • g.hom := (rfl)

/-- The forgetful functor is additive. -/
instance : (forgetToEquivariant.{f, k, x, e, v} S rho).Additive where
  map_add := add_hom _ _

/-- The forgetful functor is linear over the base field. -/
instance :
    letI := MulSemiringAction.compHom K S.rightHom
    letI : SMulCommClass E F K := SMul.comp.smulCommClass S.rightHom
    (forgetToEquivariant.{f, k, x, e, v} S rho).Linear F := by
  let := MulSemiringAction.compHom K S.rightHom
  let : SMulCommClass E F K := SMul.comp.smulCommClass S.rightHom
  exact ⟨fun g c ↦ smul_hom c g⟩

/-- Over a finite extension the morphism spaces are finite-dimensional over the base. -/
instance finite_hom [Module.Finite F K] (V W : GerbRep.{f, k, x, e, v} S rho) :
    Module.Finite F (V ⟶ W) := by
  let := MulSemiringAction.compHom K S.rightHom
  let : SMulCommClass E F K := SMul.comp.smulCommClass S.rightHom
  let U := forgetToEquivariant.{f, k, x, e, v} S rho
  have : Module.Finite F (U.obj V ⟶ U.obj W) :=
    EquivariantModuleCat.finite_hom (k := F) V.toEquivariant W.toEquivariant
  exact Module.Finite.of_injective (U.mapLinearMap F (X := V) (Y := W)) U.map_injective

end GroupExtension.GerbRep
