/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GroupAlgebra.Galois.Descent
public import TauCeti.Algebra.CrossedProduct.Noncommutative.GroupExtension
public import TauCeti.GroupTheory.GroupExtension.Restriction
public import TauCeti.RepresentationTheory.GaloisGerb.Weight.Stabilizer
public import Mathlib.FieldTheory.Galois.Basic
import TauCeti.FieldTheory.Galois.IsGaloisGroup

/-!
# Weight spaces as modules over a crossed product

Let `G` be the stabilizer of a weight `i`, and let `s` be a normalized section of the gerb over
`G`, with factor set `α`. Evaluation at `i` is `G`-equivariant on the band, so the units
`α (g, h) i` are the factors of a crossed system on `K` over the fixed field of `G`. The weight
space of a gerb representation at `i` is a left module over the crossed product: `K` acts by
scalars and the basis element at `g` acts by `s g`. The factor set enters without an inverse and
the opposite algebra does not occur. Morphisms of gerb representations give linear maps.

The functor, its restriction of morphisms and its evaluation lemmas are adapted from
`GroupExtension.GerbRep.pieceFunctor`, which gives the weight space with the action of the
restricted gerb (`TauCeti.RepresentationTheory.GaloisGerb.Weight.Stabilizer`).

The hypothesis `hact` is the one of `TauCeti.RepresentationTheory.GaloisGerb.Weight.Transport`.

## Main definitions

* `GroupExtension.GerbRep.weightCrossedSystem`: the crossed system with factors `α (g, h) i`.
* `GroupExtension.GerbRep.pieceSemilinearAction`: its operators on the weight space.
* `GroupExtension.GerbRep.pieceCrossedProductMap`: the linear map of a morphism.
* `GroupExtension.GerbRep.pieceCrossedProductFunctor`: weight spaces as modules over the
  crossed product.

## References

* R. Kottwitz, *B(G) for all local and global fields* (2014), arXiv:1401.5728.
-/

public section

open CategoryTheory TauCeti TauCeti.GroupExtension

namespace GroupExtension.GerbRep

universe f k x e v

section Evaluation

variable {F : Type f} {K : Type k} {X : Type x} {E : Type e}
    [CommSemiring F] [CommSemiring K] [Algebra F K] [AddCommGroup X] [Group E]
    {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
    {rho : Representation ℤ (K ≃ₐ[F] K) X}
    (hact : ∀ e d, S.conjAct e d = rho.diagonalizablePointsAction (S.rightHom e) d)
    (i : X)

include hact in
/-- Above the stabilizer of `i`, evaluation at `i` intertwines conjugation on the band with the
Galois action on the coefficients. -/
theorem conjAct_apply_ofAdd_of_mem_stabilizer {a : E} (ha : S.rightHom a ∈ rho.stabilizer i)
    (d : Multiplicative X →* Kˣ) :
    (S.conjAct a d (.ofAdd i) : K) = S.rightHom a (d (.ofAdd i) : K) := by
  rw [hact, Representation.coe_diagonalizablePointsAction_apply, toAdd_ofAdd,
    Representation.mem_stabilizer.mp (inv_mem ha)]

end Evaluation

variable {F : Type f} {K : Type k} {X : Type x} {E : Type e}
    [Field F] [Field K] [Algebra F K] [AddCommGroup X] [Group E]
    {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
    {rho : Representation ℤ (K ≃ₐ[F] K) X}
    (hact : ∀ e d, S.conjAct e d = rho.diagonalizablePointsAction (S.rightHom e) d)
    (i : X) (s : (S.restrict (rho.stabilizer i)).Section) (hs : s 1 = 1)

/-- The crossed system on `K` over the fixed field of the stabilizer of `i`: the stabilizer acts
by its Galois action, and the factors are the values at `i` of the factor set of `s`. -/
noncomputable def weightCrossedSystem :
    CrossedSystem (IntermediateField.fixedField (rho.stabilizer i)) K (rho.stabilizer i) :=
  have := (IsGaloisGroup.fixedField (rho.stabilizer i)).commutes
  s.crossedSystem hs
    ((MulSemiringAction.toAlgAut (rho.stabilizer i)
      (IntermediateField.fixedField (rho.stabilizer i)) K).comp
        (S.restrict (rho.stabilizer i)).rightHom)
    (MonoidHom.eval (.ofAdd i))
    (fun a d ↦ by
      simpa [Subgroup.smul_def] using
        conjAct_apply_ofAdd_of_mem_stabilizer hact i a.property d)
    (fun d c ↦ by simp [mul_comm])

/-- The automorphism at `g` is the Galois action of `g`. -/
@[simp]
theorem weightCrossedSystem_action_apply (g : rho.stabilizer i) (c : K) :
    (weightCrossedSystem hact i s hs).action g c = g.val c := by
  simp [weightCrossedSystem, Subgroup.smul_def]

/-- The factors are the values at `i` of the factor set of the section. -/
@[simp]
theorem weightCrossedSystem_factor (g h : rho.stabilizer i) :
    (weightCrossedSystem hact i s hs).factor g h = factorSetFun s (g, h) (.ofAdd i) := by
  simp [weightCrossedSystem]

variable [DecidableEq X]

/-- The values of the section act on the weight space at `i` with the factors of
`weightCrossedSystem`. -/
noncomputable def pieceSemilinearAction (V : GerbRep.{f, k, x, e, v} S rho) :
    CrossedSystem.SemilinearAction (weightCrossedSystem hact i s hs) (V.grading.piece i) :=
  s.semilinearAction hs _ _ _ _
    (fun a c w ↦ by
      let := MulSemiringAction.compHom K S.rightHom
      rw [smul_distrib_smul a c w, Subgroup.smul_def, MulAction.compHom_smul_def]
      simp [Subgroup.smul_def])
    (fun d w ↦ Subtype.ext <| by simpa using V.inl_smul i d w.val w.property)

/-- The operator at `g` is the action of the value of the section. -/
@[simp]
theorem pieceSemilinearAction_operator_apply (V : GerbRep.{f, k, x, e, v} S rho)
    (g : rho.stabilizer i) (w : V.grading.piece i) :
    (pieceSemilinearAction hact i s hs V).operator g w = s g • w := by
  simp [pieceSemilinearAction]

/-- A morphism of gerb representations restricts to a map of weight spaces that is linear over
the crossed product. -/
noncomputable def pieceCrossedProductMap {V W : GerbRep.{f, k, x, e, v} S rho} (f : V ⟶ W) :
    letI := (pieceSemilinearAction hact i s hs V).module
    letI := (pieceSemilinearAction hact i s hs W).module
    V.grading.piece i →ₗ[CrossedSystem.Algebra (weightCrossedSystem hact i s hs)]
      W.grading.piece i :=
  letI := MulSemiringAction.compHom K S.rightHom
  CrossedSystem.SemilinearAction.linearMap
    (pieceSemilinearAction hact i s hs V) (pieceSemilinearAction hact i s hs W)
    ((f.hom.hom.restrict (p := V.grading.piece i) (q := W.grading.piece i)
      fun _ h ↦ f.mapsTo i h).restrictScalars _)
    (fun c w ↦ Subtype.ext (map_smul f.hom.hom c w.val))
    (fun g w ↦ Subtype.ext <| by simp)

/-- The linear map of weight spaces agrees with the original morphism on vectors. -/
@[simp]
theorem coe_pieceCrossedProductMap_apply {V W : GerbRep.{f, k, x, e, v} S rho} (f : V ⟶ W)
    (w : V.grading.piece i) :
    letI := MulSemiringAction.compHom K S.rightHom
    letI := (pieceSemilinearAction hact i s hs V).module
    letI := (pieceSemilinearAction hact i s hs W).module
    (pieceCrossedProductMap hact i s hs f w).val = f.hom.hom w.val := by
  let := MulSemiringAction.compHom K S.rightHom
  simp [pieceCrossedProductMap]

/-- The identity morphism gives the identity map of the weight space. -/
@[simp]
theorem pieceCrossedProductMap_id (V : GerbRep.{f, k, x, e, v} S rho) :
    letI := (pieceSemilinearAction hact i s hs V).module
    pieceCrossedProductMap hact i s hs (𝟙 V) = LinearMap.id := by
  let := MulSemiringAction.compHom K S.rightHom
  let := (pieceSemilinearAction hact i s hs V).module
  refine LinearMap.ext fun w ↦ Subtype.ext ?_
  rw [coe_pieceCrossedProductMap_apply, id_hom, EquivariantModuleCat.id_hom, LinearMap.id_apply,
    LinearMap.id_apply]

/-- A composition of morphisms gives the composition of the maps of weight spaces. -/
theorem pieceCrossedProductMap_comp {U V W : GerbRep.{f, k, x, e, v} S rho} (f : U ⟶ V)
    (g : V ⟶ W) :
    letI := (pieceSemilinearAction hact i s hs U).module
    letI := (pieceSemilinearAction hact i s hs V).module
    letI := (pieceSemilinearAction hact i s hs W).module
    pieceCrossedProductMap hact i s hs (f ≫ g) =
      (pieceCrossedProductMap hact i s hs g).comp (pieceCrossedProductMap hact i s hs f) := by
  let := MulSemiringAction.compHom K S.rightHom
  let := (pieceSemilinearAction hact i s hs U).module
  let := (pieceSemilinearAction hact i s hs V).module
  let := (pieceSemilinearAction hact i s hs W).module
  refine LinearMap.ext fun w ↦ Subtype.ext ?_
  rw [LinearMap.comp_apply, coe_pieceCrossedProductMap_apply, coe_pieceCrossedProductMap_apply,
    coe_pieceCrossedProductMap_apply, comp_hom, EquivariantModuleCat.comp_hom, LinearMap.comp_apply]

/-- Take the weight space at `i` as a module over the crossed product of `weightCrossedSystem`. -/
-- Expose the carrier so that the action and map lemmas apply to vectors of the piece.
@[expose] noncomputable def pieceCrossedProductFunctor :
    GerbRep.{f, k, x, e, v} S rho ⥤
      ModuleCat.{v} (CrossedSystem.Algebra (weightCrossedSystem hact i s hs)) where
  obj V :=
    letI := (pieceSemilinearAction hact i s hs V).module
    ModuleCat.of _ (V.grading.piece i)
  map {V W} f :=
    letI := (pieceSemilinearAction hact i s hs V).module
    letI := (pieceSemilinearAction hact i s hs W).module
    ModuleCat.ofHom (pieceCrossedProductMap hact i s hs f)
  map_id V := by
    let := (pieceSemilinearAction hact i s hs V).module
    rw [pieceCrossedProductMap_id]
    exact ModuleCat.ofHom_id
  map_comp {U V W} f g := by
    let := (pieceSemilinearAction hact i s hs U).module
    let := (pieceSemilinearAction hact i s hs V).module
    let := (pieceSemilinearAction hact i s hs W).module
    rw [pieceCrossedProductMap_comp]
    exact ModuleCat.ofHom_comp _ _

/-- The functor sends a gerb representation to its weight space, with the module structure of
`pieceSemilinearAction`. -/
@[simp]
theorem pieceCrossedProductFunctor_obj (V : GerbRep.{f, k, x, e, v} S rho) :
    letI := (pieceSemilinearAction hact i s hs V).module
    (pieceCrossedProductFunctor hact i s hs).obj V =
      ModuleCat.of (CrossedSystem.Algebra (weightCrossedSystem hact i s hs))
        (V.grading.piece i) :=
  (rfl)

/-- A coefficient in `K` acts on the weight space by its scalar action. -/
@[simp]
theorem coe_pieceCrossedProductFunctor_inc_smul (V : GerbRep.{f, k, x, e, v} S rho) (c : K)
    (w : (pieceCrossedProductFunctor hact i s hs).obj V) :
    (CrossedSystem.Algebra.inc (weightCrossedSystem hact i s hs) c • w).val = c • w.val :=
  congrArg Subtype.val ((pieceSemilinearAction hact i s hs V).module_inc_smul c w)

/-- The basis element at `g` acts on the weight space by the value of the section at `g`. -/
@[simp]
theorem coe_pieceCrossedProductFunctor_basis_smul (V : GerbRep.{f, k, x, e, v} S rho)
    (g : rho.stabilizer i) (w : (pieceCrossedProductFunctor hact i s hs).obj V) :
    (CrossedSystem.Algebra.basis (weightCrossedSystem hact i s hs) g • w).val =
      (s g).val • w.val :=
  (congrArg Subtype.val (((pieceSemilinearAction hact i s hs V).module_basis_smul g w).trans
    (pieceSemilinearAction_operator_apply hact i s hs V g w))).trans
      (V.coe_stabilizer_smul i (s g) w)

/-- The functor sends a morphism to its restriction to the weight spaces. -/
@[simp]
theorem pieceCrossedProductFunctor_map_hom_apply {V W : GerbRep.{f, k, x, e, v} S rho}
    (f : V ⟶ W) (w : (pieceCrossedProductFunctor hact i s hs).obj V) :
    letI := MulSemiringAction.compHom K S.rightHom
    (((pieceCrossedProductFunctor hact i s hs).map f).hom w).val = f.hom.hom w.val :=
  coe_pieceCrossedProductMap_apply hact i s hs f w

end GroupExtension.GerbRep
