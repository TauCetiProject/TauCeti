/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.RepresentationTheory.Smooth.Averaging
public import TauCeti.RepresentationTheory.Smooth.CoefficientChange
public import TauCeti.RepresentationTheory.Smooth.Invariants

/-!
# Scalar extension of smooth invariants at invertible pro-order

For a compact group `K` of invertible pro-order in `A`, taking `K`-fixed vectors in a smooth
representation commutes with extension to any commutative `A`-algebra `B`. In particular this
identifies the fixed vectors after specialization along a quotient of the coefficient ring.
The comparison is the base change of the inclusion of the invariant submodule, and its inverse
is induced by `Representation.smoothAverage` with its codomain restricted to the invariants.
For a compact subgroup `U`, this comparison is natural in smooth representations of the
ambient group.
-/

public section

open TensorProduct

namespace Representation

variable {A B K V : Type*} [CommRing A] [CommRing B] [Algebra A B] [Group K]
  [TopologicalSpace K] [SeparatelyContinuousMul K] [CompactSpace K] [AddCommGroup V] [Module A V]
  (σ : Representation A K V) [IsSmooth σ] (hK : TauCeti.HasUnitProOrder A K)

/-- Extending scalars on the averaging projector gives the averaging projector for the
base-changed representation. -/
theorem smoothAverage_baseChange :
    (σ.smoothAverage hK).baseChange B =
      (σ.baseChange B).smoothAverage (hK.map (algebraMap A B)) := by
  apply AlgebraTensorModule.ext
  intro b v
  let avg := (σ.baseChange B).smoothAverage (hK.map (algebraMap A B))
  let f := (avg.restrictScalars A) ∘ₗ TensorProduct.mk A B V b
  have hf (k : K) : f (σ k v) = f v := by
    simpa only [f, avg, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      TensorProduct.mk_apply, baseChange_apply, LinearMap.baseChange_tmul] using
      (σ.baseChange B).smoothAverage_apply_apply (hK.map (algebraMap A B)) k (b ⊗ₜ[A] v)
  have havg := σ.map_smoothAverage_of_forall_apply_eq hK f hf
  simp only [f, avg, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    TensorProduct.mk_apply] at havg
  rw [LinearMap.baseChange_tmul, ← havg]
  exact ((σ.baseChange B).smoothAverage_apply_of_mem_invariants (hK.map (algebraMap A B))
    (mem_invariants _ _ |>.2 fun k ↦ by
      simp only [baseChange_apply, LinearMap.baseChange_tmul, apply_smoothAverage_apply])).symm

/-- For a compact group of invertible pro-order, scalar extension of the invariant submodule is
canonically equivalent to the invariants of the base-changed representation. -/
noncomputable def invariantsBaseChangeEquivOfHasUnitProOrder :
    B ⊗[A] σ.invariants ≃ₗ[B] (σ.baseChange B).invariants := by
  let proj := σ.isProj_smoothAverage hK
  refine LinearEquiv.ofLinearMap σ.invariantsBaseChangeMap
    (proj.codRestrict.baseChange B ∘ₗ (σ.baseChange B).invariants.subtype) ?_ ?_
  · ext x : 1
    apply Subtype.ext
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.subtype_apply,
      coe_invariantsBaseChangeMap, ← LinearMap.baseChange_eq_lTensor]
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, proj.subtype_comp_codRestrict,
      σ.smoothAverage_baseChange hK]
    exact (σ.baseChange B).smoothAverage_apply_of_mem_invariants
      (hK.map (algebraMap A B)) x.property
  · apply AlgebraTensorModule.ext
    intro b v
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.subtype_apply,
      coe_invariantsBaseChangeMap_tmul, LinearMap.baseChange_tmul, proj.codRestrict_apply_cod]

/-- The equivalence on invariants is the canonical comparison map. -/
@[simp] theorem toLinearMap_invariantsBaseChangeEquivOfHasUnitProOrder :
    (σ.invariantsBaseChangeEquivOfHasUnitProOrder (B := B) hK).toLinearMap =
      σ.invariantsBaseChangeMap :=
  (rfl)

/-- On a pure tensor the comparison takes the invariant vector to the same vector in the
ambient tensor product. -/
theorem coe_invariantsBaseChangeEquivOfHasUnitProOrder_tmul (b : B) (v : σ.invariants) :
    (σ.invariantsBaseChangeEquivOfHasUnitProOrder hK (b ⊗ₜ[A] v) : B ⊗[A] V) =
      b ⊗ₜ[A] (v : V) := by
  rw [← LinearEquiv.coe_toLinearMap, toLinearMap_invariantsBaseChangeEquivOfHasUnitProOrder,
    coe_invariantsBaseChangeMap_tmul]

/-- In the ambient tensor product, the comparison acts by tensoring the inclusion of invariants. -/
@[simp] theorem coe_invariantsBaseChangeEquivOfHasUnitProOrder (x : B ⊗[A] σ.invariants) :
    (σ.invariantsBaseChangeEquivOfHasUnitProOrder hK x : B ⊗[A] V) =
      σ.invariants.subtype.lTensor B x := by
  rw [← LinearEquiv.coe_toLinearMap, toLinearMap_invariantsBaseChangeEquivOfHasUnitProOrder,
    coe_invariantsBaseChangeMap]

/-- The inverse comparison acts by scalar extension of averaging into the invariant submodule. -/
theorem invariantsBaseChangeEquivOfHasUnitProOrder_symm_apply (x : (σ.baseChange B).invariants) :
    (σ.invariantsBaseChangeEquivOfHasUnitProOrder hK).symm x =
      (σ.isProj_smoothAverage hK).codRestrict.baseChange B (x : B ⊗[A] V) :=
  (rfl)

include hK in
/-- Taking invariants under a compact group of invertible pro-order commutes with arbitrary
extension of the coefficient ring. -/
theorem invariantsBaseChangeMap_bijective_of_hasUnitProOrder :
    Function.Bijective (σ.invariantsBaseChangeMap (A := B)) := by
  rw [← σ.toLinearMap_invariantsBaseChangeEquivOfHasUnitProOrder hK, LinearEquiv.coe_toLinearMap]
  exact (σ.invariantsBaseChangeEquivOfHasUnitProOrder hK).bijective

end Representation

namespace TauCeti.SmoothRep

open CategoryTheory ModuleCat Representation
open scoped ChangeOfRings

universe u v w t

variable {A : Type u} (B : Type v) [CommRing A] [CommRing B] [Algebra A B]
  {G : Type w} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  (U : Subgroup G) [CompactSpace U] (hU : HasUnitProOrder A U)

-- Transport along restriction to U before switching tensor presentations.
private noncomputable def invariantsExtendScalarsEquiv (V : SmoothRep.{max v t} A G) :
    B ⊗[A] ((invariantsFunctor A U).obj V) ≃ₗ[B]
      (invariantsFunctor B U).obj ((extendScalars B).obj V) :=
  let e := invariantsBaseChangeEquivOfHasUnitProOrder (B := B) (V.obj.ρ.comp U.subtype) hU
  let h := congrArg Representation.invariants (baseChange_comp (A := B) V.obj.ρ U.subtype)
  e.trans (LinearEquiv.ofEq _ _ h)

private theorem coe_invariantsExtendScalarsEquiv_tmul (V : SmoothRep.{max v t} A G) (b : B)
    (v : (invariantsFunctor A U).obj V) :
    Subtype.val (invariantsExtendScalarsEquiv B U hU V (b ⊗ₜ[A] v)) = b ⊗ₜ[A] Subtype.val v := by
  let h := congrArg Representation.invariants (baseChange_comp (A := B) V.obj.ρ U.subtype)
  exact (LinearEquiv.coe_ofEq_apply h _).trans
    (coe_invariantsBaseChangeEquivOfHasUnitProOrder_tmul (V.obj.ρ.comp U.subtype) hU b v)

private theorem invariantsExtendScalarsEquiv_naturality {V W : SmoothRep.{max v t} A G}
    (f : V ⟶ W) :
    ofHom (((invariantsFunctor A U).map f).hom.baseChange B) ≫
        (invariantsExtendScalarsEquiv B U hU W).toModuleIso.hom =
      (invariantsExtendScalarsEquiv B U hU V).toModuleIso.hom ≫
        (invariantsFunctor B U).map ((extendScalars B).map f) := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul b v =>
    apply Subtype.ext
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, LinearEquiv.toModuleIso_hom,
      ModuleCat.hom_ofHom, LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap,
      coe_invariantsExtendScalarsEquiv_tmul, coe_invariantsFunctor_map_hom_apply]
    exact (Rep.extendScalars_map_hom_tmul (B := B) f.hom b v.val).symm

/-- For a compact subgroup of invertible pro-order, extension of scalars commutes naturally
with the functor of invariants on smooth representations. -/
noncomputable def invariantsExtendScalarsIso :
    invariantsFunctor A U ⋙ ModuleCat.extendScalars (algebraMap A B) ≅
      extendScalars B ⋙ invariantsFunctor.{max v t} B U := by
  refine NatIso.ofComponents (fun V ↦ ModuleCat.extendScalarsAlgebraMapIso _ ≪≫
    (invariantsExtendScalarsEquiv B U hU V).toModuleIso) fun {V W} f ↦ ?_
  simp only [Functor.comp_map, Iso.trans_hom, Category.assoc,
    ModuleCat.extendScalarsAlgebraMapIso_hom_naturality_assoc]
  exact congrArg
    (fun g ↦ (ModuleCat.extendScalarsAlgebraMapIso ((invariantsFunctor A U).obj V)).hom ≫ g)
    (invariantsExtendScalarsEquiv_naturality B U hU f)

/-- The component of the natural comparison sends a pure tensor of an invariant vector to the
same pure tensor in the ambient scalar extension. Use this lemma with `rw`, since `simp` unfolds
the functor object wrappers first. -/
theorem coe_invariantsExtendScalarsIso_hom_app_tmul (V : SmoothRep.{max v t} A G) (b : B)
    (v : (invariantsFunctor A U).obj V) :
    Subtype.val ((invariantsExtendScalarsIso B U hU).hom.app V (b ⊗ₜ[A, algebraMap A B] v)) =
      b ⊗ₜ[A] Subtype.val v :=
  -- The algebra-map isomorphism converts the ring-hom tensor to the ordinary tensor.
  (congrArg (fun x ↦ Subtype.val (invariantsExtendScalarsEquiv B U hU V x))
    (ModuleCat.extendScalarsAlgebraMapIso_hom_tmul ((invariantsFunctor A U).obj V) b v)).trans
      (coe_invariantsExtendScalarsEquiv_tmul B U hU V b v)

/-- The inverse component extends the averaging projection into the invariant submodule
and transports its value to the tensor presentation of `ModuleCat.extendScalars`. -/
theorem invariantsExtendScalarsIso_inv_app_apply (V : SmoothRep.{max v t} A G)
    (x : (invariantsFunctor B U).obj ((extendScalars B).obj V)) :
    (invariantsExtendScalarsIso B U hU).inv.app V x =
      (ModuleCat.extendScalarsAlgebraMapIso ((invariantsFunctor A U).obj V)).inv
        ((isProj_smoothAverage (V.obj.ρ.comp U.subtype) hU).codRestrict.baseChange B
          (Subtype.val x)) := by
  let h := congrArg Representation.invariants (baseChange_comp (A := B) V.obj.ρ U.subtype)
  exact congrArg (ModuleCat.extendScalarsAlgebraMapIso ((invariantsFunctor A U).obj V)).inv
    (invariantsBaseChangeEquivOfHasUnitProOrder_symm_apply (V.obj.ρ.comp U.subtype) hU
      ((LinearEquiv.ofEq _ _ h).symm x))

end TauCeti.SmoothRep
