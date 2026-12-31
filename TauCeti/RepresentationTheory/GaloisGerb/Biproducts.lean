/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.DirectSum.Finite
public import TauCeti.Algebra.Module.GradedModule.DirectSum
public import TauCeti.RepresentationTheory.GaloisGerb.Linear

/-!
# Finite biproducts of gerb representations

The direct sum of the underlying equivariant modules has a componentwise weight grading.
The inclusions and the universal map preserve this grading, giving finite coproducts.
Preadditivity then gives finite biproducts.
-/

public section

open CategoryTheory CategoryTheory.Limits TauCeti
open scoped DirectSum

namespace GroupExtension.GerbRep

universe f k x e v

variable {F : Type f} {K : Type k} {X : Type x} {E : Type e}
    [Field F] [Field K] [Algebra F K] [AddCommGroup X] [Group E]
    {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
    [DecidableEq X] {rho : Representation ℤ (K ≃ₐ[F] K) X}

/-- The graded direct sum gives the coproduct of a finite family. -/
private theorem hasCoproductGerbRep {ι : Type} [Finite ι]
    (V : ι → GerbRep.{f, k, x, e, v} S rho) : HasCoproduct V := by
  classical
  let := MulSemiringAction.compHom K S.rightHom
  let M := fun i ↦ (V i).toEquivariant
  let G := fun i ↦ (V i).grading
  have mem (x : X) (z : ⨁ i, M i) :
      z ∈ (InternalGrading.directSum G).piece x ↔
        ∀ i, DirectSum.component K ι (fun j ↦ M j) i z ∈ (G i).piece x := by
    rw [InternalGrading.directSum_piece, InternalGrading.mem_directSumPiece_iff]
    simp only [← DirectSum.apply_eq_component]
  let W : GerbRep.{f, k, x, e, v} S rho :=
    { toEquivariant := EquivariantModuleCat.directSum M
      finite := Module.Finite.instDirectSum (fun i ↦ ↥(M i))
      grading := InternalGrading.directSum G
      inl_smul := by
        intro x d z hz
        refine DirectSum.ext_component K (M := fun i ↦ M i) fun i ↦ ?_
        rw [EquivariantModuleCat.directSum_component_smul M]
        exact ((V i).inl_smul x d _ ((mem x z).mp hz i)).trans
          (map_smul (DirectSum.component K ι (fun j ↦ M j) i) (d (.ofAdd x) : K) z).symm
      smul_mem := by
        intro a x z hz
        refine (mem _ _).mpr fun i ↦ ?_
        rw [EquivariantModuleCat.directSum_component_smul M]
        exact (V i).smul_mem a x _ ((mem x z).mp hz i) }
  have piece (x : X) : W.grading.piece x = InternalGrading.directSumPiece G x :=
    InternalGrading.directSum_piece G x
  let incl : ∀ i, V i ⟶ W := fun i ↦
    ⟨EquivariantModuleCat.directSum.ι.{0, v} M i, by
      intro x z hz
      rw [EquivariantModuleCat.directSum.ι_hom_apply, piece]
      exact InternalGrading.lof_mem_directSumPiece G x i ⟨z, hz⟩⟩
  let desc (s : Cofan V) : W ⟶ s.pt :=
    ⟨EquivariantModuleCat.directSum.desc.{0, v} (fun i ↦ (s.inj i).hom), by
      intro x z hz
      have h : (EquivariantModuleCat.directSum.desc.{0, v} (fun i ↦ (s.inj i).hom)).hom =
          DirectSum.toModule K ι s.pt.toEquivariant (fun i ↦ (s.inj i).hom.hom) := by
        exact DirectSum.linearMap_ext K fun i ↦ LinearMap.ext fun y ↦
          (EquivariantModuleCat.directSum.desc_hom_lof.{0, v} (fun j ↦ (s.inj j).hom) i y).trans
            (DirectSum.toModule_lof (φ := fun j ↦ (s.inj j).hom.hom) K i y).symm
      rw [piece] at hz
      rw [h]
      exact InternalGrading.toModule_mem_of_mem_directSumPiece G s.pt.grading.piece
        (fun i ↦ (s.inj i).hom.hom) (fun i _ h ↦ (s.inj i).mapsTo x h) hz⟩
  have fac (s : Cofan V) (i : ι) : incl i ≫ desc s = s.inj i :=
    hom_ext (EquivariantModuleCat.directSum.ι_desc.{0, v} (fun j ↦ (s.inj j).hom) i)
  refine ⟨⟨Cofan.mk W incl, Cofan.IsColimit.mk _ desc fac ?_⟩⟩
  intro s m hm
  exact hom_ext (EquivariantModuleCat.directSum.hom_ext.{0, v} (X := M)
    fun i ↦ congrArg Hom.hom ((hm i).trans (fac s i).symm))

/-- Gerb representations admit finite biproducts, including the empty biproduct. -/
instance instHasFiniteBiproducts :
    HasFiniteBiproducts (GerbRep.{f, k, x, e, v} S rho) where
  out _ := ⟨fun V ↦ by
    let := hasCoproductGerbRep V
    exact HasBiproduct.of_hasCoproduct V⟩

end GroupExtension.GerbRep
