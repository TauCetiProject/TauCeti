/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.RingTheory.Etale.Weakly
public import TauCeti.RingTheory.Etale.IndEtale
import Mathlib.RingTheory.RingHom.Flat
import TauCeti.Algebra.Algebra.Epi
import TauCeti.Algebra.Category.CommAlgCat.FilteredColimits
import TauCeti.Algebra.Category.AlgCat.FilteredColimits
import TauCeti.RingTheory.Flat.Colimit
import TauCeti.RingTheory.Ideal.Pure
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Weakly étale algebras

Permanence properties of weakly étale algebras: flat surjective ring maps are weakly étale,
algebra maps between weakly étale algebras are weakly étale, and weakly étale ring maps are
stable under cobase change.

Filtered colimits of weakly étale algebras are weakly étale. In particular, an ind-étale
algebra has flat multiplication map `S ⊗[R] S → S`, as well as being flat over `R`.
This provides the diagonal-flatness condition used in the pro-étale topology.

In an algebra tower `R → S → T` with `S` weakly étale over `R`, flatness of `T`
over `R` implies flatness over `S`. This permits faithfully flat descent from a
Noetherian complete algebra to a henselization.

For the filtered-colimit statement, the proof tests flatness of the surjective multiplication
map on its kernel. Every
kernel element comes from a self-tensor product at one stage, and its product
vanishes at a later stage. The elementwise pure-ideal criterion then passes from that
stage to the colimit. No finite generation, Noetherianity or reducedness is required.

## References

* B. Bhatt and P. Scholze, *The pro-étale topology for schemes*, Proposition 2.3.3.
* [Stacks Project, Tag 092N](https://stacks.math.columbia.edu/tag/092N).
-/

public section

open CategoryTheory Limits
open scoped TensorProduct

universe u

namespace Algebra.WeaklyEtale

/-- A flat surjective ring map is weakly étale. -/
theorem of_surjective (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
    (h : Function.Surjective (algebraMap R S)) : WeaklyEtale R S := by
  have : Algebra.IsEpi R S := Algebra.isEpi_of_surjective_algebraMap R S h
  exact ⟨‹_›, RingHom.Flat.of_bijective ((Algebra.isEpi_iff_bijective_lift_mul R S).1 this)⟩

/-- If the multiplication map of `S` over `R` is flat, then so is the multiplication map
`S ⊗[R] T → T` of an `S`-algebra `T`. -/
private theorem flat_lid_comp_mapOfCompatibleSMul {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] (h : (Algebra.TensorProduct.lmul' R (S := S)).Flat) (T : Type u) [CommRing T]
    [Algebra R T] [Algebra S T] [IsScalarTower R S T] :
    ((Algebra.TensorProduct.lid S T).toAlgHom.comp
      (Algebra.TensorProduct.mapOfCompatibleSMul S R S S T)).toRingHom.Flat :=
  .comp (RingHom.Flat.mapOfCompatibleSMul S T h)
    (.of_bijective (Algebra.TensorProduct.lid S T).bijective)

/-- An algebra over a weakly étale algebra is flat over the intermediate algebra exactly
when it is flat over the original base. No finiteness hypothesis is needed. -/
theorem flat_iff {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [WeaklyEtale R S] : Module.Flat S T ↔ Module.Flat R T := by
  refine ⟨fun _ ↦ Module.Flat.trans R S T, fun _ ↦ ?_⟩
  have h₁ : (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] T).Flat := by
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  have h₂ := flat_lid_comp_mapOfCompatibleSMul (flat_lmul' R S) T
  have heq : ((Algebra.TensorProduct.lid S T).toAlgHom.comp
      (Algebra.TensorProduct.mapOfCompatibleSMul S R S S T)).toRingHom.comp
        (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] T).toRingHom = algebraMap S T := by
    ext s
    simp [Algebra.smul_def]
  exact RingHom.flat_algebraMap_iff.mp (heq ▸ h₁.comp h₂)

/-- An algebra map `S → T` of `R`-algebras is weakly étale when `T` is weakly étale over `R` and
the multiplication map of `S` over `R` is flat, for instance when `S` is weakly étale over `R`. -/
@[stacks 092L]
theorem of_restrictScalars (R S T : Type u) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T] [WeaklyEtale R T]
    (h : (Algebra.TensorProduct.lmul' R (S := S)).Flat) : WeaklyEtale S T := by
  -- Factor `S → T` as the base change `S → S ⊗[R] T` followed by the multiplication map.
  let m : S ⊗[R] T →ₐ[S] T := (Algebra.TensorProduct.lid S T).toAlgHom.comp
    (Algebra.TensorProduct.mapOfCompatibleSMul S R S S T)
  let := m.toRingHom.toAlgebra
  have : IsScalarTower S (S ⊗[R] T) T := .of_algHom m
  have : Module.Flat (S ⊗[R] T) T := flat_lid_comp_mapOfCompatibleSMul h T
  have : WeaklyEtale (S ⊗[R] T) T := of_surjective _ _ fun t ↦
    ⟨1 ⊗ₜ t, by simp [RingHom.algebraMap_toAlgebra, m]⟩
  exact .trans S (S ⊗[R] T) T

/-- Weakly étale ring maps are stable under cobase change. -/
theorem of_isPushout {R S T P : Type u} [CommRing R] [CommRing S] [CommRing T]
    [CommRing P] [Algebra R S] [Algebra R T] [Algebra T P] [WeaklyEtale R S]
    {g : S →+* P}
    (h : CategoryTheory.IsPushout (CommRingCat.ofHom (algebraMap R T))
      (CommRingCat.ofHom (algebraMap R S))
      (CommRingCat.ofHom (algebraMap T P)) (CommRingCat.ofHom g)) : WeaklyEtale T P := by
  have h' := CommRingCat.isPushout_tensorProduct R T S
  let e := (h'.isoIsPushout _ _ h).commRingCatIsoToRingEquiv
  let := e.toRingHom.toAlgebra
  have : IsScalarTower T (T ⊗[R] S) P := .of_algebraMap_eq fun t ↦
    (ConcreteCategory.congr_hom (h'.inl_isoIsPushout_hom _ _ h) t).symm
  have : Module.Flat (T ⊗[R] S) P := RingHom.Flat.of_bijective e.bijective
  have : WeaklyEtale (T ⊗[R] S) P := of_surjective _ _ e.surjective
  exact .trans T (T ⊗[R] S) P

/-- A filtered colimit of weakly étale algebras is weakly étale. -/
theorem of_isColimit {R : Type u} [CommRing R] {J : Type u} [SmallCategory J]
    [IsFiltered J] {F : J ⥤ CommAlgCat.{u} R} [∀ j, WeaklyEtale R (F.obj j)]
    {c : Cocone F} (hc : IsColimit c) : WeaklyEtale R c.pt := by
  let G := forget₂ (CommAlgCat.{u} R) (AlgCat.{u} R) ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)
  -- These forgetful functors retain the original underlying type and scalar action.
  have (j : J) : Module.Flat R ((F ⋙ G).obj j) :=
    inferInstanceAs (Module.Flat R (F.obj j))
  refine ⟨Module.Flat.of_isColimit (isColimitOfPreserves G hc), ?_⟩
  apply (AlgHom.flat_iff_forall_exists_eq_mul_of_surjective _
    (Algebra.TensorProduct.lmul'_surjective R c.pt)).mpr
  intro x hx
  -- The tensor-product lemmas are stated in `AlgCat R`: view `c` there. The legs of `c'` are
  -- those of `c`, seen as algebra maps (`forget₂_algCat_map`, `hom_ofHom`).
  let c' := (forget₂ (CommAlgCat.{u} R) (AlgCat.{u} R)).mapCocone c
  have hc' : IsColimit c' := isColimitOfPreserves _ hc
  obtain ⟨i, y, rfl⟩ : ∃ i, ∃ y : F.obj i ⊗[R] F.obj i,
      Algebra.TensorProduct.map (c.ι.app i).hom (c.ι.app i).hom y = x := by
    simpa only [c', Functor.mapCocone_ι_app, Functor.comp_obj, CommAlgCat.forget₂_algCat_obj,
      CommAlgCat.forget₂_algCat_map, AlgCat.coe_of, AlgCat.hom_ofHom]
      using AlgCat.isColimit_exists_tensor_rep hc' hc' x
  have hy : c.ι.app i (Algebra.TensorProduct.lmul' R y) = c.ι.app i 0 := by
    simpa only [Algebra.TensorProduct.lmul'_map_self, map_zero] using hx
  obtain ⟨j, f, _, hf⟩ := Concrete.isColimit_exists_of_rep_eq F hc _ _ hy
  let z := Algebra.TensorProduct.map (F.map f).hom (F.map f).hom y
  have hz : Algebra.TensorProduct.lmul' R z = 0 := by
    simpa only [z, Algebra.TensorProduct.lmul'_map_self, map_zero] using hf
  obtain ⟨w, hw, hzw⟩ :=
    (AlgHom.flat_iff_forall_exists_eq_mul_of_surjective _
      (Algebra.TensorProduct.lmul'_surjective R (F.obj j))).mp (flat_lmul' R (F.obj j)) z hz
  let m := Algebra.TensorProduct.map (c.ι.app j).hom (c.ι.app j).hom
  have hm : m z = Algebra.TensorProduct.map (c.ι.app i).hom (c.ι.app i).hom y := by
    simpa only [c', Functor.mapCocone_ι_app, Functor.comp_map, CommAlgCat.forget₂_algCat_map,
      AlgCat.hom_ofHom] using AlgCat.tensorProduct_map_ι_app_map c' c' f y
  refine ⟨m w, ?_, ?_⟩
  · simpa only [m, Algebra.TensorProduct.lmul'_map_self, map_zero] using
      congrArg (c.ι.app j).hom hw
  · rw [← hm, ← map_mul, ← hzw]

end Algebra.WeaklyEtale

namespace TauCeti.Algebra.IndEtale

/-- Ind-étale algebras are weakly étale: their multiplication map is flat. -/
instance weaklyEtale {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [IndEtale R S] : _root_.Algebra.WeaklyEtale R S := by
  obtain ⟨J, _, _, pres, hD⟩ := IndEtale.ind_etale (R := R) (S := S)
  have (j : J) : _root_.Algebra.WeaklyEtale R (pres.diag.obj j) := by
    have := hD j
    infer_instance
  exact _root_.Algebra.WeaklyEtale.of_isColimit pres.isColimit

end TauCeti.Algebra.IndEtale
