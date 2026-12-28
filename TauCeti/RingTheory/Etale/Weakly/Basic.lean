/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Weakly
public import TauCeti.Algebra.Algebra.Epi
public import TauCeti.RingTheory.Etale.IndEtale
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import TauCeti.Algebra.Category.CommAlgCat.FilteredColimits
import TauCeti.Algebra.Category.AlgCat.FilteredColimits
import TauCeti.RingTheory.Flat.Colimit
import TauCeti.RingTheory.Ideal.Pure
import TauCeti.RingTheory.RingHom.Flat

/-!
# Weakly étale algebras

Permanence properties of weakly étale algebras: flat epimorphisms of rings, in particular
localizations and flat surjective ring maps, are weakly étale, algebra maps between weakly étale
algebras are weakly étale, and weakly étale ring maps are stable under cobase change.

Filtered colimits of weakly étale algebras are weakly étale. In particular, an ind-étale
algebra has flat multiplication map `S ⊗[R] S → S`, as well as being flat over `R`.
This provides the diagonal-flatness condition used in the pro-étale topology.

In an algebra tower `R → S → T` with `S` weakly étale over `R`, flatness of `T`
over `R` implies flatness over `S`. This permits faithfully flat descent from a
Noetherian complete algebra to a henselization.

For algebras `S` over `R` and a base ring `k`, if the multiplication `S ⊗[R] S → S` is flat, as it
is for `S` weakly étale over `R`, the kernels of the multiplication `S ⊗[k] S → S` and of
`S ⊗[k] S → S ⊗[R] S` agree up to elements of `S ⊗[k] S` with product one
(`Algebra.TensorProduct.exists_lmul'_eq_one_and_mul_mem_span`).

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

/-- A flat epimorphism of commutative rings, for instance a localization, is weakly étale. -/
theorem of_isEpi (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
    [Algebra.IsEpi R S] : WeaklyEtale R S :=
  ⟨inferInstance,
    RingHom.Flat.of_bijective ((Algebra.isEpi_iff_bijective_lift_mul R S).1 inferInstance)⟩

/-- A flat surjective ring map is weakly étale. -/
theorem of_surjective (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
    (h : Function.Surjective (algebraMap R S)) : WeaklyEtale R S := by
  have : Algebra.IsEpi R S := Algebra.isEpi_of_surjective_algebraMap R S h
  exact of_isEpi R S

/-- An algebra over a weakly étale algebra is flat over the intermediate algebra exactly
when it is flat over the original base. No finiteness hypothesis is needed. -/
theorem flat_iff {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [WeaklyEtale R S] : Module.Flat S T ↔ Module.Flat R T := by
  refine ⟨fun _ ↦ Module.Flat.trans R S T, fun _ ↦ RingHom.flat_algebraMap_iff.mp ?_⟩
  have h₁ : (algebraMap S (S ⊗[R] T)).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  have h₂ := RingHom.Flat.mulLeft (flat_lmul' R S) T
  rw [← (Algebra.TensorProduct.mulLeft : S ⊗[R] T →ₐ[S] T).comp_algebraMap]
  exact h₁.comp h₂

/-- An algebra map `S → T` of `R`-algebras is weakly étale when `T` is weakly étale over `R` and
the multiplication map of `S` over `R` is flat, for instance when `S` is weakly étale over `R`. -/
@[stacks 092L]
theorem of_restrictScalars (R S T : Type*) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T] [WeaklyEtale R T]
    (h : (Algebra.TensorProduct.lmul' R (S := S)).Flat) : WeaklyEtale S T := by
  -- Factor `S → T` as the base change `S → S ⊗[R] T` followed by the multiplication map.
  let m : S ⊗[R] T →ₐ[S] T := Algebra.TensorProduct.mulLeft
  let := m.toRingHom.toAlgebra
  have : IsScalarTower S (S ⊗[R] T) T := .of_algHom m
  have : Module.Flat (S ⊗[R] T) T := RingHom.Flat.mulLeft h T
  have : WeaklyEtale (S ⊗[R] T) T := of_surjective _ _ fun t ↦
    ⟨1 ⊗ₜ t, by simp [RingHom.algebraMap_toAlgebra, m]⟩
  exact .trans S (S ⊗[R] T) T

/-- Weakly étale algebras are stable under cobase change. -/
theorem of_isPushout (R S T P : Type*) [CommRing R] [CommRing S] [CommRing T] [CommRing P]
    [Algebra R S] [Algebra R T] [Algebra R P] [Algebra S P] [Algebra T P] [IsScalarTower R S P]
    [IsScalarTower R T P] [Algebra.IsPushout R T S P] [WeaklyEtale R S] : WeaklyEtale T P := by
  let e : T ⊗[R] S ≃ₐ[T] P := Algebra.IsPushout.equiv R T S P
  let := e.toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower T (T ⊗[R] S) P := .of_algHom e.toAlgHom
  have : Module.Flat (T ⊗[R] S) P := RingHom.Flat.of_bijective e.bijective
  have : WeaklyEtale (T ⊗[R] S) P := of_surjective _ _ e.surjective
  exact .trans T (T ⊗[R] S) P

/-- Weakly étale ring maps are stable under cobase change: the form of
`Algebra.WeaklyEtale.of_isPushout` for a pushout square in the category of commutative rings. -/
theorem of_commRingCat_isPushout {R S T P : Type u} [CommRing R] [CommRing S] [CommRing T]
    [CommRing P] [Algebra R S] [Algebra R T] [Algebra T P] [WeaklyEtale R S]
    {g : S →+* P}
    (h : CategoryTheory.IsPushout (CommRingCat.ofHom (algebraMap R T))
      (CommRingCat.ofHom (algebraMap R S))
      (CommRingCat.ofHom (algebraMap T P)) (CommRingCat.ofHom g)) : WeaklyEtale T P := by
  let := g.toAlgebra
  let := (g.comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S P := .of_algebraMap_eq' rfl
  have : IsScalarTower R T P := .of_algebraMap_eq fun r ↦ (ConcreteCategory.congr_hom h.w r).symm
  have : Algebra.IsPushout R T S P := CommRingCat.isPushout_iff_isPushout.1 h
  exact of_isPushout R S T P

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

namespace Algebra.TensorProduct

/-- Let `B` be an algebra over `A` for which the multiplication `B ⊗[A] B → B` is flat, for instance
a weakly étale one (`Algebra.WeaklyEtale.flat_lmul'`), and let both be algebras over `k`. If `x` is
in the kernel of the multiplication `μ : B ⊗[k] B → B`, some `s` with `μ s = 1` moves `x` into the
ideal generated by the differences `a ⊗ 1 - 1 ⊗ a` with `a` in `A`. That ideal is the kernel of
`B ⊗[k] B → B ⊗[A] B`, and the kernel of the flat map `B ⊗[A] B → B` is pure. -/
theorem exists_lmul'_eq_one_and_mul_mem_span (k : Type*) {A B : Type*} [CommRing k] [CommRing A]
    [CommRing B] [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    (h : (lmul' A (S := B)).Flat) {x : B ⊗[k] B} (hx : lmul' k x = 0) :
    ∃ s : B ⊗[k] B, lmul' k s = 1 ∧ s * x ∈
      Ideal.span (Set.range fun a : A ↦
        algebraMap A B a ⊗ₜ[k] (1 : B) - 1 ⊗ₜ algebraMap A B a) := by
  let π : B ⊗[k] B →ₐ[A] B ⊗[A] B := mapOfCompatibleSMul A k A B B
  let μ : B ⊗[A] B →ₐ[A] B := lmul' A
  have hμ (y) : μ (π y) = lmul' k y := by
    induction y using _root_.TensorProduct.inductionOn with
    | tmul b c => simp [μ, π]
    | add y z hy hz => simp only [map_add, hy, hz]
  obtain ⟨y, hy, hxy⟩ := (μ.flat_iff_forall_exists_eq_mul_of_surjective
    fun b ↦ ⟨b ⊗ₜ 1, by simp [μ]⟩).1 h (π x) ((hμ x).trans hx)
  obtain ⟨y, rfl⟩ : ∃ z, π z = y := mapOfCompatibleSMul_surjective A k A B B y
  refine ⟨1 - y, by rw [map_sub, map_one, ← hμ, hy, sub_zero], ?_⟩
  have hπ : π.toLinearMap = _root_.TensorProduct.mapOfCompatibleSMul A k A B B :=
    _root_.TensorProduct.AlgebraTensorModule.ext fun b c ↦ by simp [π]
  have hker : (1 - y) * x ∈ LinearMap.ker π.toLinearMap := by
    rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, map_mul, map_sub, map_one]
    linear_combination hxy
  rw [hπ, _root_.TensorProduct.AlgebraTensorModule.ker_mapOfCompatibleSMul] at hker
  refine Submodule.span_le (p := (Ideal.span _).restrictScalars A).2 ?_ hker
  rintro _ ⟨a, b, c, rfl⟩
  have : (a • b) ⊗ₜ[k] c - b ⊗ₜ[k] (a • c) =
      (b ⊗ₜ c) * (algebraMap A B a ⊗ₜ[k] (1 : B) - 1 ⊗ₜ algebraMap A B a) := by
    simp [mul_sub, Algebra.smul_def, mul_comm]
  rw [this]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨a, rfl⟩)

end Algebra.TensorProduct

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
