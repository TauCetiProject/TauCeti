/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Center.Preadditive
public import TauCeti.RepresentationTheory.FDRep.GradedHalfBraiding
public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.ConjugacyGrading
import TauCeti.CategoryTheory.Functor.Basic

/-!
# Objects of the Drinfeld centre induced from a centralizer

Let `a` be an element of a group `G` whose centralizer has finite index, and `A` a
finite-dimensional representation of the centralizer. The representation of `G` induced from `A` has
a grading by the conjugacy class of `a`, in which `⟦x ⊗ v⟧` has degree `x⁻¹ * a * x`
(`FDRep.centralizerGrading`), and so it is an object of the Drinfeld centre of `FDRep k G`. If `G`
is finite, this construction is a fully faithful functor, and there are no nonzero morphisms between
objects given by elements that are not conjugate. The field is arbitrary.

## Main definitions

* `FDRep.centralizerCenterObj`: the object of the centre.
* `FDRep.centralizerCenterFunctor`: the functor from the representations of the centralizer.

## Main results

* `FDRep.centralizerCenterObj_β`: the half-braiding.
* `FDRep.finrank_centralizerCenterObj`: the dimension.
* `FDRep.centralizerCenterObj_hom_eq_zero`: morphisms for elements that are not conjugate vanish.
* `FDRep.nonempty_iso_centralizerCenterObj_iff`: isomorphisms for one element `a`.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §§7.13–7.15
-/

public section

open CategoryTheory MonoidalCategory Representation TauCeti

namespace FDRep

universe u v

variable {k : Type u} {G : Type v} [Field k] [Group G] {a : G} [DecidableEq G]

section FiniteIndex

variable [(Subgroup.centralizer {a}).FiniteIndex]

/-- The object of the Drinfeld centre given by `a` and a representation of its centralizer. -/
@[expose] noncomputable def centralizerCenterObj (A : FDRep k (Subgroup.centralizer {a})) :
    Center (FDRep k G) :=
  let _ := centralizerGradingDecomposition A
  gradedCenterObj (indFDRep A) (centralizerGrading A) (ρ_mem_centralizerGrading A)

/-- The underlying representation of `FDRep.centralizerCenterObj`. -/
@[simp]
theorem centralizerCenterObj_fst (A : FDRep k (Subgroup.centralizer {a})) :
    (centralizerCenterObj A).1 = indFDRep A :=
  rfl

/-- The half-braiding of `FDRep.centralizerCenterObj` is the one given by the grading. -/
@[simp]
theorem centralizerCenterObj_β (A : FDRep k (Subgroup.centralizer {a})) (U : FDRep k G) :
    letI := centralizerGradingDecomposition A
    (centralizerCenterObj A).2.β U =
      gradedBraidingIso (indFDRep A) (centralizerGrading A) (ρ_mem_centralizerGrading A) U :=
  let _ := centralizerGradingDecomposition A
  gradedCenterObj_β _ _ _ U

/-- The dimension of the object of the centre is that of `A` times the number of conjugates of
`a`. -/
theorem finrank_centralizerCenterObj (A : FDRep k (Subgroup.centralizer {a})) :
    Module.finrank k (centralizerCenterObj A).1 =
      (Subgroup.centralizer {a}).index * Module.finrank k A :=
  finrank_indFDRep A

/-- Induction of a morphism of representations of the centralizer. -/
noncomputable def centralizerCenterObjMap {A B : FDRep k (Subgroup.centralizer {a})} (f : A ⟶ B) :
    centralizerCenterObj A ⟶ centralizerCenterObj B :=
  let _ := centralizerGradingDecomposition A
  let _ := centralizerGradingDecomposition B
  gradedCenterObjHom (centralizerGrading A) (ρ_mem_centralizerGrading A)
    (centralizerGrading B) (ρ_mem_centralizerGrading B) (indFDRepMap f)
    (hom_mem_of_indFDRepUnit_mem (ρ_mem_centralizerGrading B) (indFDRepMap f) fun v ↦
      (congrArg (· ∈ centralizerGrading B a) (indFDRepMap_indFDRepUnitLinearMap f v)).mpr
        (indFDRepUnit_mem_centralizerGrading B (f.hom.hom.hom v)))

/-- The underlying morphism is the induced one. -/
@[simp]
theorem centralizerCenterObjMap_f {A B : FDRep k (Subgroup.centralizer {a})} (f : A ⟶ B) :
    (centralizerCenterObjMap f).f = indFDRepMap f :=
  let _ := centralizerGradingDecomposition A
  let _ := centralizerGradingDecomposition B
  gradedCenterObjHom_f _ _ _ _ _ _

/-- Induction to the centre is injective on morphisms. -/
theorem centralizerCenterObjMap_injective {A B : FDRep k (Subgroup.centralizer {a})} :
    Function.Injective (centralizerCenterObjMap : (A ⟶ B) → _) := fun f f' h ↦ by
  refine indFDRepMap_injective ?_
  rw [← centralizerCenterObjMap_f, ← centralizerCenterObjMap_f, h]

variable (k a) in
/-- Induction from the centralizer of `a`, as a functor to the Drinfeld centre. The definition is
exposed because the types of morphisms between its values mention the underlying objects. -/
@[expose, simps] noncomputable def centralizerCenterFunctor :
    FDRep k (Subgroup.centralizer {a}) ⥤ Center (FDRep k G) where
  obj := centralizerCenterObj
  map := centralizerCenterObjMap
  map_id A := Center.Hom.ext ((centralizerCenterObjMap_f _).trans (indFDRepMap_id A))
  map_comp f g := Center.Hom.ext <| by
    rw [centralizerCenterObjMap_f, Center.comp_f, centralizerCenterObjMap_f,
      centralizerCenterObjMap_f]
    exact indFDRepMap_comp f g

instance : (centralizerCenterFunctor k a).Additive where
  map_add {_ _} f g := Center.Hom.ext <| (centralizerCenterObjMap_f _).trans <|
    (indFDRepMap_add f g).trans <| congrArg₂ (· + ·) (centralizerCenterObjMap_f f).symm
      (centralizerCenterObjMap_f g).symm

instance : (centralizerCenterFunctor k a).Linear k where
  map_smul f r := Center.Hom.ext <| (centralizerCenterObjMap_f _).trans <|
    (indFDRepMap_smul r f).trans <| congrArg (r • ·) (centralizerCenterObjMap_f f).symm

instance : (centralizerCenterFunctor k a).Faithful where
  map_injective h := centralizerCenterObjMap_injective h

end FiniteIndex

section Finite

variable [Finite G]

/-- There are no nonzero morphisms between objects of the centre given by elements that are not
conjugate. -/
theorem centralizerCenterObj_hom_eq_zero {b : G} (hab : ¬IsConj a b)
    (A : FDRep k (Subgroup.centralizer {a})) (B : FDRep k (Subgroup.centralizer {b}))
    (f : centralizerCenterObj A ⟶ centralizerCenterObj B) : f = 0 := by
  let _ := centralizerGradingDecomposition A
  let _ := centralizerGradingDecomposition B
  refine Center.Hom.ext ?_
  rw [Center.zero_f]
  refine indFDRep_hom_ext (A := A) (B := indFDRep B) fun v ↦ ?_
  have h := gradedCenterObj_hom_mem (centralizerGrading A) (ρ_mem_centralizerGrading A)
    (centralizerGrading B) (ρ_mem_centralizerGrading B) f (indFDRepUnit_mem_centralizerGrading A v)
  exact (Submodule.mem_bot k).1 ((centralizerGrading_eq_bot B fun h ↦ hab h.symm).le h)

/-- Every morphism of the centre between induced objects is induced. -/
theorem centralizerCenterObjMap_surjective {A B : FDRep k (Subgroup.centralizer {a})} :
    Function.Surjective (centralizerCenterObjMap : (A ⟶ B) → _) := fun F ↦ by
  let _ := centralizerGradingDecomposition A
  let _ := centralizerGradingDecomposition B
  let F' : indFDRep A ⟶ indFDRep B := F.f
  -- `t` is the adjoint of `F`, and `u` is the unit, as intertwining maps.
  let H := forget₂ (FDRep k (Subgroup.centralizer {a})) (Rep k (Subgroup.centralizer {a}))
  let t := (H.map
    (indFDRepUnit A ≫ (Action.res (FGModuleCat k) (Subgroup.centralizer {a}).subtype).map F')).hom
  let u := (H.map (indFDRepUnit B)).hom
  have ht (v : A) : t v = F'.hom.hom.hom (indFDRepUnitLinearMap A v) :=
    (comp_hom_hom_hom_apply (indFDRepUnit A) _ v).trans
      (congrArg F'.hom.hom.hom (indFDRepUnitLinearMap_apply A v).symm)
  have hu' (w : B) : u w = indFDRepUnitLinearMap B w := (indFDRepUnitLinearMap_apply B w).symm
  have hu : Function.Injective u := indFDRepUnit_injective B
  -- `F` maps the part `A` of degree `a` into the part `B` of degree `a`, so `t` factors through
  -- `u`.
  have h (v : A) : t v ∈ u.range.toSubmodule := by
    obtain ⟨w, hw⟩ := exists_indFDRepUnit_eq B (gradedCenterObj_hom_mem (centralizerGrading A)
      (ρ_mem_centralizerGrading A) (centralizerGrading B) (ρ_mem_centralizerGrading B) F
      (indFDRepUnit_mem_centralizerGrading A v))
    exact ⟨w, (hu' w).trans (hw.trans (ht v).symm)⟩
  let e := u.equivOfRange hu (P := u.range) rfl
  let φ := e.symm.toIntertwiningMap.comp (t.codRestrict u.range h)
  have hφ (v : A) : indFDRepUnitLinearMap B (φ v) =
      F'.hom.hom.hom (indFDRepUnitLinearMap A v) := by
    have h1 : e (φ v) = t.codRestrict u.range h v := e.apply_symm_apply _
    have h2 : u (φ v) = t v := (u.equivOfRange_apply_coe hu rfl (φ v)).symm.trans
      ((congrArg Subtype.val h1).trans (t.codRestrict_apply_coe u.range h v))
    exact (hu' _).symm.trans (h2.trans (ht v))
  let f : A ⟶ B := forget₂HomLinearEquiv A B (Rep.ofHom φ)
  have hf (v : A) : f.hom.hom.hom v = φ v := forget₂HomLinearEquiv_apply A B (Rep.ofHom φ) v
  refine ⟨f, Center.Hom.ext ((centralizerCenterObjMap_f f).trans (indFDRep_hom_ext fun v ↦ ?_))⟩
  exact (indFDRepMap_indFDRepUnitLinearMap f v).trans
    ((congrArg (indFDRepUnitLinearMap B) (hf v)).trans (hφ v))

instance : (centralizerCenterFunctor k a).Full where
  map_surjective := centralizerCenterObjMap_surjective

/-- Two representations of the centralizer of `a` give isomorphic objects of the centre if and only
if they are isomorphic. -/
theorem nonempty_iso_centralizerCenterObj_iff (A B : FDRep k (Subgroup.centralizer {a})) :
    Nonempty (centralizerCenterObj A ≅ centralizerCenterObj B) ↔ Nonempty (A ≅ B) :=
  (Functor.FullyFaithful.ofFullyFaithful (centralizerCenterFunctor k a)).nonempty_iso_obj_iff

end Finite

end FDRep
