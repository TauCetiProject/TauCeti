/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Center.Preadditive
public import TauCeti.RepresentationTheory.FDRep.GradedHalfBraiding
public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Unit
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.RepresentationTheory.Induction.ConjugacyGrading

/-!
# Objects of the Drinfeld centre induced from a centralizer

Let `a` be an element of a group `G` whose centralizer has finite index, and `A` a
finite-dimensional representation of the centralizer. The representation of `G` induced from `A` has
a grading by the conjugacy class of `a`, in which `⟦x ⊗ v⟧` has degree `x⁻¹ * a * x`, and so it is
an object of the Drinfeld centre of `FDRep k G`. If `G` is finite, this construction is a fully
faithful functor, and there are no nonzero morphisms between objects given by elements that are not
conjugate. The field is arbitrary.

## Main definitions

* `FDRep.centralizerGrading`: the grading of the induced representation.
* `FDRep.centralizerCenterObj`: the object of the centre.
* `FDRep.centralizerCenterFunctor`: the functor from the representations of the centralizer.

## Main results

* `FDRep.hom_mem_of_indFDRepUnit_mem`: a morphism preserves the degrees if it does so on `A`.
* `FDRep.centralizerCenterObj_hom_eq_zero`: morphisms for elements that are not conjugate vanish.
* `FDRep.nonempty_iso_centralizerCenterObj_iff`: isomorphisms for one element `a`.
* `FDRep.finrank_centralizerCenterObj`: the dimension.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §§7.13–7.15
-/

public section

open CategoryTheory MonoidalCategory Representation TauCeti

namespace FDRep

universe u v

variable {k : Type u} {G : Type v} [Field k] [Group G] {a : G}
  [(Subgroup.centralizer {a}).FiniteIndex]

section Carrier

variable {S : Subgroup G} [S.FiniteIndex]

/-- The comparison of `indFDRep A` with Mathlib's induced representation, as a linear equivalence
of the underlying spaces. -/
private noncomputable def indLinearEquiv (A : FDRep k S) : indFDRep A ≃ₗ[k] IndV S.subtype A.ρ :=
  (indFDRepForgetEquiv A).toLinearEquiv

private theorem indLinearEquiv_ρ (A : FDRep k S) (g : G) (x : indFDRep A) :
    indLinearEquiv A ((indFDRep A).ρ g x) =
      Representation.ind S.subtype A.ρ g (indLinearEquiv A x) :=
  IntertwiningMap.isIntertwining _ _ (indFDRepForgetEquiv A).toIntertwiningMap g x

private theorem indLinearEquiv_unit (A : FDRep k S) (v : A) :
    indLinearEquiv A (indFDRepUnitLinearMap A v) = IndV.mk S.subtype A.ρ 1 v :=
  indFDRepForgetEquiv_indFDRepUnitLinearMap A v

end Carrier

/-- The part of degree `g` of the representation induced from the centralizer of `a`: it is spanned
by the vectors `⟦x ⊗ v⟧` with `x⁻¹ * a * x = g`. -/
noncomputable def centralizerGrading (A : FDRep k (Subgroup.centralizer {a})) (g : G) :
    Submodule k (indFDRep A) :=
  (indGrading (Subgroup.centralizer {a}).subtype A.ρ a g).comap (indLinearEquiv A).toLinearMap

/-- The parts `FDRep.centralizerGrading` decompose the induced representation. -/
@[instance_reducible]
noncomputable def centralizerGradingDecomposition [DecidableEq G]
    (A : FDRep k (Subgroup.centralizer {a})) :
    DirectSum.Decomposition (centralizerGrading A) :=
  let _ := indGradingDecomposition (Subgroup.centralizer {a}).subtype A.ρ a
    (Subgroup.range_subtype _).le
  TauCeti.DirectSum.Decomposition.restrict (indGrading (Subgroup.centralizer {a}).subtype A.ρ a) _
    (indLinearEquiv A) (indLinearEquiv A).injective (fun _ _ ↦ Submodule.mem_comap)
    fun _ _ ↦ (indLinearEquiv A).surjective _

/-- The action permutes the degrees by conjugation. -/
theorem ρ_mem_centralizerGrading (A : FDRep k (Subgroup.centralizer {a})) (h g : G)
    (x : indFDRep A) (hx : x ∈ centralizerGrading A g) :
    (indFDRep A).ρ h x ∈ centralizerGrading A (h * g * h⁻¹) := by
  rw [centralizerGrading, Submodule.mem_comap] at hx ⊢
  exact (indLinearEquiv_ρ A h x).symm ▸ ind_mem_indGrading _ _ a h g hx

/-- The original representation has degree `a`. -/
theorem indFDRepUnit_mem_centralizerGrading (A : FDRep k (Subgroup.centralizer {a})) (v : A) :
    indFDRepUnitLinearMap A v ∈ centralizerGrading A a := by
  rw [centralizerGrading, Submodule.mem_comap]
  rw [LinearEquiv.coe_toLinearMap, indLinearEquiv_unit]
  exact indV_mk_mem_indGrading _ A.ρ a (x := 1) (by simp) v

/-- The part of degree `a` is the original representation. -/
theorem exists_indFDRepUnit_eq (A : FDRep k (Subgroup.centralizer {a})) {x : indFDRep A}
    (hx : x ∈ centralizerGrading A a) : ∃ v, indFDRepUnitLinearMap A v = x := by
  have h := indGrading_conj _ A.ρ a (Subgroup.range_subtype _).ge 1
  rw [inv_one, one_mul, mul_one] at h
  rw [centralizerGrading, Submodule.mem_comap, h] at hx
  obtain ⟨v, hv⟩ := hx
  exact ⟨v, (indLinearEquiv A).injective ((indLinearEquiv_unit A v).trans hv)⟩

/-- The parts outside the conjugacy class of `a` are zero. -/
theorem centralizerGrading_eq_bot (A : FDRep k (Subgroup.centralizer {a})) {b : G}
    (h : ¬IsConj a b) : centralizerGrading A b = ⊥ := by
  rw [centralizerGrading, indGrading_eq_bot _ _ _ h, Submodule.comap_bot, LinearEquiv.ker]

variable [DecidableEq G]

/-- The object of the Drinfeld centre given by `a` and a representation of its centralizer. -/
@[expose] noncomputable def centralizerCenterObj (A : FDRep k (Subgroup.centralizer {a})) :
    Center (FDRep k G) :=
  let _ := centralizerGradingDecomposition A
  gradedCenterObj (indFDRep A) (centralizerGrading A) (ρ_mem_centralizerGrading A)

/-- For a finite group, there are no nonzero morphisms between objects of the centre given by
elements that are not conjugate. -/
theorem centralizerCenterObj_hom_eq_zero [Finite G] {b : G}
    [(Subgroup.centralizer {b}).FiniteIndex] (hab : ¬IsConj a b)
    (A : FDRep k (Subgroup.centralizer {a})) (B : FDRep k (Subgroup.centralizer {b}))
    (f : centralizerCenterObj A ⟶ centralizerCenterObj B) : f.f = 0 := by
  let _ := centralizerGradingDecomposition A
  let _ := centralizerGradingDecomposition B
  refine indFDRep_hom_ext fun v ↦ ?_
  have h := gradedCenterObj_hom_mem (centralizerGrading A) (ρ_mem_centralizerGrading A)
    (centralizerGrading B) (ρ_mem_centralizerGrading B) f (indFDRepUnit_mem_centralizerGrading A v)
  exact (Submodule.mem_bot k).1 ((centralizerGrading_eq_bot B fun h ↦ hab h.symm).le h)

omit [DecidableEq G] in
/-- The part of degree `g` is spanned by the translates `y⁻¹ v` of vectors `v` of `A`, for `y` with
`y⁻¹ * a * y = g`. -/
theorem centralizerGrading_le (A : FDRep k (Subgroup.centralizer {a})) {g : G}
    {W : Submodule k (indFDRep A)}
    (h : ∀ y : G, y⁻¹ * a * y = g → ∀ v, (indFDRep A).ρ y⁻¹ (indFDRepUnitLinearMap A v) ∈ W) :
    centralizerGrading A g ≤ W := fun x hx ↦ by
  have h1 := (indGrading_le_iff _ A.ρ a (W := W.comap (indLinearEquiv A).symm.toLinearMap)).2
    (fun y hy v ↦ by
      have h2 : (indLinearEquiv A).symm (IndV.mk (Subgroup.centralizer {a}).subtype A.ρ y v) =
          (indFDRep A).ρ y⁻¹ (indFDRepUnitLinearMap A v) := by
        rw [LinearEquiv.symm_apply_eq, indLinearEquiv_ρ, indLinearEquiv_unit,
          ind_mk, one_mul, inv_inv]
      exact (congrArg (· ∈ W) h2).mpr (h y hy v)) hx
  rw [Submodule.mem_comap] at h1
  simpa using h1

omit [DecidableEq G] in
/-- **Graded Frobenius reciprocity**: let the degrees of `Y` be permuted by conjugation. A morphism
from the induced representation to `Y` preserves the degrees if it maps `A` into the part of degree
`a`. -/
theorem hom_mem_of_indFDRepUnit_mem {A : FDRep k (Subgroup.centralizer {a})} {Y : FDRep k G}
    {ℬ : G → Submodule k Y} (hℬ : ∀ (h g : G) (y : Y), y ∈ ℬ g → Y.ρ h y ∈ ℬ (h * g * h⁻¹))
    (f : indFDRep A ⟶ Y) (hf : ∀ v, f.hom.hom.hom (indFDRepUnitLinearMap A v) ∈ ℬ a) (g : G)
    (x : indFDRep A) (hx : x ∈ centralizerGrading A g) : f.hom.hom.hom x ∈ ℬ g := by
  refine centralizerGrading_le A (W := (ℬ g).comap f.hom.hom.hom) (fun y hy v ↦ ?_) hx
  have h1 : f.hom.hom.hom ((indFDRep A).ρ y⁻¹ (indFDRepUnitLinearMap A v)) =
      Y.ρ y⁻¹ (f.hom.hom.hom (indFDRepUnitLinearMap A v)) :=
    LinearMap.congr_fun (hom_hom_hom_comm f y⁻¹) (indFDRepUnitLinearMap A v)
  have h2 := hℬ y⁻¹ a _ (hf v)
  rw [inv_inv, hy] at h2
  exact (congrArg (· ∈ ℬ g) h1).mpr h2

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

/-- For a finite group, every morphism of the centre between induced objects is induced. -/
theorem centralizerCenterObjMap_surjective [Finite G] {A B : FDRep k (Subgroup.centralizer {a})} :
    Function.Surjective (centralizerCenterObjMap : (A ⟶ B) → _) := fun F ↦ by
  let _ := centralizerGradingDecomposition A
  let _ := centralizerGradingDecomposition B
  let F' : indFDRep A ⟶ indFDRep B := F.f
  -- `F` maps the part `A` of degree `a` into the part `B` of degree `a`.
  have h (v : A) : ∃ w, indFDRepUnitLinearMap B w =
      F'.hom.hom.hom (indFDRepUnitLinearMap A v) :=
    exists_indFDRepUnit_eq B (gradedCenterObj_hom_mem (centralizerGrading A)
      (ρ_mem_centralizerGrading A) (centralizerGrading B) (ρ_mem_centralizerGrading B) F
      (indFDRepUnit_mem_centralizerGrading A v))
  choose φ hφ using h
  let φ' : A →ₗ[k] B :=
    { toFun := φ
      map_add' := fun v w ↦ indFDRepUnitLinearMap_injective B (by simp only [map_add, hφ])
      map_smul' := fun c v ↦ indFDRepUnitLinearMap_injective B (by
        simp only [map_smul, hφ, RingHom.id_apply]) }
  let f : A ⟶ B := forget₂HomLinearEquiv A B (Rep.ofHom ⟨φ', fun g ↦ LinearMap.ext fun v ↦
    indFDRepUnitLinearMap_injective B (by
      refine (hφ _).trans ((congrArg F'.hom.hom.hom
        (indFDRep_ρ_indFDRepUnitLinearMap A g v).symm).trans ?_)
      refine (LinearMap.congr_fun (hom_hom_hom_comm F' (g : G))
        (indFDRepUnitLinearMap A v)).trans ?_
      exact (congrArg ((indFDRep B).ρ (g : G)) (hφ v).symm).trans
        (indFDRep_ρ_indFDRepUnitLinearMap B g (φ v)))⟩)
  refine ⟨f, Center.Hom.ext ?_⟩
  exact (centralizerCenterObjMap_f f).trans
    (indFDRep_hom_ext fun v ↦ (indFDRepMap_indFDRepUnitLinearMap f v).trans (hφ v))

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

instance [Finite G] : (centralizerCenterFunctor k a).Full where
  map_surjective := centralizerCenterObjMap_surjective

/-- For a finite group, two representations of the centralizer of `a` give isomorphic objects of the
centre if and only if they are isomorphic. -/
theorem nonempty_iso_centralizerCenterObj_iff [Finite G]
    (A B : FDRep k (Subgroup.centralizer {a})) :
    Nonempty (centralizerCenterObj A ≅ centralizerCenterObj B) ↔ Nonempty (A ≅ B) :=
  ⟨fun ⟨e⟩ ↦ ⟨(centralizerCenterFunctor k a).preimageIso e⟩,
    fun ⟨e⟩ ↦ ⟨(centralizerCenterFunctor k a).mapIso e⟩⟩

/-- The underlying representation of `FDRep.centralizerCenterObj`. -/
theorem centralizerCenterObj_fst (A : FDRep k (Subgroup.centralizer {a})) :
    (centralizerCenterObj A).1 = indFDRep A :=
  rfl

/-- The dimension of the object of the centre is that of `A` times the number of conjugates of
`a`. -/
theorem finrank_centralizerCenterObj (A : FDRep k (Subgroup.centralizer {a})) :
    Module.finrank k (centralizerCenterObj A).1 =
      (Subgroup.centralizer {a}).index * Module.finrank k A :=
  finrank_indFDRep A

end FDRep
