/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.ConjugacyGrading
public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Unit
import TauCeti.Algebra.DirectSum.Internal

/-!
# The grading of a representation induced from a centralizer

Let `a` be an element of a group `G` whose centralizer has finite index, and `A` a
finite-dimensional representation of the centralizer. The finite-dimensional representation
`indFDRep A` of `G` has a grading by the conjugacy class of `a`, which corresponds to
`Representation.indGrading`: `⟦x ⊗ v⟧` has degree `x⁻¹ * a * x`. The action of `h` maps the part of
degree `g` into the part of degree `h * g * h⁻¹`, and the part of degree `a` is the copy of `A`
given by the unit of induction. Morphisms from `indFDRep A` to a representation with such a grading
preserve the degrees if they map this copy into the part of degree `a`.

## Main definitions

* `FDRep.centralizerGrading`: the part of degree `g`.
* `FDRep.centralizerGradingDecomposition`: the decomposition into these parts.

## Main results

* `FDRep.mem_centralizerGrading_iff`: the comparison with `Representation.indGrading`.
* `FDRep.ρ_mem_centralizerGrading`: the action permutes the degrees by conjugation.
* `FDRep.exists_indFDRepUnit_eq`: the part of degree `a` is the image of the unit.
* `FDRep.centralizerGrading_eq_bot`: the parts outside the conjugacy class of `a` are zero.
* `FDRep.centralizerGrading_le`: the part of degree `g` is spanned by translates of `A`.
* `FDRep.hom_mem_of_indFDRepUnit_mem`: graded Frobenius reciprocity.
-/

public section

open CategoryTheory Representation TauCeti

namespace FDRep

universe u v

variable {k : Type u} {G : Type v} [Field k] [Group G] {a : G}
  [(Subgroup.centralizer {a}).FiniteIndex]

/-- The part of degree `g` of the representation induced from the centralizer of `a`: it is spanned
by the vectors `⟦x ⊗ v⟧` with `x⁻¹ * a * x = g`. -/
noncomputable def centralizerGrading (A : FDRep k (Subgroup.centralizer {a})) (g : G) :
    Submodule k (indFDRep A) :=
  (indGrading (Subgroup.centralizer {a}).subtype A.ρ a g).comap
    (indFDRepForgetEquiv A).toLinearEquiv.toLinearMap

/-- A vector has degree `g` if and only if its image in Mathlib's induced representation has. -/
theorem mem_centralizerGrading_iff {A : FDRep k (Subgroup.centralizer {a})} {g : G}
    {x : indFDRep A} :
    x ∈ centralizerGrading A g ↔
      indFDRepForgetEquiv A x ∈ indGrading (Subgroup.centralizer {a}).subtype A.ρ a g :=
  Iff.rfl

/-- The parts `FDRep.centralizerGrading` decompose the induced representation. -/
@[instance_reducible]
noncomputable def centralizerGradingDecomposition [DecidableEq G]
    (A : FDRep k (Subgroup.centralizer {a})) :
    DirectSum.Decomposition (centralizerGrading A) :=
  let _ := indGradingDecomposition (Subgroup.centralizer {a}).subtype A.ρ a
    (Subgroup.range_subtype _).le
  let e : indFDRep A ≃ₗ[k] IndV (Subgroup.centralizer {a}).subtype A.ρ :=
    (indFDRepForgetEquiv A).toLinearEquiv
  TauCeti.DirectSum.Decomposition.restrict (indGrading (Subgroup.centralizer {a}).subtype A.ρ a) _
    e e.injective (fun _ _ ↦ mem_centralizerGrading_iff) fun _ _ ↦ e.surjective _

/-- The action permutes the degrees by conjugation. -/
theorem ρ_mem_centralizerGrading (A : FDRep k (Subgroup.centralizer {a})) (h g : G)
    (x : indFDRep A) (hx : x ∈ centralizerGrading A g) :
    (indFDRep A).ρ h x ∈ centralizerGrading A (h * g * h⁻¹) := by
  have h1 : indFDRepForgetEquiv A ((indFDRep A).ρ h x) =
      ind (Subgroup.centralizer {a}).subtype A.ρ h (indFDRepForgetEquiv A x) :=
    IntertwiningMap.isIntertwining _ _ (indFDRepForgetEquiv A).toIntertwiningMap h x
  exact mem_centralizerGrading_iff.2 <| (congrArg (· ∈ indGrading _ A.ρ a _) h1).mpr <|
    ind_mem_indGrading _ _ a h g (mem_centralizerGrading_iff.1 hx)

/-- The original representation has degree `a`. -/
@[simp]
theorem indFDRepUnit_mem_centralizerGrading (A : FDRep k (Subgroup.centralizer {a})) (v : A) :
    indFDRepUnitLinearMap A v ∈ centralizerGrading A a := by
  rw [mem_centralizerGrading_iff, indFDRepForgetEquiv_indFDRepUnitLinearMap]
  exact indV_mk_mem_indGrading _ A.ρ a (x := 1) (by simp) v

/-- The part of degree `a` is the original representation. -/
theorem exists_indFDRepUnit_eq (A : FDRep k (Subgroup.centralizer {a})) {x : indFDRep A}
    (hx : x ∈ centralizerGrading A a) : ∃ v, indFDRepUnitLinearMap A v = x := by
  have h := indGrading_conj _ A.ρ a (Subgroup.range_subtype _).ge 1
  rw [inv_one, one_mul, mul_one] at h
  rw [mem_centralizerGrading_iff, h] at hx
  obtain ⟨v, hv⟩ := hx
  exact ⟨v, EquivLike.injective (indFDRepForgetEquiv A)
    ((indFDRepForgetEquiv_indFDRepUnitLinearMap A v).trans hv)⟩

/-- The parts outside the conjugacy class of `a` are zero. -/
theorem centralizerGrading_eq_bot (A : FDRep k (Subgroup.centralizer {a})) {b : G}
    (h : ¬IsConj a b) : centralizerGrading A b = ⊥ := by
  let e : indFDRep A ≃ₗ[k] IndV (Subgroup.centralizer {a}).subtype A.ρ :=
    (indFDRepForgetEquiv A).toLinearEquiv
  refine (Submodule.eq_bot_iff _).2 fun x hx ↦ ?_
  rw [mem_centralizerGrading_iff, indGrading_eq_bot _ _ _ h] at hx
  exact e.map_eq_zero_iff.1 ((Submodule.mem_bot k).1 hx)

/-- The part of degree `g` is spanned by the translates `y⁻¹ v` of vectors `v` of `A`, for `y` with
`y⁻¹ * a * y = g`. -/
theorem centralizerGrading_le (A : FDRep k (Subgroup.centralizer {a})) {g : G}
    {W : Submodule k (indFDRep A)}
    (h : ∀ y : G, y⁻¹ * a * y = g → ∀ v, (indFDRep A).ρ y⁻¹ (indFDRepUnitLinearMap A v) ∈ W) :
    centralizerGrading A g ≤ W := fun x hx ↦ by
  let e : indFDRep A ≃ₗ[k] IndV (Subgroup.centralizer {a}).subtype A.ρ :=
    (indFDRepForgetEquiv A).toLinearEquiv
  have h1 := (indGrading_le_iff _ A.ρ a (W := W.comap e.symm.toLinearMap)).2
    (fun y hy v ↦ by
      have h2 : e ((indFDRep A).ρ y⁻¹ (indFDRepUnitLinearMap A v)) =
          IndV.mk (Subgroup.centralizer {a}).subtype A.ρ y v := by
        refine (IntertwiningMap.isIntertwining _ _ (indFDRepForgetEquiv A).toIntertwiningMap y⁻¹
          (indFDRepUnitLinearMap A v)).trans ?_
        refine (congrArg (ind (Subgroup.centralizer {a}).subtype A.ρ y⁻¹)
          (indFDRepForgetEquiv_indFDRepUnitLinearMap A v)).trans ?_
        rw [ind_mk, one_mul, inv_inv]
      exact (congrArg (· ∈ W) (e.symm_apply_eq.2 h2.symm)).mpr (h y hy v))
    (mem_centralizerGrading_iff.1 hx)
  exact (congrArg (· ∈ W) (e.symm_apply_apply x)).mp (Submodule.mem_comap.1 h1)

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

end FDRep
