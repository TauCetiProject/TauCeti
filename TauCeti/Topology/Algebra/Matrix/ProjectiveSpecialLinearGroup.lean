/-
Copyright (c) 2026 The Tau Ceti authors and The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti authors, The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.Basic
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Dilation
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Projective
public import TauCeti.Topology.Algebra.Group.Subgroup

import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup

/-!
# Topology on projective special linear groups

The quotient topology on a projective special linear group over a `T0` topological ring is
Hausdorff because the center of the special linear group is closed. The natural injection
`PSL(2, ℤ) → PSL(2, ℝ)` is a topological embedding, so its range is discrete. More generally,
the image of `SL(2, ℤ)` in `PSL(2, R)` is discrete when the integer cast is a topological
embedding. In a discrete subgroup, convergent lifts eventually lift their limit. Finally, the
translations `Matrix.ProjectiveSpecialLinearGroup.upperRightHom x` and the lower transvections
`Matrix.ProjectiveSpecialLinearGroup.lowerLeftHom c` depend continuously on their parameter for any
topology on the coefficient ring. The projective dilation family is continuous in its real
parameter.

## Main results

* `discreteTopology_range_projectiveMap_intCast`: the image of `SL(2, ℤ)` in `PSL(2, R)`
  is discrete when the integer cast is a topological embedding.
* `isEmbedding_psl2zToPSL2R`: the natural injection from the integral projective special linear
  group to the real one is a topological embedding.
* `Subgroup.discreteTopology_map_sl2zToPSL2R`: the image in `PSL(2, ℝ)` of any subgroup of
  `SL(2, ℤ)` is discrete.
* `Subgroup.eventually_mk_eq_of_tendsto`: in a discrete subgroup, lifts converging in the special
  linear group to a lift of an element of the subgroup eventually lift that element.
* `Matrix.ProjectiveSpecialLinearGroup.continuous_mk_transvection`: the class of a transvection
  in a projective special linear group depends continuously on its parameter.
* `Matrix.ProjectiveSpecialLinearGroup.continuous_upperRightHom`: in particular, projective
  translations depend continuously on their parameter.
* `Matrix.ProjectiveSpecialLinearGroup.continuous_lowerLeftHom`: so do the projective lower
  transvections.
* `Matrix.ProjectiveSpecialLinearGroup.continuous_mk_dilation` gives continuity of the projective
  real dilation family.
-/

public section

open Filter Topology
open scoped MatrixGroups

open Matrix.SpecialLinearGroup

namespace TauCeti

/-- The image of `SL(2, ℤ)` in `PSL(2, R)` is discrete when the integer cast
is a topological embedding. -/
theorem discreteTopology_range_projectiveMap_intCast {R : Type*} [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] (hR : IsEmbedding ((↑) : ℤ → R)) :
    DiscreteTopology (SpecialLinear.projectiveMap 2 (Int.castRingHom R)).range := by
  let f : SL(2, ℤ) →* SL(2, R) := Matrix.SpecialLinearGroup.map (Int.castRingHom R)
  let m := (Int.castRingHom R).mapMatrix (m := Fin 2)
  let q : SL(2, R) →* PSL(2, R) := QuotientGroup.mk' (Subgroup.center SL(2, R))
  let v (g : SL(2, R)) : Matrix (Fin 2) (Fin 2) R := g 0 0 • (g : Matrix _ _ R)
  have hv : Continuous v := by dsimp only [v]; fun_prop
  obtain ⟨U, hU, hpre⟩ := (hR.matrix_map (m := Fin 2) (n := Fin 2)).isInducing.isOpen_iff.mp
    (isOpen_discrete ({1} : Set (Matrix (Fin 2) (Fin 2) ℤ)))
  rw [← MonoidHom.range_comp_of_surjective _ _ (QuotientGroup.mk'_surjective
    (Subgroup.center SL(2, ℤ))), SpecialLinear.projectiveMap_comp_mk', MonoidHom.range_comp]
  refine discreteTopology_of_isOpen_singleton_one <| isOpen_induced_iff.mpr
    ⟨q '' (v ⁻¹' U), QuotientGroup.isOpenMap_coe _ (hU.preimage hv), ?_⟩
  ext x
  constructor
  · rintro ⟨g, hg, heq⟩
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := x.property
    have hvg : v g = m (a 0 0 • (a : Matrix (Fin 2) (Fin 2) ℤ)) := calc
      v g = v (f a) := zero_zero_smul_eq_of_div_mem_center
        (QuotientGroup.eq_iff_div_mem.mp (heq.trans ha.symm))
      _ = _ := by
        simp only [v, f, m, map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply,
          Matrix.map_smul' _ _ _ (map_mul (Int.castRingHom R))]
    have haz : a ∈ Subgroup.center SL(2, ℤ) := by
      have haU : a 0 0 • (a : Matrix (Fin 2) (Fin 2) ℤ) ∈ m ⁻¹' U :=
        Set.mem_preimage.mpr (hvg ▸ (hg : v g ∈ U))
      exact mem_center_of_zero_zero_smul_eq_one (Set.mem_singleton_iff.mp (hpre ▸ haU))
    exact Set.mem_singleton_iff.mpr (Subtype.ext
      (ha.symm.trans ((QuotientGroup.eq_one_iff (f a)).mpr
        (SpecialLinear.map_center_le_comap_center 2 _ haz))))
  · rintro (rfl : x = 1)
    have h₁ : (1 : Matrix (Fin 2) (Fin 2) ℤ) ∈ m ⁻¹' U :=
      hpre.symm ▸ Set.mem_singleton _
    exact ⟨1, by simpa [v] using Set.mem_preimage.mp h₁, map_one q⟩

/-- The natural injection `PSL(2, ℤ) → PSL(2, ℝ)` is a topological embedding.

Thus `PSL(2, ℤ)` has the topology induced from `PSL(2, ℝ)` on its image; in particular, the
projective integral image is a discrete subgroup. -/
theorem isEmbedding_psl2zToPSL2R :
    Topology.IsEmbedding (psl2zToPSL2R : PSL(2, ℤ) → PSL(2, ℝ)) := by
  let f : SL(2, ℤ) → SL(2, ℝ) :=
    Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)
  let p : SL(2, ℤ) → PSL(2, ℤ) :=
    QuotientGroup.mk
  let q : SL(2, ℝ) → PSL(2, ℝ) :=
    QuotientGroup.mk
  apply isEmbedding_of_isOpenQuotientMap_of_isInducing
    (f := f) (p := p) (q := q)
  · funext g
    dsimp only [Function.comp_apply, p, q, f]
    rw [psl2zToPSL2R_mk]
    exact sl2zToPSL2R_apply g
  · exact Real.isClosedEmbedding_intCast.specialLinearGroup_map.toIsEmbedding.isInducing
  · exact QuotientGroup.isQuotientMap_mk _
  · exact QuotientGroup.isOpenQuotientMap_mk
  · exact psl2zToPSL2R_injective
  · dsimp only [q, f]
    rw [← MonoidHom.coe_range, QuotientGroup.preimage_image_mk_eq_mul]
    intro g hg
    rcases hg with ⟨a, ha, c, hc, rfl⟩
    apply Subgroup.mul_mem _ ha
    have hc' : c ∈ Subgroup.center SL(2, ℝ) := hc
    rw [Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one] at hc'
    rcases hc' with rfl | rfl
    · exact Subgroup.one_mem _
    · exact ⟨-1, by simp⟩

/-- The image of `PSL(2, ℤ)` in `PSL(2, ℝ)` is a discrete subgroup. -/
instance : DiscreteTopology psl2zToPSL2R.range := by
  let _ : DiscreteTopology PSL(2, ℤ) :=
    QuotientGroup.discreteTopology (by simp)
  exact isEmbedding_psl2zToPSL2R.toHomeomorph.discreteTopology

end TauCeti

/-- The image in `PSL(2, ℝ)` of a subgroup of `SL(2, ℤ)` is discrete, as a subgroup of the
discrete image of `PSL(2, ℤ)`. -/
instance Subgroup.discreteTopology_map_sl2zToPSL2R (H : Subgroup SL(2, ℤ)) :
    DiscreteTopology (H.map sl2zToPSL2R) :=
  .of_subset (inferInstance : DiscreteTopology psl2zToPSL2R.range)
    H.map_sl2zToPSL2R_le_range_psl2zToPSL2R

/-- In a discrete subgroup `Γ` of a projective special linear group, lifts of elements of `Γ`
converging in the special linear group to a lift of an element of `Γ` eventually lift that
element: `Γ` has no other points near it. -/
theorem Subgroup.eventually_mk_eq_of_tendsto {n R α : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [TopologicalSpace R] {Γ : Subgroup (Matrix.ProjectiveSpecialLinearGroup n R)}
    [DiscreteTopology Γ] {l : Filter α} {M : α → Matrix.SpecialLinearGroup n R}
    {D : Matrix.SpecialLinearGroup n R}
    (hM : ∀ x, (M x : Matrix.ProjectiveSpecialLinearGroup n R) ∈ Γ)
    (hD : (D : Matrix.ProjectiveSpecialLinearGroup n R) ∈ Γ) (h : Tendsto M l (𝓝 D)) :
    ∀ᶠ x in l, (M x : Matrix.ProjectiveSpecialLinearGroup n R) = D := by
  have hconv : Tendsto (fun x ↦ (⟨_, hM x⟩ : Γ)) l (𝓝 ⟨_, hD⟩) :=
    tendsto_subtype_rng.mpr <| (continuous_quot_mk.tendsto D).comp h
  rw [nhds_discrete, tendsto_pure] at hconv
  exact hconv.mono fun x hx ↦ congrArg Subtype.val hx

namespace Matrix.ProjectiveSpecialLinearGroup

/-- The class in a projective special linear group of the transvection
`SpecialLinearGroup.transvection h c` depends continuously on `c` for any topology on `R`. -/
theorem continuous_mk_transvection {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    [TopologicalSpace R] {i j : n} (h : i ≠ j) :
    Continuous fun c : R ↦
      (SpecialLinearGroup.transvection h c : ProjectiveSpecialLinearGroup n R) :=
  continuous_quot_mk.comp (SpecialLinearGroup.continuous_transvection h)

/-- The translation `upperRightHom x ∈ PSL(2, R)` depends continuously on `x` for any topology
on `R`. -/
@[fun_prop]
theorem continuous_upperRightHom {R : Type*} [CommRing R] [TopologicalSpace R] :
    Continuous (upperRightHom : R → PSL(2, R)) :=
  (continuous_mk_transvection _).congr fun x ↦ (upperRightHom_apply x).symm

/-- The lower transvection `lowerLeftHom c ∈ PSL(2, R)` depends continuously on `c` for any
topology on `R`. -/
@[fun_prop]
theorem continuous_lowerLeftHom {R : Type*} [CommRing R] [TopologicalSpace R] :
    Continuous (lowerLeftHom : R → PSL(2, R)) :=
  (continuous_mk_transvection _).congr fun c ↦ (lowerLeftHom_apply c).symm

/-- The class of the dilation matrix depends continuously on its signed real parameter. -/
@[fun_prop]
theorem continuous_mk_dilation : Continuous fun s : ℝ ↦ (↑(dilation s) : PSL(2, ℝ)) :=
  QuotientGroup.continuous_mk.comp SpecialLinearGroup.continuous_dilation

end Matrix.ProjectiveSpecialLinearGroup
