/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.PointTopology.Scheme.Functoriality
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.AffineChart

/-!
# Closed immersions on scheme-valued points

A closed immersion of schemes over an affine base induces a closed embedding on
points over a local topological ring with open units and continuous inversion on
its units, provided the coefficient ring is T1. No finiteness or separation
hypothesis on the schemes is needed. Without the T1 assumption the map on points is
still an embedding, and so is that of an immersion, which is a closed immersion into
an open subscheme.

The results let closed subschemes carry their subspace point topology, just as open
subschemes do. On each affine target chart, the inverse image is the spectrum of a
quotient algebra. Its points are the locus on which the defining ideal vanishes, which
is closed if the coefficient ring is T1. These affine descriptions glue using the
open-chart topology.

## References

* B. Conrad, *Weil and Grothendieck approaches to adelic points*, Prop. 2.1 and
  Prop. 3.1, pp. 2–4.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology
open scoped TauCeti.PointTopology TauCeti.SchemePointTopology

universe u

namespace TauCeti.SchemePointTopology

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {X Y : Scheme.{u}} {fX : X ⟶ Spec (.of k)} {fY : Y ⟶ Spec (.of k)}

/-- The affine point description of the pullback square identifies the inverse image
of a scheme-point image with the image of the corresponding algebra-point map. -/
private theorem preimage_chartPoint_image_map
    (g : X ⟶ Y) (hg : g ≫ fY = fX)
    (A B : CommAlgCat.{u} k) (i : Spec (.of A) ⟶ Y) (j : Spec (.of B) ⟶ X)
    (hi : i ≫ fY = Spec.algebraMap k A) (hj : j ≫ fX = Spec.algebraMap k B)
    (φ : A →ₐ[k] B)
    (h : IsPullback j (Spec.map (CommRingCat.ofHom φ.toRingHom)) g i)
    (s : Set (Points (R := R) fX)) :
    chartPoint fY A i hi ⁻¹' (map g hg '' s) =
      (fun z : B →ₐ[k] R ↦ z.comp φ) '' (chartPoint fX B j hj ⁻¹' s) := by
  simp only [AlgHom.toRingHom_eq_coe] at h
  ext y
  constructor
  · rintro ⟨x, hx, hxy⟩
    have hc : x.val ≫ g = Spec.map (CommRingCat.ofHom y.toRingHom) ≫ i :=
      by simpa only [map_val, chartPoint_val] using congrArg Subtype.val hxy
    let z := h.lift x.val (Spec.map (CommRingCat.ofHom y.toRingHom)) hc
    have hz : z ≫ Spec.algebraMap k B = Spec.algebraMap k R := by
      rw [← hj, ← Category.assoc, h.lift_fst, x.property]
    let b : B →ₐ[k] R := Spec.homEquivAlgHom ⟨z, hz⟩
    have hb : Spec.map (CommRingCat.ofHom (b : B →+* R)) = z := by
      rw [← AlgHom.toRingHom_eq_coe, ← Spec.homEquivAlgHom_symm_apply_val,
        Equiv.symm_apply_apply]
    refine ⟨b, ?_, ?_⟩
    · have : chartPoint fX B j hj b = x := by
        apply Subtype.ext
        rw [chartPoint_val, AlgHom.toRingHom_eq_coe, hb]
        exact h.lift_fst _ _ _
      simpa only [Set.mem_preimage, this] using hx
    · apply Spec.homEquivAlgHom.symm.injective
      apply Subtype.ext
      simp only [Spec.homEquivAlgHom_symm_apply_val, AlgHom.toRingHom_eq_coe,
        AlgHom.comp_toRingHom, CommRingCat.ofHom_comp, Spec.map_comp]
      rw [hb]
      exact h.lift_snd _ _ _
  · rintro ⟨b, hb, rfl⟩
    refine ⟨chartPoint fX B j hj b, hb, ?_⟩
    apply Subtype.ext
    simp only [map_val, chartPoint_val, AlgHom.toRingHom_eq_coe, AlgHom.comp_toRingHom,
      CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    rw [h.w]

variable [TopologicalSpace R]

section T1

variable [T1Space R]

/-- A closed immersion over the base is a closed map on points with T1 coefficients.
This property of the chart topology needs neither locality nor hypotheses on units. -/
theorem isClosedMap_of_isClosedImmersion (g : X ⟶ Y) (hg : g ≫ fY = fX)
    [IsClosedImmersion g] : IsClosedMap (map (R := R) g hg) := by
  intro s hs
  rw [← isOpen_compl_iff, isOpen_iff]
  intro A i hi _
  suffices IsClosed (chartPoint fY A i hi ⁻¹' (map g hg '' s)) by
    simpa only [Set.preimage_compl] using this.isOpen_compl
  obtain ⟨B, j, φ, hj, hφ, hpb⟩ := g.exists_isPullback_specMap hi
  rw [hg] at hj
  have : IsOpenImmersion j := MorphismProperty.of_isPullback hpb.flip inferInstance
  rw [preimage_chartPoint_image_map g hg A B i j hi hj φ hpb]
  exact (PointTopology.isClosedEmbedding_comap_of_surjective φ hφ).isClosedMap _
      (hs.preimage (continuous_chartPoint fX B j hj))

end T1

variable [ContinuousMul R] [IsLocalRing R] [IsOpenUnits R]

/-- The case of a closed immersion of `AlgebraicGeometry.Scheme.Hom.isEmbedding_pointsMap`: on an
affine chart of the target it is precomposition with a surjective algebra homomorphism. -/
private theorem isEmbedding_of_isClosedImmersion (g : X ⟶ Y) (hg : g ≫ fY = fX)
    [IsClosedImmersion g] : IsEmbedding (map (R := R) g hg) := by
  -- in a chart `Spec A` of `Y` at the image of `x`, `X` is given by a quotient `φ : A → B`
  have hchart (x : Points (R := R) fX) : ∃ (U : TopologicalSpace.Opens (Points (R := R) fY))
      (B : CommAlgCat.{u} k) (c : (B →ₐ[k] R) → Points (R := R) fX),
      map g hg x ∈ U ∧ Continuous c ∧ map g hg ⁻¹' U ⊆ Set.range c ∧
        IsEmbedding (map g hg ∘ c) := by
    obtain ⟨A, i, hi, _, hx⟩ := exists_mem_range_chartPoint fY (map g hg x)
    obtain ⟨B, j, φ, hj, hφ, hpb⟩ := g.exists_isPullback_specMap hi
    rw [hg] at hj
    have : IsOpenImmersion j := MorphismProperty.of_isPullback hpb.flip inferInstance
    refine ⟨⟨_, (isOpenEmbedding_chartPoint fY A i hi).isOpen_range⟩, B, chartPoint fX B j hj, hx,
      continuous_chartPoint fX B j hj, ?_, ?_⟩
    · rintro y ⟨a, ha⟩
      have h : a ∈ chartPoint fY A i hi ⁻¹' (map g hg '' {y}) := ⟨y, rfl, ha.symm⟩
      rw [preimage_chartPoint_image_map g hg A B i j hi hj φ hpb] at h
      obtain ⟨b, hb, -⟩ := h
      exact ⟨b, hb⟩
    · have hcomp : map (R := R) g hg ∘ chartPoint fX B j hj =
          chartPoint fY A i hi ∘ fun b : B →ₐ[k] R ↦ b.comp φ := by
        funext b
        simp only [Function.comp_apply, map_chartPoint, hpb.w]
        exact chartPoint_spec_map_comp _ _ hi φ _ b
      rw [hcomp]
      exact (isOpenEmbedding_chartPoint fY A i hi).isEmbedding.comp
        (PointTopology.isEmbedding_comap_of_surjective φ hφ)
  choose U B c hU hc hUc he using hchart
  exact isEmbedding_of_iSup_eq_top_of_preimage_subset_range _ (continuous_map g hg) U
    (Set.range_subset_iff.2 fun x ↦ TopologicalSpace.Opens.mem_iSup.2 ⟨x, hU x⟩) _ c hc hUc he

/-- A closed immersion over the base induces a closed embedding on points over a local
T1 coefficient ring with continuous multiplication, open units and continuous inversion
on its units. -/
theorem isClosedEmbedding_of_isClosedImmersion [T1Space R] (g : X ⟶ Y) (hg : g ≫ fY = fX)
    [IsClosedImmersion g] : IsClosedEmbedding (map (R := R) g hg) :=
  .of_continuous_injective_isClosedMap (continuous_map g hg) (map_injective g hg)
    (isClosedMap_of_isClosedImmersion g hg)

/-- An immersion over the base, that is a closed immersion into an open subscheme, induces an
embedding on points over a local coefficient ring with continuous multiplication, open units and
continuous inversion on its units. For a closed immersion and a T1 ring it is a closed embedding,
by `TauCeti.SchemePointTopology.isClosedEmbedding_of_isClosedImmersion`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.isEmbedding_pointsMap {X Y : Scheme.{u}} (g : X ⟶ Y)
    {fX : X ⟶ Spec (.of k)} {fY : Y ⟶ Spec (.of k)} (hg : g ≫ fY = fX) [IsImmersion g] :
    IsEmbedding (map (R := R) g hg) := by
  have hc : g.liftCoborder ≫ g.coborderRange.ι ≫ fY = fX := by rw [g.liftCoborder_ι_assoc, hg]
  convert (isOpenEmbedding_of_isOpenImmersion (R := R) g.coborderRange.ι
    (fY := fY) rfl).isEmbedding.comp
      (isEmbedding_of_isClosedImmersion g.liftCoborder hc) using 1
  funext x
  exact Subtype.ext (by simp)

end TauCeti.SchemePointTopology
