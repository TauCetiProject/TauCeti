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

The result lets closed subschemes carry their subspace point topology, just as open
subschemes do. On each affine target chart, the inverse image is the spectrum of a
quotient algebra. Its points are the closed locus on which the defining ideal
vanishes. These affine descriptions glue using the open-chart topology.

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
  obtain ⟨B, j, φ, hj, hφ, hpb⟩ := IsClosedImmersion.exists_isPullback_specMap g hi
  rw [hg] at hj
  have : IsOpenImmersion j := MorphismProperty.of_isPullback hpb.flip inferInstance
  rw [preimage_chartPoint_image_map g hg A B i j hi hj φ hpb]
  exact (PointTopology.isClosedEmbedding_comap_of_surjective φ hφ).isClosedMap _
      (hs.preimage (continuous_chartPoint fX B j hj))

end T1

variable [ContinuousMul R] [IsLocalRing R] [IsOpenUnits R]

/-- A closed immersion over the base induces an embedding on points over a local coefficient ring
with continuous multiplication, open units and continuous inversion on its units. If the ring is T1
the embedding is closed, by `isClosedEmbedding_of_isClosedImmersion`. -/
theorem isEmbedding_of_isClosedImmersion (g : X ⟶ Y) (hg : g ≫ fY = fX) [IsClosedImmersion g] :
    IsEmbedding (map (R := R) g hg) := by
  refine ⟨isInducing_iff_nhds.2 fun x ↦ le_antisymm
    (continuous_map g hg).continuousAt.tendsto.le_comap fun s hs ↦ ?_, map_injective g hg⟩
  obtain ⟨t, hts, ht, hxt⟩ := mem_nhds_iff.1 hs
  -- in a chart `Spec A` of `Y` at the image of `x`, `X` is given by a quotient `φ : A → B`
  obtain ⟨A, i, hi, _, a, ha⟩ := exists_mem_range_chartPoint fY (map g hg x)
  obtain ⟨B, j, φ, hj, hφ, hpb⟩ := IsClosedImmersion.exists_isPullback_specMap g hi
  rw [hg] at hj
  have : IsOpenImmersion j := MorphismProperty.of_isPullback hpb.flip inferInstance
  obtain ⟨u, hu, hut⟩ :=
    (PointTopology.isEmbedding_comap_of_surjective φ hφ).isInducing.isOpen_iff.1
      (ht.preimage (continuous_chartPoint (R := R) fX B j hj))
  have key {y : Points (R := R) fX} {c : A →ₐ[k] R} (hc : chartPoint fY A i hi c = map g hg y) :
      c ∈ u ↔ y ∈ t := by
    have hc' : c ∈ chartPoint fY A i hi ⁻¹' (map g hg '' {y}) := ⟨y, rfl, hc.symm⟩
    rw [preimage_chartPoint_image_map g hg A B i j hi hj φ hpb] at hc'
    obtain ⟨b, rfl, rfl⟩ := hc'
    exact Set.ext_iff.1 hut b
  refine Filter.mem_comap.2 ⟨chartPoint fY A i hi '' u,
    ((isOpenEmbedding_chartPoint fY A i hi).isOpenMap u hu).mem_nhds ⟨a, (key ha).2 hxt, ha⟩, ?_⟩
  rintro y ⟨c, hc, hcy⟩
  exact hts ((key hcy).1 hc)

/-- A closed immersion over the base induces a closed embedding on points over a local
T1 coefficient ring with continuous multiplication, open units and continuous inversion
on its units. -/
theorem isClosedEmbedding_of_isClosedImmersion [T1Space R] (g : X ⟶ Y) (hg : g ≫ fY = fX)
    [IsClosedImmersion g] : IsClosedEmbedding (map (R := R) g hg) :=
  .of_continuous_injective_isClosedMap (continuous_map g hg) (map_injective g hg)
    (isClosedMap_of_isClosedImmersion g hg)

/-- An immersion over the base, that is a closed immersion into an open subscheme, induces an
embedding on points over a local coefficient ring with continuous multiplication, open units and
continuous inversion on its units. -/
theorem isEmbedding_of_isImmersion (g : X ⟶ Y) (hg : g ≫ fY = fX) [IsImmersion g] :
    IsEmbedding (map (R := R) g hg) := by
  have hc : g.liftCoborder ≫ g.coborderRange.ι ≫ fY = fX := by rw [g.liftCoborder_ι_assoc, hg]
  convert (isOpenEmbedding_of_isOpenImmersion (R := R) g.coborderRange.ι
    (fY := fY) rfl).isEmbedding.comp
      (isEmbedding_of_isClosedImmersion g.liftCoborder hc) using 1
  funext x
  exact Subtype.ext (by simp)

end TauCeti.SchemePointTopology
