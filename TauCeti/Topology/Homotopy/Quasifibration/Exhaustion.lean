/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.RestrictPreimage
public import TauCeti.Topology.Homotopy.HomotopyGroup.CompactApproximation
public import TauCeti.Topology.Homotopy.Quasifibration.Basic

/-!
# Quasifibrations over exhaustions by compact sets

A subspace `U` of `B` is *distinguished* for a map `p : E → B`, in the terminology of Dold and
Thom, when the restriction `p⁻¹(U) → U` of `p` is a quasifibration. This file proves the
criterion of Dold and Thom for exhaustions: if every compact subset of `B` lies in a distinguished
subspace, then `p` is a quasifibration (`ContinuousMap.isQuasifibration_of_forall_isCompact`).
The classical case is that of an increasing sequence `B₁ ⊆ B₂ ⊆ ⋯` of distinguished subspaces such
that every compact subset of `B` lies in some `Bₙ`, as for the skeleta of a CW complex, or for the
filtration of an infinite symmetric product, or of a realisation, by finite stages. Neither the
monotonicity of the sequence nor that it covers `B` needs to be assumed separately: the second
follows from the hypothesis for the compact sets `{b}`.

The criterion holds fibre by fibre
(`ContinuousMap.isWeakHomotopyEquivalence_ofFiber_of_forall_isCompact`). A sphere in the
homotopy fibre of `p` over `b`, or a homotopy between two spheres, has compact image, so the points
of its paths form a compact subset of `B`. If this lies in a subspace `U` containing `b`, the sphere
or the homotopy lies in the paths which stay in `U`, which form the homotopy fibre over `b` of the
restriction of `p` to `p⁻¹(U)`. When the fibre of that restriction over `b`, which is the fibre of
`p`, is its homotopy fibre up to weak homotopy equivalence, the sphere or homotopy comes from the
fibre (`ContinuousMap.isWeakHomotopyEquivalence_of_forall_isCompact_codRestrict`).

## Main declarations

* `ContinuousMap.isWeakHomotopyEquivalence_ofFiber_of_forall_isCompact`: the fibre of `p` over `b`
  is its homotopy fibre, up to weak homotopy equivalence, if every compact subset of `B` lies in a
  subspace `U` containing `b` for which this holds for the restriction of `p` to `p⁻¹(U)`.
* `ContinuousMap.isQuasifibration_of_forall_isCompact`: a map is a quasifibration if every compact
  subset of its base lies in a distinguished subspace.

## References

* A. Dold and R. Thom, *Quasifaserungen und unendliche symmetrische Produkte*, Annals of
  Mathematics **67** (1958), 239–281.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.K, Lemma 4K.3(b).
* J. P. May, *Weak equivalences and quasifibrations*, in *Groups of self-equivalences and related
  topics*, Lecture Notes in Mathematics 1425, Springer, 1990, 91–101, Theorem 2.6.
-/

public section

open Set TauCeti

namespace ContinuousMap

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]

/-- The homotopy fibre over `b` of the restriction `p⁻¹(U) → U` of `p` is the subspace of the
homotopy fibre of `p` over `b` made of the points whose paths stay in `U`. -/
private def mappingPathFiberRestrictPreimageHomeomorph (p : C(E, B)) {U : Set B} {b : B}
    (hb : b ∈ U) :
    MappingPathFiber (p.restrictPreimage U) ⟨b, hb⟩ ≃ₜ
      {q : MappingPathFiber p b | ∀ t, q.val.2 t ∈ U} where
  toFun q := ⟨⟨(q.val.1.val, (subtypeVal U).comp q.val.2), congrArg Subtype.val q.property.1,
    congrArg Subtype.val q.property.2⟩, fun t ↦ (q.val.2 t).property⟩
  invFun q := ⟨(⟨q.val.val.1, mem_preimage.2 (q.val.property.1 ▸ q.property 0)⟩,
    q.val.val.2.codRestrict U q.property), Subtype.ext (by simpa using q.val.property.1),
    Subtype.ext (by simpa using q.val.property.2)⟩
  left_inv q := Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t ↦
    Subtype.ext (coe_codRestrict_apply _ _ _ t)))
  right_inv q := Subtype.ext (Subtype.ext (Prod.ext rfl (subtypeVal_comp_codRestrict _ _ _)))
  continuous_toFun := by
    refine ((Continuous.prodMk ?_ ?_).subtype_mk _).subtype_mk _
    · exact continuous_subtypeVal.comp continuous_subtypeVal.fst
    · exact (continuous_postcomp _).comp continuous_subtypeVal.snd
  continuous_invFun := by
    refine (Continuous.prodMk ?_ ?_).subtype_mk _
    · exact (continuous_subtypeVal.fst.comp continuous_subtypeVal).subtype_mk _
    · refine ((isEmbedding_postcomp (subtypeVal U)
        (by exact Topology.IsEmbedding.subtypeVal)).continuous_iff).2 ?_
      exact (continuous_subtypeVal.snd.comp continuous_subtypeVal).congr fun q ↦
        (subtypeVal_comp_codRestrict _ _ _).symm

/-- **The fibre criterion of Dold and Thom for exhaustions.** Let `p : E → B` be a continuous map
and `b` a point of `B`. Suppose that every compact subset `K` of `B` lies in a subspace `U`
containing `b` such that the fibre over `b` of the restriction `p⁻¹(U) → U` of `p` is its homotopy
fibre, up to weak homotopy equivalence. Then the fibre of `p` over `b` is its homotopy fibre, up to
weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_ofFiber_of_forall_isCompact (p : C(E, B)) (b : B)
    (h : ∀ K : Set B, IsCompact K → ∃ (U : Set B) (hb : b ∈ U), K ⊆ U ∧
      (MappingPathFiber.ofFiber (p.restrictPreimage U) ⟨b, hb⟩).IsWeakHomotopyEquivalence) :
    (MappingPathFiber.ofFiber p b).IsWeakHomotopyEquivalence := by
  refine isWeakHomotopyEquivalence_of_forall_isCompact_codRestrict fun K hK ↦ ?_
  -- The points of the paths of `K` form a compact subset `L` of `B`.
  set L : Set B := (fun x : MappingPathFiber p b × unitInterval ↦ x.1.val.2 x.2) '' (K ×ˢ univ)
  have hL : IsCompact L := (hK.prod isCompact_univ).image (by fun_prop)
  obtain ⟨U, hb, hLU, hU⟩ := h L hL
  refine ⟨{q | ∀ t, q.val.2 t ∈ U}, fun _ _ ↦ by simpa using hb,
    fun q hq t ↦ hLU ⟨(q, t), ⟨hq, trivial⟩, rfl⟩, ?_⟩
  -- Read through the identifications of the fibre and of the paths staying in `U` with the fibre
  -- and the homotopy fibre of the restriction, the corestriction is the inclusion of that fibre.
  rw [← Homeomorph.isWeakHomotopyEquivalence_comp_comp_iff
    (p.preimageSingletonHomeomorphFiber hb).symm
    (mappingPathFiberRestrictPreimageHomeomorph p hb).symm]
  convert hU using 1
  ext x : 1
  refine Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun t ↦ Subtype.ext ?_)) <;>
    simp [mappingPathFiberRestrictPreimageHomeomorph]

/-- **The criterion of Dold and Thom for exhaustions.** A continuous map `p : E → B` is a
quasifibration if every compact subset of `B` lies in a subspace `U` over which `p` restricts to a
quasifibration `p⁻¹(U) → U`. For instance, `B` may be the union of an increasing sequence of such
subspaces with every compact subset of `B` lying in one of them. -/
theorem isQuasifibration_of_forall_isCompact {p : C(E, B)}
    (h : ∀ K : Set B, IsCompact K → ∃ U : Set B, K ⊆ U ∧ (p.restrictPreimage U).IsQuasifibration) :
    p.IsQuasifibration := isQuasifibration_iff.2 fun b ↦
  isWeakHomotopyEquivalence_ofFiber_of_forall_isCompact p b fun K hK ↦
    have ⟨U, hKU, hU⟩ := h (insert b K) (hK.insert b)
    ⟨U, hKU (mem_insert b K), (subset_insert b K).trans hKU, hU.isWeakHomotopyEquivalence_ofFiber _⟩

end ContinuousMap
