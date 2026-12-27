/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.FieldTheory.Fixed
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RepresentationTheory.Stabilizer
import TauCeti.Algebra.Algebra.SMulDistribClass
import TauCeti.RepresentationTheory.PeriodRing.Regular
import TauCeti.Topology.Algebra.GroupAction.Discrete

/-!
# Descent of discrete semilinear modules to an open normal subgroup

Let a group `G` act on a field `L` and semilinearly on an `L`-vector space `D`. For a subgroup `H`,
the fixed vectors `Dᴴ` are a vector space over the fixed field `Lᴴ`. If `H` is normal, `G ⧸ H` acts
semilinearly on `Dᴴ` (`Subgroup.smulDistribClass_quotient_fixedPoints`). This file compares
`L ⊗ Dᴴ` with `D`. The comparison map is always injective. If `G` is compact, `D` is
finite-dimensional and the stabilizers of the vectors of `D` are open, it is bijective for every
subgroup `H` of some open normal subgroup. So such a module comes from a semilinear module of a
finite quotient of `G`.

The action of `G` on `L` need not be faithful. So the results apply to the absolute Galois group of
a `p`-adic field, which acts on the maximal unramified extension of `ℚ_p` through a quotient. The
comparison map and the descent theorem
`exists_openNormalSubgroup_forall_le_fixedVectorsBaseChange_bijective` also do not need that `L` is
algebraic over the field fixed by `G`. The converse does need that `G` acts on `L` with open
stabilizers.

## Main definitions

* `TauCeti.GaloisDescent.fixedVectorsBaseChange`: the comparison map `L ⊗ Dᴳ → D` over the fixed
  field `Lᴳ`, for a monoid `G`. For a subgroup `H` it is the map `L ⊗ Dᴴ → D`.

## Main results

* `TauCeti.GaloisDescent.fixedVectorsBaseChange_injective`: the comparison map is injective.
* `TauCeti.GaloisDescent.range_fixedVectorsBaseChange`: its range is the span of the fixed vectors.
* `TauCeti.GaloisDescent.exists_openNormalSubgroup_forall_le_fixedVectorsBaseChange_bijective`: if
  `G` is compact, `D` is finite-dimensional and the stabilizers of the vectors of `D` are open, then
  the comparison map is bijective for all subgroups of some open normal subgroup.
* `TauCeti.GaloisDescent.isOpen_stabilizer_of_fixedVectorsBaseChange_surjective`: if `G` acts on `L`
  with open stabilizers and the comparison map is surjective for some open subgroup, then the
  stabilizers of the vectors of `D` are open.
* `TauCeti.GaloisDescent.forall_isOpen_stabilizer_iff_exists_fixedVectorsBaseChange_bijective`: if
  `G` is compact and acts on `L` with open stabilizers, and `D` is finite-dimensional, then the
  stabilizers of the vectors of `D` are open exactly when the comparison map is bijective for some
  open normal subgroup.

## References

* L. A. Betts and J. Stix, *Galois sections and p-adic period mappings*, Section 2.2.
* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque 223 (1994), Section 4.
-/

public section

open scoped TensorProduct

namespace TauCeti.GaloisDescent

/-! ### The comparison map -/

section Monoid

variable (L D G : Type*) [Monoid G] [Field L] [MulSemiringAction G L] [AddCommGroup D] [Module L D]
  [DistribMulAction G D] [SMulDistribClass G L D]

/-- The **comparison map** `L ⊗ Dᴳ → D`, `a ⊗ x ↦ a • x`, over the fixed field `Lᴳ`. -/
noncomputable def fixedVectorsBaseChange :
    L ⊗[FixedPoints.subfield G L] FixedPoints.addSubgroup G D →ₗ[L] D :=
  (fixedPointsLinearSubtype (FixedPoints.subfield G L)).liftBaseChange L

variable {L D G} in
/-- The comparison map sends `a ⊗ x` to `a • x`. -/
@[simp]
theorem fixedVectorsBaseChange_tmul (a : L) (x : FixedPoints.addSubgroup G D) :
    fixedVectorsBaseChange L D G (a ⊗ₜ x) = a • (x : D) := by
  simp [fixedVectorsBaseChange]

/-- The range of the comparison map is the span of the fixed vectors. -/
@[simp]
theorem range_fixedVectorsBaseChange :
    LinearMap.range (fixedVectorsBaseChange L D G) =
      Submodule.span L (FixedPoints.addSubgroup G D : Set D) := by
  rw [fixedVectorsBaseChange, LinearMap.range_liftBaseChange]
  congr 1
  ext x
  simp

/-- The comparison map `L ⊗ Dᴳ → D` is **injective**, with no finiteness assumption on `G`, `L` or
`D`. -/
theorem fixedVectorsBaseChange_injective :
    Function.Injective (fixedVectorsBaseChange L D G) := by
  let b := Module.Basis.ofVectorSpace (FixedPoints.subfield G L) (FixedPoints.addSubgroup G D)
  have hb := b.linearIndependent.map' (fixedPointsLinearSubtype (FixedPoints.subfield G L))
    (LinearMap.ker_eq_bot.2 fun _ _ h ↦ Subtype.ext (by simpa using h))
  -- Fixed vectors that are linearly independent over the fixed field are so over `L`.
  refine (LinearMap.liftBaseChange_injective_iff _ b).2 <|
    hb.of_invariant (G := G) (DistribMulAction.toSemilinearMap L D) (fun g i ↦ ?_)
      (IsRegularPeriodRing.of_field (F := FixedPoints.subfield G L)
        (E := FixedPoints.subfield G L) (G := G)
        fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩).exists_algebraMap_mul_eq
  simpa using (b i).property g

/-- The comparison map is bijective exactly when the fixed vectors span `D`. -/
theorem fixedVectorsBaseChange_bijective_iff :
    Function.Bijective (fixedVectorsBaseChange L D G) ↔
      Submodule.span L (FixedPoints.addSubgroup G D : Set D) = ⊤ := by
  rw [Function.Bijective, and_iff_right (fixedVectorsBaseChange_injective L D G),
    ← LinearMap.range_eq_top, range_fixedVectorsBaseChange]

end Monoid

variable {G L D : Type*} [Group G] [Field L] [MulSemiringAction G L] [AddCommGroup D] [Module L D]
  [DistribMulAction G D] [SMulDistribClass G L D]

/-- For `H` normal, `g` maps the image of a pure tensor `a ⊗ x` to the image of `(g • a) ⊗ (g • x)`,
where `g` acts on the fixed vector `x` through `G ⧸ H`. -/
theorem _root_.Subgroup.smul_fixedVectorsBaseChange_tmul (H : Subgroup G) [H.Normal] (g : G)
    (a : L) (x : FixedPoints.addSubgroup H D) :
    g • fixedVectorsBaseChange L D H (a ⊗ₜ x) =
      fixedVectorsBaseChange L D H ((g • a) ⊗ₜ ((g : G ⧸ H) • x)) := by
  simp [smul_distrib_smul]

/-! ### Discrete modules -/

variable [TopologicalSpace G]

/-- **Descent to a finite quotient.** If `G` is compact, `D` is finite-dimensional and the
stabilizers of its vectors are open, then `L ⊗ Dᴴ → D` is bijective for all subgroups `H` of some
open normal subgroup. -/
theorem exists_openNormalSubgroup_forall_le_fixedVectorsBaseChange_bijective
    [IsTopologicalGroup G] [CompactSpace G] [Module.Finite L D]
    (hD : ∀ x : D, IsOpen (MulAction.stabilizer G x : Set G)) :
    ∃ N : OpenNormalSubgroup G, ∀ H : Subgroup G, H ≤ N.toSubgroup →
      Function.Bijective (fixedVectorsBaseChange L D H) := by
  let b := Module.finBasis L D
  -- With the discrete topology on `D`, open stabilizers say that the action is continuous.
  let _ : TopologicalSpace D := ⊥
  have : DiscreteTopology D := ⟨rfl⟩
  have : ContinuousSMul G D := continuousSMul_iff_stabilizer_isOpen.2 hD
  obtain ⟨N, hN⟩ := exists_openNormalSubgroup_smul_eq_self_range (G := G) b
  refine ⟨N, fun H hH ↦ (fixedVectorsBaseChange_bijective_iff L D H).2 (top_unique ?_)⟩
  rw [← b.span_eq]
  exact Submodule.span_mono (Set.range_subset_iff.2 fun i h ↦ hN h (hH h.property) i)

/-- If `G` acts on `L` with open stabilizers and `L ⊗ Dᴴ → D` is surjective for an open subgroup
`H`, then the stabilizers of the vectors of `D` are open. -/
theorem isOpen_stabilizer_of_fixedVectorsBaseChange_surjective [SeparatelyContinuousMul G]
    {H : Subgroup G} (hH : IsOpen (H : Set G))
    (hL : ∀ a : L, IsOpen (MulAction.stabilizer G a : Set G))
    (h : Function.Surjective (fixedVectorsBaseChange L D H)) (x : D) :
    IsOpen (MulAction.stabilizer G x : Set G) := by
  obtain ⟨t, rfl⟩ := h x
  induction t with
  | tmul a x =>
    have hx : H ≤ MulAction.stabilizer G (x : D) :=
      MulAction.mem_fixedPoints_iff_le_stabilizer.1 x.property
    refine Subgroup.isOpen_mono (H₁ := MulAction.stabilizer G a ⊓ H) (fun g hg ↦ ?_)
      ((hL a).inter hH)
    rw [MulAction.mem_stabilizer_iff, fixedVectorsBaseChange_tmul, smul_distrib_smul,
      MulAction.mem_stabilizer_iff.1 hg.1, MulAction.mem_stabilizer_iff.1 (hx hg.2)]
  | add s t hs ht =>
    rw [map_add]
    let ρ := Representation.ofDistribMulAction ℕ G D
    have hstab (v : D) : ρ.stabilizer v = MulAction.stabilizer G v := by
      ext g
      simp only [ρ, Representation.mem_stabilizer, Representation.ofDistribMulAction_apply_apply,
        MulAction.mem_stabilizer_iff]
    rw [← hstab] at hs ht ⊢
    exact Subgroup.isOpen_mono (ρ.le_stabilizer_add _ _) (hs.inter ht)

/-- **Discrete semilinear modules.** Let `G` be compact and act on `L` with open stabilizers. The
stabilizers of the vectors of a finite-dimensional semilinear module `D` are open exactly when
`L ⊗ Dᴺ → D` is bijective for some open normal subgroup `N`. -/
theorem forall_isOpen_stabilizer_iff_exists_fixedVectorsBaseChange_bijective
    [IsTopologicalGroup G] [CompactSpace G] [Module.Finite L D]
    (hL : ∀ a : L, IsOpen (MulAction.stabilizer G a : Set G)) :
    (∀ x : D, IsOpen (MulAction.stabilizer G x : Set G)) ↔
      ∃ N : OpenNormalSubgroup G, Function.Bijective (fixedVectorsBaseChange L D N.toSubgroup) :=
  ⟨fun hD ↦ (exists_openNormalSubgroup_forall_le_fixedVectorsBaseChange_bijective hD).imp
    fun _ h ↦ h _ le_rfl,
  fun ⟨N, hN⟩ ↦ isOpen_stabilizer_of_fixedVectorsBaseChange_surjective N.isOpen' hL hN.surjective⟩

end TauCeti.GaloisDescent
