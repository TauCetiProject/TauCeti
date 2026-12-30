/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.RepresentationTheory.GaloisDescent.Comparison
import TauCeti.RepresentationTheory.Stabilizer
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# Descent of discrete semilinear modules to an open normal subgroup

Let a group `G` act on a field `L` and semilinearly on an `L`-vector space `D`. For a subgroup `H`,
the fixed vectors `Dᴴ` are a vector space over the fixed field `Lᴴ`. If `H` is normal, `G ⧸ H` acts
semilinearly on `Dᴴ` (`Subgroup.smulDistribClass_quotient_fixedPoints`). This file compares
`L ⊗ Dᴴ` with `D`. The comparison map is always injective. If `G` is compact with
separately continuous multiplication, `D` is finite-dimensional and the stabilizers of its vectors
are open, the map is bijective for every subgroup `H` of some open normal subgroup.
So such a module comes from a semilinear module of a finite quotient of `G`.

The action of `G` on `L` need not be faithful. So the results apply to the absolute Galois group of
a `p`-adic field, which acts on the maximal unramified extension of `ℚ_p` through a quotient. The
comparison map and the descent theorem
`exists_openNormalSubgroup_forall_le_fixedVectorsBaseChange_bijective` also do not need that `L` is
algebraic over the field fixed by `G`. The converse does need that `G` acts on `L` with open
stabilizers.

## Main results

* `TauCeti.GaloisDescent.exists_openNormalSubgroup_forall_le_fixedVectorsBaseChange_bijective`: if
  `G` is compact with separately continuous multiplication and `D` is finite-dimensional with
  open stabilizers, the comparison map is bijective for all subgroups of some open normal subgroup.
* `TauCeti.GaloisDescent.isOpen_stabilizer_of_fixedVectorsBaseChange_surjective`: if `G` acts on `L`
  with open stabilizers and the comparison map is surjective for some open subgroup, then the
  stabilizers of the vectors of `D` are open.
* `TauCeti.GaloisDescent.forall_isOpen_stabilizer_iff_exists_fixedVectorsBaseChange_bijective`: if
  `G` is compact with separately continuous multiplication and acts on `L` with open stabilizers,
  then a finite-dimensional `D` has open stabilizers exactly when the comparison map is bijective
  for some open normal subgroup.

## References

* L. A. Betts and J. Stix, *Galois sections and p-adic period mappings*, Section 2.2.
* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque 223 (1994), Section 4.
-/

public section

open scoped TensorProduct

namespace TauCeti.GaloisDescent

variable {G L D : Type*} [Group G] [Field L] [MulSemiringAction G L] [AddCommGroup D] [Module L D]
  [DistribMulAction G D] [SMulDistribClass G L D]

/-! ### Discrete modules -/

variable [TopologicalSpace G]

/-- **Descent to a finite quotient.** If `G` is compact with separately continuous
multiplication and `D` is finite-dimensional with open stabilizers, then `L ⊗ Dᴴ → D` is bijective
for all subgroups `H` of some open normal subgroup. -/
theorem exists_openNormalSubgroup_forall_le_fixedVectorsBaseChange_bijective
    [SeparatelyContinuousMul G] [CompactSpace G] [Module.Finite L D]
    (hD : ∀ x : D, IsOpen (MulAction.stabilizer G x : Set G)) :
    ∃ N : OpenNormalSubgroup G, ∀ H : Subgroup G, H ≤ N.toSubgroup →
      Function.Bijective (fixedVectorsBaseChange L D H) := by
  let b := Module.finBasis L D
  -- A finite basis has a common open stabilizer. Take an open normal subgroup inside it.
  let U := fun i ↦ OpenSubgroup.mk (MulAction.stabilizer G (b i)) (hD (b i))
  let V := OpenSubgroup.iInfOfFinite U
  have : V.toSubgroup.FiniteIndex := OpenSubgroup.finiteIndex_toSubgroup V
  obtain ⟨N, hN, -⟩ := V.exists_openNormalSubgroup_le
  refine ⟨N, fun H hH ↦ (fixedVectorsBaseChange_bijective_iff L D H).2 (top_unique ?_)⟩
  rw [← b.span_eq]
  refine Submodule.span_mono (Set.range_subset_iff.2 fun i ↦ ?_)
  exact MulAction.mem_fixedPoints_iff_le_stabilizer.2
    (hH.trans (hN.trans (OpenSubgroup.iInfOfFinite_le U i)))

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
    rw [← Representation.stabilizer_ofDistribMulAction (A := ℕ)] at hs ht ⊢
    exact Subgroup.isOpen_mono (ρ.le_stabilizer_add _ _) (hs.inter ht)

/-- **Discrete semilinear modules.** Let `G` be compact with separately continuous multiplication
and act on `L` with open stabilizers. A finite-dimensional semilinear module `D` has open
stabilizers exactly when `L ⊗ Dᴺ → D` is bijective for some open normal subgroup `N`. -/
theorem forall_isOpen_stabilizer_iff_exists_fixedVectorsBaseChange_bijective
    [SeparatelyContinuousMul G] [CompactSpace G] [Module.Finite L D]
    (hL : ∀ a : L, IsOpen (MulAction.stabilizer G a : Set G)) :
    (∀ x : D, IsOpen (MulAction.stabilizer G x : Set G)) ↔
      ∃ N : OpenNormalSubgroup G, Function.Bijective (fixedVectorsBaseChange L D N.toSubgroup) :=
  ⟨fun hD ↦ (exists_openNormalSubgroup_forall_le_fixedVectorsBaseChange_bijective hD).imp
    fun _ h ↦ h _ le_rfl,
  fun ⟨N, hN⟩ ↦ isOpen_stabilizer_of_fixedVectorsBaseChange_surjective N.isOpen' hL hN.surjective⟩

end TauCeti.GaloisDescent
