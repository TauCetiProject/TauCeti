/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.NoetherianSpace
import TauCeti.Topology.KrullDimension.Basic
import TauCeti.Topology.KrullDimension.Irreducible

/-!
# Finiteness in Noetherian spaces of small Krull dimension

A Noetherian `T₀` space of Krull dimension at most zero is finite
(`TauCeti.finite_of_topologicalKrullDim_le_zero`). It has finitely many irreducible components,
and each of them is an irreducible `T₀` space of dimension zero, hence a single point.

In an irreducible Noetherian quasi-sober `T₀` space, a closed set which does not contain the
generic point has only finitely many points of codimension one
(`IsClosed.finite_setOf_coheight_eq_one`): each of them is the generic point of one of the
finitely many irreducible components of the closed set. For a surface, these are the generic
points of the curves in the closed set.

In a Noetherian `T₀` space of Krull dimension at most one, two distinct irreducible
components meet in finitely many points
(`TauCeti.finite_inter_of_mem_irreducibleComponents`): their intersection is a closed subset
strictly contained in an irreducible component, so its dimension is at most zero. For the
underlying space of a curve over a field, this says that distinct irreducible components meet in
finitely many points, which makes degrees of line bundles additive over the components.

## Main results

* `TauCeti.finite_of_topologicalKrullDim_le_zero`: a Noetherian `T₀` space of Krull dimension at
  most zero is finite.
* `TauCeti.finite_inter_of_mem_irreducibleComponents`: in a Noetherian `T₀` space of Krull
  dimension at most one, two distinct irreducible components meet in a finite set.
* `IsClosed.finite_setOf_coheight_eq_one`: in an irreducible Noetherian sober space, a closed set
  avoiding the generic point contains finitely many points of codimension one.
-/

public section

open Set TopologicalSpace

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [NoetherianSpace X] [T0Space X]

/-- A Noetherian `T₀` space of Krull dimension at most zero is finite: each of its finitely many
irreducible components is an irreducible `T₀` space of dimension zero, hence a single point. -/
theorem finite_of_topologicalKrullDim_le_zero (h : topologicalKrullDim X ≤ 0) : Finite X := by
  have hC (C : Set X) (hC : C ∈ irreducibleComponents X) : C.Subsingleton := by
    have : IrreducibleSpace C := Subtype.irreducibleSpace hC.1
    have : Nonempty C := hC.1.nonempty.to_subtype
    have h0 : topologicalKrullDim C = 0 :=
      ((topologicalKrullDim_subspace_le X C).trans h).antisymm
        (topologicalKrullDim_nonneg_iff.mpr ‹_›)
    exact subsingleton_coe C |>.mp (topologicalKrullDim_eq_zero_iff_subsingleton.mp h0)
  rw [← finite_univ_iff, ← sUnion_irreducibleComponents]
  exact NoetherianSpace.finite_irreducibleComponents.sUnion fun C hC' ↦ (hC C hC').finite

/-- In a Noetherian `T₀` space of Krull dimension at most one, two distinct irreducible
components meet in finitely many points. -/
theorem finite_inter_of_mem_irreducibleComponents (hX : topologicalKrullDim X ≤ 1) {Z W : Set X}
    (hZ : Z ∈ irreducibleComponents X) (hW : W ∈ irreducibleComponents X) (hZW : Z ≠ W) :
    (Z ∩ W).Finite := by
  -- `Z ∩ W` is a closed subset strictly contained in the irreducible set `Z`: otherwise `Z ⊆ W`,
  -- and maximality of `Z` among irreducible sets gives `Z = W`.
  have hlt : Z ∩ W ⊂ Z := inter_subset_left.ssubset_of_ne fun h ↦
    hZW ((inter_eq_left.mp h).antisymm (hZ.2 hW.1 (inter_eq_left.mp h)))
  have hclosed : IsClosed (Z ∩ W) :=
    (isClosed_of_mem_irreducibleComponents Z hZ).inter (isClosed_of_mem_irreducibleComponents W hW)
  have hdim : topologicalKrullDim (Z ∩ W : Set X) + 1 ≤ 1 :=
    (hZ.1.topologicalKrullDim_add_one_le hclosed hlt).trans
      ((topologicalKrullDim_subspace_le X Z).trans hX)
  -- Rewrite `hdim` with `0 + ↑1` on the right, to cancel the `+ 1` on both sides.
  have hdim' :
      topologicalKrullDim (Z ∩ W : Set X) + ((1 : ℕ) : WithBot ℕ∞) ≤ 0 + ((1 : ℕ) : _) := by
    simpa only [Nat.cast_one, zero_add] using hdim
  exact finite_coe_iff.mp
    (finite_of_topologicalKrullDim_le_zero (ENat.WithBot.add_le_add_natCast_right_iff.mp hdim'))

end TauCeti

attribute [local instance] specializationOrder in
/-- In an irreducible Noetherian quasi-sober `T₀` space, a closed set not containing the generic
point contains only finitely many points of codimension one: each of them is the generic point of
an irreducible component of the closed set. -/
theorem IsClosed.finite_setOf_coheight_eq_one {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
    [T0Space X] [QuasiSober X] [IrreducibleSpace X] {s : Set X} (hs : IsClosed s)
    (hgen : genericPoint X ∉ s) : {x ∈ s | Order.coheight x = 1}.Finite := by
  obtain ⟨C, hCf, hCcl, hCirr, hCeq⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hs
  refine (hCf.biUnion fun t _ ↦ Set.Subsingleton.finite (s := {g | IsGenericPoint g t})
    fun _ h₁ _ h₂ ↦ h₁.eq h₂).subset fun x hx ↦ ?_
  obtain ⟨t, htC, hxt⟩ := Set.mem_sUnion.mp (hCeq ▸ hx.1 : x ∈ ⋃₀ C)
  obtain ⟨g, hg⟩ := QuasiSober.sober (hCirr t htC) (hCcl t htC)
  refine Set.mem_biUnion htC ?_
  -- The generic point `g` of `t` generalizes `x`; were it a proper generalization, the chain
  -- `x < g < genericPoint X` would give `x` codimension at least two.
  suffices g = x from this ▸ hg
  by_contra hne
  have hgX : g ≠ genericPoint X := fun h ↦
    hgen (h ▸ (hCeq ▸ Set.mem_sUnion.mpr ⟨t, htC, hg.mem⟩ : g ∈ s))
  have hlt : x < g := lt_of_le_of_ne (hg.specializes hxt) (Ne.symm hne)
  have hfin : Order.coheight g < ⊤ := (Order.coheight_anti hlt.le).trans_lt (by simp [hx.2])
  have h := Order.coheight_strictAnti hlt hfin
  rw [hx.2, Order.lt_one_iff, Order.coheight_eq_zero] at h
  exact h.not_lt (lt_of_le_of_ne (genericPoint_specializes g) hgX)
