/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.Algebra.Algebra.FixedInvertedUnits
public import TauCeti.Topology.Algebra.Group.Connected
import Mathlib.Algebra.Ring.Action.ConjAct
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Algebra.Algebra.Spectrum
import TauCeti.Topology.Algebra.Algebra.IsIntegral

/-!
# Squares of units fixed by endomorphisms and inverted by anti-endomorphisms

Let `A` be a complex topological algebra, let `Φ` be a set of algebra endomorphisms of `A` and let
`Ψ` be a set of algebra anti-endomorphisms of `A`. This file studies the identity component of the
group `TauCeti.fixedInvertedUnits Φ Ψ` of units `u` with `φ u = u` for all `φ ∈ Φ` and `ψ u = u⁻¹`
for all `ψ ∈ Ψ`.

The main result is that, if `A` is finite-dimensional, the square of every element of this group
lies in its identity component. For `z : ℂ` put `u_z = 1 + z (u - 1)` and `v_z = 1 + z (u⁻¹ - 1)`.
Then `u_z v_z⁻¹` lies in the group whenever `u_z` and `v_z` are invertible
(`TauCeti.one_add_smul_sub_one_mul_inv_mem_fixedInvertedUnits`). It is `1` at `z = 0`
and `u²` at `z = 1`, and only finitely many `z` are excluded, since `u` has finite spectrum, so that
the remaining ones form a connected subset of `ℂ`. No decomposition of `A` is used.

If `Ψ` is empty and every element of `A` is algebraic over `ℂ`, for instance if `A` is
finite-dimensional, the elements `u_z` themselves join `1` to `u` in the group, which is therefore
connected. In particular, the centralizer of a set of units of such an algebra is connected.

## Main definitions

* `Subgroup.IsFixedInvertedUnitsUpToComponent`: a group of units of a complex algebra is a group of
  fixed and inverted units up to components if it lies between a group `fixedInvertedUnits Φ Ψ` and
  the identity component of that group. This includes the special orthogonal groups, which in
  general are not themselves of the form `fixedInvertedUnits Φ Ψ`.

## Main results

* `TauCeti.sq_mem_ambientConnectedComponentOfOne_fixedInvertedUnits`: the square of an element of
  the group that is algebraic over `ℂ` lies in the identity component.
* `Subgroup.IsFixedInvertedUnitsUpToComponent.sq_mem_ambientConnectedComponentOfOne`: the same for
  groups of fixed and inverted units up to components.
* `TauCeti.connectedSpace_fixedInvertedUnits_empty`: if every element of `A` is algebraic over `ℂ`,
  for instance if `A` is finite-dimensional, the group `fixedInvertedUnits Φ ∅` is connected.
* `Subgroup.connectedSpace_centralizer_units`: if every element of `A` is algebraic over `ℂ`, the
  centralizer of a set of units is connected.
-/

public section

namespace TauCeti

variable {A : Type*} [Ring A] [Algebra ℂ A] [TopologicalSpace A] [ContinuousMul A]
  {Φ : Set (A →ₐ[ℂ] A)} {Ψ : Set (A →ₐ[ℂ] Aᵐᵒᵖ)} {u : Aˣ}

/-- In a complex topological algebra, let `u` be a unit that is algebraic over `ℂ`, fixed by the
endomorphisms in `Φ` and inverted by the anti-endomorphisms in `Ψ`. Then `u ^ 2` lies in the
identity component of the group of all such units. -/
theorem sq_mem_ambientConnectedComponentOfOne_fixedInvertedUnits [ContinuousAdd A]
    [ContinuousSMul ℂ A] (hu : u ∈ fixedInvertedUnits Φ Ψ) (hi : IsIntegral ℂ (u : A)) :
    u ^ 2 ∈ (fixedInvertedUnits Φ Ψ).ambientConnectedComponentOfOne := by
  have hb : IsIntegral ℂ ((u : A) - 1) :=
    .of_mem_of_fg (Algebra.adjoin ℂ {(u : A)}) hi.fg_adjoin_singleton _
      (sub_mem (Algebra.self_mem_adjoin_singleton ℂ _) (one_mem _))
  let S : Set ℂ := {z | ¬IsUnit (1 + z • ((u : A) - 1))}
  have hS : S.Countable :=
    spectrum.countable_setOf_not_isUnit_one_add_smul hb.finite_spectrum.countable
  let T : Set ℂ := S ∪ (1 - ·) ⁻¹' S
  have hT : T.Countable := hS.union (hS.preimage sub_right_injective)
  have : PreconnectedSpace ↥Tᶜ := isPreconnected_iff_preconnectedSpace.mp
    (hT.isConnected_compl_of_one_lt_rank (by simp [Complex.rank_real_complex])).isPreconnected
  have hT1 (z : ↥Tᶜ) : IsUnit (1 + (z : ℂ) • ((u : A) - 1)) :=
    not_not.mp fun h ↦ z.property (.inl h)
  have hT2 (z : ↥Tᶜ) : IsUnit (1 + (1 - (z : ℂ)) • ((u : A) - 1)) :=
    not_not.mp fun h ↦ z.property (.inr h)
  -- The unit `1 + z (u⁻¹ - 1)` is `(1 + (1 - z) (u - 1)) u⁻¹`.
  have hcont : Continuous fun z : ↥Tᶜ ↦ (hT1 z).unit * ((hT2 z).unit * u⁻¹)⁻¹ := by
    have hc := hb.continuous_unit_one_add_smul
    exact (hc.comp (continuous_subtypeVal.subtype_mk hT1)).mul
      (((hc.comp ((continuous_const.sub continuous_subtypeVal).subtype_mk hT2)).mul
        continuous_const).inv)
  have hmem (z : ↥Tᶜ) : (hT1 z).unit * ((hT2 z).unit * u⁻¹)⁻¹ ∈ fixedInvertedUnits Φ Ψ :=
    one_add_smul_sub_one_mul_inv_mem_fixedInvertedUnits hu (z := (z : ℂ)) (hT1 z).unit_spec <| by
      simp only [Units.val_mul, IsUnit.unit_spec, add_mul, sub_mul, smul_mul_assoc, one_mul,
        Units.mul_inv, sub_smul, smul_sub, one_smul]
      abel
  have h0 : (0 : ℂ) ∈ Tᶜ := by simp [T, S]
  have h1 : (1 : ℂ) ∈ Tᶜ := by simp [T, S]
  convert Subgroup.mem_ambientConnectedComponentOfOne_of_continuous hcont hmem
    (x₀ := ⟨0, h0⟩) (by ext; simp) ⟨1, h1⟩ using 1
  ext
  simp [sq]

omit [ContinuousMul A] in
/-- In a complex topological algebra all of whose elements are algebraic over `ℂ`, for instance a
finite-dimensional one, the group of units fixed by a set of algebra endomorphisms is connected.
Continuity of the multiplication is not needed. -/
instance connectedSpace_fixedInvertedUnits_empty [ContinuousAdd A] [ContinuousSMul ℂ A]
    [Algebra.IsIntegral ℂ A] :
    ConnectedSpace (fixedInvertedUnits Φ (∅ : Set (A →ₐ[ℂ] Aᵐᵒᵖ))) where
  toNonempty := ⟨1⟩
  isPreconnected_univ := isPreconnected_of_forall 1 fun ⟨u, hu⟩ _ ↦ by
    have hb : IsIntegral ℂ ((u : A) - 1) := Algebra.IsIntegral.isIntegral _
    -- Join `1` to `u` by the units among the elements `1 + z (u - 1)`.
    let S : Set ℂ := {z | IsUnit (1 + z • ((u : A) - 1))}
    have hS : Sᶜ.Countable :=
      spectrum.countable_setOf_not_isUnit_one_add_smul hb.finite_spectrum.countable
    have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp <| by
      simpa using (hS.isConnected_compl_of_one_lt_rank
        (by simp [Complex.rank_real_complex])).isPreconnected
    let p (z : S) : fixedInvertedUnits Φ (∅ : Set (A →ₐ[ℂ] Aᵐᵒᵖ)) := ⟨z.property.unit,
      mem_fixedInvertedUnits.mpr
        ⟨fun φ hφ ↦ by simp [(mem_fixedInvertedUnits.mp hu).1 φ hφ], by simp⟩⟩
    exact ⟨Set.range p, Set.subset_univ _, ⟨⟨0, by simp [S]⟩, by ext; simp [p]⟩,
      ⟨⟨1, by simp [S]⟩, by ext; simp [p]⟩,
      isPreconnected_range (hb.continuous_unit_one_add_smul.subtype_mk _)⟩

omit [ContinuousMul A] in
/-- In a complex topological algebra all of whose elements are algebraic over `ℂ`, the centralizer
of a set of units in the group of units is connected. For matrix algebras this says that
centralizers in `GL n ℂ` are connected. -/
instance _root_.Subgroup.connectedSpace_centralizer_units [ContinuousAdd A] [ContinuousSMul ℂ A]
    [Algebra.IsIntegral ℂ A] {T : Set Aˣ} :
    ConnectedSpace (Subgroup.centralizer T) := by
  have h : Subgroup.centralizer T = fixedInvertedUnits
      ((fun t ↦ MulSemiringAction.toAlgHom ℂ A (ConjAct.toConjAct t)) '' T) ∅ := by
    ext u
    simp [Subgroup.mem_centralizer_iff, ConjAct.units_smul_def, Units.ext_iff,
      Units.mul_inv_eq_iff_eq_mul]
  rw [h]
  infer_instance

/-- A group `G` of units of a complex algebra is a **group of fixed and inverted units up to
components** if it lies between the group of units fixed by some endomorphisms and inverted by some
anti-endomorphisms (`TauCeti.fixedInvertedUnits`) and the identity component of that group. The
general linear, orthogonal, special orthogonal and symplectic groups are examples, and so are the
centralizers of arbitrary sets of units, which need not be reductive. -/
def _root_.Subgroup.IsFixedInvertedUnitsUpToComponent (G : Subgroup Aˣ) : Prop :=
  ∃ (Φ : Set (A →ₐ[ℂ] A)) (Ψ : Set (A →ₐ[ℂ] Aᵐᵒᵖ)),
    G ≤ fixedInvertedUnits Φ Ψ ∧ (fixedInvertedUnits Φ Ψ).ambientConnectedComponentOfOne ≤ G

theorem _root_.Subgroup.isFixedInvertedUnitsUpToComponent_iff {G : Subgroup Aˣ} :
    G.IsFixedInvertedUnitsUpToComponent ↔ ∃ (Φ : Set (A →ₐ[ℂ] A)) (Ψ : Set (A →ₐ[ℂ] Aᵐᵒᵖ)),
      G ≤ fixedInvertedUnits Φ Ψ ∧ (fixedInvertedUnits Φ Ψ).ambientConnectedComponentOfOne ≤ G :=
  Iff.rfl

/-- The group of units fixed by `Φ` and inverted by `Ψ` is a group of fixed and inverted units up to
components. -/
theorem isFixedInvertedUnitsUpToComponent_fixedInvertedUnits (Φ : Set (A →ₐ[ℂ] A))
    (Ψ : Set (A →ₐ[ℂ] Aᵐᵒᵖ)) : (fixedInvertedUnits Φ Ψ).IsFixedInvertedUnitsUpToComponent :=
  ⟨Φ, Ψ, le_rfl, Subgroup.ambientConnectedComponentOfOne_le _⟩

/-- The group of all units is a group of fixed and inverted units up to components: no equation is
imposed. -/
theorem _root_.Subgroup.isFixedInvertedUnitsUpToComponent_top :
    (⊤ : Subgroup Aˣ).IsFixedInvertedUnitsUpToComponent :=
  ⟨∅, ∅, fun _ _ ↦ by simp, le_top⟩

/-- In a complex topological algebra, let `u` be an element of a group of fixed and inverted units
up to components. If `u` is algebraic over `ℂ`, as every element of a finite-dimensional algebra is,
then `u ^ 2` lies in the identity component of the group. -/
theorem _root_.Subgroup.IsFixedInvertedUnitsUpToComponent.sq_mem_ambientConnectedComponentOfOne
    [ContinuousAdd A] [ContinuousSMul ℂ A] {G : Subgroup Aˣ}
    (hG : G.IsFixedInvertedUnitsUpToComponent) (hu : u ∈ G) (hi : IsIntegral ℂ (u : A)) :
    u ^ 2 ∈ G.ambientConnectedComponentOfOne := by
  obtain ⟨Φ, Ψ, h, h'⟩ := hG
  exact Subgroup.le_ambientConnectedComponentOfOne h'
    (sq_mem_ambientConnectedComponentOfOne_fixedInvertedUnits (h hu) hi)

end TauCeti
