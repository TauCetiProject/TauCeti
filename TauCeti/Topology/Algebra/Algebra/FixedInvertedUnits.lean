/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.Topology.Algebra.Group.Connected
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Algebra.Algebra.Spectrum
import TauCeti.Topology.Algebra.Algebra.Basic

/-!
# Units fixed by endomorphisms and inverted by anti-endomorphisms

Let `A` be an algebra over a commutative ring `k`, let `Φ` be a set of algebra endomorphisms of `A`
and let `Ψ` be a set of algebra anti-endomorphisms of `A`, written as homomorphisms
`A →ₐ[k] Aᵐᵒᵖ`. The units `u` of `A` with `φ u = u` for all `φ ∈ Φ` and `ψ u = u⁻¹` for all
`ψ ∈ Ψ` form a subgroup of `Aˣ`. For a matrix algebra and the adjoint anti-involution
`a ↦ J aᵀ J⁻¹` of a bilinear form this is the isometry group of the form; adding the inner
automorphisms by a set of units to `Φ` gives the centralizer of that set in the isometry group.

The main result is that over `ℂ`, if `A` is finite-dimensional, the square of every element of this
group lies in its identity component. For `z : ℂ` put `u_z = 1 + z (u - 1)` and
`v_z = 1 + z (u⁻¹ - 1)`. An endomorphism that fixes `u` fixes `u_z` and `v_z`, and an
anti-endomorphism that inverts `u` exchanges them. So `u_z v_z⁻¹` lies in the group whenever `u_z`
and `v_z` are invertible. It is `1` at `z = 0` and `u²` at `z = 1`, and only finitely many `z` are
excluded, since `u` has finite spectrum, so that the remaining ones form a connected subset of `ℂ`.
No decomposition of `A` is used.

## Main definitions

* `TauCeti.fixedInvertedUnits`: the group of units fixed by `Φ` and inverted by `Ψ`.
* `Subgroup.IsClassical`: a group of units of a complex algebra is of classical type if it lies
  between a group of fixed and inverted units and its identity component. This includes the special
  orthogonal groups, which in general are not themselves of the form `fixedInvertedUnits Φ Ψ`.

## Main results

* `TauCeti.mul_inv_mem_fixedInvertedUnits`: the element `u_z v_z⁻¹` lies in the group.
* `TauCeti.sq_mem_ambientConnectedComponentOfOne_fixedInvertedUnits`: the square of an element of
  the group that is algebraic over `ℂ` lies in the identity component.
* `Subgroup.IsClassical.sq_mem_ambientConnectedComponentOfOne`: the same for groups of classical
  type, if `A` is algebraic over `ℂ`, for instance finite-dimensional.
-/

public section

open MulOpposite

namespace TauCeti

section Algebraic

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-- The units `u` of an algebra with `φ u = u` for every endomorphism `φ ∈ Φ` and `ψ u = u⁻¹` for
every anti-endomorphism `ψ ∈ Ψ`. -/
def fixedInvertedUnits (Φ : Set (A →ₐ[k] A)) (Ψ : Set (A →ₐ[k] Aᵐᵒᵖ)) : Subgroup Aˣ where
  carrier := {u | (∀ φ ∈ Φ, φ u = u) ∧ ∀ ψ ∈ Ψ, ψ u = op (↑u⁻¹ : A)}
  one_mem' := by simp
  mul_mem' {u v} hu hv := by
    refine ⟨fun φ hφ ↦ ?_, fun ψ hψ ↦ ?_⟩
    · rw [Units.val_mul, map_mul, hu.1 φ hφ, hv.1 φ hφ]
    · rw [Units.val_mul, map_mul, hu.2 ψ hψ, hv.2 ψ hψ, mul_inv_rev, Units.val_mul, op_mul]
  inv_mem' {u} hu := by
    refine ⟨fun φ hφ ↦ ?_, fun ψ hψ ↦ ?_⟩
    · have h : Units.map (φ : A →* A) u = u := Units.ext (hu.1 φ hφ)
      simpa using congrArg (fun v : Aˣ ↦ (↑v⁻¹ : A)) h
    · have h : Units.map (ψ : A →* Aᵐᵒᵖ) u = Units.opEquiv.symm (op u⁻¹) :=
        Units.ext (hu.2 ψ hψ)
      simpa using congrArg (fun v : Aᵐᵒᵖˣ ↦ (↑v⁻¹ : Aᵐᵒᵖ)) h

variable {Φ Φ' : Set (A →ₐ[k] A)} {Ψ Ψ' : Set (A →ₐ[k] Aᵐᵒᵖ)} {u : Aˣ}

@[simp]
theorem mem_fixedInvertedUnits :
    u ∈ fixedInvertedUnits Φ Ψ ↔ (∀ φ ∈ Φ, φ u = u) ∧ ∀ ψ ∈ Ψ, ψ u = op (↑u⁻¹ : A) :=
  Iff.rfl

/-- Imposing more equations gives a smaller group. -/
theorem fixedInvertedUnits_anti (hΦ : Φ ⊆ Φ') (hΨ : Ψ ⊆ Ψ') :
    fixedInvertedUnits Φ' Ψ' ≤ fixedInvertedUnits Φ Ψ :=
  fun _ hu ↦ ⟨fun φ hφ ↦ hu.1 φ (hΦ hφ), fun ψ hψ ↦ hu.2 ψ (hΨ hψ)⟩

/-- If `u` is fixed by `Φ` and inverted by `Ψ`, so is `p * q⁻¹`, where `p = 1 + z (u - 1)` and
`q = 1 + z (u⁻¹ - 1)` are assumed to be units. -/
theorem mul_inv_mem_fixedInvertedUnits (hu : u ∈ fixedInvertedUnits Φ Ψ) {z : k} {p q : Aˣ}
    (hp : (p : A) = 1 + z • ((u : A) - 1)) (hq : (q : A) = 1 + z • ((↑u⁻¹ : A) - 1)) :
    p * q⁻¹ ∈ fixedInvertedUnits Φ Ψ := by
  have hu' := inv_mem hu
  have hpq : Commute q p := Units.ext <| by
    rw [Units.val_mul, Units.val_mul, hp, hq]
    have h : Commute (↑u⁻¹ : A) (u : A) := by simp [Commute, SemiconjBy]
    exact Commute.add_left (.one_left _) <| .add_right (.one_right _) <| .smul_left (.smul_right
      (.sub_left (.sub_right h (.one_right _)) (.one_left _)) z) z
  refine ⟨fun φ hφ ↦ ?_, fun ψ hψ ↦ ?_⟩
  · have hp' : Units.map (φ : A →* A) p = p := Units.ext <| by simp [hp, hu.1 φ hφ]
    have hq' : Units.map (φ : A →* A) q = q := Units.ext <| by simp [hq, hu'.1 φ hφ]
    have h : Units.map (φ : A →* A) (p * q⁻¹) = p * q⁻¹ := by rw [map_mul, map_inv, hp', hq']
    simpa using congrArg Units.val h
  · have hp' : Units.map (ψ : A →* Aᵐᵒᵖ) p = Units.opEquiv.symm (op q) := Units.ext <| by
      simp [hp, hq, hu.2 ψ hψ]
    have hq' : Units.map (ψ : A →* Aᵐᵒᵖ) q = Units.opEquiv.symm (op p) := Units.ext <| by
      simp [hp, hq, hu'.2 ψ hψ]
    have h : Units.map (ψ : A →* Aᵐᵒᵖ) (p * q⁻¹) = Units.opEquiv.symm (op (p * q⁻¹)⁻¹) := by
      rw [map_mul, map_inv, hp', hq', ← map_inv, ← map_mul, ← op_inv, ← op_mul, mul_inv_rev,
        inv_inv, hpq.inv_right.eq]
    simpa only [Units.coe_map, MonoidHom.coe_ofClass, Units.coe_opEquiv_symm, unop_op] using
      congrArg Units.val h

end Algebraic

section Complex

variable {A : Type*} [Ring A] [Algebra ℂ A] [TopologicalSpace A] [IsTopologicalRing A]
  {Φ : Set (A →ₐ[ℂ] A)} {Ψ : Set (A →ₐ[ℂ] Aᵐᵒᵖ)} {u : Aˣ}

/-- In a complex topological algebra, let `u` be a unit that is algebraic over `ℂ`, fixed by the
endomorphisms in `Φ` and inverted by the anti-endomorphisms in `Ψ`. Then `u ^ 2` lies in the
identity component of the group of all such units. -/
theorem sq_mem_ambientConnectedComponentOfOne_fixedInvertedUnits [ContinuousSMul ℂ A]
    (hu : u ∈ fixedInvertedUnits Φ Ψ) (hi : IsIntegral ℂ (u : A)) :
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
    mul_inv_mem_fixedInvertedUnits hu (z := (z : ℂ)) (hT1 z).unit_spec <| by
      simp [add_mul, sub_mul, sub_smul, smul_sub]
      abel
  have h0 : (0 : ℂ) ∈ Tᶜ := by simp [T, S]
  have h1 : (1 : ℂ) ∈ Tᶜ := by simp [T, S]
  convert Subgroup.mem_ambientConnectedComponentOfOne_of_continuous hcont hmem
    (x₀ := ⟨0, h0⟩) (by ext; simp) ⟨1, h1⟩ using 1
  ext
  simp [sq]

/-- A group `G` of units of a complex algebra is of **classical type** if it lies between the group
of units fixed by some endomorphisms and inverted by some anti-endomorphisms
(`TauCeti.fixedInvertedUnits`) and the identity component of that group. The general linear,
orthogonal, special orthogonal and symplectic groups are examples. -/
def _root_.Subgroup.IsClassical (G : Subgroup Aˣ) : Prop :=
  ∃ (Φ : Set (A →ₐ[ℂ] A)) (Ψ : Set (A →ₐ[ℂ] Aᵐᵒᵖ)),
    G ≤ fixedInvertedUnits Φ Ψ ∧ (fixedInvertedUnits Φ Ψ).ambientConnectedComponentOfOne ≤ G

theorem _root_.Subgroup.isClassical_iff {G : Subgroup Aˣ} :
    G.IsClassical ↔ ∃ (Φ : Set (A →ₐ[ℂ] A)) (Ψ : Set (A →ₐ[ℂ] Aᵐᵒᵖ)),
      G ≤ fixedInvertedUnits Φ Ψ ∧ (fixedInvertedUnits Φ Ψ).ambientConnectedComponentOfOne ≤ G :=
  Iff.rfl

/-- The group of units fixed by `Φ` and inverted by `Ψ` is of classical type. -/
theorem isClassical_fixedInvertedUnits (Φ : Set (A →ₐ[ℂ] A)) (Ψ : Set (A →ₐ[ℂ] Aᵐᵒᵖ)) :
    (fixedInvertedUnits Φ Ψ).IsClassical :=
  ⟨Φ, Ψ, le_rfl, Subgroup.ambientConnectedComponentOfOne_le _⟩

/-- The group of all units is of classical type. -/
theorem _root_.Subgroup.isClassical_top : (⊤ : Subgroup Aˣ).IsClassical :=
  ⟨∅, ∅, fun _ _ ↦ by simp, le_top⟩

/-- In a complex topological algebra all of whose elements are algebraic, for instance a
finite-dimensional one, the square of every element of a group of units of classical type lies in
the identity component of the group. -/
theorem _root_.Subgroup.IsClassical.sq_mem_ambientConnectedComponentOfOne [ContinuousSMul ℂ A]
    [Algebra.IsIntegral ℂ A] {G : Subgroup Aˣ} (hG : G.IsClassical)
    (hu : u ∈ G) : u ^ 2 ∈ G.ambientConnectedComponentOfOne := by
  obtain ⟨Φ, Ψ, h, h'⟩ := hG
  exact Subgroup.le_ambientConnectedComponentOfOne h'
    (sq_mem_ambientConnectedComponentOfOne_fixedInvertedUnits (h hu)
      (Algebra.IsIntegral.isIntegral _))

end Complex

end TauCeti
