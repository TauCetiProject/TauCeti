/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.WreathProduct.Monomial
public import TauCeti.Topology.Algebra.Group.WreathProduct.Basic
public import TauCeti.Topology.Algebra.Group.Quotient.Basic
public import TauCeti.Topology.Algebra.Group.TransversalWord
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Continuity of the monomial homomorphism

For an open subgroup the transversal-dependent monomial homomorphism is continuous in the
coordinate topology of the permutation wreath product when multiplication on the source is
separately continuous.
The finite-coordinate form is continuous after a chosen relabeling of the cosets by
`Fin U.index`.
If `U` has finite index, the kernel stays open after a homomorphism with open kernel is applied in
every coordinate (`Subgroup.isOpen_ker_map_comp_monomialHom`).
The public continuous maps are `Subgroup.monomialContinuousHom` and
`Subgroup.monomialFinContinuousHom`, used as `U.monomialContinuousHom hU s`.
-/

public section

namespace Subgroup

open TauCeti

universe u

variable {G : Type u} [Group G] (U : Subgroup G)

/-- The monomial homomorphism is continuous when `U` is open and multiplication on `G` is
separately continuous. -/
theorem continuous_monomialHom [TopologicalSpace G] [SeparatelyContinuousMul G]
    (hU : IsOpen (U : Set G)) (s : U.LeftTransversal) :
    Continuous (monomialHom U s) := by
  apply WreathProduct.continuous_iff.mpr
  constructor
  · intro x
    have h : Continuous (fun g : G =>
        (⟨lWord U (leftTransversalRep U s) x g,
          lWord_mem U (leftTransversalRep U s) (leftTransversalRep_mk U s) x g⟩ : U)) :=
      (continuous_lWord U (leftTransversalRep U s) hU x).subtype_mk _
    exact h.congr fun g => by
      apply Subtype.ext
      simp only [monomialHom_left, Subtype.coe_mk]
  · intro x
    exact (U.continuous_smul_const x).congr fun g =>
      (monomialHom_right U s g x).symm

/-- Let `U` be an open subgroup of finite index, and let `f : U →* D` have open kernel. Then the
composite of the monomial homomorphism with `f` in every coordinate has open kernel. -/
theorem isOpen_ker_map_comp_monomialHom [TopologicalSpace G] [SeparatelyContinuousMul G]
    [Finite (G ⧸ U)] (hU : IsOpen (U : Set G)) {D : Type*} [Group D] {f : U →* D}
    (hf : IsOpen (f.ker : Set U)) (s : U.LeftTransversal) :
    IsOpen (((WreathProduct.map f).comp (monomialHom U s)).ker : Set G) := by
  have h : (((WreathProduct.map f).comp (monomialHom U s)).ker : Set G) =
      ⋂ x, {g | (monomialHom U s g).left x ∈ f.ker} ∩ {g | g • x = x} := by
    ext g
    simp [SemidirectProduct.ext_iff, funext_iff, Equiv.ext_iff, forall_and]
  rw [h]
  have : DiscreteTopology (G ⧸ U) := QuotientGroup.discreteTopology hU
  exact isOpen_iInter_of_finite fun x ↦
    (hf.preimage ((WreathProduct.continuous_left x).comp (continuous_monomialHom U hU s))).inter
      ((isOpen_discrete {x}).preimage (U.continuous_smul_const x))

/-- The continuous monomial homomorphism for an open subgroup and a chosen transversal. -/
noncomputable def monomialContinuousHom [TopologicalSpace G] [SeparatelyContinuousMul G]
    (hU : IsOpen (U : Set G)) (s : U.LeftTransversal) :
    G →ₜ* WreathProduct U (G ⧸ U) :=
  ⟨monomialHom U s, continuous_monomialHom U hU s⟩

/-- The continuous monomial homomorphism has the same underlying homomorphism. -/
@[simp] theorem monomialContinuousHom_apply [TopologicalSpace G] [SeparatelyContinuousMul G]
    (hU : IsOpen (U : Set G)) (s : U.LeftTransversal) (g : G) :
    monomialContinuousHom U hU s g = monomialHom U s g := by
  rfl

section FiniteCoordinates

/-- The finite-coordinate monomial homomorphism is continuous for an open subgroup. -/
theorem continuous_monomialFinHom [TopologicalSpace G] [SeparatelyContinuousMul G]
    (hU : IsOpen (U : Set G)) (s : U.LeftTransversal)
    (e : G ⧸ U ≃ Fin U.index) :
    Continuous (monomialFinHom U s e) := by
  have : DiscreteTopology (G ⧸ U) := QuotientGroup.discreteTopology hU
  have h := (WreathProduct.continuous_congr
      e continuous_of_discreteTopology).comp (continuous_monomialHom U hU s)
  exact h.congr fun g => (monomialFinHom_apply U s e g).symm

/-- The finite-coordinate continuous monomial homomorphism for an open subgroup. -/
noncomputable def monomialFinContinuousHom [TopologicalSpace G] [SeparatelyContinuousMul G]
    (hU : IsOpen (U : Set G)) (s : U.LeftTransversal)
    (e : G ⧸ U ≃ Fin U.index) :
    G →ₜ* WreathProduct U (Fin U.index) :=
  ⟨monomialFinHom U s e, continuous_monomialFinHom U hU s e⟩

/-- The finite-coordinate continuous map has the finite-coordinate monomial homomorphism as
its underlying map. -/
@[simp] theorem monomialFinContinuousHom_apply [TopologicalSpace G] [SeparatelyContinuousMul G]
    (hU : IsOpen (U : Set G)) (s : U.LeftTransversal)
    (e : G ⧸ U ≃ Fin U.index) (g : G) :
    monomialFinContinuousHom U hU s e g = monomialFinHom U s e g := by
  rfl

end FiniteCoordinates

end Subgroup
