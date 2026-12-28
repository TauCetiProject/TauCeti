/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Map
public import Mathlib.Topology.Algebra.IsOpenUnits
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.Algebra.Ring.Idempotent.Pair

/-!
# Homotopy invariance of idempotent matrices

Let `B` be a topological ring whose matrix rings have open units, for instance a complete normed
ring (`Matrix.instIsOpenUnitsOfCompleteSpace`) or a commutative topological ring with open units
(`Matrix.instIsOpenUnits`). Two idempotent matrices `p` and `q` over `B` that are close to each
other are conjugate: their intertwiner `q * p + (1 - q) * (1 - p)` carries `p` to `q`
(`IsIdempotentElem.intertwiner_mul`), and it is invertible because it is close to `1`. So the class
of an idempotent matrix is locally constant along a continuous family, and it is constant when the
parameter space is preconnected (`Continuous.idempotentEquivalent`).

A family `φ_t : A → B` of ring homomorphisms which is pointwise continuous in `t` carries an
idempotent matrix over `A` to a continuous family of idempotent matrices over `B`. Hence all the
`φ_t` induce the same homomorphism on the monoid of idempotent matrices
(`TauCeti.IdempotentMonoid.map_eq_of_continuous`) and on algebraic `K₀`
(`TauCeti.KZero.map_eq_of_continuous`).

For projections over C⋆-algebras and star homomorphisms, see
`TauCeti.Analysis.CStarAlgebra.Projection.KZero.Homotopy`.

## Main results

* `Continuous.idempotentEquivalent`: the values of a continuous family of idempotent matrices,
  parametrized by a preconnected space, are equivalent.
* `TauCeti.IdempotentMonoid.map_eq_of_continuous`, `TauCeti.KZero.map_eq_of_continuous`: homotopic
  ring homomorphisms induce the same homomorphism on classes of idempotent matrices and on `K₀`.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Springer, Chapter I, §4.6, for the
  intertwiner of two idempotents.
-/

public section

open Matrix TauCeti Topology

universe u

variable {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]

/-- **Homotopic idempotent matrices are equivalent.** If the units of the matrix ring are open, the
values of a continuous family of idempotent matrices, parametrized by a preconnected space, are
equivalent idempotents. -/
theorem Continuous.idempotentEquivalent {B : Type*} [Ring B] [TopologicalSpace B]
    [IsTopologicalRing B] {n : Type*} [Fintype n] [DecidableEq n] [IsOpenUnits (Matrix n n B)]
    {e : X → Matrix n n B} (he : Continuous e) (hidem : ∀ x, IsIdempotentElem (e x)) (x y : X) :
    IdempotentEquivalent (e x) (e y) := by
  suffices IsLocallyConstant fun x ↦ IdempotentMonoid.mk (e x) (hidem x) from
    (IdempotentMonoid.mk_eq_mk_iff _ _).1 (this.apply_eq_of_preconnectedSpace x y)
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x ↦ ?_
  have hc : Continuous fun y ↦ intertwiner (e x) (e y) := by
    simp only [intertwiner_def]
    fun_prop
  -- Near `x` the intertwiner of `e x` and `e y` is a unit `u`, which conjugates `e x` to `e y`.
  filter_upwards [hc.continuousAt.eventually_mem
    (IsOpenUnits.isOpenEmbedding_unitsVal.isOpen_range.mem_nhds
      (hidem x).isUnit_intertwiner_self)] with y ⟨u, hu⟩
  have h : e y = u * e x * u⁻¹ := by
    rw [hu, (hidem x).intertwiner_mul (hidem y), ← hu, Units.mul_inv_cancel_right]
  exact IdempotentMonoid.mk_eq_mk (h ▸ (idempotentEquivalent_conj (hidem x) u).symm)

namespace TauCeti

/-- **Homotopy invariance on classes of idempotent matrices.** The members of a pointwise continuous
family `φ` of ring homomorphisms, indexed by a preconnected space, induce the same homomorphism of
monoids of idempotent matrices, if the matrix rings of the target have open units. -/
theorem IdempotentMonoid.map_eq_of_continuous {A B : Type*} [NonUnitalSemiring A] [Ring B]
    [TopologicalSpace B] [IsTopologicalRing B] [∀ n, IsOpenUnits (Matrix (Fin n) (Fin n) B)]
    {φ : X → A →ₙ+* B} (hφ : ∀ a, Continuous fun t ↦ φ t a) (x y : X) :
    map (φ x) = map (φ y) := by
  ext n e he
  rw [map_mk, map_mk]
  exact mk_eq_mk (Continuous.idempotentEquivalent (e := fun t ↦ e.map (φ t))
    (continuous_matrix fun i j ↦ hφ (e i j)) (fun t ↦ he.matrix_map (φ t)) x y)

/-- **Homotopy invariance of `K₀`.** The members of a pointwise continuous family `φ` of ring
homomorphisms, indexed by a preconnected space, induce the same homomorphism on algebraic `K₀`, if
the matrix rings of the target have open units. -/
theorem KZero.map_eq_of_continuous {A B : Type u} [Ring A] [Ring B] [TopologicalSpace B]
    [IsTopologicalRing B] [∀ n, IsOpenUnits (Matrix (Fin n) (Fin n) B)] {φ : X → A →+* B}
    (hφ : ∀ a, Continuous fun t ↦ φ t a) (x y : X) : KZero.map (φ x) = KZero.map (φ y) := by
  refine AddMonoidHom.ext fun z ↦ ?_
  obtain ⟨a, b, rfl⟩ := IdempotentMonoid.exists_eq_toKZero_sub_toKZero z
  have h := IdempotentMonoid.map_eq_of_continuous (φ := fun t ↦ (φ t).toNonUnitalRingHom) hφ x y
  simp only [map_sub, map_toKZero, h]

end TauCeti
