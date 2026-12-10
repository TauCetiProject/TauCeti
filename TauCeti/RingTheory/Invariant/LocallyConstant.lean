/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Monoid.Defs
public import TauCeti.RingTheory.Invariant.Free
public import TauCeti.Topology.LocallyConstant.Algebra

import TauCeti.Topology.Algebra.GroupAction.Discrete

/-!
# The Galois map with locally constant values

Let a topological group `G` act on a commutative `R`-algebra `A` by `R`-algebra automorphisms,
and suppose that every element of `A` has an open stabiliser, as for the continuous action of a
profinite Galois group on a discrete ring. Then every orbit map `g ↦ g • b` is locally constant,
and the Galois map `A ⊗[R] A → (G → A)`, `a ⊗ b ↦ (g ↦ a * g • b)`
(`TauCeti.MulSemiringAction.tensorToPi`), takes values in the locally constant functions. This
file packages the orbit map and the Galois map with these values. For infinite Galois groups the
locally constant functions, not all functions, are the right target: for the colimit of a tower of
finite étale torsors, the Galois map is an isomorphism onto them.

## Main definitions

* `TauCeti.MulSemiringAction.orbitAlgHom R A G h`: the `R`-algebra map
  `A →ₐ[R] LocallyConstant G A`, `b ↦ (g ↦ g • b)`.
* `TauCeti.MulSemiringAction.tensorToLocallyConstant R A G h`: the `A`-algebra map
  `A ⊗[R] A →ₐ[A] LocallyConstant G A`, `a ⊗ b ↦ (g ↦ a * g • b)`.

## Main results

* `TauCeti.MulSemiringAction.tensorToLocallyConstant_apply`: as functions on `G`, its values are
  those of `TauCeti.MulSemiringAction.tensorToPi`.
-/

public section

open TensorProduct

namespace TauCeti.MulSemiringAction

variable (R A G : Type*) [CommSemiring R] [CommSemiring A] [Algebra R A] [Group G]
  [TopologicalSpace G] [SeparatelyContinuousMul G] [MulSemiringAction G A] [SMulCommClass G R A]
  (h : ∀ b : A, IsOpen (MulAction.stabilizer G b : Set G))

/-- The orbit map `A → LocallyConstant G A`, `b ↦ (g ↦ g • b)`, of an action by `R`-algebra
automorphisms with open stabilisers, as an `R`-algebra map. -/
noncomputable def orbitAlgHom : A →ₐ[R] LocallyConstant G A where
  toFun b := ⟨fun g ↦ g • b, isLocallyConstant_smul_of_isOpen_stabilizer (h b)⟩
  map_one' := LocallyConstant.ext fun g ↦ smul_one g
  map_mul' b c := LocallyConstant.ext fun g ↦ smul_mul' g b c
  map_zero' := LocallyConstant.ext fun g ↦ smul_zero g
  map_add' b c := LocallyConstant.ext fun g ↦ smul_add g b c
  commutes' r := LocallyConstant.ext fun g ↦ smul_algebraMap g r

/-- The Galois map `A ⊗[R] A → LocallyConstant G A`, `a ⊗ b ↦ (g ↦ a * g • b)`, of an action by
`R`-algebra automorphisms with open stabilisers, as an `A`-algebra map through the left factor. As
functions on `G`, its values are those of `TauCeti.MulSemiringAction.tensorToPi`
(`tensorToLocallyConstant_apply`). -/
noncomputable def tensorToLocallyConstant : A ⊗[R] A →ₐ[A] LocallyConstant G A :=
  Algebra.TensorProduct.lift (LocallyConstant.constₐ A) (orbitAlgHom R A G h) fun _ _ ↦ .all _ _

variable {R A G h}

/-- The orbit map sends `b` to the function `g ↦ g • b`. -/
@[simp]
theorem orbitAlgHom_apply (b : A) (g : G) : orbitAlgHom R A G h b g = g • b :=
  (rfl)

/-- The locally constant Galois map sends `a ⊗ b` to the function `g ↦ a * g • b`. -/
@[simp]
theorem tensorToLocallyConstant_tmul (a b : A) (g : G) :
    tensorToLocallyConstant R A G h (a ⊗ₜ b) g = a * g • b := by
  rw [tensorToLocallyConstant, Algebra.TensorProduct.lift_tmul, LocallyConstant.mul_apply,
    LocallyConstant.constₐ_apply_apply, orbitAlgHom_apply]

/-- As functions on `G`, the values of the locally constant Galois map are those of
`TauCeti.MulSemiringAction.tensorToPi`. -/
theorem tensorToLocallyConstant_apply (x : A ⊗[R] A) (g : G) :
    tensorToLocallyConstant R A G h x g = tensorToPi R A G x g := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp
  | add x x' hx hx' => simp [hx, hx']

end TauCeti.MulSemiringAction
