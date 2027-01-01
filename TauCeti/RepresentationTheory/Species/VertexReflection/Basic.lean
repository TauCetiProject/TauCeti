/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Species.Basic
public import TauCeti.RepresentationTheory.Species.Field
public import TauCeti.RepresentationTheory.Species.FiniteDualization

/-!
# Reflecting a species at a vertex

The reflection of a species `S` at a vertex `k` reverses all arrows at `k` and replaces their
bimodules by dual bimodules: an arrow `j → k` with bimodule `M` becomes an arrow `k → j` with the
right dual of `M`, and an arrow `k → j` becomes an arrow `j → k` with the left dual. The division
rings and the bimodules away from `k` stay the same. With this choice of duals, tensoring along a
reversed arrow is adjoint to tensoring along the original one.

A dual of a bimodule that is finite-dimensional on both sides may have infinite dimension on one
side. `TauCeti.Species.IsReflectableAt` is the condition that this does not happen for the arrows
at `k`. It holds if these arrows have finite dualization, and for species over a central field.

## Main definitions

* `TauCeti.Species.Bimodule`: a bimodule over two fixed division rings.
* `TauCeti.Species.IsReflectableAt`: finiteness of the duals of the arrows at a vertex.
* `TauCeti.Species.reflectAt`: the reflected species.
* `TauCeti.Species.reflectAtTensorIsoRightDual`, `TauCeti.Species.reflectAtTensorIsoLeftDual` and
  `TauCeti.Species.reflectAtTensorIsoOfNe`: the tensor functors of the reflected species.

## References

* P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite representation
  type*, LNM 832 (1980), §1, pp. 232–234 and §3, p. 236.
* S. Oppermann, *Auslander–Reiten theory of representation-directed Artinian rings*,
  Construction 5.6.
-/

public section

open CategoryTheory Limits

universe u v

namespace TauCeti.Species

/-- A bimodule with left scalars `E` and right scalars `D`. Fixing the two division rings makes
bimodules attached to the same pair of vertices comparable by equality. No finiteness is assumed,
since duals need not be finite-dimensional on both sides. -/
structure Bimodule (E D : Type u) [DivisionRing E] [DivisionRing D] where
  /-- The additive group of the bimodule. -/
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [leftModule : Module E carrier]
  [rightModule : Module Dᵐᵒᵖ carrier]
  [commute : SMulCommClass E Dᵐᵒᵖ carrier]

attribute [instance] Bimodule.addCommGroup Bimodule.leftModule Bimodule.rightModule
  Bimodule.commute

namespace Bimodule

variable {E D : Type u} [DivisionRing E] [DivisionRing D]

/-- The bimodule together with its two division rings. -/
abbrev toArrow (M : Bimodule E D) : Arrow.{u} where
  left := E
  right := D
  carrier := M.carrier

/-- The left dual `Hom_E(M, E)`. -/
abbrev leftDual (M : Bimodule E D) : Bimodule D E where
  carrier := M.toArrow.leftDual.carrier
  leftModule := M.toArrow.leftDual.leftModule
  rightModule := M.toArrow.leftDual.rightModule
  commute := M.toArrow.leftDual.commute

/-- The right dual `Hom_D(M, D)`. -/
abbrev rightDual (M : Bimodule E D) : Bimodule D E where
  carrier := M.toArrow.rightDual.carrier
  leftModule := M.toArrow.rightDual.leftModule
  rightModule := M.toArrow.rightDual.rightModule
  commute := M.toArrow.rightDual.commute

/-- Equal bimodules have isomorphic tensor functors. -/
noncomputable def tensorIsoOfEq {M N : Bimodule E D} (h : M = N) (hM : M.toArrow.FiniteLeft)
    (hN : N.toArrow.FiniteLeft) : M.toArrow.tensorFunctor hM ≅ N.toArrow.tensorFunctor hN :=
  eqToIso (by subst h; rfl)

end Bimodule

variable {ι : Type v} (S : Species.{u} ι)

/-- The bimodule of a species on the arrow from `i` to `j`. -/
abbrev bimodule (i j : ι) : Bimodule (S.D j) (S.D i) where
  carrier := S.M i j

/-- The species can be reflected at `k`: the duals that occur on the reversed arrows at `k` are
finite-dimensional on both sides. On one side this is automatic, and the fields ask for the
other. -/
structure IsReflectableAt (k : ι) : Prop where
  /-- The right duals of the arrows into `k` are finite-dimensional on the right. -/
  finiteRight_rightDual (i : ι) : (S.arrowAt i k).rightDual.FiniteRight
  /-- The left duals of the arrows out of `k` are finite-dimensional on the left. -/
  finiteLeft_leftDual (i : ι) : (S.arrowAt k i).leftDual.FiniteLeft

variable {S} in
/-- A species can be reflected at `k` if all arrows into and out of `k` have finite
dualization. -/
theorem isReflectableAt_of_hasFiniteDualization {k : ι}
    (hin : ∀ i, (S.arrowAt i k).HasFiniteDualization)
    (hout : ∀ i, (S.arrowAt k i).HasFiniteDualization) : S.IsReflectableAt k where
  finiteRight_rightDual i := (hin i).rightDual.finiteRight
  finiteLeft_leftDual i := (hout i).leftDual.finiteLeft

variable [DecidableEq ι]

/-- The bimodule from `i` to `j` after reflection at `k`. -/
@[expose, implicit_reducible]
def reflectBimodule (k i j : ι) : Bimodule (S.D j) (S.D i) :=
  if i = k then (S.bimodule j i).rightDual
  else if j = k then (S.bimodule j i).leftDual
  else S.bimodule i j

variable {S} {k : ι}

/-- The new bimodule on an arrow out of `k` is the right dual of the old one into `k`. -/
theorem reflectBimodule_left (j : ι) :
    S.reflectBimodule k k j = (S.bimodule j k).rightDual :=
  ite_eq_left rfl

/-- The new bimodule on an arrow into `k` is the left dual of the old one out of `k`. -/
theorem reflectBimodule_right {i : ι} (hi : i ≠ k) :
    S.reflectBimodule k i k = (S.bimodule k i).leftDual :=
  (ite_eq_right hi).trans (ite_eq_left rfl)

/-- Reflection at `k` does not change the bimodules between other vertices. -/
theorem reflectBimodule_of_ne {i j : ι} (hi : i ≠ k) (hj : j ≠ k) :
    S.reflectBimodule k i j = S.bimodule i j :=
  (ite_eq_right hi).trans (ite_eq_right hj)

/-- The bimodules of the reflection are finite-dimensional on the left. -/
theorem IsReflectableAt.finiteLeft_reflectBimodule (h : S.IsReflectableAt k) (i j : ι) :
    (S.reflectBimodule k i j).toArrow.FiniteLeft := by
  by_cases hi : i = k
  · subst i
    rw [reflectBimodule_left]
    exact (S.arrowAt j k).finiteLeft_rightDual_iff.mpr (S.finiteRight_arrowAt j k)
  by_cases hj : j = k
  · subst j
    rw [reflectBimodule_right hi]
    exact h.finiteLeft_leftDual i
  · rw [reflectBimodule_of_ne hi hj]
    exact S.finiteLeft_arrowAt i j

/-- The bimodules of the reflection are finite-dimensional on the right. -/
theorem IsReflectableAt.finiteRight_reflectBimodule (h : S.IsReflectableAt k) (i j : ι) :
    (S.reflectBimodule k i j).toArrow.FiniteRight := by
  by_cases hi : i = k
  · subst i
    rw [reflectBimodule_left]
    exact h.finiteRight_rightDual j
  by_cases hj : j = k
  · subst j
    rw [reflectBimodule_right hi]
    exact (S.arrowAt k i).finiteRight_leftDual_iff.mpr (S.finiteLeft_arrowAt k i)
  · rw [reflectBimodule_of_ne hi hj]
    exact S.finiteRight_arrowAt i j

variable (S k) in
/-- The reflection of a species at the vertex `k`. The arrows at `k` are reversed and carry dual
bimodules, and everything else is unchanged. The vertex rings compute, so that representations of
the two species have vertex spaces over the same division rings. -/
@[expose, implicit_reducible]
def reflectAt (h : S.IsReflectableAt k) : Species.{u} ι where
  D := S.D
  M i j := (S.reflectBimodule k i j).carrier
  finiteLeft i j := (Arrow.finiteLeft_def _).mp (h.finiteLeft_reflectBimodule i j)
  finiteRight i j := (Arrow.finiteRight_def _).mp (h.finiteRight_reflectBimodule i j)

variable (h : S.IsReflectableAt k)

/-- Out of `k`, the reflected species tensors with the right dual of the old bimodule into `k`. -/
noncomputable def reflectAtTensorIsoRightDual (j : ι) :
    (S.reflectAt k h).tensor k j ≅ (S.arrowAt j k).rightDual.tensorFunctor
      ((S.arrowAt j k).finiteLeft_rightDual_iff.mpr (S.finiteRight_arrowAt j k)) :=
  Bimodule.tensorIsoOfEq (reflectBimodule_left (S := S) j) _ _

/-- Into `k`, the reflected species tensors with the left dual of the old bimodule out of `k`. -/
noncomputable def reflectAtTensorIsoLeftDual {i : ι} (hi : i ≠ k) :
    (S.reflectAt k h).tensor i k ≅ (S.arrowAt k i).leftDual.tensorFunctor
      (h.finiteLeft_leftDual i) :=
  Bimodule.tensorIsoOfEq (reflectBimodule_right (S := S) hi) _ _

/-- Away from `k`, the reflected species has the same tensor functors. -/
noncomputable def reflectAtTensorIsoOfNe {i j : ι} (hi : i ≠ k) (hj : j ≠ k) :
    (S.reflectAt k h).tensor i j ≅ S.tensor i j :=
  Bimodule.tensorIsoOfEq (reflectBimodule_of_ne (S := S) hi hj) _ _

/-- Reflection turns a sink into a source. -/
theorem subsingleton_reflectAt_M_of_sink (hk : ∀ j, Subsingleton (S.M k j)) (i : ι) :
    Subsingleton ((S.reflectAt k h).M i k) := by
  have hi' := hk i
  suffices Subsingleton (S.reflectBimodule k i k).carrier from this
  by_cases hi : i = k
  · subst i
    rw [reflectBimodule_left]
    infer_instance
  · rw [reflectBimodule_right hi]
    infer_instance

/-- Reflection turns a source into a sink. -/
theorem subsingleton_reflectAt_M_of_source (hk : ∀ i, Subsingleton (S.M i k)) (j : ι) :
    Subsingleton ((S.reflectAt k h).M k j) := by
  have := hk j
  suffices Subsingleton (S.reflectBimodule k k j).carrier from this
  rw [reflectBimodule_left]
  infer_instance

end TauCeti.Species

namespace TauCeti.Species.Arrow

open MulOpposite

variable (K : Type*) [CommSemiring K] (X : Arrow.{u}) [Algebra K X.left] [Algebra K X.right]
  [Module K X.carrier] [IsScalarTower K X.left X.carrier] [IsScalarTower K X.rightᵐᵒᵖ X.carrier]

/-- Suppose that `K` is central in both endpoint rings and acts in the same way through
both. If the source ring is finite over `K`, then the right dual of a right-finite arrow is finite
on both sides. This is its right finiteness. -/
theorem finiteRight_rightDual_of_central [Module.Finite K X.right] (h : X.FiniteRight) :
    X.rightDual.FiniteRight := by
  let := X.rightDual.rightModule
  have : Module.Finite X.right (X.carrier →ₗ[X.rightᵐᵒᵖ] X.right) :=
    X.rightDual.finiteLeft_def.mp (X.finiteLeft_rightDual_iff.mpr h)
  have : Module.Finite K (X.carrier →ₗ[X.rightᵐᵒᵖ] X.right) := Module.Finite.trans X.right _
  have : IsScalarTower K X.leftᵐᵒᵖ (X.carrier →ₗ[X.rightᵐᵒᵖ] X.right) :=
    .of_algebraMap_smul fun c ψ ↦ LinearMap.ext fun x ↦ by
      rw [algebraMap_apply, X.rightDual_op_smul_apply, algebraMap_smul, LinearMap.smul_apply,
        ← algebraMap_smul X.rightᵐᵒᵖ c x, map_smul, algebraMap_apply, op_smul_eq_mul,
        ← Algebra.commutes, Algebra.smul_def]
  exact X.rightDual.finiteRight_def.mpr
    (Module.Finite.of_restrictScalars_finite K X.leftᵐᵒᵖ (X.carrier →ₗ[X.rightᵐᵒᵖ] X.right))

/-- Suppose that `K` is central in both endpoint rings and acts in the same way through
both. If the target ring is finite over `K`, then the left dual of a left-finite arrow is finite
on both sides. This is its left finiteness. -/
theorem finiteLeft_leftDual_of_central [Module.Finite K X.left] (h : X.FiniteLeft) :
    X.leftDual.FiniteLeft := by
  let := X.leftDual.leftModule
  have : Module.Finite X.leftᵐᵒᵖ (Module.Dual X.left X.carrier) :=
    X.leftDual.finiteRight_def.mp (X.finiteRight_leftDual_iff.mpr h)
  have : Module.Finite K (Module.Dual X.left X.carrier) := Module.Finite.trans X.leftᵐᵒᵖ _
  have : IsScalarTower K X.right (Module.Dual X.left X.carrier) :=
    .of_algebraMap_smul fun c φ ↦ LinearMap.ext fun x ↦ by
      rw [OppositeDual.homModule_smul_apply, ← algebraMap_apply, algebraMap_smul,
        LinearMap.smul_apply, ← algebraMap_smul X.left c x, map_smul, smul_eq_mul, Algebra.smul_def]
  exact X.leftDual.finiteLeft_def.mpr
    (Module.Finite.of_restrictScalars_finite K X.right (Module.Dual X.left X.carrier))

end TauCeti.Species.Arrow

/-- A species over a central field can be reflected at every vertex. -/
theorem TauCeti.FieldSpecies.isReflectableAt {K : Type*} {ι : Type*} [Field K]
    (S : TauCeti.FieldSpecies K ι) (k : ι) : S.IsReflectableAt k where
  finiteRight_rightDual i :=
    (S.arrowAt i k).finiteRight_rightDual_of_central K (S.finiteRight_arrowAt i k)
  finiteLeft_leftDual i :=
    (S.arrowAt k i).finiteLeft_leftDual_of_central K (S.finiteLeft_arrowAt k i)
