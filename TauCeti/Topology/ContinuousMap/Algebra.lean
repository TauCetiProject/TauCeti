/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.RingTheory.LocalRing.Pullback
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Sets.Opens
import Mathlib.Algebra.GroupWithZero.Units.Lemmas

/-!
# Algebraic operations on continuous maps

When a bundled continuous map `f : C(X, M₀)` into a topological monoid with zero is a unit,
evaluating `f⁻¹ʳ` at `x : X` agrees with `(f x)⁻¹ʳ` (`ContinuousMap.ringInverse_apply`). Without
`IsUnit f`, `f⁻¹ʳ` vanishes globally even at points where `f x` is individually invertible.
A continuous map whose values are all non-zero-divisors of `M₀` is a non-zero-divisor of
`C(X, M₀)` (`ContinuousMap.mem_nonZeroDivisors_of_forall`).

Postcomposition `ContinuousLinearMap.compLeftContinuous` with a continuous linear map `L` sends `u`
to `x ↦ L (u x)` (`ContinuousLinearMap.compLeftContinuous_apply_apply`), and postcomposition
`RingHom.compLeftContinuous` with a continuous ring homomorphism is continuous
(`RingHom.continuous_compLeftContinuous`).

For a continuous map `f : s → X` on a subset `s` of a topological additive group, the
*displacement* `ContinuousMap.displacement f` is the continuous map `z ↦ z - f z`, whose zeros are
the fixed points of `f` (`ContinuousMap.preimage_displacement_zero`).

Precomposition `ContinuousMap.compRightAlgHom R A` with a composite `g ∘ f` is precomposition with
`g` followed by precomposition with `f` (`ContinuousMap.compRightAlgHom_comp`).
For continuous maps `i : C(S, X)` and `j : C(S, Y)`, a pair `(f, g)` of functions with values in a
topological algebra lies in the fibre product `AlgHom.pullback` of the restrictions
`ContinuousMap.compRightAlgHom R A i` and `ContinuousMap.compRightAlgHom R A j` exactly when
`f ∘ i = g ∘ j` (`ContinuousMap.mem_pullback_compRightAlgHom_iff`).

For a topological semiring `R`, not necessarily commutative or associative,
`ContinuousMap.constRingHom X R` is the ring homomorphism `R →+* C(X, R)` taking an element to the
constant function with that value. Evaluation at a point, `FunLike.evalRingHom`, is a left inverse
of it (`ContinuousMap.evalRingHom_comp_constRingHom`), and both are continuous.
Mathlib's `ContinuousMap.C` is the algebra map from a commutative semiring of scalars.

For any topological space `X` and topological ring `A`, the compact-open topology makes
`C(X, A)` a topological ring (`ContinuousMap.isTopologicalRing`). This allows nonunital and
nonassociative rings.

For a subring `S` of a possibly nonassociative topological ring `A`, maps into `S` form the subring
`⨅ x, S.comap (FunLike.evalRingHom C(X, A) x)`. When `X` is compact and `S` is open, this
subring is open (`IsOpen.iInf_comap_evalRingHom`).

Precomposition with a homeomorphism `f : X ≃ₜ Y` is an isomorphism of algebras
`C(Y, A) ≃ₐ[R] C(X, A)`
(`Homeomorph.compRightAlgEquiv`). Mathlib's `Homeomorph.compStarAlgEquiv'` is the version for star
algebras.
-/

public section

open Set TopologicalSpace
open scoped Ring nonZeroDivisors

namespace ContinuousMap

/-- Postcomposition with a continuous linear map is computed pointwise. -/
theorem _root_.ContinuousLinearMap.compLeftContinuous_apply_apply {R X M N : Type*} [Semiring R]
    [TopologicalSpace X] [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M] [Module R M]
    [ContinuousConstSMul R M] [AddCommMonoid N] [TopologicalSpace N] [ContinuousAdd N] [Module R N]
    [ContinuousConstSMul R N] (L : M →L[R] N) (u : C(X, M)) (x : X) :
    L.compLeftContinuous R X u x = L (u x) := (rfl)

/-- Postcomposition with a continuous ring homomorphism is continuous. -/
theorem _root_.RingHom.continuous_compLeftContinuous (X : Type*) {R S : Type*} [TopologicalSpace X]
    [TopologicalSpace R] [Semiring R] [IsTopologicalSemiring R] [TopologicalSpace S] [Semiring S]
    [IsTopologicalSemiring S] (f : R →+* S) (hf : Continuous f) :
    Continuous (f.compLeftContinuous X hf) :=
  continuous_postcomp ⟨f, hf⟩

/-- Evaluating `f⁻¹ʳ` at a point `x` gives `(f x)⁻¹ʳ` whenever `f : C(X, M₀)` is a unit. -/
theorem ringInverse_apply {X M₀ : Type*} [TopologicalSpace X] [MonoidWithZero M₀]
    [TopologicalSpace M₀] [ContinuousMul M₀] {f : C(X, M₀)} (hf : IsUnit f) (x : X) :
    f⁻¹ʳ x = (f x)⁻¹ʳ :=
  hf.map_ringInverse
    ((Pi.evalMonoidHom (fun _ ↦ M₀) x).comp (FunLike.coeMonoidHom C(X, M₀)))

/-- A continuous map whose values are all non-zero-divisors is a non-zero-divisor. -/
theorem mem_nonZeroDivisors_of_forall {X M₀ : Type*} [TopologicalSpace X] [MonoidWithZero M₀]
    [TopologicalSpace M₀] [ContinuousMul M₀] {g : C(X, M₀)} (hg : ∀ x, g x ∈ M₀⁰) :
    g ∈ C(X, M₀)⁰ := by
  simp only [mem_nonZeroDivisors_iff] at hg ⊢
  exact ⟨fun f hf ↦ ext fun x ↦ (hg x).1 _ (by simpa using DFunLike.congr_fun hf x),
    fun f hf ↦ ext fun x ↦ (hg x).2 _ (by simpa using DFunLike.congr_fun hf x)⟩

section Displacement

variable {X S : Type*} [TopologicalSpace X] [AddGroup X] [IsTopologicalAddGroup X] [SetLike S X]
  {s : S}

/-- The **displacement** of a continuous map `f : s → X` on a subset `s` of a topological additive
group: the map `z ↦ z - f z`, whose zeros are the fixed points of `f`
(`ContinuousMap.preimage_displacement_zero`). -/
def displacement (f : C(s, X)) : C(s, X) :=
  subtypeVal (s : Set X) - f

/-- The displacement of `f` sends `z` to `z - f z`. -/
@[simp]
theorem displacement_apply (f : C(s, X)) (z : s) : f.displacement z = z - f z :=
  (rfl)

/-- The zeros of the displacement `z ↦ z - f z` are the fixed points of `f`. -/
theorem preimage_displacement_zero (f : C(s, X)) : f.displacement ⁻¹' {0} = {z | f z = z} := by
  ext z
  rw [mem_preimage, mem_singleton_iff, displacement_apply, sub_eq_zero, mem_ofPred_eq]
  exact eq_comm

/-- The displacement of the restriction of `f : U → X` to an open subset `V ⊆ U` is the
restriction of the displacement of `f`. -/
@[simp]
theorem displacement_comp_inclusion {U V : Opens X} (hVU : V ≤ U) (f : C(U, X)) :
    (f.comp (inclusion hVU)).displacement = f.displacement.comp (inclusion hVU) := by
  ext z
  simp [inclusion]

end Displacement

/-- Precomposition with a composite is the composite of the precompositions, in the opposite
order. -/
theorem compRightAlgHom_comp (R A : Type*) {X Y Z : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [TopologicalSpace A] [IsTopologicalSemiring A] [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) :
    compRightAlgHom R A (g.comp f) = (compRightAlgHom R A f).comp (compRightAlgHom R A g) :=
  AlgHom.ext fun _ ↦ rfl

/-- A commutative square `i ∘ m = j ∘ g` of continuous maps gives a commutative square of
precompositions, as ring homomorphisms. -/
theorem toRingHom_compRightAlgHom_comp_eq (R A : Type*) {S X Y Z : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [TopologicalSpace A] [IsTopologicalSemiring A] [TopologicalSpace S]
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {m : C(S, X)} {g : C(S, Y)}
    {i : C(X, Z)} {j : C(Y, Z)} (h : i.comp m = j.comp g) :
    (compRightAlgHom R A m : C(X, A) →+* C(S, A)).comp (compRightAlgHom R A i : C(Z, A) →+* _) =
      (compRightAlgHom R A g : C(Y, A) →+* C(S, A)).comp
        (compRightAlgHom R A j : C(Z, A) →+* _) := by
  rw [← AlgHom.comp_toRingHom, ← AlgHom.comp_toRingHom, ← compRightAlgHom_comp,
    ← compRightAlgHom_comp, h]

/-- A pair of functions lies in the fibre product of the restrictions along `i : C(S, X)` and
`j : C(S, Y)` exactly when the two functions agree on `S`. -/
theorem mem_pullback_compRightAlgHom_iff {R A X Y S : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [TopologicalSpace A] [IsTopologicalSemiring A] [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace S] {i : C(S, X)} {j : C(S, Y)} {p : C(X, A) × C(Y, A)} :
    p ∈ AlgHom.pullback (compRightAlgHom R A i) (compRightAlgHom R A j) ↔
      ∀ s, p.1 (i s) = p.2 (j s) := by
  simp [ContinuousMap.ext_iff]

section ConstRingHom

variable (X R : Type*) [TopologicalSpace X] [NonAssocSemiring R] [TopologicalSpace R]
  [IsTopologicalSemiring R]

/-- The constant functions, as a ring homomorphism `R →+* C(X, R)`. -/
def constRingHom : R →+* C(X, R) where
  toFun := const X
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

variable {X R}

/-- The value of `constRingHom X R` at `r` is the constant function `r`. -/
@[simp]
theorem constRingHom_apply (r : R) : constRingHom X R r = const X r :=
  (rfl)

/-- Evaluation at a point is continuous, for the bundled ring homomorphism. -/
theorem continuous_evalRingHom (x : X) : Continuous (FunLike.evalRingHom C(X, R) x) :=
  continuous_eval_const x

/-- Evaluation at a point is a left inverse of the inclusion of the constant functions. -/
@[simp]
theorem evalRingHom_comp_constRingHom (x : X) :
    (FunLike.evalRingHom C(X, R) x).comp (constRingHom X R) = RingHom.id R :=
  RingHom.ext fun _ ↦ rfl

/-- The inclusion of the constant functions is continuous. -/
theorem continuous_constRingHom : Continuous (constRingHom X R) :=
  continuous_const'

end ConstRingHom

/-- For any space `X` and topological ring `A`, possibly nonunital and nonassociative,
`C(X, A)` is a topological ring in the compact-open topology. Mathlib supplies the additive
structure for any source. This instance adds continuity of multiplication.
For locally compact sources and associative ring targets, Mathlib’s instance takes priority. -/
instance (priority := 100) isTopologicalRing {X A : Type*} [TopologicalSpace X]
    [NonUnitalNonAssocRing A] [TopologicalSpace A] [IsTopologicalRing A] :
    IsTopologicalRing C(X, A) where
  -- The additive group of the target is regular, so pairing is continuous.
  continuous_mul :=
    (continuous_postcomp (⟨_, continuous_mul⟩ : C(A × A, A))).comp ContinuousMap.continuous_prodMk

section OpenSubring

variable {X A : Type*} [TopologicalSpace X] [NonAssocRing A] [TopologicalSpace A]
  [IsTopologicalRing A]

/-- For a compact source, continuous maps valued in an open subring form an open subring. -/
theorem _root_.IsOpen.iInf_comap_evalRingHom [CompactSpace X] {S : Subring A}
    (hS : IsOpen (S : Set A)) :
    IsOpen ((⨅ x, S.comap (FunLike.evalRingHom C(X, A) x) : Subring C(X, A)) :
      Set C(X, A)) := by
  convert isOpen_setOfPred_range_subset (X := X) hS using 1
  ext f
  simp only [SetLike.mem_coe, Subring.mem_iInf, Subring.mem_comap, FunLike.evalRingHom_apply,
    Set.mem_ofPred_eq, Set.range_subset_iff]

end OpenSubring

end ContinuousMap

section CompRight

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (R A : Type*) [CommSemiring R]
  [Semiring A] [Algebra R A] [TopologicalSpace A] [IsTopologicalSemiring A]

/-- Precomposition with a homeomorphism `f : X ≃ₜ Y`, as an isomorphism of the algebras of
continuous functions. This is `ContinuousMap.compRightAlgHom` for a homeomorphism. -/
def Homeomorph.compRightAlgEquiv (f : X ≃ₜ Y) : C(Y, A) ≃ₐ[R] C(X, A) :=
  .ofAlgHom (ContinuousMap.compRightAlgHom R A f.toContinuousMap)
    (ContinuousMap.compRightAlgHom R A f.symm.toContinuousMap)
    (by ext; simp) (by ext; simp)

/-- Precomposition with `f` sends `g` to `x ↦ g (f x)`. -/
@[simp]
theorem Homeomorph.compRightAlgEquiv_apply_apply (f : X ≃ₜ Y) (g : C(Y, A)) (x : X) :
    f.compRightAlgEquiv R A g x = g (f x) :=
  (rfl)

/-- The inverse of precomposition with `f` is precomposition with the inverse of `f`. -/
@[simp]
theorem Homeomorph.compRightAlgEquiv_symm (f : X ≃ₜ Y) :
    (f.compRightAlgEquiv R A).symm = f.symm.compRightAlgEquiv R A :=
  (rfl)

end CompRight
