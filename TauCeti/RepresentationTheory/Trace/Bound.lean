/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Topology.Algebra.Group.Defs
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.Topology.Algebra.Module.OpenIdeal

/-!
# Open-ideal membership from trace bounds on finite modules of matrices

Let `O` be a commutative ring with a compact topology and continuous subtraction, `G` an indexing
type, `K` a normed `O`-algebra with continuous `O`-action, and `R : G → Matrix m m K` a family of
matrices whose trace form is non-degenerate on `Submodule.span O (Set.range R)` (or on
`Submodule.span K (Set.range R)`). For any finite `O`-module `T` equipped with an injective
`O`-linear map `u : T →ₗ[O] Matrix m m K` whose range lies in the corresponding span, applying
`LinearMap.exists_pos_mem_smul_top_of_forall_norm_le` to `t ↦ (g ↦ (u t * R g).trace)` shows that
uniformly small traces force `t ∈ I • ⊤` for every open ideal `I` of `O` (and `∃ s : T, a • s = t`
for every open principal ideal `Ideal.span {a}`).

## Main results

* `TauCeti.RepresentationTheory.exists_pos_mem_smul_top_of_forall_norm_trace_le`: uniform trace
  bound forcing `t ∈ I • ⊤` for an injective `O`-linear map `u : T →ₗ[O] Matrix m m K` with image
  in `Submodule.span O (Set.range R)`.
* `TauCeti.RepresentationTheory.exists_pos_mem_smul_top_of_forall_norm_trace_le_of_span`: the same
  with trace non-degeneracy and image containment assumed on `Submodule.span K (Set.range R)`.
* `TauCeti.RepresentationTheory.exists_pos_exists_smul_eq_of_forall_norm_trace_le`: principal-ideal
  specialization giving `∃ s : T, a • s = t` whenever `Ideal.span {a}` is open in `O`.
* `TauCeti.RepresentationTheory.exists_pos_mem_smul_top_of_forall_norm_trace_le_of_monoidAlgebra`:
  corollary for a finite quotient `q : MonoidAlgebra O G →ₐ[O] T` factoring a matrix
  representation `R : G →* Matrix m m K` through an injective `u : T →ₐ[O] Matrix m m K`.

## Attribution

Adapted and generalized from `New.Period.exists_pos_mem_pow_of_norm_trace_le` in
`src/Lib/PadicHodge/Limit/CrystallineLimit.lean` of `grh-lean`
(<https://github.com/lsernau/grh-lean> at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace TauCeti.RepresentationTheory

section Helpers

variable {O G K m T : Type*} [CommRing O] [Ring K] [Algebra O K]
  [Fintype m] [AddCommGroup T] [Module O T]

private def traceEval (R : G → Matrix m m K) (u : T →ₗ[O] Matrix m m K) : T →ₗ[O] G → K where
  toFun t g := (u t * R g).trace
  map_add' t₁ t₂ := by ext g; simp [add_mul]
  map_smul' r t := by ext g; simp

private lemma traceEval_ker {S : Set (Matrix m m K)} {R : G → Matrix m m K}
    {u : T →ₗ[O] Matrix m m K}
    (hR_nondeg : ∀ x ∈ S, (∀ g : G, (x * R g).trace = 0) → x = 0)
    (hu : Function.Injective u)
    (hrange : ∀ t : T, u t ∈ S) :
    ∀ t : T, (∀ g : G, traceEval R u t g = 0) → t = 0 :=
  fun t ht ↦ hu (by simpa using hR_nondeg (u t) (hrange t) ht)

end Helpers

section TraceBound

variable {O G K m T : Type*} [CommRing O] [TopologicalSpace O] [CompactSpace O] [ContinuousSub O]
  [NormedRing K] [Algebra O K] [ContinuousSMul O K]
  [Fintype m]
  [AddCommGroup T] [Module O T] [Module.Finite O T]

/-- For a finite `O`-module `T`, a family of matrices `R : G → Matrix m m K` whose trace form is
non-degenerate on `Submodule.span O (Set.range R)`, and an injective `O`-linear map
`u : T →ₗ[O] Matrix m m K` with image in `Submodule.span O (Set.range R)`, every open ideal
`I : Ideal O` admits `ε > 0` such that `‖(u t * R g).trace‖ ≤ ε` for all `g : G` implies
`t ∈ I • ⊤`. -/
theorem exists_pos_mem_smul_top_of_forall_norm_trace_le
    {R : G → Matrix m m K} {u : T →ₗ[O] Matrix m m K}
    (hR_nondeg : ∀ x ∈ Submodule.span O (Set.range R), (∀ g : G, (x * R g).trace = 0) → x = 0)
    (hu : Function.Injective u)
    (hrange : ∀ t : T, u t ∈ Submodule.span O (Set.range R))
    {I : Ideal O} (hI : IsOpen (I : Set O)) :
    ∃ ε > (0 : ℝ), ∀ t : T, (∀ g : G, ‖(u t * R g).trace‖ ≤ ε) →
      t ∈ I • (⊤ : Submodule O T) :=
  (traceEval R u).exists_pos_mem_smul_top_of_forall_norm_le
    (traceEval_ker (S := Submodule.span O (Set.range R)) hR_nondeg hu hrange) hI

/-- Variant of `exists_pos_mem_smul_top_of_forall_norm_trace_le` with trace non-degeneracy and
image containment assumed on `Submodule.span K (Set.range R)`. -/
theorem exists_pos_mem_smul_top_of_forall_norm_trace_le_of_span
    {R : G → Matrix m m K} {u : T →ₗ[O] Matrix m m K}
    (hR_nondeg : ∀ x ∈ Submodule.span K (Set.range R), (∀ g : G, (x * R g).trace = 0) → x = 0)
    (hu : Function.Injective u)
    (hrange : ∀ t : T, u t ∈ Submodule.span K (Set.range R))
    {I : Ideal O} (hI : IsOpen (I : Set O)) :
    ∃ ε > (0 : ℝ), ∀ t : T, (∀ g : G, ‖(u t * R g).trace‖ ≤ ε) →
      t ∈ I • (⊤ : Submodule O T) :=
  (traceEval R u).exists_pos_mem_smul_top_of_forall_norm_le
    (traceEval_ker (S := Submodule.span K (Set.range R)) hR_nondeg hu hrange) hI

/-- Principal-ideal specialization of `exists_pos_mem_smul_top_of_forall_norm_trace_le`: when
`Ideal.span {a}` is open in `O`, uniformly small traces force divisibility by `a` in `T`. -/
theorem exists_pos_exists_smul_eq_of_forall_norm_trace_le
    {R : G → Matrix m m K} {u : T →ₗ[O] Matrix m m K}
    (hR_nondeg : ∀ x ∈ Submodule.span O (Set.range R), (∀ g : G, (x * R g).trace = 0) → x = 0)
    (hu : Function.Injective u)
    (hrange : ∀ t : T, u t ∈ Submodule.span O (Set.range R))
    {a : O} (ha : IsOpen (Ideal.span {a} : Set O)) :
    ∃ ε > (0 : ℝ), ∀ t : T, (∀ g : G, ‖(u t * R g).trace‖ ≤ ε) → ∃ s : T, a • s = t :=
  (traceEval R u).exists_pos_exists_smul_eq_of_forall_norm_le
    (traceEval_ker (S := Submodule.span O (Set.range R)) hR_nondeg hu hrange) ha

end TraceBound

section MonoidAlgebra

variable {O G K m T : Type*} [CommRing O] [TopologicalSpace O] [CompactSpace O] [ContinuousSub O]
  [Monoid G]
  [NormedRing K] [Algebra O K] [ContinuousSMul O K]
  [Fintype m] [DecidableEq m]
  [Ring T] [Algebra O T] [Module.Finite O T]

/-- Corollary of `exists_pos_mem_smul_top_of_forall_norm_trace_le` for a finite quotient
`q : MonoidAlgebra O G →ₐ[O] T` factoring a matrix representation `R : G →* Matrix m m K` through
an injective `O`-algebra homomorphism `u : T →ₐ[O] Matrix m m K`. -/
theorem exists_pos_mem_smul_top_of_forall_norm_trace_le_of_monoidAlgebra
    {R : G →* Matrix m m K} {q : MonoidAlgebra O G →ₐ[O] T} {u : T →ₐ[O] Matrix m m K}
    (hR_nondeg : ∀ x ∈ Submodule.span O (Set.range R), (∀ g : G, (x * R g).trace = 0) → x = 0)
    (hq : Function.Surjective q)
    (hu_inj : Function.Injective u)
    (hu : ∀ y : MonoidAlgebra O G, u (q y) = MonoidAlgebra.lift O (Matrix m m K) G R y)
    {I : Ideal O} (hI : IsOpen (I : Set O)) :
    ∃ ε > (0 : ℝ), ∀ t : T, (∀ g : G, ‖(u t * R g).trace‖ ≤ ε) →
      t ∈ I • (⊤ : Submodule O T) :=
  exists_pos_mem_smul_top_of_forall_norm_trace_le (R := R) (u := u.toLinearMap) hR_nondeg hu_inj
    (fun t ↦ by
      obtain ⟨y, rfl⟩ := hq t
      rw [AlgHom.toLinearMap_apply, hu, ← MonoidAlgebra.toSubmodule_range_lift R]
      exact ⟨y, rfl⟩)
    hI

end MonoidAlgebra

end TauCeti.RepresentationTheory
