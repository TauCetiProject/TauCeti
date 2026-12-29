/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Metrizable.Basic
import TauCeti.LinearAlgebra.End.Idempotent
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.IdempotentRange

/-!
# Pro-projective modules

* `TauCeti.Huber.IsProProjective` expresses approximation of a complete metrizable module
  by compatible continuous linear projectors with finite projective images.
* `IsProProjective.of_truncations` applies to pointwise convergent truncations through
  finite projective modules when each truncation fixes its own image and the images
  of all earlier truncations.
* `IsProProjective.exists_monotone_dense_iUnion` gives an increasing sequence of finite
  projective submodules with dense union.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory, II: Imperfect period rings*,
  Definition 2.4.6.
-/

public section

open Filter Topology

namespace TauCeti.Huber

variable (A : Type*) [Semiring A] (B : Type*) [AddCommMonoid B] [Module A B] [UniformSpace B]

/-- A complete metrizable module is pro-projective if it admits continuous linear projectors
with finite projective images that fix earlier images and converge pointwise to the identity. -/
@[mk_iff]
structure IsProProjective : Prop where
  /-- Completeness for the given uniformity. -/
  complete : CompleteSpace B
  /-- Metrizability of the induced topology. -/
  metrizable : TopologicalSpace.MetrizableSpace B
  /-- The compatibility condition includes idempotence by taking equal indices. -/
  out : ∃ p : ℕ → B →L[A] B,
    (∀ n, Module.Finite A (p n).toLinearMap.range ∧ Module.Projective A (p n).toLinearMap.range) ∧
    (∀ k l, k ≤ l → (p l).comp (p k) = p k) ∧
    ∀ x, Tendsto (fun n ↦ p n x) atTop (𝓝 x)

variable {A B}

/-- A complete metrizable module is pro-projective if continuous linear truncations converge
pointwise to the identity, factor through finite projective modules, and fix their own images
and those of earlier truncations. -/
theorem IsProProjective.of_truncations [CompleteSpace B] [TopologicalSpace.MetrizableSpace B]
    {P : ℕ → Type*} [∀ n, AddCommMonoid (P n)] [∀ n, Module A (P n)]
    [∀ n, Module.Finite A (P n)] [∀ n, Module.Projective A (P n)]
    (p : ℕ → B →L[A] B) (i : ∀ n, P n →ₗ[A] B) (r : ∀ n, B →ₗ[A] P n)
    (hp : ∀ n, (p n).toLinearMap = (i n).comp (r n))
    (hfix : ∀ k l, k ≤ l → (p l).comp (p k) = p k)
    (hlim : ∀ x, Tendsto (fun n ↦ p n x) atTop (𝓝 x)) : IsProProjective A B := by
  refine ⟨inferInstance, inferInstance, p, ?_, hfix, hlim⟩
  intro n
  let f := (p n).toLinearMap
  let s := f.rangeRestrict.comp (i n)
  let t := (r n).comp f.range.subtype
  have hf : IsIdempotentElem f := congrArg ContinuousLinearMap.toLinearMap (hfix n n le_rfl)
  have hsplit : s.comp t = LinearMap.id := by
    apply LinearMap.ext
    intro x
    -- Expose the composite inside the range restriction so that hp rewrites it.
    change f.rangeRestrict (((i n).comp (r n)) x.val) = x
    rw [← hp n]
    exact (LinearMap.IsIdempotentElem.rangeRestrict_apply_self hf x.val).trans
      (LinearMap.IsIdempotentElem.rangeRestrict_coe hf x)
  exact ⟨Module.Finite.of_surjective s (LinearMap.surjective_of_comp_eq_id t s hsplit),
    Module.Projective.of_split t s hsplit⟩

/-- The images of the approximating projectors form an increasing sequence of finite
projective submodules with dense union. -/
theorem IsProProjective.exists_monotone_dense_iUnion (h : IsProProjective A B) :
    ∃ S : ℕ → Submodule A B, Monotone S ∧
      (∀ n, Module.Finite A (S n) ∧ Module.Projective A (S n)) ∧
      Dense (⋃ n, (S n : Set B)) := by
  obtain ⟨p, hfin, hfix, hlim⟩ := h.out
  refine ⟨fun n ↦ (p n).toLinearMap.range, ?_, hfin, ?_⟩
  · intro k l hkl
    have hl : IsIdempotentElem (p l) := hfix l l le_rfl
    exact (ContinuousLinearMap.IsIdempotentElem.comp_eq_right_iff hl (p k)).mp (hfix k l hkl)
  · intro x
    exact mem_closure_of_tendsto (hlim x) (Eventually.of_forall fun n ↦
      Set.mem_iUnion.mpr ⟨n, x, rfl⟩)

end TauCeti.Huber
