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
public import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Pro-projective modules

* `TauCeti.Huber.IsProProjective` expresses approximation of a complete metrizable module
  by compatible continuous linear projectors with finite projective images.
* `IsProProjective.of_truncations` applies to pointwise convergent truncations through
  finite projective modules when each truncation fixes the included terms at its level
  and all earlier levels.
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
pointwise to the identity, factor through finite projective modules, and fix the images of
the maps back from those modules at the same or earlier indices. -/
theorem IsProProjective.of_truncations [CompleteSpace B] [TopologicalSpace.MetrizableSpace B]
    {P : ℕ → Type*} [∀ n, AddCommMonoid (P n)] [∀ n, Module A (P n)]
    [∀ n, Module.Finite A (P n)] [∀ n, Module.Projective A (P n)]
    (p : ℕ → B →L[A] B) (i : ∀ n, P n →ₗ[A] B) (r : ∀ n, B →ₗ[A] P n)
    (hp : ∀ n, (p n).toLinearMap = (i n).comp (r n))
    (hfix : ∀ k l, k ≤ l → (p l).toLinearMap.comp (i k) = i k)
    (hlim : ∀ x, Tendsto (fun n ↦ p n x) atTop (𝓝 x)) : IsProProjective A B := by
  have hcomp (k l : ℕ) (h : k ≤ l) : (p l).toLinearMap.comp (p k).toLinearMap =
      (p k).toLinearMap := by
    rw [hp k, ← LinearMap.comp_assoc, hfix k l h]
  refine ⟨inferInstance, inferInstance, p, ?_, fun k l h ↦
    ContinuousLinearMap.coe_injective ((ContinuousLinearMap.toLinearMap_comp _ _).trans
      (hcomp k l h)), hlim⟩
  intro n
  let f := (p n).toLinearMap
  let s := f.rangeRestrict.comp (i n)
  let t := (r n).comp f.range.subtype
  have hs : f.range.subtype.comp s = i n := by
    dsimp only [s, f]
    rw [← LinearMap.comp_assoc, LinearMap.subtype_comp_rangeRestrict, hfix n n le_rfl]
  have hsplit : s.comp t = LinearMap.id := by
    apply (LinearMap.cancel_left f.range.subtype_injective).mp
    rw [← LinearMap.comp_assoc, hs]
    dsimp only [t, f]
    rw [← LinearMap.comp_assoc, ← hp n, LinearMap.comp_id]
    apply (LinearMap.cancel_right f.surjective_rangeRestrict).mp
    dsimp only [f]
    rw [LinearMap.comp_assoc, LinearMap.subtype_comp_rangeRestrict, hcomp n n le_rfl]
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
  · intro k l hkl x hx
    obtain ⟨y, rfl⟩ := hx
    exact ⟨p k y, DFunLike.congr_fun (hfix k l hkl) y⟩
  · intro x
    exact mem_closure_of_tendsto (hlim x) (Eventually.of_forall fun n ↦
      Set.mem_iUnion.mpr ⟨n, x, rfl⟩)

end TauCeti.Huber
