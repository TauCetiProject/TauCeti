/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GaloisGerb.Weights
public import Mathlib.Order.Filter.Finite
import Mathlib.Algebra.Module.Torsion.Free

/-!
# The kernel of the band action

The occurring weights detect whether a band element acts trivially.
For a family indexed by places, take the cofinite filter to obtain one
finite exceptional set for all vectors and all band elements at each place.
-/

public section

open Filter

namespace GroupExtension.GerbRep

variable {F K X E : Type*} [Field F] [Field K] [Algebra F K] [AddCommGroup X] [Group E]
    {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
    [DecidableEq X] {rho : Representation ℤ (K ≃ₐ[F] K) X} (V : GerbRep S rho)

/-- A band element fixes every vector if and only if every occurring weight kills it. -/
theorem forall_inl_smul_eq_self_iff (d : Multiplicative X →* Kˣ) :
    (∀ v : V.toEquivariant, S.inl d • v = v) ↔ ∀ x ∈ V.weights, d (.ofAdd x) = 1 := by
  constructor
  · intro h x hx
    obtain ⟨v, hv, hne⟩ := (V.grading.piece x).ne_bot_iff.mp ((V.mem_weights_iff x).mp hx)
    apply Units.ext
    apply smul_left_injective K hne
    -- Unfold the function in the injectivity goal to expose scalar multiplication.
    change (d (.ofAdd x) : K) • v = (1 : K) • v
    rw [← V.inl_smul x d v hv, h, one_smul]
  · intro h v
    induction v using DirectSum.Decomposition.inductionOn V.grading.piece with
    | zero => exact smul_zero _
    | add v w hv hw => rw [smul_add, hv, hw]
    | @homogeneous x v =>
      by_cases hv : v.val = 0
      · rw [hv, smul_zero]
      have hx := (V.mem_weights_iff x).mpr ((V.grading.piece x).ne_bot_iff.mpr ⟨_, v.property, hv⟩)
      rw [V.inl_smul x d _ v.property, h x hx, Units.val_one, one_smul]

/-- Eventual triviality can be tested one weight at a time, uniformly over a family
of band elements at each index. -/
theorem eventually_forall_inl_smul_eq_self_iff {ι : Type*} {l : Filter ι} {A : ι → Type*}
    (d : ∀ i, A i → Multiplicative X →* Kˣ) :
    (∀ᶠ i in l, ∀ a, ∀ v : V.toEquivariant, S.inl (d i a) • v = v) ↔
      ∀ x ∈ V.weights, ∀ᶠ i in l, ∀ a, d i a (.ofAdd x) = 1 := by
  simp only [V.forall_inl_smul_eq_self_iff]
  have h := eventually_all_finset (l := l) V.weights.toFinset
    (p := fun x i ↦ ∀ a, d i a (.ofAdd x) = 1)
  simp only [Multiset.mem_toFinset] at h
  rw [← h]
  exact eventually_congr (Eventually.of_forall fun i ↦
    ⟨fun f x hx a ↦ f a x hx, fun f a x hx ↦ f x hx a⟩)

end GroupExtension.GerbRep
