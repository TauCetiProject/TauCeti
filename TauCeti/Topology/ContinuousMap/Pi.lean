/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Basic

/-!
# Continuous maps on products

The bundled product `ContinuousMap.piMap f` of a family of continuous maps acts as the product
map `Pi.map` of their underlying functions (`ContinuousMap.coe_piMap`). The projection `Fin.tail`
forgetting the first entry of a tuple is bundled as `ContinuousMap.finTail`; a nonzero tuple has a
nonzero first entry or a nonzero tail (`ContinuousMap.compl_zero_subset_eval_zero_union_finTail`).
Precomposition with a cast between equal tuple lengths preserves a continuous map up to
heterogeneous equality.
-/

public section

namespace ContinuousMap

/-- The bundled product `piMap f` of a family of continuous maps is the product map of their
underlying functions. -/
@[simp]
theorem coe_piMap {I : Type*} {X Y : I → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, TopologicalSpace (Y i)] (f : ∀ i, C(X i, Y i)) : ⇑(piMap f) = Pi.map fun i ↦ f i :=
  rfl

/-- The projection `Fin.tail` forgetting the first entry of a tuple, as a continuous map. -/
@[expose] def finTail {n : ℕ} (A : Fin (n + 1) → Type*) [∀ i, TopologicalSpace (A i)] :
    C((i : Fin (n + 1)) → A i, (i : Fin n) → A i.succ) where
  toFun := Fin.tail
  continuous_toFun := continuous_id.finTail

@[simp]
theorem finTail_apply {n : ℕ} (A : Fin (n + 1) → Type*) [∀ i, TopologicalSpace (A i)]
    (w : (i : Fin (n + 1)) → A i) : finTail A w = Fin.tail w :=
  (rfl)

section Zero

variable {V : Type*} [TopologicalSpace V] [Zero V]

/-- A nonzero vector of `V¹` has nonzero coordinate. -/
theorem mapsTo_eval_zero_compl_zero_fin_one :
    Set.MapsTo (eval 0 : C(Fin 1 → V, V)) ({0}ᶜ : Set (Fin 1 → V)) {0}ᶜ :=
  fun w hw h0 ↦ hw (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact h0)

/-- A map to `V¹` nonzero off `Z` has coordinate nonzero off `Z`. -/
theorem eval_zero_comp_ne_zero_fin_one {B : Type*} [TopologicalSpace B] (G : C(B, Fin 1 → V))
    {Z : Set B} (hZ : ∀ b ∉ Z, G b ≠ 0) : ∀ b ∉ Z, (eval 0).comp G b ≠ 0 :=
  fun b hb ↦ mapsTo_eval_zero_compl_zero_fin_one (hZ b hb)

/-- A nonzero vector of `Vⁿ⁺²` has a nonzero first coordinate or a nonzero tail. -/
theorem compl_zero_subset_eval_zero_union_finTail (n : ℕ) :
    ({0}ᶜ : Set (Fin (n + 2) → V)) ⊆
      (eval 0 : C(Fin (n + 2) → V, V)) ⁻¹' {0}ᶜ ∪ finTail (fun _ : Fin (n + 2) ↦ V) ⁻¹' {0}ᶜ := by
  intro w hw
  by_contra h
  simp only [Set.mem_union, Set.mem_preimage, Set.mem_compl_singleton_iff, not_or, not_not,
    eval_apply, finTail_apply] at h
  have h0 : w 0 = 0 := h.1
  refine hw (funext fun i ↦ Fin.cases h0 (fun j ↦ ?_) i)
  exact congrFun h.2 j

end Zero

/-- Precomposing with the cast between equal tuple lengths preserves the continuous map
up to heterogeneous equality. -/
theorem comp_precomp_fin_cast_heq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {i j : ℕ} (f : C(Fin j → X, Y)) (e : i = j) :
    HEq (f.comp (precomp (X := fun _ ↦ X) (Fin.cast e.symm))) f := by
  subst e
  -- Casting along reflexivity acts as the identity on tuples.
  rfl

end ContinuousMap
