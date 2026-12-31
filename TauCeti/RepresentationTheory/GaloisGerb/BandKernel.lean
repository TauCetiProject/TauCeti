/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GaloisGerb.Weight.Basic
public import Mathlib.Order.Filter.Finite
import Mathlib.Algebra.Module.Torsion.Free

/-!
# The kernel of the band action

The occurring weights detect whether a band element acts trivially.
Suppose the set of occurring weights is constant outside finitely many places.
If each occurring weight kills the given family of band elements outside its own
finite exceptional set of places, one finite exceptional set suffices for all
vectors and all elements of the family.
-/

public section

open Filter

namespace GroupExtension.GerbRep

section

variable {F K X E : Type*} [Field F] [Field K] [Algebra F K] [AddCommGroup X] [Group E]
    {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
    [DecidableEq X] {rho : Representation ℤ (K ≃ₐ[F] K) X} (V : GerbRep S rho)

/-- A band element fixes every vector if and only if every occurring weight kills it. -/
theorem forall_inl_smul_eq_self_iff (d : Multiplicative X →* Kˣ) :
    (∀ v : V.toEquivariant, S.inl d • v = v) ↔ ∀ x ∈ V.weights, d (.ofAdd x) = 1 := by
  constructor
  · intro h x hx
    obtain ⟨v, hv, hne⟩ := (V.grading.piece x).ne_bot_iff.mp ((V.mem_weights_iff x).mp hx)
    apply Units.val_eq_one.mp
    apply smul_left_injective K hne
    dsimp only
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

end

variable {X : Type*} [AddCommGroup X] [DecidableEq X]

/-- If the set of occurring weights eventually stabilizes, eventual triviality of a
family of band actions can be tested one weight at a time. Multiplicities may vary. -/
theorem eventually_forall_inl_smul_eq_self_iff {ι : Type*} {l : Filter ι} {A : ι → Type*}
    {F K E : ι → Type*} [∀ i, Field (F i)] [∀ i, Field (K i)] [∀ i, Algebra (F i) (K i)]
    [∀ i, Group (E i)]
    {S : ∀ i, GroupExtension (Multiplicative X →* (K i)ˣ) (E i) (K i ≃ₐ[F i] K i)}
    {rho : ∀ i, Representation ℤ (K i ≃ₐ[F i] K i) X}
    (V : ∀ i, GerbRep (S i) (rho i)) {w : Finset X} (hw : ∀ᶠ i in l, (V i).weights.toFinset = w)
    (d : ∀ i, A i → Multiplicative X →* (K i)ˣ) :
    (∀ᶠ i in l, ∀ a, ∀ v : (V i).toEquivariant, (S i).inl (d i a) • v = v) ↔
      ∀ x ∈ w, ∀ᶠ i in l, ∀ a, d i a (.ofAdd x) = 1 := by
  rw [← eventually_all_finset w (p := fun x i ↦ ∀ a, d i a (.ofAdd x) = 1)]
  apply eventually_congr
  filter_upwards [hw] with i hi
  rw [← hi]
  simp only [forall_inl_smul_eq_self_iff, Multiset.mem_toFinset]
  exact ⟨fun f x hx a ↦ f a x hx, fun f a x hx ↦ f x hx a⟩

end GroupExtension.GerbRep
