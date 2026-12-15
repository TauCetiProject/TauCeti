/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.RingTheory.Noetherian.Basic

/-!
# Minimal algebraic sets in a coordinate system

An algebraic set is the common zero set of polynomials in the given
coordinates. The coordinate map need not be injective. If the polynomial
semiring is Noetherian, the ascending chain condition for ideals gives
minimal algebraic sets with a specified property. This includes finitely
many coordinates over a Noetherian commutative ring.
-/

public section

open Set MvPolynomial

namespace TauCeti

variable {G ι R : Type*} [CommSemiring R]

/-- A set cut out by polynomial equations in the coordinates `c`. -/
def IsAlgebraicSet (c : G → ι → R) (S : Set G) : Prop :=
  ∀ x : G, (∀ p : MvPolynomial ι R, (∀ y ∈ S, eval (c y) p = 0) → eval (c x) p = 0) → x ∈ S

variable {c : G → ι → R} {S T : Set G}

/-- To prove algebraicity, it suffices to test the polynomials that vanish on the set. -/
theorem isAlgebraicSet_iff :
    IsAlgebraicSet c S ↔
      ∀ x : G, (∀ p : MvPolynomial ι R, (∀ y ∈ S, eval (c y) p = 0) → eval (c x) p = 0) →
        x ∈ S := Iff.rfl

namespace IsAlgebraicSet

/-- The ideal of all polynomials that vanish on the coordinate image of `S`. -/
noncomputable def vanishingIdeal (c : G → ι → R) (S : Set G) : Ideal (MvPolynomial ι R) :=
  ⨅ x ∈ S, RingHom.ker (eval (c x))

@[simp]
theorem mem_vanishingIdeal_iff {p : MvPolynomial ι R} :
    p ∈ vanishingIdeal c S ↔ ∀ x ∈ S, eval (c x) p = 0 := by
  simp only [vanishingIdeal, Ideal.mem_iInf, RingHom.mem_ker]

/-- A larger set imposes more conditions on its vanishing ideal. -/
theorem vanishingIdeal_antitone (c : G → ι → R) : Antitone (vanishingIdeal c) := by
  intro S T h
  unfold vanishingIdeal
  exact iInf_le_iInf_of_subset h

/-- A point belongs to an algebraic set if and only if all polynomials in its
vanishing ideal vanish at the point. -/
theorem mem_iff (hS : IsAlgebraicSet c S) {x : G} :
    x ∈ S ↔ ∀ p ∈ vanishingIdeal c S, eval (c x) p = 0 :=
  ⟨fun hx _ hp ↦ mem_vanishingIdeal_iff.mp hp x hx,
    fun h ↦ hS x fun p hp ↦ h p (mem_vanishingIdeal_iff.mpr hp)⟩

theorem subset_of_vanishingIdeal_le (hT : IsAlgebraicSet c T)
    (h : vanishingIdeal c T ≤ vanishingIdeal c S) : S ⊆ T :=
  fun x hx ↦ hT.mem_iff.mpr fun _ hp ↦ mem_vanishingIdeal_iff.mp (h hp) x hx

end IsAlgebraicSet

/-- Algebraic sets are precisely the common zero sets of families of polynomials. -/
theorem isAlgebraicSet_iff_exists :
    IsAlgebraicSet c S ↔
      ∃ P : Set (MvPolynomial ι R), S = {x | ∀ p ∈ P, eval (c x) p = 0} := by
  constructor
  · intro h
    exact ⟨↑(IsAlgebraicSet.vanishingIdeal c S), Set.ext fun _ ↦ h.mem_iff⟩
  rintro ⟨P, rfl⟩ x hx p hp
  exact hx p fun _ hy ↦ hy p hp

namespace IsAlgebraicSet

theorem univ (c : G → ι → R) : IsAlgebraicSet c Set.univ := fun _ _ ↦ trivial

theorem inter (hS : IsAlgebraicSet c S) (hT : IsAlgebraicSet c T) :
    IsAlgebraicSet c (S ∩ T) := fun x h ↦
  ⟨hS x fun p hp ↦ h p fun y hy ↦ hp y hy.1, hT x fun p hp ↦ h p fun y hy ↦ hp y hy.2⟩

theorem iInter {κ : Sort*} {s : κ → Set G} (h : ∀ i, IsAlgebraicSet c (s i)) :
    IsAlgebraicSet c (⋂ i, s i) := by
  intro x hx
  exact mem_iInter.mpr fun i ↦ h i x fun p hp ↦ hx p fun y hy ↦ hp y (mem_iInter.mp hy i)

theorem isClosed [TopologicalSpace G] [TopologicalSpace R] [T1Space R]
    [IsTopologicalSemiring R] (h : IsAlgebraicSet c S) (hc : Continuous c) : IsClosed S := by
  apply isClosed_of_closure_subset
  intro x hx
  apply h
  intro p hp
  exact ((continuous_eval p).comp hc).continuousWithinAt.eq_const_of_mem_closure hx hp

/-- Inverse images under polynomial changes of coordinates are algebraic. -/
theorem preimage (h : IsAlgebraicSet c S) {H κ : Type*} {d : H → κ → R} {f : H → G}
    (hf : ∀ i, ∃ q : MvPolynomial κ R, ∀ y, eval (d y) q = c (f y) i) :
    IsAlgebraicSet d (f ⁻¹' S) := by
  choose q hq using hf
  have hei (y : H) (p : MvPolynomial ι R) :
      eval (d y) (aeval q p) = eval (c (f y)) p := by
    simpa only [aeval_eq_eval, hq] using MvPolynomial.comp_aeval_apply (f := q) (aeval (d y)) p
  intro x hx
  apply h
  intro p hp
  rw [← hei]
  apply hx
  intro y hy
  rw [hei]
  exact hp _ hy

/-- Minimize an arbitrary property among algebraic subsets of a given set. -/
theorem exists_minimal [IsNoetherianRing (MvPolynomial ι R)] (hS : IsAlgebraicSet c S)
    {P : Set G → Prop} (h : P S) :
    ∃ M ⊆ S, IsAlgebraicSet c M ∧ P M ∧
      ∀ T ⊆ M, IsAlgebraicSet c T → P T → T = M := by
  let F := {T | T ⊆ S ∧ IsAlgebraicSet c T ∧ P T}
  obtain ⟨M, ⟨hMS, hM, hp⟩, hm⟩ := exists_maximalFor_of_wellFoundedGT
    (· ∈ F) (vanishingIdeal c) ⟨S, Subset.rfl, hS, h⟩
  refine ⟨M, hMS, hM, hp, fun T hTM hT ht ↦ Subset.antisymm hTM ?_⟩
  exact hT.subset_of_vanishingIdeal_le (hm ⟨hTM.trans hMS, hT, ht⟩ (vanishingIdeal_antitone c hTM))

end IsAlgebraicSet

end TauCeti
