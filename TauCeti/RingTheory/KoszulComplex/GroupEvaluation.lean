/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.LowDegree

/-!
# Evaluating group cochains on Koszul directions

A family of group elements gives a degree-one evaluation and an alternating
degree-two evaluation, both linear over the coefficient ring. These maps
do not require finitely many directions.
-/

public section

noncomputable section

open Finset

namespace TauCeti

variable {G M ι : Type*} (R : Type*) [CommRing R] [AddCommGroup M] [Module R M]
  [LinearOrder ι] (g : ι → G)

/-- Evaluate a one-cochain on single directions, extending by zero. -/
def koszulEvalOne : (G → M) →ₗ[R] Finset ι → M :=
  LinearMap.pi fun S ↦ if h : S.card = 1 then
    LinearMap.proj (g (S.min' (card_pos.mp (by omega)))) else 0

/-- Evaluate a two-cochain on ordered pairs and antisymmetrize. -/
def koszulEvalTwo : (G × G → M) →ₗ[R] Finset ι → M :=
  LinearMap.pi fun S ↦ if h : S.card = 2 then
    let hn : S.Nonempty := card_pos.mp (by omega)
    (LinearMap.proj (g (S.min' hn), g (S.max' hn)) : (G × G → M) →ₗ[R] M) -
      LinearMap.proj (g (S.max' hn), g (S.min' hn))
    else 0

lemma koszulEvalOne_mem (a : G → M) :
    koszulEvalOne R g a ∈ koszulCochains R ι M 1 := by
  rw [mem_koszulCochains]
  intro S hS
  simp [koszulEvalOne, hS]

lemma koszulEvalTwo_mem (a : G × G → M) :
    koszulEvalTwo R g a ∈ koszulCochains R ι M 2 := by
  rw [mem_koszulCochains]
  intro S hS
  simp [koszulEvalTwo, hS]

@[simp]
lemma koszulEvalOne_singleton (a : G → M) (i : ι) :
    koszulEvalOne R g a {i} = a (g i) := by
  simp [koszulEvalOne]

lemma koszulEvalTwo_pair (a : G × G → M) {i j : ι} (h : i < j) :
    koszulEvalTwo R g a {i, j} = a (g i, g j) - a (g j, g i) := by
  simp [koszulEvalTwo, h.ne, min_eq_left h.le, max_eq_right h.le]

lemma koszulEvalOne_equivariant {N : Type*} [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (a : G → M) :
    koszulEvalOne R g (f ∘ a) = f ∘ koszulEvalOne R g a := by
  apply koszulCochains_ext_one (koszulEvalOne_mem _ _ _)
  · rw [mem_koszulCochains]
    intro S hs
    simp [mem_koszulCochains.mp (koszulEvalOne_mem R g a) S hs]
  · intro i
    simp

lemma koszulEvalTwo_equivariant {N : Type*} [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (a : G × G → M) :
    koszulEvalTwo R g (f ∘ a) = f ∘ koszulEvalTwo R g a := by
  apply koszulCochains_ext_two (koszulEvalTwo_mem _ _ _)
  · rw [mem_koszulCochains]
    intro S hs
    simp [mem_koszulCochains.mp (koszulEvalTwo_mem R g a) S hs]
  · intro i j hij
    simp [koszulEvalTwo_pair _ _ _ hij]

end TauCeti
