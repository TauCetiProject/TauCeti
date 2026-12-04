/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic
public import TauCeti.RingTheory.Semisimple.DoubleCentralizer
public import TauCeti.RingTheory.Semisimple.Schur
public import TauCeti.RingTheory.SimpleModule.Isotypic

/-!
# Burnside's theorem for several simple modules

Over an algebraically closed field `k`, Burnside's theorem says that a `k`-algebra `A` maps onto
`End_k(T)` for a finite-dimensional simple module `T`. This file extends it to finitely many
pairwise non-isomorphic finite-dimensional simple modules `T_j`: `A` maps onto `∏ j, End_k(T_j)`.
Each factor is Burnside's theorem (`IsSimpleModule.lsmul_surjective_of_isAlgClosed`), and the
isotypic projections of `∏ j, T_j`, which are actions of elements of `A`
(`IsSemisimpleModule.exists_forall_smul_eq_ite`), separate the factors. That second step needs
nothing of `k`: over any field, `A` maps onto `∏ j, End_k(T_j)` as soon as it maps onto each
factor (`IsSemisimpleModule.exists_forall_lsmul_eq_of_surjective`).

## Main results

* `IsSemisimpleModule.exists_forall_lsmul_eq_of_surjective`: over any field, if `A` maps onto
  each `End_k(T_j)` for pairwise non-isomorphic finite-dimensional simple modules `T_j`, then it
  maps onto `∏ j, End_k(T_j)`.
* `IsSemisimpleModule.exists_forall_lsmul_eq`: for a finite family of pairwise non-isomorphic
  finite-dimensional simple modules `T_j` over an algebraically closed field,
  `A → ∏ j, End_k(T_j)` is surjective.
-/

public section

open Module TauCeti

namespace IsSemisimpleModule

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

section Family

variable {ι : Type*} [Finite ι] {T : ι → Type*} [∀ i, AddCommGroup (T i)] [∀ i, Module k (T i)]
  [∀ i, Module A (T i)] [∀ i, IsScalarTower k A (T i)] [∀ i, IsSimpleModule A (T i)]
  [∀ i, FiniteDimensional k (T i)]

/-- **Jacobson density for simple modules with surjective action maps.** Let `T_i` be finitely many
pairwise non-isomorphic simple `A`-modules, finite-dimensional over `k`, such that each action map
`A → End_k(T_i)` is surjective. Then `A → ∏ i, End_k(T_i)` is surjective: any family of `k`-linear
endomorphisms is the action of one element. Over an algebraically closed field the surjectivity of
each action map is Burnside's theorem, and this is `IsSemisimpleModule.exists_forall_lsmul_eq`. -/
theorem exists_forall_lsmul_eq_of_surjective (hT : Pairwise fun i j => IsEmpty (T i ≃ₗ[A] T j))
    (hs : ∀ i, Function.Surjective (Algebra.lsmul k k (T i) : A →ₐ[k] Module.End k (T i)))
    (f : ∀ i, Module.End k (T i)) : ∃ a : A, ∀ i, Algebra.lsmul k k (T i) a = f i := by
  classical
  cases nonempty_fintype ι
  have : Module.Finite (Module.End A (∀ i, T i)) (∀ i, T i) :=
    Module.Finite.of_restrictScalars_finite k _ _
  choose b hb using fun i => hs i (f i)
  -- The isotypic projections of `∏ j, T_j` are actions of elements `e i`, which separate the
  -- factors.
  choose e he using fun i => exists_forall_smul_eq_ite (R := A) (M := ∀ i, T i) (T i)
  have hδ (i j : ι) (y : T j) : e i • y = if i = j then y else 0 := by
    rw [smul_eq_ite_of_injective (he i) (LinearMap.single A T j) (Pi.single_injective j)]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left ⟨LinearEquiv.refl A _⟩, ite_eq_left rfl]
    · rw [ite_eq_right fun ⟨e⟩ => (hT hij).false e, ite_eq_right hij]
  refine ⟨∑ i, e i * b i, fun j => LinearMap.ext fun x => ?_⟩
  simpa [Finset.sum_smul, mul_smul, hδ] using LinearMap.congr_fun (hb j) x

end Family

variable [IsAlgClosed k]

/-- **Burnside's theorem for several simple modules.** Over an algebraically closed field, an
algebra maps onto `∏ j, End_k(T_j)` for finitely many pairwise non-isomorphic finite-dimensional
simple modules `T_j`: any family of `k`-linear endomorphisms is the action of one element. -/
theorem exists_forall_lsmul_eq {ι : Type*} [Finite ι] {T : ι → Type*}
    [∀ i, AddCommGroup (T i)] [∀ i, Module k (T i)] [∀ i, Module A (T i)]
    [∀ i, IsScalarTower k A (T i)] [∀ i, IsSimpleModule A (T i)] [∀ i, FiniteDimensional k (T i)]
    (hT : Pairwise fun i j => IsEmpty (T i ≃ₗ[A] T j)) (f : ∀ i, Module.End k (T i)) :
    ∃ a : A, ∀ i, Algebra.lsmul k k (T i) a = f i :=
  exists_forall_lsmul_eq_of_surjective hT
    (fun _ => IsSimpleModule.lsmul_surjective_of_isAlgClosed k) f

end IsSemisimpleModule
