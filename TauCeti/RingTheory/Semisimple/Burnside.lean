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

* `IsSimpleModule.of_lsmul_surjective`: a nonzero module on which `A` acts through all of
  `End_k(M)` is simple.
* `IsSemisimpleModule.exists_forall_lsmul_eq_of_surjective`: over any field, if `A` maps onto
  each `End_k(T_j)` for pairwise non-isomorphic finite-dimensional simple modules `T_j`, then it
  maps onto `∏ j, End_k(T_j)`.
* `IsSemisimpleRing.pi_lsmul_bijective_of_surjective`: if moreover `A` is semisimple and every
  simple `A`-module is isomorphic to some `T_j`, then `A → ∏ j, End_k(T_j)` is bijective.
* `IsSemisimpleModule.exists_lsmul_eq_and_lsmul_eq_zero_of_surjective`: over any field, if `A`
  maps onto `End_k(S)` for a finite-dimensional simple module `S`, then every endomorphism of `S`
  is the action of an element killing a given non-isomorphic finite-dimensional simple module `T`.
* `IsSemisimpleModule.exists_forall_lsmul_eq`: for a finite family of pairwise non-isomorphic
  finite-dimensional simple modules `T_j` over an algebraically closed field,
  `A → ∏ j, End_k(T_j)` is surjective.

## References

* T. Y. Lam, *A First Course in Noncommutative Rings*, §3, for the Wedderburn decomposition of a
  semisimple ring.
-/

public section

open Module TauCeti

namespace IsSemisimpleModule

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

/-- A nonzero module on which `A` acts through all of `End_k(M)` is simple: every nonzero vector
is sent to every vector by some `k`-linear endomorphism, hence by some element of `A`. -/
theorem _root_.IsSimpleModule.of_lsmul_surjective {M : Type*} [AddCommGroup M] [Module k M]
    [Module A M] [IsScalarTower k A M] [Nontrivial M]
    (hs : Function.Surjective (Algebra.lsmul k k M : A →ₐ[k] Module.End k M)) :
    IsSimpleModule A M :=
  isSimpleModule_iff_toSpanSingleton_surjective.mpr ⟨inferInstance, fun x hx z => by
    obtain ⟨f, rfl⟩ := IsSimpleModule.toSpanSingleton_surjective (Module.End k M) hx z
    obtain ⟨a, ha⟩ := hs f
    exact ⟨a, by simp [← ha]⟩⟩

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

/-- **The split Wedderburn isomorphism.** Let `T_i` be a complete finite family of pairwise
non-isomorphic simple modules of a semisimple `k`-algebra `A`, finite-dimensional over `k`, such
that each action map `A → End_k(T_i)` is surjective. Then `A → ∏ i, End_k(T_i)` is bijective. -/
theorem _root_.IsSemisimpleRing.pi_lsmul_bijective_of_surjective [IsSemisimpleRing A]
    (hT : Pairwise fun i j => IsEmpty (T i ≃ₗ[A] T j))
    (hT' : ∀ I : Ideal A, I.IsMaximal → ∃ i, Nonempty ((A ⧸ I) ≃ₗ[A] T i))
    (hs : ∀ i, Function.Surjective (Algebra.lsmul k k (T i) : A →ₐ[k] Module.End k (T i))) :
    Function.Bijective
      (AlgHom.pi fun i => Algebra.lsmul k k (T i) : A →ₐ[k] ∀ i, Module.End k (T i)) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx => ?_, fun f =>
    (exists_forall_lsmul_eq_of_surjective hT hs f).imp fun _ h => funext h⟩
  -- An element acting as zero on every `T i` lies in every maximal left ideal.
  rw [← Submodule.mem_bot A, ← IsSemisimpleRing.jacobson_eq_bot A, Ring.jacobson_eq_sInf_isMaximal]
  refine Ideal.mem_sInf.mpr fun {I} hI => ?_
  obtain ⟨i, ⟨e⟩⟩ := hT' I hI
  have hz : x • Submodule.Quotient.mk (p := I) (1 : A) = 0 := e.injective <| by
    simpa using LinearMap.congr_fun (congrFun hx i) (e (Submodule.Quotient.mk 1))
  rwa [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero] at hz

end Family

/-- **Jacobson density for a simple module against another one.** Let `S` and `T` be
non-isomorphic simple `A`-modules, finite-dimensional over `k`, such that the action map
`A → End_k(S)` is surjective. Then every `k`-linear endomorphism of `S` is the action of an element
of `A` that acts by zero on `T`. No surjectivity is asked of the action on `T`. -/
theorem exists_lsmul_eq_and_lsmul_eq_zero_of_surjective {S T : Type*} [AddCommGroup S]
    [Module k S] [Module A S] [IsScalarTower k A S] [IsSimpleModule A S] [FiniteDimensional k S]
    [AddCommGroup T] [Module k T] [Module A T] [IsScalarTower k A T] [IsSimpleModule A T]
    [FiniteDimensional k T] (hST : IsEmpty (S ≃ₗ[A] T))
    (hs : Function.Surjective (Algebra.lsmul k k S : A →ₐ[k] Module.End k S))
    (f : Module.End k S) :
    ∃ a : A, Algebra.lsmul k k S a = f ∧ Algebra.lsmul k k T a = 0 := by
  have : Module.Finite (Module.End A (S × T)) (S × T) :=
    Module.Finite.of_restrictScalars_finite k _ _
  obtain ⟨b, hb⟩ := hs f
  -- The isotypic projection of `S × T` onto its `S`-component is the action of an element `e`.
  obtain ⟨e, he⟩ := exists_forall_smul_eq_ite (R := A) (M := S × T) S
  refine ⟨e * b, LinearMap.ext fun x => ?_, LinearMap.ext fun y => ?_⟩
  · rw [← hb, Algebra.lsmul_apply, Algebra.lsmul_apply, mul_smul,
      smul_eq_ite_of_injective he (LinearMap.inl A S T) LinearMap.inl_injective,
      ite_eq_left ⟨LinearEquiv.refl A S⟩]
  · rw [Algebra.lsmul_apply, LinearMap.zero_apply, mul_smul,
      smul_eq_ite_of_injective he (LinearMap.inr A S T) LinearMap.inr_injective,
      ite_eq_right fun ⟨g⟩ => hST.false g]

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
