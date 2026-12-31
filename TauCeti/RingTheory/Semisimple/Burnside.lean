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

For infinite-dimensional `T_j` there is still a statement about finitely many vectors, over any ring
`A`: a family of endomorphisms `f_j` of the `T_j`, each linear over `End_A(T_j)`, agrees on given
finite sets with the action of one element of `A` (`IsSemisimpleModule.exists_forall_mem_smul_eq`).

## Main results

* `IsSemisimpleModule.exists_forall_mem_smul_eq`: Jacobson density for finitely many pairwise
  non-isomorphic simple modules over any ring.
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

section Density

variable {R ι : Type*} [Ring R] [Finite ι] {T : ι → Type*} [∀ i, AddCommGroup (T i)]
  [∀ i, Module R (T i)] [∀ i, IsSimpleModule R (T i)]

/-- **Jacobson density for several simple modules.** Let `T_i` be finitely many pairwise
non-isomorphic simple modules over a ring `R`. For each `i` let `f_i` be an additive endomorphism of
`T_i` that commutes with `End_R(T_i)`, and let `s_i` be a finite subset of `T_i`. Then one element
of `R` acts on every `s_i` as `f_i`. -/
theorem exists_forall_mem_smul_eq (hT : Pairwise fun i j => IsEmpty (T i ≃ₗ[R] T j))
    (f : ∀ i, Module.End (Module.End R (T i)) (T i)) (s : ∀ i, Finset (T i)) :
    ∃ r : R, ∀ i, ∀ x ∈ s i, r • x = f i x := by
  classical
  cases nonempty_fintype ι
  -- An endomorphism of `∏ i, T i` is diagonal, since there are no nonzero maps `T j → T i`.
  have hdiag (φ : Module.End R (∀ i, T i)) (x : ∀ i, T i) (i : ι) :
      φ x i = (LinearMap.proj i ∘ₗ φ ∘ₗ LinearMap.single R T i) (x i) := by
    conv_lhs => rw [← Finset.univ_sum_single x, map_sum, Finset.sum_apply]
    refine Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hji => ?_
    refine LinearMap.congr_fun (((LinearMap.proj i ∘ₗ φ ∘ₗ LinearMap.single R T j)
      |>.bijective_or_eq_zero).resolve_left fun h => ?_) (x j)
    exact (hT hji).false (LinearEquiv.ofBijective _ h)
  -- So the product of the `f i` commutes with all endomorphisms.
  let F : Module.End (Module.End R (∀ i, T i)) (∀ i, T i) :=
    { toFun x i := f i (x i)
      map_add' x y := funext fun i => map_add (f i) _ _
      map_smul' φ x := funext fun i => by
        simp only [Module.End.smul_def, RingHom.id_apply]
        rw [hdiag φ x, hdiag φ fun i => f i (x i)]
        exact map_smul (f i) (LinearMap.proj i ∘ₗ φ ∘ₗ LinearMap.single R T i) (x i) }
  obtain ⟨r, hr⟩ := jacobson_density F (Finset.univ.biUnion fun i => (s i).image (Pi.single i))
  refine ⟨r, fun i x hx => ?_⟩
  have := congrFun (hr (Pi.single i x) (Finset.mem_biUnion.mpr
    ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hx⟩)) i
  simpa [F] using this.symm

end Density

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
  choose e hδ using exists_forall_smul_eq_ite_of_pairwise (R := A) hT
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
