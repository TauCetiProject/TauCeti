/-
Copyright (c) 2026 Mei contributors and The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex, The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.GradedAlgebra.AlgHom
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Group.AddChar
public import TauCeti.RingTheory.GradedAlgebra.DirectSum
public import Mathlib.Data.Finsupp.Weight
public import TauCeti.Data.Finsupp.Multiset
public import Mathlib.RingTheory.Finiteness.Basic

import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Algebra.Order.BigOperators.Group.List
import TauCeti.LinearAlgebra.LinearIndependent.NonnegCombination


/-!
# Homogeneous words in algebra generators

For an arbitrary map of generators `e : S → A` equipped with degrees `deg : S → Γ` in an
additive monoid `Γ`, `TauCeti.GradedAlgebra.wordSpan R e deg n` is the `R`-submodule spanned by
products of generators whose degrees sum to `n`. These spans form a `SetLike.GradedMonoid`
whose supremum over all degrees is `(Algebra.adjoin R (Set.range e)).toSubmodule`. Given any
target family `ℬ : Γ' → S'` whose pieces are closed under addition, `R`-scalar multiplication,
and graded multiplication (`AddSubmonoidClass`, `SMulMemClass`, `SetLike.GradedMonoid`), an
`R`-algebra homomorphism carrying each generator of degree `d` into degree `σ d` for an additive
degree map `σ : Γ →+ Γ'` carries `wordSpan R e deg c` into `ℬ (σ c)`.

If a family of homogeneous elements generates a graded algebra, each graded piece is spanned by
the words in that family whose total degree is exactly the degree of the piece. No basis,
commutativity of the algebra, or positivity of the grading is required.

This reduces questions about a graded piece to words of a prescribed total degree; in
particular, when an additive numerical degree on `Γ` is bounded below by a positive constant on
the generators, fixed total degree bounds word length. Moreover, an algebra map out of such an
algebra is graded as soon as it sends each generator into the piece of the generator's degree.

## Main definitions and results

* `TauCeti.GradedAlgebra.wordSpan`: the `R`-submodule spanned by generator words of a given total
  degree, with `wordSpan_gradedMonoid`, `iSup_wordSpan`, `map_mem_of_mem_wordSpan`, and
  `algHom_apply_of_mem_wordSpan`; `unop_map_mem_of_mem_wordSpan` is the version for algebra
  anti-homomorphisms, which reverse words.
* `AlgHom.apply_eq_smul_of_mem_wordSpan`: a generator scaling given by a character of the degrees
  acts on each word span by the character of its total degree.
* `TauCeti.GradedAlgebra.isInternal_wordSpan_of_algHom`: the word spans form an internal direct sum
  as soon as an algebra map to their direct sum places each generator in its summand.
* `TauCeti.GradedAlgebra.wordSpan_zero_eq_span_one`: for canonically ordered degrees, when every
  degree-zero generator vanishes, the degree-zero word span is `R ∙ 1`.
* `TauCeti.GradedAlgebra.finite_wordSpan_single`, `wordSpan_single_zero`: for the multidegree
  grading `deg i = Finsupp.single i 1`, each word span is finitely generated, and degree `0` gives
  `R ∙ 1`.
* `TauCeti.GradedAlgebra.wordSpan_comp_single`: for the multidegree grading, the word spans of a
  reindexed family `e ∘ f` are those of `e` in the degrees `β.mapDomain f`.
* `TauCeti.GradedAlgebra.grade_eq_wordSpan`: a homogeneous generating family spans each graded piece
  by `wordSpan`, i.e., words of that total degree.
* `TauCeti.GradedAlgebra.grade_le_of_adjoin_eq_top` and
  `TauCeti.GradedAlgebra.grade_le_of_adjoin_range_eq_top`: graded induction from algebra generators
  for any family of submodules `ℬ : Γ → Submodule R A` closed under `1` and graded multiplication.
* `AlgHom.map_mem_of_adjoin_range_eq_top`: an algebra map preserving the degrees of a homogeneous
  generating family preserves the degree of every homogeneous element.
* `GradedAlgHom.ofAdjoinRangeEqTop`: such an algebra map, as a graded algebra map.

## Attribution

`TauCeti.GradedAlgebra.grade_eq_wordSpan` is adapted from
`Mei/RingTheory/GradedAlgebra/Generators.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`9cf969cdee9748087aae45dbf4888a130890655c` (Apache 2.0). Original copyright and author credit
are retained. The generic `wordSpan` construction and lemmas are generalized from
`TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule` (itself adapted from
`Mei/Algebra/Lie/UniversalEnveloping/Grading.lean`, commit
`68536122a97fed8e87bc6870b9427151971b9ab2`).
-/

public section

open scoped DirectSum

namespace TauCeti.GradedAlgebra

open _root_.GradedAlgebra

section WordSpan

variable (R : Type*) {A S Γ : Type*} [AddMonoid Γ]
  [CommSemiring R] [Semiring A] [Algebra R A]

/-- The `R`-submodule spanned by products of generators `e : S → A` whose degrees under
`deg : S → Γ` sum to `n`. -/
def wordSpan (e : S → A) (deg : S → Γ) (n : Γ) : Submodule R A :=
  Submodule.span R {a | ∃ l : List S, (l.map deg).sum = n ∧ (l.map e).prod = a}

/-- The defining word-span formula for `wordSpan R e deg n`. -/
theorem wordSpan_def (e : S → A) (deg : S → Γ) (n : Γ) :
    wordSpan R e deg n =
      Submodule.span R {a | ∃ l : List S, (l.map deg).sum = n ∧ (l.map e).prod = a} :=
  (rfl)

variable {R}

/-- A submodule contains `wordSpan R e deg n` exactly when it contains every word of degree `n`. -/
theorem wordSpan_le_iff {e : S → A} {deg : S → Γ} (n : Γ) (p : Submodule R A) :
    wordSpan R e deg n ≤ p ↔
      ∀ l : List S, (l.map deg).sum = n → (l.map e).prod ∈ p := by
  rw [wordSpan_def, Submodule.span_le]
  exact ⟨fun h l hl => h ⟨l, hl, rfl⟩, by rintro h _ ⟨l, hl, rfl⟩; exact h l hl⟩

/-- An algebra homomorphism that kills the generators kills every word span of nonzero degree. -/
theorem _root_.AlgHom.eq_zero_of_mem_wordSpan {B : Type*} [Semiring B] [Algebra R B]
    (f : A →ₐ[R] B) {e : S → A} (hf : ∀ i, f (e i) = 0)
    {deg : S → Γ} {n : Γ} (hn : n ≠ 0) {x : A} (hx : x ∈ wordSpan R e deg n) : f x = 0 := by
  refine (wordSpan_le_iff n (LinearMap.ker f.toLinearMap)).mpr ?_ hx
  intro w hw
  rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply]
  cases w with
  | nil => exact (hn (by simpa using hw.symm)).elim
  | cons i w => simp [hf]

/-- A word in `e` lies in the `wordSpan` piece indexed by its total `deg`-degree. -/
theorem prod_mem_wordSpan (e : S → A) (deg : S → Γ) (l : List S) :
    (l.map e).prod ∈ wordSpan R e deg (l.map deg).sum :=
  Submodule.subset_span ⟨l, rfl, rfl⟩

/-- A word in `e` whose `deg`-degrees sum to `n` lies in `wordSpan R e deg n`. -/
theorem prod_mem_wordSpan_of_eq {e : S → A} {deg : S → Γ} {n : Γ} {l : List S}
    (hl : (l.map deg).sum = n) : (l.map e).prod ∈ wordSpan R e deg n :=
  hl ▸ prod_mem_wordSpan e deg l

/-- Structural induction on `wordSpan R e deg n` from generator words of degree `n` under zero,
addition, and `R`-scalar multiplication. -/
@[elab_as_elim]
theorem wordSpan_induction {e : S → A} {deg : S → Γ} {n : Γ} {x : A}
    {P : (x : A) → x ∈ wordSpan R e deg n → Prop} (hx : x ∈ wordSpan R e deg n)
    (word : ∀ l : List S, (hl : (l.map deg).sum = n) →
      P (l.map e).prod (prod_mem_wordSpan_of_eq hl))
    (zero : P 0 (Submodule.zero_mem _))
    (add : ∀ x y hx hy, P x hx → P y hy → P (x + y) (Submodule.add_mem _ hx hy))
    (smul : ∀ (r : R) x hx, P x hx → P (r • x) (Submodule.smul_mem _ r hx)) : P x hx :=
  Submodule.span_induction (by rintro _ ⟨l, hl, rfl⟩; exact word l hl) zero add smul hx

/-- Each generator `e s` lies in `wordSpan R e deg (deg s)`. -/
theorem mem_wordSpan_self (e : S → A) (deg : S → Γ) (s : S) :
    e s ∈ wordSpan R e deg (deg s) := by
  simpa using prod_mem_wordSpan e deg [s]

/-- The image of a word span under an algebra homomorphism is the word span of the images
of its generators, with the same degrees. -/
theorem _root_.AlgHom.map_wordSpan {B : Type*} [Semiring B] [Algebra R B]
    (f : A →ₐ[R] B) (e : S → A) (deg : S → Γ) (n : Γ) :
    (wordSpan R e deg n).map f.toLinearMap = wordSpan R (f ∘ e) deg n := by
  rw [wordSpan_def, Submodule.map_span, wordSpan_def]
  congr 1
  ext b
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    exact ⟨l, hl, by simp only [AlgHom.toLinearMap_apply, map_list_prod, List.map_map]⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨_, ⟨l, hl, rfl⟩, by simp only [AlgHom.toLinearMap_apply, map_list_prod, List.map_map]⟩

/-- If an algebra endomorphism scales each generator by the character of its degree, it acts
on each word span by the character of the total degree. -/
theorem _root_.AlgHom.apply_eq_smul_of_mem_wordSpan (f : A →ₐ[R] A) (ψ : AddChar Γ R)
    {e : S → A} {deg : S → Γ} (hf : ∀ s, f (e s) = ψ (deg s) • e s)
    {n : Γ} {x : A} (hx : x ∈ wordSpan R e deg n) : f x = ψ n • x := by
  induction hx using wordSpan_induction with
  | word l hl =>
    subst n
    induction l with
    | nil => simp
    | cons s l ih =>
      simp only [List.map_cons, List.sum_cons, List.prod_cons, map_mul, hf, ih,
        ψ.map_add_eq_mul, smul_mul_smul_comm]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, smul_add, hx, hy]
  | smul r x _ hx => rw [map_smul, hx, smul_comm r]

/-- The supremum of `wordSpan R e deg` over all degrees is the `R`-subalgebra generated by `e`. -/
theorem iSup_wordSpan (e : S → A) (deg : S → Γ) :
    ⨆ n, wordSpan R e deg n = (Algebra.adjoin R (Set.range e)).toSubmodule := by
  have hclosure : (Submonoid.closure (Set.range e) : Set A) =
      Set.range (fun l : List S => (l.map e).prod) := by
    rw [Submonoid.closure_eq_image_prod, ← Set.range_list_map, ← Set.range_comp']
  simp_rw [wordSpan_def, Submodule.iSup_span, Algebra.adjoin_eq_span, hclosure]
  congr 1
  ext a
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_range]
  exact ⟨fun ⟨_, l, _, hl⟩ => ⟨l, hl⟩, fun ⟨l, hl⟩ => ⟨(l.map deg).sum, l, rfl, hl⟩⟩

/-- Multiplication maps `wordSpan` pieces into the piece of the sum of their degrees. -/
instance wordSpan_gradedMonoid (e : S → A) (deg : S → Γ) :
    SetLike.GradedMonoid (wordSpan R e deg) where
  one_mem := Submodule.subset_span ⟨[], by simp, rfl⟩
  mul_mem := by
    intro m n a b ha hb
    have hmul : wordSpan R e deg m * wordSpan R e deg n ≤ wordSpan R e deg (m + n) := by
      rw [wordSpan_def, wordSpan_def, Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, ⟨l, hl, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
      simpa [hl, ht] using prod_mem_wordSpan e deg (l ++ t)
    exact hmul (Submodule.mul_mem_mul ha hb)

/-- An `R`-algebra homomorphism carrying each generator `e s` into `ℬ (σ (deg s))` carries
`wordSpan R e deg c` into `ℬ (σ c)`. -/
theorem map_mem_of_mem_wordSpan {B S' Γ' F : Type*} [Semiring B] [Algebra R B]
    [AddMonoid Γ'] [SetLike S' B] [AddSubmonoidClass S' B] [SMulMemClass S' R B]
    {ℬ : Γ' → S'} [SetLike.GradedMonoid ℬ] [FunLike F A B] [AlgHomClass F R A B]
    (f : F) (σ : Γ →+ Γ') {e : S → A} {deg : S → Γ}
    (hf : ∀ s, f (e s) ∈ ℬ (σ (deg s))) {c : Γ} {x : A} (hx : x ∈ wordSpan R e deg c) :
    f x ∈ ℬ (σ c) := by
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨l, hl, rfl⟩ := h
    have hprod := SetLike.list_prod_map_mem_graded l (fun s => σ (deg s)) (fun s => f (e s))
      fun s _ => hf s
    have hsum : (l.map fun s => σ (deg s)).sum = σ c := by
      simpa only [List.map_map, Function.comp_def, map_list_sum] using congrArg σ hl
    simpa only [map_list_prod, List.map_map, Function.comp_def, hsum] using hprod
  | zero => simp [zero_mem]
  | add _ _ _ _ ha hb => simpa only [map_add] using add_mem ha hb
  | smul r _ _ ha => simpa only [map_smul] using SMulMemClass.smul_mem r ha

/-- An `R`-algebra anti-homomorphism, written as a homomorphism `f` into the opposite algebra,
carrying each generator `e s` into `ℬ (σ (deg s))` carries `wordSpan R e deg c` into
`ℬ (σ c)`. The degree monoid of `ℬ` is commutative, since `f` reverses the order of the
generators in each word. -/
theorem unop_map_mem_of_mem_wordSpan {B S' Γ' F : Type*} [Semiring B] [Algebra R B]
    [AddCommMonoid Γ'] [SetLike S' B] [AddSubmonoidClass S' B] [SMulMemClass S' R B]
    {ℬ : Γ' → S'} [SetLike.GradedMonoid ℬ] [FunLike F A Bᵐᵒᵖ] [AlgHomClass F R A Bᵐᵒᵖ]
    (f : F) (σ : Γ →+ Γ') {e : S → A} {deg : S → Γ}
    (hf : ∀ s, MulOpposite.unop (f (e s)) ∈ ℬ (σ (deg s))) {c : Γ} {x : A}
    (hx : x ∈ wordSpan R e deg c) : MulOpposite.unop (f x) ∈ ℬ (σ c) := by
  induction hx using wordSpan_induction with
  | word l hl =>
    have hprod := SetLike.list_prod_map_mem_graded l.reverse (fun s => σ (deg s))
      (fun s => MulOpposite.unop (f (e s))) fun s _ => hf s
    have hsum : (l.map fun s => σ (deg s)).reverse.sum = σ c := by
      simpa only [List.sum_reverse, List.map_map, Function.comp_def, map_list_sum] using
        congrArg σ hl
    simpa only [unop_map_list_prod, List.map_map, Function.comp_def,
      List.map_reverse, hsum] using hprod
  | zero => simp [zero_mem]
  | add _ _ _ _ ha hb => simpa only [map_add, MulOpposite.unop_add] using add_mem ha hb
  | smul r _ _ ha => simpa only [map_smul, MulOpposite.unop_smul] using SMulMemClass.smul_mem r ha

/-- An `R`-algebra homomorphism to `⨁ n, wordSpan R e deg n` with `DirectSum.coeAlgHom` as a left
inverse that places each generator `e s` in its `(deg s)`-th summand sends every element of
`wordSpan R e deg c` to its canonical summand injection. -/
theorem algHom_apply_of_mem_wordSpan {F : Type*} [DecidableEq Γ]
    {e : S → A} {deg : S → Γ}
    [FunLike F A (⨁ n, wordSpan R e deg n)] [AlgHomClass F R A (⨁ n, wordSpan R e deg n)]
    (f : F) (hcoe : ∀ x, DirectSum.coeAlgHom (wordSpan R e deg) (f x) = x)
    (hf : ∀ s, f (e s) ∈ DirectSum.summand R (fun n => ↥(wordSpan R e deg n)) (deg s))
    {c : Γ} {x : A} (hx : x ∈ wordSpan R e deg c) :
    f x = DirectSum.of (fun n => ↥(wordSpan R e deg n)) c ⟨x, hx⟩ :=
  DirectSum.eq_of_mem_summand_of_coeAlgHom_eq (wordSpan R e deg)
    (map_mem_of_mem_wordSpan (ℬ := DirectSum.summand R fun n => ↥(wordSpan R e deg n))
      f (AddMonoidHom.id Γ) hf hx)
    (hcoe x)

/-- If an algebra map `f : A → ⨁ n, wordSpan R e deg n` places each generator `e s` in its
`(deg s)`-th summand and is split by `DirectSum.coeAlgHom`, then the word spans form an internal
direct sum: the grading by `deg` descends to `A`. -/
theorem isInternal_wordSpan_of_algHom [DecidableEq Γ] (e : S → A) (deg : S → Γ)
    (f : A →ₐ[R] ⨁ n, wordSpan R e deg n)
    (hcoe : (DirectSum.coeAlgHom (wordSpan R e deg)).comp f = AlgHom.id R A)
    (hf : ∀ s, f (e s) ∈ DirectSum.summand R (fun n => ↥(wordSpan R e deg n)) (deg s)) :
    DirectSum.IsInternal (wordSpan R e deg) := by
  let := _root_.GradedAlgebra.ofAlgHom (wordSpan R e deg) f hcoe fun _ x =>
    algHom_apply_of_mem_wordSpan f (AlgHom.congr_fun hcoe) hf x.property
  exact DirectSum.Decomposition.isInternal (wordSpan R e deg)

end WordSpan

section OrderedDegree

variable (R : Type*) {A S : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- If generators of degree zero vanish in a canonically ordered degree monoid, the
degree-zero word span is the scalar line. -/
theorem wordSpan_zero_eq_span_one {Γ : Type*} [AddMonoid Γ] [PartialOrder Γ]
    [CanonicallyOrderedAdd Γ] (e : S → A) (deg : S → Γ)
    (hzero : ∀ s, deg s = 0 → e s = 0) : wordSpan R e deg 0 = R ∙ (1 : A) := by
  apply le_antisymm
  · rw [wordSpan_le_iff]
    intro l hl
    cases l with
    | nil =>
      simpa only [List.map_nil, List.prod_nil] using Submodule.mem_span_singleton_self (1 : A)
    | cons a l =>
      have ha : deg a = 0 := by
        exact le_antisymm (hl ▸ List.le_sum_of_mem (by simp)) zero_le
      simpa only [List.map_cons, List.prod_cons, hzero a ha, zero_mul] using
        (Submodule.zero_mem (R ∙ (1 : A)))
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr
      (SetLike.one_mem_graded (wordSpan R e deg))

/-- If generators of degree zero vanish in a natural-number grading, the degree-one word span is
spanned by the generators of degree one. -/
theorem wordSpan_one_eq_span (e : S → A) (deg : S → ℕ) (hzero : ∀ s, deg s = 0 → e s = 0) :
    wordSpan R e deg 1 = Submodule.span R (e '' {s | deg s = 1}) := by
  apply le_antisymm
  · rw [wordSpan_le_iff]
    intro l hl
    cases l with
    | nil => simp only [List.map_nil, List.sum_nil, zero_ne_one] at hl
    | cons s l =>
      rw [List.map_cons, List.sum_cons] at hl
      rw [List.map_cons, List.prod_cons]
      by_cases hs : deg s = 0
      · rw [hzero s hs, zero_mul]
        exact Submodule.zero_mem _
      -- The remaining letters have total degree zero, so their product is a scalar.
      have ht : (l.map e).prod ∈ R ∙ (1 : A) := by
        rw [← wordSpan_zero_eq_span_one R e deg hzero]
        exact prod_mem_wordSpan_of_eq (by omega)
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp ht
      have hs1 : deg s = 1 := by omega
      rw [← hr, mul_smul_comm, mul_one]
      exact Submodule.smul_mem _ r (Submodule.subset_span ⟨s, hs1, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨s, hs, rfl⟩
    exact hs ▸ mem_wordSpan_self e deg s

end OrderedDegree

section Multidegree

variable {I : Type*}

/-- Lists of letters with multidegree `ν`, counting each letter separately. -/
abbrev MultidegreeWords (ν : I →₀ ℕ) :=
  {w : List I // (w.map fun i => Finsupp.single i 1).sum = ν}

instance (ν : I →₀ ℕ) : Finite (MultidegreeWords ν) :=
  (Finsupp.linearIndependent_single_one ℕ I).finite_setOf_sum_map_eq ν

variable (R : Type*) {A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- The multidegree word span is spanned by the products indexed by `MultidegreeWords`. -/
theorem wordSpan_single_eq_span_range (e : I → A) (ν : I →₀ ℕ) :
    wordSpan R e (fun i => Finsupp.single i 1) ν =
      Submodule.span R (Set.range fun w : MultidegreeWords ν => (w.val.map e).prod) := by
  rw [wordSpan_def]
  exact congrArg (Submodule.span R)
    (Set.image_eq_range (fun w : List I => (w.map e).prod)
      {w | (w.map fun i => Finsupp.single i 1).sum = ν})

/-- For the multidegree grading, each word span is finitely generated. -/
theorem finite_wordSpan_single (e : I → A) (ν : I →₀ ℕ) :
    Module.Finite R (wordSpan R e (fun i => Finsupp.single i 1) ν) := by
  rw [wordSpan_single_eq_span_range]
  exact Module.Finite.span_of_finite R (Set.finite_range _)

/-- For the multidegree grading, the word span of degree `0` is the line `R ∙ 1`. -/
theorem wordSpan_single_zero (e : I → A) :
    wordSpan R e (fun i => Finsupp.single i 1) 0 = R ∙ 1 := by
  exact wordSpan_zero_eq_span_one R e _ fun i hi => by
    have h : (1 : ℕ) = 0 := by simpa only [Finsupp.single_eq_zero] using hi
    exact (Nat.one_ne_zero h).elim

/-- The word span at a simple multidegree is the line spanned by the corresponding generator. -/
theorem wordSpan_single_one (e : I → A) (i : I) :
    wordSpan R e (fun j => Finsupp.single j (1 : ℕ)) (Finsupp.single i 1) = R ∙ e i := by
  refine le_antisymm ((wordSpan_le_iff _ _).mpr ?_)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
  · intro l hl
    have h := (List.sum_map_single_one_eq_single_iff (R := ℕ) (m := 1)).mp (by simpa using hl)
    simp [h]
  · exact mem_wordSpan_self e (fun j => Finsupp.single j (1 : ℕ)) i

/-- A word whose multidegree is `β.mapDomain f` is the image under `f` of a word of multidegree
`β`. -/
private theorem exists_map_eq_of_sum_single_eq_mapDomain {I' : Type*} (f : I' → I) (w : List I)
    (β : I' →₀ ℕ) (h : (w.map fun i => Finsupp.single i 1).sum = β.mapDomain f) :
    ∃ w' : List I', w'.map f = w ∧ (w'.map fun i => Finsupp.single i 1).sum = β := by
  classical
  induction w generalizing β with
  | nil =>
    have h' := congrArg Finsupp.toMultiset h
    rw [← Finsupp.toMultiset_map] at h'
    have h0 : Finsupp.toMultiset β = 0 := by simpa using h'
    exact ⟨[], rfl, by rw [← Finsupp.toMultiset_toFinsupp β, h0]; simp⟩
  | cons l w ih =>
    rw [List.map_cons, List.sum_cons] at h
    have hl : l ∈ (β.mapDomain f).support := by rw [← h]; simp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hl)
    have hβ : Finsupp.single i 1 + (β - Finsupp.single i 1) = β :=
      add_tsub_cancel_of_le <| Finsupp.single_le_iff.2 <|
        Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)
    rw [← hβ, Finsupp.mapDomain_add, Finsupp.mapDomain_single, add_right_inj] at h
    obtain ⟨w', rfl, hw'⟩ := ih _ h
    exact ⟨i :: w', rfl, by rw [List.map_cons, List.sum_cons, hw', hβ]⟩

/-- Reindexing the generators along a map `f`, injective or not, identifies the multidegree word
span of `e ∘ f` in degree `β` with that of `e` in degree `β.mapDomain f`. -/
theorem wordSpan_comp_single {I' : Type*} (f : I' → I) (e : I → A) (β : I' →₀ ℕ) :
    wordSpan R (e ∘ f) (fun i => Finsupp.single i 1) β =
      wordSpan R e (fun i => Finsupp.single i 1) (β.mapDomain f) := by
  refine le_antisymm ((wordSpan_le_iff _ _).2 fun w hw => ?_)
    ((wordSpan_le_iff _ _).2 fun w hw => ?_)
  · rw [← List.map_map]
    refine prod_mem_wordSpan_of_eq ?_
    rw [← hw, ← Finsupp.mapDomain.addMonoidHom_apply, map_list_sum, List.map_map, List.map_map]
    simp [Function.comp_def]
  · obtain ⟨w, rfl, hw'⟩ := exists_map_eq_of_sum_single_eq_mapDomain f w β hw
    rw [List.map_map]
    exact prod_mem_wordSpan_of_eq hw'

end Multidegree

section Words

variable {Γ R A S : Type*} [AddMonoid Γ] [DecidableEq Γ]
  [CommSemiring R] [Semiring A] [Algebra R A]
  (𝒜 : Γ → Submodule R A) [_root_.GradedAlgebra 𝒜]

/-- A homogeneous generating family spans each graded piece by its words of exactly that total
degree (`wordSpan R e deg n`). -/
theorem grade_eq_wordSpan (e : S → A) (deg : S → Γ)
    (he : Algebra.adjoin R (Set.range e) = ⊤) (hhom : ∀ s, e s ∈ 𝒜 (deg s)) (n : Γ) :
    𝒜 n = wordSpan R e deg n := by
  have hle (m : Γ) : wordSpan R e deg m ≤ 𝒜 m := fun _ hx =>
    map_mem_of_mem_wordSpan (AlgHom.id R A) (AddMonoidHom.id Γ)
      (fun s => by simpa only [AlgHom.id_apply, AddMonoidHom.id_apply] using hhom s) hx
  refine le_antisymm ?_ (hle n)
  intro x hx
  have hsup : x ∈ ⨆ m, wordSpan R e deg m := by
    rw [iSup_wordSpan, he, Algebra.top_toSubmodule]
    trivial
  have hproj : proj 𝒜 n x ∈ wordSpan R e deg n := by
    refine Submodule.iSup_induction (wordSpan R e deg)
      (motive := fun y => proj 𝒜 n y ∈ wordSpan R e deg n) hsup
      (fun m y hy => ?_) (by simp) (fun y z hy hz => by simpa only [map_add] using add_mem hy hz)
    by_cases hm : m = n
    · subst hm
      simpa only [proj_apply, DirectSum.decompose_of_mem_same 𝒜 (hle m hy)] using hy
    · simp only [proj_apply, DirectSum.decompose_of_mem_ne 𝒜 (hle m hy) hm, Submodule.zero_mem]
  simpa only [proj_apply, DirectSum.decompose_of_mem_same 𝒜 hx] using hproj

end Words

section Induction

variable {Γ R A : Type*} [AddMonoid Γ] [DecidableEq Γ]
  [CommSemiring R] [Semiring A] [Algebra R A]
  (𝒜 : Γ → Submodule R A) [_root_.GradedAlgebra 𝒜]

/-- **Graded induction from algebra generators.** If a family of submodules `ℬ : Γ → Submodule R A`
contains `1` in degree `0`, is closed under products of homogeneous elements, and an
algebra-generating set `S` lies in `⨆ i, 𝒜 i ⊓ ℬ i`, then `𝒜 n ≤ ℬ n` for every `n`. -/
theorem grade_le_of_adjoin_eq_top {ℬ : Γ → Submodule R A}
    (h1 : (1 : A) ∈ ℬ 0)
    (hmul : ∀ {i j : Γ} {a b : A},
      a ∈ 𝒜 i → a ∈ ℬ i → b ∈ 𝒜 j → b ∈ ℬ j → a * b ∈ ℬ (i + j))
    {S : Set A} (hadj : Algebra.adjoin R S = ⊤)
    (hS : S ⊆ (⨆ i : Γ, 𝒜 i ⊓ ℬ i : Submodule R A)) (n : Γ) :
    𝒜 n ≤ ℬ n := by
  let F : Γ → Submodule R A := fun i ↦ 𝒜 i ⊓ ℬ i
  let P : Submodule R A := ⨆ i, F i
  have h1P : (1 : A) ∈ P := le_iSup F 0 ⟨SetLike.GradedOne.one_mem, h1⟩
  have hmulP : ∀ a b, a ∈ P → b ∈ P → a * b ∈ P := fun a b ha hb ↦ by
    refine Submodule.iSup_induction F (motive := fun a ↦ a * b ∈ P) ha
      (fun i a ha ↦ ?_) (by simp) fun a₁ a₂ h₁ h₂ ↦ by rw [add_mul]; exact add_mem h₁ h₂
    refine Submodule.iSup_induction F (motive := fun b ↦ a * b ∈ P) hb
      (fun j b hb ↦ ?_) (by simp) fun b₁ b₂ h₁ h₂ ↦ by rw [mul_add]; exact add_mem h₁ h₂
    exact le_iSup F (i + j) ⟨SetLike.GradedMul.mul_mem ha.1 hb.1, hmul ha.1 ha.2 hb.1 hb.2⟩
  have htop : (⊤ : Subalgebra R A) ≤ P.toSubalgebra h1P hmulP :=
    hadj ▸ Algebra.adjoin_le fun x hx ↦ Submodule.mem_toSubalgebra.2 (hS hx)
  have hproj : P ≤ (ℬ n).comap (proj 𝒜 n) := iSup_le fun i x hx ↦ by
    rw [Submodule.mem_comap, proj_apply]
    by_cases hin : i = n
    · subst hin
      simpa [DirectSum.decompose_of_mem_same 𝒜 hx.1] using hx.2
    · simp [DirectSum.decompose_of_mem_ne 𝒜 hx.1 hin]
  intro a ha
  have haP : a ∈ P := Submodule.mem_toSubalgebra.1 (htop Algebra.mem_top)
  simpa only [Submodule.mem_comap, proj_apply, DirectSum.decompose_of_mem_same 𝒜 ha] using hproj haP

/-- If a linear map `g : V →ₗ[R] A` has algebra-generating image, `𝒱` spans `V`, and `g` maps
each `𝒱 i` into `𝒜 i ⊓ ℬ i`, then under the closure hypotheses of
`TauCeti.GradedAlgebra.grade_le_of_adjoin_eq_top`, `𝒜 n ≤ ℬ n` for every `n`. -/
theorem grade_le_of_adjoin_range_eq_top {V : Type*} [AddCommMonoid V] [Module R V]
    {𝒱 : Γ → Submodule R V} {ℬ : Γ → Submodule R A}
    (h1 : (1 : A) ∈ ℬ 0)
    (hmul : ∀ {i j : Γ} {a b : A},
      a ∈ 𝒜 i → a ∈ ℬ i → b ∈ 𝒜 j → b ∈ ℬ j → a * b ∈ ℬ (i + j))
    {g : V →ₗ[R] A} (hadj : Algebra.adjoin R (Set.range g) = ⊤) (h𝒱 : ⨆ i, 𝒱 i = ⊤)
    (hg : ∀ {i : Γ} {x : V}, x ∈ 𝒱 i → g x ∈ 𝒜 i)
    (hℬ : ∀ {i : Γ} {x : V}, x ∈ 𝒱 i → g x ∈ ℬ i) (n : Γ) :
    𝒜 n ≤ ℬ n := by
  refine grade_le_of_adjoin_eq_top 𝒜 h1 hmul hadj ?_ n
  rintro _ ⟨v, rfl⟩
  have hle : (⊤ : Submodule R V) ≤ (⨆ i : Γ, 𝒜 i ⊓ ℬ i).comap g := by
    rw [← h𝒱]
    exact iSup_le fun i x hx ↦
      le_iSup (fun k ↦ 𝒜 k ⊓ ℬ k) i ⟨hg hx, hℬ hx⟩
  exact hle Submodule.mem_top

end Induction

end TauCeti.GradedAlgebra

section AlgHom

variable {Γ R A B S : Type*} [AddMonoid Γ] [DecidableEq Γ]
  [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
  {𝒜 : Γ → Submodule R A} [GradedAlgebra 𝒜] {e : S → A} {deg : S → Γ}

/-- An algebra map out of a graded algebra generated by homogeneous elements `e s` of degrees
`deg s` sends every element of degree `n` to an element of degree `n`, provided it sends each
`e s` to an element of degree `deg s`. -/
theorem AlgHom.map_mem_of_adjoin_range_eq_top {ℬ : Γ → Submodule R B}
    [SetLike.GradedMonoid ℬ] (φ : A →ₐ[R] B) (he : Algebra.adjoin R (Set.range e) = ⊤)
    (hhom : ∀ s, e s ∈ 𝒜 (deg s)) (hφ : ∀ s, φ (e s) ∈ ℬ (deg s)) {n : Γ} {a : A}
    (ha : a ∈ 𝒜 n) : φ a ∈ ℬ n := by
  rw [TauCeti.GradedAlgebra.grade_eq_wordSpan 𝒜 e deg he hhom n] at ha
  exact TauCeti.GradedAlgebra.map_mem_of_mem_wordSpan φ (AddMonoidHom.id Γ) hφ ha

/-- An algebra map out of a graded algebra generated by homogeneous elements `e s` of degrees
`deg s`, sending each `e s` to an element of degree `deg s`, as a graded algebra map. -/
def GradedAlgHom.ofAdjoinRangeEqTop {ℬ : Γ → Submodule R B} [GradedAlgebra ℬ]
    (φ : A →ₐ[R] B) (he : Algebra.adjoin R (Set.range e) = ⊤) (hhom : ∀ s, e s ∈ 𝒜 (deg s))
    (hφ : ∀ s, φ (e s) ∈ ℬ (deg s)) : 𝒜 →ₐᵍ[R] ℬ where
  toAlgHom := φ
  map_mem := φ.map_mem_of_adjoin_range_eq_top he hhom hφ

@[simp]
theorem GradedAlgHom.coe_ofAdjoinRangeEqTop {ℬ : Γ → Submodule R B} [GradedAlgebra ℬ]
    (φ : A →ₐ[R] B) (he : Algebra.adjoin R (Set.range e) = ⊤) (hhom : ∀ s, e s ∈ 𝒜 (deg s))
    (hφ : ∀ s, φ (e s) ∈ ℬ (deg s)) : ⇑(ofAdjoinRangeEqTop φ he hhom hφ) = φ := (rfl)

end AlgHom
