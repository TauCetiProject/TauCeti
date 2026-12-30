/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Coding.Pairing
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Tactic.FinCases
import TauCeti.ModelTheory.Semantics

/-!
# Coded functions, Cartesian products, and minimization in models of `RCA₀`

This file develops Cartesian products, finite tuples, coded functions (represented by their graphs
under the quadratic pairing map `L2.pair`), closure under pairing, tupling, and composition, and
unbounded minimization for total parameter-witnessed coded functions inside models of `RCA₀`
[S, §§II.3.1–II.3.2, II.3.5].

## Main definitions

* `TauCeti.SecondOrderArithmetic.L2.codedProd`, `L2.tuple`, `L2.codedPow`, and `L2.codedUniv`:
  coded Cartesian products, iterated quadratic pairing tuples, `k`-th powers, and the universal
  coded set.
* `TauCeti.SecondOrder.Model.IsCodedFun` and `IsCodedFun2`: unary and binary functions coded by
  their graphs inside a second-order model `M`.

## Main results

* `TauCeti.SecondOrderArithmetic.L2.codedProd_mem_sets` and `L2.codedPow_mem_sets`: closure of
  `M.sets` under Cartesian products and finite powers.
* `TauCeti.SecondOrder.Model.isCodedFun_of_sigma00_graph`, `isCodedFun2_of_sigma00_graph`,
  `isCodedFun_of_term`, and `isCodedFun2_of_term`: coded functions from `Σ⁰₀` graphs and
  `L₂`-terms.
* `TauCeti.SecondOrder.Model.IsCodedFun.pair`, `IsCodedFun.tuple`, `IsCodedFun.comp`,
  `IsCodedFun.comp_tuple`, and `IsCodedFun2.comp`: closure under pairing, tupling, and
  composition.
* `TauCeti.SecondOrderArithmetic.exists_minimization`: closure under unbounded minimization for
  total parameter-witnessed coded functions.

## References

* [S] S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §§II.3.1–II.3.2, II.3.5.
-/

public section

universe w

namespace TauCeti.SecondOrderArithmetic.L2

open TauCeti.SecondOrder FirstOrder.Language
open scoped FirstOrder TauCeti.SecondOrder

section ProductsAndTuples

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

/-- Coded Cartesian product `{(x, y) | x ∈ X ∧ y ∈ Y}` using quadratic pairing `L2.pair`. -/
def codedProd (X Y : Set N) : Set N :=
  {p : N | ∃ x ∈ X, ∃ y ∈ Y, p = pair x y}

theorem codedProd_def (X Y : Set N) :
    codedProd X Y = {p : N | ∃ x ∈ X, ∃ y ∈ Y, p = pair x y} :=
  (rfl)

@[simp] theorem mem_codedProd {X Y : Set N} {p : N} :
    p ∈ codedProd X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, p = pair x y :=
  (Iff.rfl)

/-- Membership of a pair in `codedProd X Y` recovers membership in both factors. -/
theorem pair_mem_codedProd_iff (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {X Y : Set N} {x y : N} :
    pair x y ∈ codedProd X Y ↔ x ∈ X ∧ y ∈ Y := by
  constructor
  · rintro ⟨x', hx', y', hy', hp⟩
    obtain ⟨rfl, rfl⟩ := (pair_inj hB hI).mp hp
    exact ⟨hx', hy'⟩
  · rintro ⟨hx, hy⟩
    exact ⟨x, hx, y, hy, rfl⟩

/-- The full carrier `Set.univ` is coded in any model of `Σ⁰₀` comprehension. -/
theorem univ_mem_sets (hCA : M ⊨ sigma0kCA 0) : (Set.univ : Set N) ∈ M.sets := by
  let φ : BareFormula L2 1 0 := ⊤
  have hφ : φ.IsSigma0 0 := .of_isSigma00 (by simp [φ])
  obtain ⟨U, hU⟩ :=
    (M.satisfies_caInstance φ).mp (models_sigma0kCA_iff.mp hCA 0 0 φ hφ) Fin.elim0 Fin.elim0
  have heq : (U : Set N) = Set.univ := Set.ext fun x => by simpa [φ] using hU x
  exact heq ▸ U.coe_mem_sets

/-- The universal coded set `N` in a model of `Σ⁰₀` comprehension. -/
def codedUniv (hCA : M ⊨ sigma0kCA 0) : CodedSet M :=
  ⟨Set.univ, univ_mem_sets hCA⟩

@[simp] theorem mem_codedUniv (hCA : M ⊨ sigma0kCA 0) (x : N) : x ∈ codedUniv hCA :=
  trivial

/-- Any coded set containing every element of `N` equals `codedUniv`. -/
theorem codedUniv_eq_of_forall_mem (hCA : M ⊨ sigma0kCA 0) {U : CodedSet M}
    (hU : ∀ x : N, x ∈ U) : U = codedUniv hCA :=
  CodedSet.ext fun x => ⟨fun _ => trivial, fun _ => hU x⟩

/-- `M.sets` is closed under coded Cartesian products in any model of `basicAxioms`, `Σ⁰₀`
induction, and `Σ⁰₀` comprehension [S, II.3.1]. -/
theorem codedProd_mem_sets (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hCA : M ⊨ sigma0kCA 0) (X Y : CodedSet M) :
    codedProd (X : Set N) (Y : Set N) ∈ M.sets := by
  let φ : BareFormula L2 1 2 :=
    exLtN (&(Fin.last 0) + 1)
      (exLtN (&(Fin.last 0).castSucc + 1)
        ((.bdMem (&(Fin.last 1).castSucc) 0 ⊓ .bdMem (&(Fin.last 2)) 1) ⊓
          (&(Fin.last 0).castSucc.castSucc =' pairTerm (&(Fin.last 1).castSucc) (&(Fin.last 2)))))
  have hφ : φ.IsSigma0 0 := .of_isSigma00 (by simp [φ])
  obtain ⟨Z, hZ⟩ :=
    (M.satisfies_caInstance φ).mp (models_sigma0kCA_iff.mp hCA 0 2 φ hφ) Fin.elim0 ![X, Y]
  have heq : (Z : Set N) = codedProd (X : Set N) (Y : Set N) := Set.ext fun p => by
    rw [SetLike.mem_coe, hZ p, mem_codedProd]
    simp only [φ, BareFormula.Realize, realize_exLtN, SecondOrder.BoundedFormula.realize_inf,
      SecondOrder.BoundedFormula.realize_bdMem, SecondOrder.BoundedFormula.realize_equal,
      realize_pairTerm, realize_add, realize_one, Term.realize_var, Function.comp_apply,
      Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc, Matrix.cons_val_zero, Matrix.cons_val_one,
      SetLike.mem_coe]
    constructor
    · rintro ⟨x, -, y, -, ⟨hx, hy⟩, hp⟩
      exact ⟨x, hx, y, hy, hp⟩
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact ⟨x, (lt_add_one_iff hB).mpr (left_le_pair hB hI x y),
        y, (lt_add_one_iff hB).mpr (right_le_pair hB hI x y), ⟨hx, hy⟩, rfl⟩
  exact heq ▸ Z.coe_mem_sets

/-- Iterated quadratic pairing coding a `k`-tuple `xs : Fin k → N` as a single element of `N`. -/
def tuple : {k : ℕ} → (Fin k → N) → N
  | 0, _ => zero
  | 1, xs => xs 0
  | _ + 2, xs => pair (tuple (Fin.init xs)) (xs (Fin.last _))

@[simp] theorem tuple_zero (xs : Fin 0 → N) : tuple xs = zero :=
  (rfl)

@[simp] theorem tuple_one (xs : Fin 1 → N) : tuple xs = xs 0 :=
  (rfl)

@[simp] theorem tuple_add_two {k : ℕ} (xs : Fin (k + 2) → N) :
    tuple xs = pair (tuple (Fin.init xs)) (xs (Fin.last (k + 1))) :=
  (rfl)

theorem tuple_two (x y : N) : tuple ![x, y] = pair x y := by
  simp [tuple, Fin.init]

/-- Every coordinate of a coded `k`-tuple is bounded by `tuple xs`. -/
theorem le_tuple (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0) :
    ∀ {k : ℕ} (xs : Fin k → N) (i : Fin k), le (xs i) (tuple xs)
  | 0, _, i => i.elim0
  | 1, xs, i => by
    fin_cases i
    simp [le_refl]
  | k + 2, xs, i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [tuple_add_two]
      exact right_le_pair hB hI _ _
    · rw [tuple_add_two]
      exact le_trans hB hI (le_tuple hB hI (Fin.init xs) j) (left_le_pair hB hI _ _)

/-- Coded `k`-tupling is injective on `Fin k → N`. -/
theorem tuple_inj (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0) :
    ∀ {k : ℕ} {xs ys : Fin k → N}, tuple xs = tuple ys ↔ xs = ys
  | 0, xs, ys => ⟨fun _ => Subsingleton.elim xs ys, fun _ => rfl⟩
  | 1, xs, ys => by
    refine ⟨fun h => funext fun i => ?_, fun h => congrArg tuple h⟩
    fin_cases i
    exact h
  | k + 2, xs, ys => by
    refine ⟨fun h => ?_, fun h => congrArg tuple h⟩
    rw [tuple_add_two, tuple_add_two] at h
    obtain ⟨hinit, hlast⟩ := (pair_inj hB hI).mp h
    have hinit' : Fin.init xs = Fin.init ys := (tuple_inj hB hI).mp hinit
    exact funext <| Fin.lastCases hlast fun j => congrFun hinit' j

/-- The coded `k`-th Cartesian power `{tuple xs | ∀ i, xs i ∈ X}`. -/
def codedPow (X : Set N) (k : ℕ) : Set N :=
  {p : N | ∃ xs : Fin k → N, (∀ i, xs i ∈ X) ∧ p = tuple xs}

theorem codedPow_def (X : Set N) (k : ℕ) :
    codedPow X k = {p : N | ∃ xs : Fin k → N, (∀ i, xs i ∈ X) ∧ p = tuple xs} :=
  (rfl)

@[simp] theorem mem_codedPow {X : Set N} {k : ℕ} {p : N} :
    p ∈ codedPow X k ↔ ∃ xs : Fin k → N, (∀ i, xs i ∈ X) ∧ p = tuple xs :=
  (Iff.rfl)

/-- Membership of `tuple xs` in `codedPow X k` recovers membership of every coordinate in `X`. -/
theorem tuple_mem_codedPow_iff (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {X : Set N} {k : ℕ} {xs : Fin k → N} :
    tuple xs ∈ codedPow X k ↔ ∀ i, xs i ∈ X := by
  constructor
  · rintro ⟨ys, hy, h⟩
    obtain rfl := (tuple_inj hB hI).mp h
    exact hy
  · intro h
    exact ⟨xs, h, rfl⟩

@[simp] theorem codedPow_zero (X : Set N) : codedPow X 0 = {zero} :=
  Set.ext fun p => by
    simp only [mem_codedPow, tuple_zero, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, hp⟩ => hp, fun hp => ⟨Fin.elim0, fun i => i.elim0, hp⟩⟩

@[simp] theorem codedPow_one (X : Set N) : codedPow X 1 = X :=
  Set.ext fun p => by
    simp only [mem_codedPow, tuple_one]
    exact ⟨fun ⟨_, hxs, hp⟩ => hp ▸ hxs 0,
      fun hp => ⟨![p], fun i => by fin_cases i; exact hp, rfl⟩⟩

theorem codedPow_add_two (X : Set N) (k : ℕ) :
    codedPow X (k + 2) = codedProd (codedPow X (k + 1)) X :=
  Set.ext fun p => by
    simp only [mem_codedPow, mem_codedProd, tuple_add_two]
    constructor
    · rintro ⟨xs, hxs, hp⟩
      exact ⟨tuple (Fin.init xs), ⟨Fin.init xs, fun j => hxs j.castSucc, rfl⟩,
        xs (Fin.last (k + 1)), hxs (Fin.last (k + 1)), hp⟩
    · rintro ⟨_, ⟨ys, hys, rfl⟩, z, hz, hp⟩
      refine ⟨Fin.snoc ys z, Fin.lastCases (by simpa using hz) (fun j => by simpa using hys j), ?_⟩
      rw [Fin.init_snoc, Fin.snoc_last, hp]

theorem codedPow_two (X : Set N) : codedPow X 2 = codedProd X X := by
  rw [codedPow_add_two X 0, codedPow_one]

/-- `M.sets` is closed under finite coded Cartesian powers `codedPow X k`. -/
theorem codedPow_mem_sets (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hCA : M ⊨ sigma0kCA 0) (X : CodedSet M) :
    ∀ k : ℕ, codedPow (X : Set N) k ∈ M.sets
  | 0 => by
    let φ : BareFormula L2 1 0 := (&(Fin.last 0) =' 0 : BareFormula L2 1 0)
    have hφ : φ.IsSigma0 0 := .of_isSigma00 (by simp [φ])
    obtain ⟨Z, hZ⟩ :=
      (M.satisfies_caInstance φ).mp (models_sigma0kCA_iff.mp hCA 0 0 φ hφ) Fin.elim0 Fin.elim0
    have heq : (Z : Set N) = codedPow (X : Set N) 0 := Set.ext fun p => by
      rw [codedPow_zero, Set.mem_singleton_iff, SetLike.mem_coe, hZ p]
      simp only [φ, BareFormula.Realize, SecondOrder.BoundedFormula.realize_equal, realize_zero,
        Term.realize_var, Function.comp_apply, Sum.elim_inr, Fin.snoc_last]
    exact heq ▸ Z.coe_mem_sets
  | 1 => by
    rw [codedPow_one]
    exact X.coe_mem_sets
  | k + 2 => by
    rw [codedPow_add_two]
    exact codedProd_mem_sets hB hI hCA
      ⟨codedPow (X : Set N) (k + 1), codedPow_mem_sets hB hI hCA X (k + 1)⟩ X

end ProductsAndTuples

end TauCeti.SecondOrderArithmetic.L2

namespace TauCeti.SecondOrder.Model

open TauCeti.SecondOrderArithmetic
open scoped FirstOrder TauCeti.SecondOrder

section CodedFunctions

variable {N : Type w} [L2.Structure N] {M : Model N}

/-- `f : dom → N` is coded in `M` by its graph `{(x, f x) | x ∈ dom} ∈ M.sets` [S, II.3.1]. -/
def IsCodedFun (M : Model N) (dom : CodedSet M) (f : N → N) : Prop :=
  {p : N | ∃ x ∈ dom, p = L2.pair x (f x)} ∈ M.sets

/-- Binary coded function `dom₁ × dom₂ → N` in an `L₂`-model `M` [S, II.3.1]. -/
def IsCodedFun2 (M : Model N) (dom₁ dom₂ : CodedSet M) (f : N → N → N) : Prop :=
  {p : N | ∃ x ∈ dom₁, ∃ y ∈ dom₂, p = L2.pair (L2.pair x y) (f x y)} ∈ M.sets

theorem isCodedFun_def (dom : CodedSet M) (f : N → N) :
    M.IsCodedFun dom f ↔ {p : N | ∃ x ∈ dom, p = L2.pair x (f x)} ∈ M.sets :=
  (Iff.rfl)

theorem isCodedFun2_def (dom₁ dom₂ : CodedSet M) (f : N → N → N) :
    M.IsCodedFun2 dom₁ dom₂ f ↔
      {p : N | ∃ x ∈ dom₁, ∃ y ∈ dom₂, p = L2.pair (L2.pair x y) (f x y)} ∈ M.sets :=
  (Iff.rfl)

/-- The coded graph set of a unary coded function. -/
def IsCodedFun.graph {dom : CodedSet M} {f : N → N} (hf : M.IsCodedFun dom f) : CodedSet M :=
  ⟨{p : N | ∃ x ∈ dom, p = L2.pair x (f x)}, hf⟩

@[simp] theorem IsCodedFun.mem_graph {dom : CodedSet M} {f : N → N} (hf : M.IsCodedFun dom f)
    {p : N} : p ∈ hf.graph ↔ ∃ x ∈ dom, p = L2.pair x (f x) :=
  (Iff.rfl)

/-- Characterization of pair membership in the graph of a unary coded function. -/
theorem IsCodedFun.pair_mem_graph_iff (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {dom : CodedSet M} {f : N → N} (hf : M.IsCodedFun dom f) {x y : N} (hx : x ∈ dom) :
    L2.pair x y ∈ hf.graph ↔ y = f x := by
  constructor
  · rintro ⟨x', -, hp⟩
    obtain ⟨rfl, rfl⟩ := (L2.pair_inj hB hI).mp hp
    rfl
  · rintro rfl
    exact ⟨x, hx, rfl⟩

/-- The coded graph set of a binary coded function. -/
def IsCodedFun2.graph {dom₁ dom₂ : CodedSet M} {f : N → N → N}
    (hf : M.IsCodedFun2 dom₁ dom₂ f) : CodedSet M :=
  ⟨{p : N | ∃ x ∈ dom₁, ∃ y ∈ dom₂, p = L2.pair (L2.pair x y) (f x y)}, hf⟩

@[simp] theorem IsCodedFun2.mem_graph {dom₁ dom₂ : CodedSet M} {f : N → N → N}
    (hf : M.IsCodedFun2 dom₁ dom₂ f) {p : N} :
    p ∈ hf.graph ↔ ∃ x ∈ dom₁, ∃ y ∈ dom₂, p = L2.pair (L2.pair x y) (f x y) :=
  (Iff.rfl)

/-- Characterization of pair membership in the graph of a binary coded function. -/
theorem IsCodedFun2.pair_mem_graph_iff (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {dom₁ dom₂ : CodedSet M} {f : N → N → N} (hf : M.IsCodedFun2 dom₁ dom₂ f)
    {x y z : N} (hx : x ∈ dom₁) (hy : y ∈ dom₂) :
    L2.pair (L2.pair x y) z ∈ hf.graph ↔ z = f x y := by
  constructor
  · rintro ⟨x', -, y', -, hp⟩
    obtain ⟨hxy, rfl⟩ := (L2.pair_inj hB hI).mp hp
    obtain ⟨rfl, rfl⟩ := (L2.pair_inj hB hI).mp hxy
    rfl
  · rintro rfl
    exact ⟨x, hx, y, hy, rfl⟩

/-- Being coded depends only on the values of `f` on its domain `dom`. -/
theorem IsCodedFun.congr {dom : CodedSet M} {f f' : N → N} (hf : M.IsCodedFun dom f)
    (heq : Set.EqOn f f' dom) : M.IsCodedFun dom f' := by
  rw [isCodedFun_def]
  have h : {p : N | ∃ x ∈ dom, p = L2.pair x (f' x)} =
      {p : N | ∃ x ∈ dom, p = L2.pair x (f x)} := Set.ext fun p =>
    exists_congr fun x => and_congr_right fun hx => by rw [heq hx]
  exact h ▸ hf

/-- Being coded as a binary function depends only on values on `dom₁ × dom₂`. -/
theorem IsCodedFun2.congr {dom₁ dom₂ : CodedSet M} {f f' : N → N → N}
    (hf : M.IsCodedFun2 dom₁ dom₂ f)
    (heq : ∀ x ∈ dom₁, ∀ y ∈ dom₂, f x y = f' x y) : M.IsCodedFun2 dom₁ dom₂ f' := by
  rw [isCodedFun2_def]
  have h : {p : N | ∃ x ∈ dom₁, ∃ y ∈ dom₂, p = L2.pair (L2.pair x y) (f' x y)} =
      {p : N | ∃ x ∈ dom₁, ∃ y ∈ dom₂, p = L2.pair (L2.pair x y) (f x y)} := Set.ext fun p =>
    exists_congr fun x => and_congr_right fun hx =>
      exists_congr fun y => and_congr_right fun hy => by rw [heq x hx y hy]
  exact h ▸ hf

/-- Restricting a coded function to a smaller coded domain yields a coded function. -/
theorem IsCodedFun.restrict (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hCA : M ⊨ sigma0kCA 0) {dom dom' : CodedSet M} {f : N → N}
    (hf : M.IsCodedFun dom f) (hsub : (dom' : Set N) ⊆ dom) :
    M.IsCodedFun dom' f := by
  rw [isCodedFun_def]
  let φ : BareFormula L2 1 2 :=
    .bdMem (&(Fin.last 0)) 0 ⊓ L2.exLtN (&(Fin.last 0) + 1)
      (L2.exLtN (&(Fin.last 0).castSucc + 1)
        ((&(Fin.last 0).castSucc.castSucc ='
          L2.pairTerm (&(Fin.last 1).castSucc) (&(Fin.last 2))) ⊓
          .bdMem (&(Fin.last 1).castSucc) 1))
  have hφ : φ.IsSigma0 0 := .of_isSigma00 (by simp [φ])
  obtain ⟨G, hG⟩ :=
    (M.satisfies_caInstance φ).mp (models_sigma0kCA_iff.mp hCA 0 2 φ hφ) Fin.elim0 ![hf.graph, dom']
  have heq : (G : Set N) = {p : N | ∃ x ∈ dom', p = L2.pair x (f x)} := Set.ext fun p => by
    rw [SetLike.mem_coe, hG p]
    simp only [φ, BareFormula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_bdMem,
      L2.realize_exLtN, BoundedFormula.realize_equal, L2.realize_pairTerm, L2.realize_add,
      L2.realize_one, FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr,
      Fin.snoc_last, Fin.snoc_castSucc, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hp, x, -, y, -, hpe, hx'⟩
      rw [hpe] at hp ⊢
      exact ⟨x, hx', by rw [(hf.pair_mem_graph_iff hB hI (hsub hx')).mp hp]⟩
    · rintro ⟨x, hx', rfl⟩
      exact ⟨(hf.pair_mem_graph_iff hB hI (hsub hx')).mpr rfl,
        x, (L2.lt_add_one_iff hB).mpr (L2.left_le_pair hB hI x (f x)),
        f x, (L2.lt_add_one_iff hB).mpr (L2.right_le_pair hB hI x (f x)), rfl, hx'⟩
  exact heq ▸ G.coe_mem_sets

/-- A binary coded function `dom₁ × dom₂ → N` induces a unary coded function on the coded
Cartesian product `dom₁ × dom₂`. -/
theorem IsCodedFun2.isCodedFun_codedProd (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hCA : M ⊨ sigma0kCA 0) {dom₁ dom₂ : CodedSet M} {f : N → N → N}
    (hf : M.IsCodedFun2 dom₁ dom₂ f) {F : N → N}
    (hF : ∀ x ∈ dom₁, ∀ y ∈ dom₂, F (L2.pair x y) = f x y) :
    M.IsCodedFun ⟨L2.codedProd (dom₁ : Set N) (dom₂ : Set N),
      L2.codedProd_mem_sets hB hI hCA dom₁ dom₂⟩ F := by
  rw [isCodedFun_def]
  have heq : {p : N | ∃ q ∈ L2.codedProd (dom₁ : Set N) (dom₂ : Set N), p = L2.pair q (F q)} =
      {p : N | ∃ x ∈ dom₁, ∃ y ∈ dom₂, p = L2.pair (L2.pair x y) (f x y)} :=
    Set.ext fun p => by
      simp only [Set.mem_ofPred_eq, L2.mem_codedProd, SetLike.mem_coe]
      constructor
      · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, hp⟩
        exact ⟨x, hx, y, hy, by rwa [← hF x hx y hy]⟩
      · rintro ⟨x, hx, y, hy, hp⟩
        exact ⟨L2.pair x y, ⟨x, hx, y, hy, rfl⟩, by rwa [hF x hx y hy]⟩
  exact heq ▸ hf

/-- Conversely, a unary coded function on `dom₁ × dom₂` defines a binary coded function. -/
theorem IsCodedFun2.of_isCodedFun_codedProd (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hCA : M ⊨ sigma0kCA 0) {dom₁ dom₂ : CodedSet M} {F : N → N}
    (hF : M.IsCodedFun ⟨L2.codedProd (dom₁ : Set N) (dom₂ : Set N),
      L2.codedProd_mem_sets hB hI hCA dom₁ dom₂⟩ F) :
    M.IsCodedFun2 dom₁ dom₂ (fun x y => F (L2.pair x y)) := by
  rw [isCodedFun2_def]
  have heq : {p : N | ∃ x ∈ dom₁, ∃ y ∈ dom₂, p = L2.pair (L2.pair x y) (F (L2.pair x y))} =
      {p : N | ∃ q ∈ L2.codedProd (dom₁ : Set N) (dom₂ : Set N), p = L2.pair q (F q)} :=
    Set.ext fun p => by
      simp only [Set.mem_ofPred_eq, L2.mem_codedProd, SetLike.mem_coe]
      exact ⟨fun ⟨x, hx, y, hy, hp⟩ => ⟨L2.pair x y, ⟨x, hx, y, hy, rfl⟩, hp⟩,
        fun ⟨_, ⟨x, hx, y, hy, rfl⟩, hp⟩ => ⟨x, hx, y, hy, hp⟩⟩
  exact heq ▸ hF

/-- A function whose graph on `dom` is defined by a `Σ⁰₀` formula (with number and set
parameters) is coded in any model of `basicAxioms`, `Σ⁰₀` induction, and `Σ⁰₀` comprehension. -/
theorem isCodedFun_of_sigma00_graph (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hCA : M ⊨ sigma0kCA 0) {n s : ℕ} {dom : CodedSet M} {f : N → N}
    (φ : BareFormula L2 (n + 2) s) (hφ : φ.IsSigma00)
    (ρ : Fin n → N) (σ : Fin s → CodedSet M)
    (hdef : ∀ x ∈ dom, ∀ y : N, φ.Realize M (Fin.snoc (Fin.snoc ρ x) y) σ ↔ y = f x) :
    M.IsCodedFun dom f := by
  rw [isCodedFun_def]
  let φ' : BareFormula L2 (n + 3) (s + 1) :=
    (φ.substBoundN (Fin.snoc (Fin.snoc (fun i : Fin n => &(i.castSucc.castSucc.castSucc))
      (&(Fin.last (n + 1)).castSucc)) (&(Fin.last (n + 2))))).liftS
  let ψ : BareFormula L2 (n + 1) (s + 1) :=
    L2.exLtN (&(Fin.last n) + 1)
      (L2.exLtN (&(Fin.last n).castSucc + 1)
        (((&(Fin.last n).castSucc.castSucc ='
            L2.pairTerm (&(Fin.last (n + 1)).castSucc) (&(Fin.last (n + 2)))) ⊓
          .bdMem (&(Fin.last (n + 1)).castSucc) (Fin.last s)) ⊓ φ'))
  have hψ : ψ.IsSigma0 0 := .of_isSigma00 (by simp [ψ, φ', (hφ.substBoundN _).liftS])
  obtain ⟨G, hG⟩ :=
    (M.satisfies_caInstance ψ).mp (models_sigma0kCA_iff.mp hCA n (s + 1) ψ hψ)
      ρ (Fin.snoc σ dom)
  have heq : (G : Set N) = {p : N | ∃ x ∈ dom, p = L2.pair x (f x)} := Set.ext fun p => by
    rw [SetLike.mem_coe, hG p]
    simp only [ψ, φ', BareFormula.Realize, L2.realize_exLtN, BoundedFormula.realize_inf,
      BoundedFormula.realize_equal, L2.realize_pairTerm, BoundedFormula.realize_bdMem,
      BoundedFormula.realize_liftS, BoundedFormula.realize_substBoundN_snoc_snoc,
      L2.realize_add, L2.realize_one, FirstOrder.Language.Term.realize_var,
      Function.comp_apply, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, -, y, -, ⟨hp, hx⟩, hrel⟩
      exact ⟨x, hx, by rwa [(hdef x hx y).mp hrel] at hp⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, (L2.lt_add_one_iff hB).mpr (L2.left_le_pair hB hI x (f x)),
        f x, (L2.lt_add_one_iff hB).mpr (L2.right_le_pair hB hI x (f x)),
        ⟨rfl, hx⟩, (hdef x hx (f x)).mpr rfl⟩
  exact heq ▸ G.coe_mem_sets

private def graph2Sub (n : ℕ) : Fin (n + 3) → L2.Term (Empty ⊕ Fin (n + 4)) :=
  Fin.snoc (Fin.snoc (Fin.snoc
    (fun i : Fin n => &(i.castSucc.castSucc.castSucc.castSucc))
    (&(Fin.last (n + 1)).castSucc.castSucc))
    (&(Fin.last (n + 2)).castSucc))
    (&(Fin.last (n + 3)))

private def graph2Formula {n s : ℕ} (φ : BareFormula L2 (n + 3) s) :
    BareFormula L2 (n + 1) (s + 2) :=
  let φ' : BareFormula L2 (n + 4) (s + 2) := ((φ.substBoundN (graph2Sub n)).liftS).liftS
  L2.exLtN (&(Fin.last n) + 1)
    (L2.exLtN (&(Fin.last n).castSucc + 1)
      (L2.exLtN (&(Fin.last n).castSucc.castSucc + 1)
        (((&(Fin.last n).castSucc.castSucc.castSucc ='
            L2.pairTerm
              (L2.pairTerm (&(Fin.last (n + 1)).castSucc.castSucc)
                (&(Fin.last (n + 2)).castSucc))
              (&(Fin.last (n + 3)))) ⊓
          .bdMem (&(Fin.last (n + 1)).castSucc.castSucc) (Fin.last s).castSucc) ⊓
          .bdMem (&(Fin.last (n + 2)).castSucc) (Fin.last (s + 1)) ⊓ φ')))

/-- A binary function whose graph on `dom₁ × dom₂` is defined by a `Σ⁰₀` formula (with number
and set parameters) is coded in any model of `basicAxioms`, `Σ⁰₀` induction, and `Σ⁰₀`
comprehension. -/
theorem isCodedFun2_of_sigma00_graph (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hCA : M ⊨ sigma0kCA 0) {n s : ℕ} {dom₁ dom₂ : CodedSet M} {f : N → N → N}
    (φ : BareFormula L2 (n + 3) s) (hφ : φ.IsSigma00)
    (ρ : Fin n → N) (σ : Fin s → CodedSet M)
    (hdef : ∀ x ∈ dom₁, ∀ y ∈ dom₂, ∀ z : N,
      φ.Realize M (Fin.snoc (Fin.snoc (Fin.snoc ρ x) y) z) σ ↔ z = f x y) :
    M.IsCodedFun2 dom₁ dom₂ f := by
  rw [isCodedFun2_def]
  have hψ : (graph2Formula φ).IsSigma0 0 :=
    .of_isSigma00 (by simp [graph2Formula, (hφ.substBoundN _).liftS.liftS])
  obtain ⟨G, hG⟩ :=
    (M.satisfies_caInstance (graph2Formula φ)).mp
      (models_sigma0kCA_iff.mp hCA n (s + 2) (graph2Formula φ) hψ)
      ρ (Fin.snoc (Fin.snoc σ dom₁) dom₂)
  have hsub : ∀ p x y z : N,
      (fun i : Fin (n + 3) => (graph2Sub n i).realize (Sum.elim Empty.elim
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ρ p) x) y) z))) =
      Fin.snoc (Fin.snoc (Fin.snoc ρ x) y) z := by
    intro p x y z; ext i
    refine Fin.lastCases ?_ (Fin.lastCases ?_ (Fin.lastCases ?_ fun j => ?_)) i <;>
      simp [graph2Sub, Fin.snoc_last, Fin.snoc_castSucc]
  have heq : (G : Set N) =
      {p : N | ∃ x ∈ dom₁, ∃ y ∈ dom₂, p = L2.pair (L2.pair x y) (f x y)} :=
    Set.ext fun p => by
      rw [SetLike.mem_coe, hG p]
      simp only [graph2Formula, BareFormula.Realize, L2.realize_exLtN, BoundedFormula.realize_inf,
        BoundedFormula.realize_equal, L2.realize_pairTerm, BoundedFormula.realize_bdMem,
        BoundedFormula.realize_liftS, BoundedFormula.realize_substBoundN, hsub,
        L2.realize_add, L2.realize_one, FirstOrder.Language.Term.realize_var,
        Function.comp_apply, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, -, y, -, z, -, ⟨⟨hp, hx⟩, hy⟩, hrel⟩
        exact ⟨x, hx, y, hy, by rwa [(hdef x hx y hy z).mp hrel] at hp⟩
      · rintro ⟨x, hx, y, hy, rfl⟩
        have hxy := L2.left_le_pair hB hI (L2.pair x y) (f x y)
        exact ⟨x, (L2.lt_add_one_iff hB).mpr (L2.le_trans hB hI (L2.left_le_pair hB hI x y) hxy),
          y, (L2.lt_add_one_iff hB).mpr (L2.le_trans hB hI (L2.right_le_pair hB hI x y) hxy),
          f x y, (L2.lt_add_one_iff hB).mpr (L2.right_le_pair hB hI _ _),
          ⟨⟨rfl, hx⟩, hy⟩, (hdef x hx y hy (f x y)).mpr rfl⟩
  exact heq ▸ G.coe_mem_sets

/-- Every `L₂`-term (with number parameters) defines a coded unary function on any coded domain. -/
theorem isCodedFun_of_term (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hCA : M ⊨ sigma0kCA 0) {n : ℕ} (dom : CodedSet M)
    (t : L2.Term (Empty ⊕ Fin (n + 1))) (ρ : Fin n → N) :
    M.IsCodedFun dom (fun x => t.realize (Sum.elim Empty.elim (Fin.snoc ρ x))) := by
  let φ : BareFormula L2 (n + 2) 0 := &(Fin.last (n + 1)) =' t.liftAt 1 (n + 1)
  refine isCodedFun_of_sigma00_graph hB hI hCA φ (by simp [φ]) ρ Fin.elim0 fun x _ y => ?_
  simp only [φ, BareFormula.Realize, BoundedFormula.realize_equal,
    FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr, Fin.snoc_last,
    FirstOrder.Language.Term.realize_liftAt_one_snoc]

/-- Every `L₂`-term (with number parameters) defines a coded binary function on any pair of
coded domains. -/
theorem isCodedFun2_of_term (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hCA : M ⊨ sigma0kCA 0) {n : ℕ} (dom₁ dom₂ : CodedSet M)
    (t : L2.Term (Empty ⊕ Fin (n + 2))) (ρ : Fin n → N) :
    M.IsCodedFun2 dom₁ dom₂
      (fun x y => t.realize (Sum.elim Empty.elim (Fin.snoc (Fin.snoc ρ x) y))) := by
  let φ : BareFormula L2 (n + 3) 0 := &(Fin.last (n + 2)) =' t.liftAt 1 (n + 2)
  refine isCodedFun2_of_sigma00_graph hB hI hCA φ (by simp [φ]) ρ Fin.elim0
    fun x _ y _ z => ?_
  simp only [φ, BareFormula.Realize, BoundedFormula.realize_equal,
    FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr, Fin.snoc_last,
    FirstOrder.Language.Term.realize_liftAt_one_snoc]

/-- Constant functions are coded on any coded domain. -/
theorem isCodedFun_const (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hCA : M ⊨ sigma0kCA 0) (dom : CodedSet M) (c : N) :
    M.IsCodedFun dom (fun _ => c) := by
  have h := isCodedFun_of_term hB hI hCA dom (&(Fin.last 0).castSucc : L2.Term (Empty ⊕ Fin 2)) ![c]
  exact h.congr fun x _ => by
    simp only [FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr,
      Fin.snoc_castSucc, Fin.last_zero, Matrix.cons_val_zero]

/-- The identity function is coded on any coded domain. -/
theorem isCodedFun_id (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hCA : M ⊨ sigma0kCA 0) (dom : CodedSet M) :
    M.IsCodedFun dom id := by
  have h := isCodedFun_of_term hB hI hCA dom (&(Fin.last 0) : L2.Term (Empty ⊕ Fin 1)) Fin.elim0
  exact h.congr fun x _ => by
    simp only [FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr,
      Fin.snoc_last, id_eq]

/-- Pairing two coded unary functions with the same domain yields a coded unary function. -/
theorem IsCodedFun.pair (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hCA : M ⊨ sigma0kCA 0) {dom : CodedSet M} {f₁ f₂ : N → N}
    (hf₁ : M.IsCodedFun dom f₁) (hf₂ : M.IsCodedFun dom f₂) :
    M.IsCodedFun dom (fun x => L2.pair (f₁ x) (f₂ x)) := by
  let φ : BareFormula L2 2 2 :=
    L2.exLtN (&(Fin.last 1) + 1)
      (L2.exLtN (&(Fin.last 1).castSucc + 1)
        (((&(Fin.last 1).castSucc.castSucc ='
            L2.pairTerm (&(Fin.last 2).castSucc) (&(Fin.last 3))) ⊓
          .bdMem (L2.pairTerm (&(Fin.last 0).castSucc.castSucc.castSucc)
            (&(Fin.last 2).castSucc)) 0) ⊓
          .bdMem (L2.pairTerm (&(Fin.last 0).castSucc.castSucc.castSucc) (&(Fin.last 3))) 1))
  refine isCodedFun_of_sigma00_graph hB hI hCA φ (by simp [φ]) Fin.elim0
    ![hf₁.graph, hf₂.graph] fun x hx z => ?_
  simp only [φ, BareFormula.Realize, L2.realize_exLtN, BoundedFormula.realize_inf,
    BoundedFormula.realize_equal, L2.realize_pairTerm, BoundedFormula.realize_bdMem,
    L2.realize_add, L2.realize_one, FirstOrder.Language.Term.realize_var,
    Function.comp_apply, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨_, -, _, -, ⟨hz, h1⟩, h2⟩
    rwa [(hf₁.pair_mem_graph_iff hB hI hx).mp h1, (hf₂.pair_mem_graph_iff hB hI hx).mp h2] at hz
  · intro hz
    exact ⟨f₁ x, (L2.lt_add_one_iff hB).mpr (hz ▸ L2.left_le_pair hB hI _ _),
      f₂ x, (L2.lt_add_one_iff hB).mpr (hz ▸ L2.right_le_pair hB hI _ _),
      ⟨hz, (hf₁.pair_mem_graph_iff hB hI hx).mpr rfl⟩,
      (hf₂.pair_mem_graph_iff hB hI hx).mpr rfl⟩

/-- Tupling finitely many coded unary functions with the same domain yields a coded function. -/
theorem IsCodedFun.tuple (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hCA : M ⊨ sigma0kCA 0) {dom : CodedSet M} :
    ∀ {k : ℕ} {gs : Fin k → N → N}, (∀ i, M.IsCodedFun dom (gs i)) →
      M.IsCodedFun dom (fun x => L2.tuple (fun i => gs i x))
  | 0, _, _ => isCodedFun_const hB hI hCA dom L2.zero
  | 1, gs, hgs => by simpa [L2.tuple] using hgs 0
  | k + 2, gs, hgs => by
    have hinit : M.IsCodedFun dom (fun x => L2.tuple (Fin.init fun i => gs i x)) :=
      IsCodedFun.tuple hB hI hCA fun j => hgs j.castSucc
    simpa [L2.tuple_add_two] using hinit.pair hB hI hCA (hgs (Fin.last (k + 1)))

private def compSigmaMat : BareFormula L2 2 3 :=
  L2.exLtN (&(Fin.last 0).castSucc + 1)
    (L2.exLtN (&(Fin.last 0).castSucc.castSucc + 1)
      (((&(Fin.last 0).castSucc.castSucc.castSucc ='
          L2.pairTerm (&(Fin.last 2).castSucc) (&(Fin.last 3))) ⊓
          .bdMem (&(Fin.last 2).castSucc) 0) ⊓
        (.bdMem (L2.pairTerm (&(Fin.last 2).castSucc) (&(Fin.last 1).castSucc.castSucc)) 1 ⊓
          .bdMem (L2.pairTerm (&(Fin.last 1).castSucc.castSucc) (&(Fin.last 3))) 2)))

private def compPiMat : BareFormula L2 2 3 :=
  L2.exLtN (&(Fin.last 0).castSucc + 1)
    (L2.exLtN (&(Fin.last 0).castSucc.castSucc + 1)
      (((&(Fin.last 0).castSucc.castSucc.castSucc ='
          L2.pairTerm (&(Fin.last 2).castSucc) (&(Fin.last 3))) ⊓
          .bdMem (&(Fin.last 2).castSucc) 0) ⊓
        (.bdMem (L2.pairTerm (&(Fin.last 2).castSucc) (&(Fin.last 1).castSucc.castSucc)) 1 ⟹
          .bdMem (L2.pairTerm (&(Fin.last 1).castSucc.castSucc) (&(Fin.last 3))) 2)))

private theorem comp_sigma_iff_pi (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {X Y : CodedSet M} {f g : N → N} (hf : M.IsCodedFun X f) (hg : M.IsCodedFun Y g) (p : N) :
    BareFormula.Realize (∃ⁿ compSigmaMat) M (Fin.snoc Fin.elim0 p) ![X, hf.graph, hg.graph] ↔
      BareFormula.Realize (∀ⁿ compPiMat) M (Fin.snoc Fin.elim0 p) ![X, hf.graph, hg.graph] := by
  simp only [compSigmaMat, compPiMat, BareFormula.Realize, BoundedFormula.realize_exN,
    BoundedFormula.realize_allN, L2.realize_exLtN, BoundedFormula.realize_inf,
    BoundedFormula.realize_imp, BoundedFormula.realize_equal, L2.realize_pairTerm,
    BoundedFormula.realize_bdMem, L2.realize_add, L2.realize_one,
    FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr,
    Fin.snoc_last, Fin.snoc_castSucc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · rintro ⟨y, x, hxp, z, hzp, ⟨hp, hx⟩, hxy, hyz⟩ y'
    refine ⟨x, hxp, z, hzp, ⟨hp, hx⟩, fun hxy' => ?_⟩
    have heq : y' = y := by
      rw [(hf.pair_mem_graph_iff hB hI hx).mp hxy', (hf.pair_mem_graph_iff hB hI hx).mp hxy]
    rwa [heq]
  · intro hall
    obtain ⟨x, hxp, z, hzp, ⟨hp, hx⟩, -⟩ := hall L2.zero
    obtain ⟨_, _, _, _, ⟨hp', _⟩, himp⟩ := hall (f x)
    obtain ⟨rfl, rfl⟩ := (L2.pair_inj hB hI).mp (hp.symm.trans hp')
    exact ⟨f x, x, hxp, z, hzp, ⟨hp, hx⟩,
      (hf.pair_mem_graph_iff hB hI hx).mpr rfl,
      himp ((hf.pair_mem_graph_iff hB hI hx).mpr rfl)⟩

/-- Composition of coded functions in a model of `basicAxioms`, `Σ⁰₀` induction, and `Δ⁰₁`
comprehension: if `f` is coded on `X`, `g` is coded on `Y`, and `f` maps `X` into `Y`, then
`g ∘ f` is coded on `X` [S, II.3.2]. -/
theorem IsCodedFun.comp (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hCA : M ⊨ delta01CA) {X Y : CodedSet M} {f g : N → N}
    (hf : M.IsCodedFun X f) (hg : M.IsCodedFun Y g) (hmaps : Set.MapsTo f X Y) :
    M.IsCodedFun X (g ∘ f) := by
  rw [isCodedFun_def]
  have hσ : (∃ⁿ compSigmaMat).IsSigma0 1 := .exN (.of_isSigma00 (by simp [compSigmaMat]))
  have hπ : (∀ⁿ compPiMat).IsPi0 1 := .allN (.of_isSigma00 (by simp [compPiMat]))
  obtain ⟨G, hG⟩ := (M.satisfies_deltaCAInstance (∃ⁿ compSigmaMat) (∀ⁿ compPiMat)).mp
    (models_delta0kCA_iff.mp hCA 0 3 (∃ⁿ compSigmaMat) (∀ⁿ compPiMat) hσ hπ)
    Fin.elim0 ![X, hf.graph, hg.graph] (comp_sigma_iff_pi hB hI hf hg)
  have heq : (G : Set N) = {p : N | ∃ x ∈ X, p = L2.pair x (g (f x))} := Set.ext fun p => by
    rw [SetLike.mem_coe, hG p]
    simp only [compSigmaMat, BareFormula.Realize, BoundedFormula.realize_exN, L2.realize_exLtN,
      BoundedFormula.realize_inf, BoundedFormula.realize_equal, L2.realize_pairTerm,
      BoundedFormula.realize_bdMem, L2.realize_add, L2.realize_one,
      FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr,
      Fin.snoc_last, Fin.snoc_castSucc, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, x, -, z, -, ⟨hp, hx⟩, hxy, hyz⟩
      have hy : y = f x := (hf.pair_mem_graph_iff hB hI hx).mp hxy
      rw [hy] at hyz
      exact ⟨x, hx, by rwa [(hg.pair_mem_graph_iff hB hI (hmaps hx)).mp hyz] at hp⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨f x, x, (L2.lt_add_one_iff hB).mpr (L2.left_le_pair hB hI x (g (f x))),
        g (f x), (L2.lt_add_one_iff hB).mpr (L2.right_le_pair hB hI x (g (f x))),
        ⟨rfl, hx⟩, (hf.pair_mem_graph_iff hB hI hx).mpr rfl,
        (hg.pair_mem_graph_iff hB hI (hmaps hx)).mpr rfl⟩
  exact heq ▸ G.coe_mem_sets

/-- Generalized composition of a coded function with a finite tuple of coded functions. -/
theorem IsCodedFun.comp_tuple (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hCA : M ⊨ delta01CA) {k : ℕ} {X Y : CodedSet M} {gs : Fin k → N → N} {f : N → N}
    (hgs : ∀ i, M.IsCodedFun X (gs i)) (hf : M.IsCodedFun Y f)
    (hmaps : ∀ x ∈ X, L2.tuple (fun i => gs i x) ∈ Y) :
    M.IsCodedFun X (fun x => f (L2.tuple (fun i => gs i x))) :=
  (IsCodedFun.tuple hB hI (models_sigma0kCA_zero_of_models_delta0kCA hCA) hgs).comp
    hB hI hCA hf hmaps

/-- Composition of a coded binary function with two coded unary functions on the same domain. -/
theorem IsCodedFun2.comp (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hCA : M ⊨ delta01CA) {X Y₁ Y₂ : CodedSet M} {f₁ f₂ : N → N} {g : N → N → N}
    (hf₁ : M.IsCodedFun X f₁) (hf₂ : M.IsCodedFun X f₂) (hg : M.IsCodedFun2 Y₁ Y₂ g)
    (h₁ : Set.MapsTo f₁ X Y₁) (h₂ : Set.MapsTo f₂ X Y₂) :
    M.IsCodedFun X (fun x => g (f₁ x) (f₂ x)) := by
  classical
  have hCA0 := models_sigma0kCA_zero_of_models_delta0kCA hCA
  let G : N → N := fun p =>
    if h : ∃ x ∈ Y₁, ∃ y ∈ Y₂, p = L2.pair x y then
      g h.choose h.choose_spec.2.choose
    else L2.zero
  have hG : ∀ x ∈ Y₁, ∀ y ∈ Y₂, G (L2.pair x y) = g x y := by
    intro x hx y hy
    have hex : ∃ x' ∈ Y₁, ∃ y' ∈ Y₂, L2.pair x y = L2.pair x' y' := ⟨x, hx, y, hy, rfl⟩
    simp only [G, dite_eq_left hex]
    have hpe : L2.pair x y = L2.pair hex.choose hex.choose_spec.2.choose :=
      hex.choose_spec.2.choose_spec.2
    obtain ⟨hxe, hye⟩ := (L2.pair_inj hB hI).mp hpe
    exact congrArg₂ g hxe.symm hye.symm
  have hcomp := (hf₁.pair hB hI hCA0 hf₂).comp hB hI hCA
    (hg.isCodedFun_codedProd hB hI hCA0 hG)
    (fun x hx => (L2.pair_mem_codedProd_iff hB hI).mpr ⟨h₁ hx, h₂ hx⟩)
  exact hcomp.congr fun x hx => hG (f₁ x) (h₁ hx) (f₂ x) (h₂ hx)

end CodedFunctions

end TauCeti.SecondOrder.Model

namespace TauCeti.SecondOrderArithmetic

open TauCeti.SecondOrder
open scoped FirstOrder TauCeti.SecondOrder

section Minimization

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

/-- Closure under unbounded minimization for total parameter-witnessed coded functions in models
of `basicAxioms`, `Σ⁰₀` induction, and `Σ⁰₀` comprehension: if `f` is coded on `U × P` (with
`U` universal) and for every `n ∈ P` some `m` satisfies `f(m, n) = c`, then
`g(n) = μm (f(m, n) = c)` is coded on `P` [S, II.3.5]. -/
theorem exists_minimization (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hCA : M ⊨ sigma0kCA 0) (U P : CodedSet M) (hU : ∀ x : N, x ∈ U)
    (f : N → N → N) (hf : M.IsCodedFun2 U P f) (c : N)
    (htot : ∀ n ∈ P, ∃ m : N, f m n = c) :
    ∃ g : N → N, M.IsCodedFun P g ∧
      ∀ n ∈ P, f (g n) n = c ∧ ∀ i : N, L2.lt i (g n) → f i n ≠ c := by
  classical
  have hmin : ∀ n ∈ P, ∃ m : N, f m n = c ∧ ∀ i : N, L2.lt i m → f i n ≠ c := by
    intro n hn
    let ψ : BareFormula L2 3 1 := .bdMem (L2.pairTerm (L2.pairTerm (&2) (&1)) (&0)) 0
    exact exists_least_of_models_sigma0kInd_zero hB hI ψ (by simp [ψ]) ![c, n] ![hf.graph]
      (fun m => by simpa [ψ, eq_comm] using hf.pair_mem_graph_iff hB hI (hU m) hn) (htot n hn)
  let g : N → N := fun n => if hn : n ∈ P then (hmin n hn).choose else L2.zero
  have hg_spec : ∀ n ∈ P, f (g n) n = c ∧ ∀ i : N, L2.lt i (g n) → f i n ≠ c :=
    fun n hn => by simpa [g, dite_eq_left hn] using (hmin n hn).choose_spec
  let φ : BareFormula L2 3 1 :=
    .bdMem (L2.pairTerm (L2.pairTerm (&(Fin.last 2)) (&(Fin.last 1).castSucc))
        (&(Fin.last 0).castSucc.castSucc)) 0 ⊓
      L2.allLtN (&(Fin.last 2))
        (∼(.bdMem (L2.pairTerm (L2.pairTerm (&(Fin.last 3)) (&(Fin.last 1).castSucc.castSucc))
            (&(Fin.last 0).castSucc.castSucc.castSucc)) 0))
  have hg : M.IsCodedFun P g :=
    Model.isCodedFun_of_sigma00_graph hB hI hCA φ (by simp [φ]) ![c] ![hf.graph]
      fun n hn m => by
        simp only [φ, BareFormula.Realize, BoundedFormula.realize_inf,
          BoundedFormula.realize_bdMem, L2.realize_pairTerm, L2.realize_allLtN,
          BoundedFormula.realize_not, FirstOrder.Language.Term.realize_var,
          Function.comp_apply, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc,
          Matrix.cons_val_zero]
        rw [hf.pair_mem_graph_iff hB hI (hU m) hn]
        have hmem_all : ∀ i : N, L2.pair (L2.pair i n) c ∈ hf.graph ↔ c = f i n :=
          fun i => hf.pair_mem_graph_iff hB hI (hU i) hn
        constructor
        · rintro ⟨hfm, hlt⟩
          rcases L2.lt_trichotomy hB hI m (g n) with h | h | h
          · exact absurd hfm.symm ((hg_spec n hn).2 m h)
          · exact h
          · exact absurd ((hmem_all (g n)).mpr (hg_spec n hn).1.symm) (hlt (g n) h)
        · rintro rfl
          exact ⟨(hg_spec n hn).1.symm, fun i hi he =>
            (hg_spec n hn).2 i hi ((hmem_all i).mp he).symm⟩
  exact ⟨g, hg, hg_spec⟩

end Minimization

end TauCeti.SecondOrderArithmetic
