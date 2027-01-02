/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Coding.Product
import TauCeti.ModelTheory.Semantics
import TauCeti.SecondOrderArithmetic.Subsystems.Induction

/-!
# Coded functions and minimization in models of `RCA₀`

This file develops coded functions (represented by their graphs under the quadratic pairing map
`L2.pair`), domain restriction, closure under pairing, tupling, and composition, and unbounded
minimization for total parameter-witnessed coded functions inside models of `RCA₀`
[S, §§II.3.1–II.3.2, II.3.5].

## Main definitions

* `TauCeti.SecondOrder.Model.IsCodedFun` and `IsCodedFun2`: unary and binary functions coded by
  their graphs inside a second-order model `M`.

## Main results

* `TauCeti.SecondOrder.Model.isCodedFun_of_sigma00_graph`, `isCodedFun2_of_sigma00_graph`,
  `isCodedFun_of_term`, and `isCodedFun2_of_term`: coded functions from `Σ⁰₀` graphs and
  `L₂`-terms.
* `TauCeti.SecondOrder.Model.IsCodedFun.restrict` and `IsCodedFun2.restrict`: domain restriction
  for unary and binary coded functions.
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

namespace TauCeti.SecondOrder.Model

open TauCeti.SecondOrderArithmetic
open scoped FirstOrder TauCeti.SecondOrder

section CodedFunctions

variable {N : Type w} [L2.Structure N] {M : Model N}

/-- `f : dom → N` is coded in `M` by its graph `{(x, f x) | x ∈ dom} ∈ M.sets` [S, II.3.1]. -/
def IsCodedFun (M : Model N) (dom : CodedSet M) (f : N → N) : Prop :=
  (fun x => L2.pair x (f x)) '' (dom : Set N) ∈ M.sets

/-- Binary coded function `dom₁ × dom₂ → N` in an `L₂`-model `M` [S, II.3.1]. -/
def IsCodedFun2 (M : Model N) (dom₁ dom₂ : CodedSet M) (f : N → N → N) : Prop :=
  Set.image2 (fun x y => L2.pair (L2.pair x y) (f x y)) (dom₁ : Set N) (dom₂ : Set N) ∈ M.sets

theorem isCodedFun_def (dom : CodedSet M) (f : N → N) :
    M.IsCodedFun dom f ↔ (fun x => L2.pair x (f x)) '' (dom : Set N) ∈ M.sets :=
  (Iff.rfl)

theorem isCodedFun2_def (dom₁ dom₂ : CodedSet M) (f : N → N → N) :
    M.IsCodedFun2 dom₁ dom₂ f ↔
      Set.image2 (fun x y => L2.pair (L2.pair x y) (f x y)) (dom₁ : Set N) (dom₂ : Set N) ∈
        M.sets :=
  (Iff.rfl)

/-- The coded graph set of a unary coded function. -/
def IsCodedFun.graph {dom : CodedSet M} {f : N → N} (hf : M.IsCodedFun dom f) : CodedSet M :=
  ⟨(fun x => L2.pair x (f x)) '' (dom : Set N), (isCodedFun_def dom f).mp hf⟩

@[simp] theorem IsCodedFun.coe_graph {dom : CodedSet M} {f : N → N} (hf : M.IsCodedFun dom f) :
    (hf.graph : Set N) = (fun x => L2.pair x (f x)) '' (dom : Set N) :=
  (rfl)

@[simp] theorem IsCodedFun.mem_graph {dom : CodedSet M} {f : N → N} (hf : M.IsCodedFun dom f)
    {p : N} : p ∈ hf.graph ↔ ∃ x ∈ dom, p = L2.pair x (f x) := by
  rw [IsCodedFun.graph, CodedSet.mem_mk, Set.mem_image]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

/-- Membership of `(x, y)` in `hf.graph` recovers both `x ∈ dom` and `y = f x`. -/
theorem IsCodedFun.mem_dom_and_eq_of_pair_mem_graph (hB : M ⊨ basicAxioms)
    (hI : M ⊨ sigma0kInd 0) {dom : CodedSet M} {f : N → N} (hf : M.IsCodedFun dom f)
    {x y : N} (h : L2.pair x y ∈ hf.graph) : x ∈ dom ∧ y = f x := by
  obtain ⟨x', hx', hp⟩ := hf.mem_graph.mp h
  obtain ⟨rfl, rfl⟩ := (L2.pair_inj hB hI).mp hp
  exact ⟨hx', rfl⟩

/-- Characterization of pair membership in the graph of a unary coded function. -/
theorem IsCodedFun.pair_mem_graph_iff (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {dom : CodedSet M} {f : N → N} (hf : M.IsCodedFun dom f) {x y : N} (hx : x ∈ dom) :
    L2.pair x y ∈ hf.graph ↔ y = f x :=
  ⟨fun h => (hf.mem_dom_and_eq_of_pair_mem_graph hB hI h).2,
    fun h => hf.mem_graph.mpr ⟨x, hx, h ▸ rfl⟩⟩

/-- A total coded function increasing at each successor grows by at least the increment
of its argument, even for nonstandard increments. -/
theorem IsCodedFun.add_le_apply_add (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {U : CodedSet M} {p : N → N} (hp : M.IsCodedFun U p) (hU : ∀ x : N, x ∈ U)
    (hs : ∀ i, L2.lt (p i) (p (L2.add i L2.one))) (i k : N) :
    L2.le (L2.add (p i) k) (p (L2.add i k)) := by
  -- Test the lower bound by excluding smaller values from the graph.
  let φ : BareFormula L2 3 1 := ∼(L2.exLtN (&1 + &2)
    (.bdMem (L2.pairTerm (&0 + &2) (&3)) 0))
  refine induction_of_models_sigma0kInd hI φ (.of_isSigma00 (by simp [φ])) ![i, p i]
    ![hp.graph] (P := fun j => L2.le (L2.add (p i) j) (p (L2.add i j))) ?_ ?_ ?_ k
  · intro j
    simp [φ, -not_exists, hp.pair_mem_graph_iff hB hI (hU _), ← L2.not_lt hB hI]
  · rw [L2.add_zero hB, L2.add_zero hB]
    exact L2.le_refl _
  · intro j hj
    rw [L2.add_add_one hB, L2.add_add_one hB, L2.add_one_le_iff hB hI]
    exact L2.lt_of_le_of_lt hB hI hj (hs _)

/-- A total coded function increasing at successors dominates the identity. -/
theorem IsCodedFun.le_apply_of_lt_succ (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {U : CodedSet M} {p : N → N} (hp : M.IsCodedFun U p) (hU : ∀ x : N, x ∈ U)
    (hs : ∀ i, L2.lt (p i) (p (L2.add i L2.one))) (x : N) : L2.le x (p x) := by
  have h := hp.add_le_apply_add hB hI hU hs L2.zero x
  rw [L2.zero_add hB hI] at h
  exact L2.le_trans hB hI (L2.le_add_left hB hI _ _) h

/-- The coded graph set of a binary coded function. -/
def IsCodedFun2.graph {dom₁ dom₂ : CodedSet M} {f : N → N → N}
    (hf : M.IsCodedFun2 dom₁ dom₂ f) : CodedSet M :=
  ⟨Set.image2 (fun x y => L2.pair (L2.pair x y) (f x y)) (dom₁ : Set N) (dom₂ : Set N),
    (isCodedFun2_def dom₁ dom₂ f).mp hf⟩

@[simp] theorem IsCodedFun2.coe_graph {dom₁ dom₂ : CodedSet M} {f : N → N → N}
    (hf : M.IsCodedFun2 dom₁ dom₂ f) :
    (hf.graph : Set N) =
      Set.image2 (fun x y => L2.pair (L2.pair x y) (f x y)) (dom₁ : Set N) (dom₂ : Set N) :=
  (rfl)

@[simp] theorem IsCodedFun2.mem_graph {dom₁ dom₂ : CodedSet M} {f : N → N → N}
    (hf : M.IsCodedFun2 dom₁ dom₂ f) {p : N} :
    p ∈ hf.graph ↔ ∃ x ∈ dom₁, ∃ y ∈ dom₂, p = L2.pair (L2.pair x y) (f x y) := by
  rw [IsCodedFun2.graph, CodedSet.mem_mk, Set.mem_image2]
  exact exists_congr fun _ => and_congr_right fun _ =>
    exists_congr fun _ => and_congr_right fun _ => eq_comm

/-- Membership of `((x, y), z)` in `hf.graph` recovers domain membership and `z = f x y`. -/
theorem IsCodedFun2.mem_dom_and_eq_of_pair_mem_graph (hB : M ⊨ basicAxioms)
    (hI : M ⊨ sigma0kInd 0) {dom₁ dom₂ : CodedSet M} {f : N → N → N}
    (hf : M.IsCodedFun2 dom₁ dom₂ f) {x y z : N}
    (h : L2.pair (L2.pair x y) z ∈ hf.graph) : x ∈ dom₁ ∧ y ∈ dom₂ ∧ z = f x y := by
  obtain ⟨x', hx', y', hy', hp⟩ := hf.mem_graph.mp h
  obtain ⟨hxy, rfl⟩ := (L2.pair_inj hB hI).mp hp
  obtain ⟨rfl, rfl⟩ := (L2.pair_inj hB hI).mp hxy
  exact ⟨hx', hy', rfl⟩

/-- Characterization of pair membership in the graph of a binary coded function. -/
theorem IsCodedFun2.pair_mem_graph_iff (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {dom₁ dom₂ : CodedSet M} {f : N → N → N} (hf : M.IsCodedFun2 dom₁ dom₂ f)
    {x y z : N} (hx : x ∈ dom₁) (hy : y ∈ dom₂) :
    L2.pair (L2.pair x y) z ∈ hf.graph ↔ z = f x y :=
  ⟨fun h => (hf.mem_dom_and_eq_of_pair_mem_graph hB hI h).2.2,
    fun h => hf.mem_graph.mpr ⟨x, hx, y, hy, h ▸ rfl⟩⟩

/-- Being coded depends only on the values of `f` on its domain `dom`. -/
theorem IsCodedFun.congr {dom : CodedSet M} {f f' : N → N} (hf : M.IsCodedFun dom f)
    (heq : Set.EqOn f f' dom) : M.IsCodedFun dom f' := by
  rw [isCodedFun_def, ← Set.image_congr fun x hx => congrArg (L2.pair x) (heq hx)]
  exact hf

/-- Being coded as a binary function depends only on values on `dom₁ × dom₂`. -/
theorem IsCodedFun2.congr {dom₁ dom₂ : CodedSet M} {f f' : N → N → N}
    (hf : M.IsCodedFun2 dom₁ dom₂ f)
    (heq : ∀ x ∈ dom₁, ∀ y ∈ dom₂, f x y = f' x y) : M.IsCodedFun2 dom₁ dom₂ f' := by
  rw [isCodedFun2_def, ← Set.image2_congr fun x hx y hy =>
    congrArg (L2.pair (L2.pair x y)) (heq x hx y hy)]
  exact hf

/-- If `f` is a binary coded function on `dom₁ × dom₂` whose coded Cartesian product is in
`M.sets`, then any unary function `F` satisfying `F (L2.pair x y) = f x y` for all `x ∈ dom₁`
and `y ∈ dom₂` is coded on that coded product. -/
theorem IsCodedFun2.isCodedFun_codedProd {dom₁ dom₂ : CodedSet M} {f : N → N → N}
    (hprod : (dom₁ : Set N).codedProd (dom₂ : Set N) ∈ M.sets)
    (hf : M.IsCodedFun2 dom₁ dom₂ f) {F : N → N}
    (hF : ∀ x ∈ dom₁, ∀ y ∈ dom₂, F (L2.pair x y) = f x y) :
    M.IsCodedFun ⟨(dom₁ : Set N).codedProd (dom₂ : Set N), hprod⟩ F := by
  rw [isCodedFun_def, CodedSet.coe_mk, Set.codedProd_def, Set.image_image2,
    Set.image2_congr fun x hx y hy => congrArg (L2.pair (L2.pair x y)) (hF x hx y hy)]
  exact hf

/-- Conversely, a unary coded function on a coded Cartesian product `dom₁ × dom₂` defines a
binary coded function. -/
theorem IsCodedFun2.of_isCodedFun_codedProd {dom₁ dom₂ : CodedSet M} {F : N → N}
    (hprod : (dom₁ : Set N).codedProd (dom₂ : Set N) ∈ M.sets)
    (hF : M.IsCodedFun ⟨(dom₁ : Set N).codedProd (dom₂ : Set N), hprod⟩ F) :
    M.IsCodedFun2 dom₁ dom₂ (fun x y => F (L2.pair x y)) := by
  rw [isCodedFun2_def, ← Set.image_image2 L2.pair (fun q => L2.pair q (F q)),
    ← Set.codedProd_def, ← CodedSet.coe_mk hprod]
  exact hF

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
    (φ.substBoundN (FirstOrder.Language.Term.liftSubst (FirstOrder.Language.Term.liftSubst
      (fun i : Fin n => (&(i.castSucc) : L2.Term (Empty ⊕ Fin (n + 1))))))).liftS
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
  have heq : (G : Set N) = (fun x => L2.pair x (f x)) '' (dom : Set N) := Set.ext fun p => by
    rw [SetLike.mem_coe, hG p, Set.mem_image]
    simp only [ψ, φ', BareFormula.Realize, L2.realize_exLtN, BoundedFormula.realize_inf,
      BoundedFormula.realize_equal, L2.realize_pairTerm, BoundedFormula.realize_bdMem,
      BoundedFormula.realize_liftS, BoundedFormula.realize_substBoundN,
      FirstOrder.Language.Term.realize_liftSubst,
      L2.realize_add, L2.realize_one, FirstOrder.Language.Term.realize_var,
      Function.comp_apply, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc, SetLike.mem_coe]
    constructor
    · rintro ⟨x, -, y, -, ⟨hp, hx⟩, hrel⟩
      exact ⟨x, hx, by rw [← (hdef x hx y).mp hrel, hp]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, (L2.lt_add_one_iff hB).mpr (L2.left_le_pair hB hI x (f x)),
        f x, (L2.lt_add_one_iff hB).mpr (L2.right_le_pair hB hI x (f x)),
        ⟨rfl, hx⟩, (hdef x hx (f x)).mpr rfl⟩
  exact heq ▸ G.coe_mem_sets

/-- Restricting a coded function to a smaller coded domain yields a coded function. -/
theorem IsCodedFun.restrict (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hCA : M ⊨ sigma0kCA 0) {dom dom' : CodedSet M} {f : N → N}
    (hf : M.IsCodedFun dom f) (hsub : (dom' : Set N) ⊆ dom) :
    M.IsCodedFun dom' f := by
  let φ : BareFormula L2 2 1 := .bdMem (L2.pairTerm (&(Fin.last 0).castSucc) (&(Fin.last 1))) 0
  refine isCodedFun_of_sigma00_graph hB hI hCA φ (by simp [φ]) Fin.elim0 ![hf.graph]
    fun x hx y => ?_
  simp only [φ, BareFormula.Realize, BoundedFormula.realize_bdMem, L2.realize_pairTerm,
    FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr,
    Fin.snoc_last, Fin.snoc_castSucc, Matrix.cons_val_zero]
  exact hf.pair_mem_graph_iff hB hI (hsub hx)

private def graph2Formula {n s : ℕ} (φ : BareFormula L2 (n + 3) s) :
    BareFormula L2 (n + 1) (s + 2) :=
  let φ' : BareFormula L2 (n + 4) (s + 2) :=
    ((φ.substBoundN (FirstOrder.Language.Term.liftSubst (FirstOrder.Language.Term.liftSubst
      (FirstOrder.Language.Term.liftSubst
        (fun i : Fin n => (&(i.castSucc) : L2.Term (Empty ⊕ Fin (n + 1)))))))).liftS).liftS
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
  have heq : (G : Set N) =
      Set.image2 (fun x y => L2.pair (L2.pair x y) (f x y)) (dom₁ : Set N) (dom₂ : Set N) :=
    Set.ext fun p => by
      rw [SetLike.mem_coe, hG p, Set.mem_image2]
      simp only [graph2Formula, BareFormula.Realize, L2.realize_exLtN, BoundedFormula.realize_inf,
        BoundedFormula.realize_equal, L2.realize_pairTerm, BoundedFormula.realize_bdMem,
        BoundedFormula.realize_liftS, BoundedFormula.realize_substBoundN,
        FirstOrder.Language.Term.realize_liftSubst,
        L2.realize_add, L2.realize_one, FirstOrder.Language.Term.realize_var,
        Function.comp_apply, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc, SetLike.mem_coe]
      constructor
      · rintro ⟨x, -, y, -, z, -, ⟨⟨hp, hx⟩, hy⟩, hrel⟩
        exact ⟨x, hx, y, hy, by rw [← (hdef x hx y hy z).mp hrel, hp]⟩
      · rintro ⟨x, hx, y, hy, rfl⟩
        have htuple : L2.tuple ![x, y, f x y] = L2.pair (L2.pair x y) (f x y) := by
          simp [L2.tuple_add_two, L2.tuple_one, Fin.init]
        exact ⟨x, (L2.lt_add_one_iff hB).mpr (htuple ▸ L2.le_tuple hB hI ![x, y, f x y] 0),
          y, (L2.lt_add_one_iff hB).mpr (htuple ▸ L2.le_tuple hB hI ![x, y, f x y] 1),
          f x y, (L2.lt_add_one_iff hB).mpr (htuple ▸ L2.le_tuple hB hI ![x, y, f x y] 2),
          ⟨⟨rfl, hx⟩, hy⟩, (hdef x hx y hy (f x y)).mpr rfl⟩
  exact heq ▸ G.coe_mem_sets

/-- Restricting a coded binary function to smaller coded factor domains yields a coded binary
function. -/
theorem IsCodedFun2.restrict (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hCA : M ⊨ sigma0kCA 0) {dom₁ dom₂ dom₁' dom₂' : CodedSet M} {f : N → N → N}
    (hf : M.IsCodedFun2 dom₁ dom₂ f)
    (hsub₁ : (dom₁' : Set N) ⊆ dom₁) (hsub₂ : (dom₂' : Set N) ⊆ dom₂) :
    M.IsCodedFun2 dom₁' dom₂' f := by
  let φ : BareFormula L2 3 1 :=
    .bdMem (L2.pairTerm
      (L2.pairTerm (&(Fin.last 0).castSucc.castSucc) (&(Fin.last 1).castSucc))
      (&(Fin.last 2))) 0
  refine isCodedFun2_of_sigma00_graph hB hI hCA φ (by simp [φ]) Fin.elim0 ![hf.graph]
    fun x hx y hy z => ?_
  simp only [φ, BareFormula.Realize, BoundedFormula.realize_bdMem, L2.realize_pairTerm,
    FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr,
    Fin.snoc_last, Fin.snoc_castSucc, Matrix.cons_val_zero]
  exact hf.pair_mem_graph_iff hB hI (hsub₁ hx) (hsub₂ hy)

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
  | 0, _, _ => by simpa [L2.tuple_zero] using isCodedFun_const hB hI hCA dom L2.zero
  | 1, gs, hgs => by simpa [L2.tuple_one] using hgs 0
  | k + 2, gs, hgs => by
    have hinit : M.IsCodedFun dom (fun x => L2.tuple (Fin.init fun i => gs i x)) :=
      IsCodedFun.tuple hB hI hCA fun j => hgs j.castSucc
    simpa [L2.tuple_add_two] using hinit.pair hB hI hCA (hgs (Fin.last (k + 1)))

private def compMat
    (op : BareFormula L2 4 3 → BareFormula L2 4 3 → BareFormula L2 4 3) :
    BareFormula L2 2 3 :=
  L2.exLtN (&(Fin.last 0).castSucc + 1)
    (L2.exLtN (&(Fin.last 0).castSucc.castSucc + 1)
      (((&(Fin.last 0).castSucc.castSucc.castSucc ='
          L2.pairTerm (&(Fin.last 2).castSucc) (&(Fin.last 3))) ⊓
          .bdMem (&(Fin.last 2).castSucc) 0) ⊓
        op (.bdMem (L2.pairTerm (&(Fin.last 2).castSucc) (&(Fin.last 1).castSucc.castSucc)) 1)
          (.bdMem (L2.pairTerm (&(Fin.last 1).castSucc.castSucc) (&(Fin.last 3))) 2)))

private theorem realize_compMat
    {op : BareFormula L2 4 3 → BareFormula L2 4 3 → BareFormula L2 4 3}
    {opR : Prop → Prop → Prop}
    (hop : ∀ (φ ψ : BareFormula L2 4 3) (xs : Fin 4 → N) (Xs : Fin 3 → CodedSet M),
      BoundedFormula.Realize (op φ ψ) M Empty.elim xs Empty.elim Xs ↔
        opR (BoundedFormula.Realize φ M Empty.elim xs Empty.elim Xs)
          (BoundedFormula.Realize ψ M Empty.elim xs Empty.elim Xs))
    {X G₁ G₂ : CodedSet M} {p y : N} :
    BoundedFormula.Realize (compMat op) M Empty.elim (Fin.snoc (Fin.snoc Fin.elim0 p) y)
      Empty.elim ![X, G₁, G₂] ↔
      ∃ x : N, L2.lt x (L2.add p L2.one) ∧ ∃ z : N, L2.lt z (L2.add p L2.one) ∧
        (p = L2.pair x z ∧ x ∈ X) ∧
        opR (L2.pair x y ∈ G₁) (L2.pair y z ∈ G₂) := by
  simp only [compMat, L2.realize_exLtN, BoundedFormula.realize_inf,
    BoundedFormula.realize_equal, L2.realize_pairTerm, BoundedFormula.realize_bdMem, hop,
    L2.realize_add, L2.realize_one, FirstOrder.Language.Term.realize_var,
    Function.comp_apply, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

private theorem comp_sigma_iff_pi (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {X Y : CodedSet M} {f g : N → N} (hf : M.IsCodedFun X f) (hg : M.IsCodedFun Y g) (p : N) :
    BareFormula.Realize (∃ⁿ compMat (· ⊓ ·)) M (Fin.snoc Fin.elim0 p)
        ![X, hf.graph, hg.graph] ↔
      BareFormula.Realize (∀ⁿ compMat (· ⟹ ·)) M (Fin.snoc Fin.elim0 p)
        ![X, hf.graph, hg.graph] := by
  simp only [BareFormula.Realize, BoundedFormula.realize_exN, BoundedFormula.realize_allN,
    realize_compMat (op := (· ⊓ ·)) (opR := (· ∧ ·)) (fun _ _ _ _ => BoundedFormula.realize_inf),
    realize_compMat (op := (· ⟹ ·)) (opR := (· → ·)) (fun _ _ _ _ => BoundedFormula.realize_imp)]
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
  have hσ : (∃ⁿ compMat (· ⊓ ·)).IsSigma0 1 := .exN (.of_isSigma00 (by simp [compMat]))
  have hπ : (∀ⁿ compMat (· ⟹ ·)).IsPi0 1 := .allN (.of_isSigma00 (by simp [compMat]))
  obtain ⟨G, hG⟩ := (M.satisfies_deltaCAInstance (∃ⁿ compMat (· ⊓ ·)) (∀ⁿ compMat (· ⟹ ·))).mp
    (models_delta0kCA_iff.mp hCA 0 3 (∃ⁿ compMat (· ⊓ ·)) (∀ⁿ compMat (· ⟹ ·)) hσ hπ)
    Fin.elim0 ![X, hf.graph, hg.graph] (comp_sigma_iff_pi hB hI hf hg)
  have heq : (G : Set N) = (fun x => L2.pair x (g (f x))) '' (X : Set N) := Set.ext fun p => by
    rw [SetLike.mem_coe, hG p, Set.mem_image]
    simp only [BareFormula.Realize, BoundedFormula.realize_exN,
      realize_compMat (op := (· ⊓ ·)) (fun _ _ _ _ => BoundedFormula.realize_inf),
      SetLike.mem_coe]
    constructor
    · rintro ⟨y, x, -, z, -, ⟨hp, hx⟩, hxy, hyz⟩
      have hy : y = f x := (hf.pair_mem_graph_iff hB hI hx).mp hxy
      rw [hy] at hyz
      exact ⟨x, hx, by rw [← (hg.pair_mem_graph_iff hB hI (hmaps hx)).mp hyz, hp]⟩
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
  have hCA0 := models_sigma0kCA_zero_of_models_delta0kCA hCA
  obtain ⟨G, hG⟩ := L2.exists_apply_pair hB hI g
  have hprod : (Y₁ : Set N).codedProd (Y₂ : Set N) ∈ M.sets :=
    L2.codedProd_mem_sets hB hI hCA0 Y₁ Y₂
  have hcomp := (hf₁.pair hB hI hCA0 hf₂).comp hB hI hCA
    (hg.isCodedFun_codedProd hprod fun x _ y _ => hG x y)
    (fun x hx => (CodedSet.mem_mk _ _).mpr ((Set.pair_mem_codedProd_iff hB hI).mpr ⟨h₁ hx, h₂ hx⟩))
  exact hcomp.congr fun x _ => hG (f₁ x) (f₂ x)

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
  let ψ : BareFormula L2 3 1 :=
    .bdMem (L2.pairTerm (L2.pairTerm (&(Fin.last 2)) (&(Fin.last 1).castSucc))
      (&(Fin.last 0).castSucc.castSucc)) 0
  have hmin : ∀ n ∈ P, ∃ m : N, f m n = c ∧ ∀ i : N, L2.lt i m → f i n ≠ c := fun n hn =>
    exists_least_of_models_sigma0kInd hB hI ψ (.of_isSigma00 (by simp [ψ]))
      ![c, n] ![hf.graph]
      (fun m => by simpa [ψ, eq_comm] using hf.pair_mem_graph_iff hB hI (hU m) hn) (htot n hn)
  let : Nonempty N := M.nonempty_carrier
  choose! g hg_spec using hmin
  have hg : M.IsCodedFun P g :=
    Model.isCodedFun_of_sigma00_graph hB hI hCA ψ.leastWitness (by simp [ψ]) ![c] ![hf.graph]
      fun n hn m => by
        let := L2.linearOrder hB hI
        have hmem_all : ∀ i : N, L2.pair (L2.pair i n) c ∈ hf.graph ↔ f i n = c :=
          fun i => (hf.pair_mem_graph_iff hB hI (hU i) hn).trans eq_comm
        simp only [ψ, BareFormula.Realize, BoundedFormula.realize_leastWitness, Fin.snoc_last,
          Fin.init_snoc, BoundedFormula.realize_bdMem, L2.realize_pairTerm,
          FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr,
          Fin.snoc_castSucc, Fin.last_zero, Matrix.cons_val_zero, hmem_all]
        exact minimal_iff_forall_lt.symm.trans
          (minimal_iff_eq (P := fun i => f i n = c) (hg_spec n hn).1
            fun i hi => le_of_not_gt fun h => (hg_spec n hn).2 i h hi)
  exact ⟨g, hg, hg_spec⟩

end Minimization

end TauCeti.SecondOrderArithmetic
