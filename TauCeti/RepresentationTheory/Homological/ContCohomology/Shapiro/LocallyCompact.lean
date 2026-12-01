/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Homotopy
public import TauCeti.RepresentationTheory.Continuous.TopRep.Coinduced
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Resolution.Evaluation

/-!
# Shapiro's lemma for continuous coinduction on locally compact groups

Let `φ : J →ₜ* H` be a continuous homomorphism into a locally compact topological group `H`, and
let `X` be a topological `J`-representation over a topological ring `k`. Suppose `φ` admits a
continuous `J`-equivariant section-like map `w : C(H, J)` satisfying `w (φ j * h) = j * w h`
and `w 1 = 1` (which automatically forces `J` to be locally compact); for any subgroup `J ≤ H`
whose quotient `H → H ⧸ J` has a continuous section `s : H ⧸ J → H`, such a `w` is supplied by
`Subgroup.exists_continuous_rightCosetFactorization_of_section`.

The compatible pair `(φ, TopRep.coindEvalOne φ X)` induces the Shapiro cochain map

```text
ContinuousCohomology.cochainsMap φ (TopRep.coindEvalOne φ X) :
  TopRep.homogeneousCochains (TopRep.coind φ X) ⟶ TopRep.homogeneousCochains X,
```

sending an invariant cochain `F` to `(j₀, …, jₙ) ↦ (F (φ j₀) ⋯ (φ jₙ)).val 1`.
Using `w`, we construct a continuous cochain map
`TauCeti.ContinuousCohomology.coindShapiroInvCochainMap` in the opposite direction by

```text
((ψ G) h₀ ⋯ hₙ).val x = G (w (x * h₀)) ⋯ (w (x * hₙ)),
```

whose composite with the forward Shapiro cochain map is strictly the identity on
`TopRep.homogeneousCochains X`. In the other direction, using the `J`-invariant shift
`τ(x, h) = x⁻¹ * φ (w (x * h))`, the simplicial prism homotopy on `Fin`-tuples contracts the
identity of `TopRep.homogeneousCochains (TopRep.coind φ X)` onto `Φ ≫ ψ`, yielding a homotopy
equivalence of cochain complexes (`TauCeti.ContinuousCohomology.coindShapiroHomotopyEquivOfMap`).

Consequently, the Shapiro map `ContinuousCohomology.map φ (TopRep.coindEvalOne φ X) n` on
continuous cohomology is an isomorphism of topological `k`-modules in every degree `n`
(`TauCeti.ContinuousCohomology.continuousCohomology_coind_iso` for a subgroup `J ≤ H`). No
termwise isomorphism of cochain complexes is needed (and none holds in general, e.g. for `J = ⊥`
on a finite group of order `≥ 2`).
-/

public section

open CategoryTheory TopRep

namespace TauCeti.ContinuousCohomology

/-! ### Simplicial prism combinatorics on `Fin` tuples -/

section SimplicialPrism

private def altFace {α M : Type*} [AddCommGroup M] {n : ℕ}
    (f : (Fin (n + 1) → α) → M) (a : Fin (n + 2) → α) : M :=
  ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) • f (a ∘ j.succAbove)

private def prismTuple {α : Type*} :
    ∀ {n : ℕ},
      (Fin (n + 1) → α) → (Fin (n + 1) → α) → Fin (n + 1) → Fin (n + 2) → α
  | 0, t, a, _ => Fin.cons (t 0) a
  | _ + 1, t, a, i =>
    Fin.cases (Fin.cons (t 0) a)
      (fun i' ↦ Fin.cons (t 0) (prismTuple (Fin.tail t) (Fin.tail a) i')) i

private theorem prismTuple_comp {α β : Type*} (g : α → β) :
    ∀ {n : ℕ} (t a : Fin (n + 1) → α) (i : Fin (n + 1)),
      prismTuple (fun k ↦ g (t k)) (fun k ↦ g (a k)) i = fun k ↦ g (prismTuple t a i k)
  | 0, t, a, _ => by
    ext k
    refine Fin.cases rfl (fun _ ↦ rfl) k
  | _ + 1, t, a, i => by
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · ext k
      refine Fin.cases rfl (fun _ ↦ rfl) k
    · ext k
      refine Fin.cases rfl (fun j ↦ ?_) k
      exact congrFun (prismTuple_comp g (Fin.tail t) (Fin.tail a) i') j

private theorem continuous_prismTuple {P α : Type*} [TopologicalSpace P] [TopologicalSpace α] :
    ∀ {n : ℕ} {T A : P → Fin (n + 1) → α},
      Continuous T → Continuous A → ∀ i : Fin (n + 1),
        Continuous fun p ↦ prismTuple (T p) (A p) i
  | 0, T, A, hT, hA, _ =>
    continuous_pi fun k ↦ by
      refine Fin.cases ?_ (fun j ↦ ?_) k
      · simp only [prismTuple, Fin.cons_zero]
        exact (continuous_apply 0).comp hT
      · simp only [prismTuple, Fin.cons_succ]
        exact (continuous_apply j).comp hA
  | _ + 1, T, A, hT, hA, i => by
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · refine continuous_pi fun k ↦ ?_
      refine Fin.cases ?_ (fun j ↦ ?_) k
      · simp only [prismTuple, Fin.cases_zero, Fin.cons_zero]
        exact (continuous_apply 0).comp hT
      · simp only [prismTuple, Fin.cases_zero, Fin.cons_succ]
        exact (continuous_apply j).comp hA
    · have hT' : Continuous fun p ↦ Fin.tail (T p) :=
        continuous_pi fun j ↦ (continuous_apply j.succ).comp hT
      have hA' : Continuous fun p ↦ Fin.tail (A p) :=
        continuous_pi fun j ↦ (continuous_apply j.succ).comp hA
      have hrec := continuous_prismTuple hT' hA' i'
      refine continuous_pi fun k ↦ ?_
      refine Fin.cases ?_ (fun j ↦ ?_) k
      · simp only [prismTuple, Fin.cases_succ, Fin.cons_zero]
        exact (continuous_apply 0).comp hT
      · simp only [prismTuple, Fin.cases_succ, Fin.cons_succ]
        exact (continuous_apply j).comp hrec

private def prismSum {α M : Type*} [AddCommGroup M] {n : ℕ}
    (f : (Fin (n + 2) → α) → M) (t a : Fin (n + 1) → α) : M :=
  ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • f (prismTuple t a i)

private theorem prismSum_zero {α M : Type*} [AddCommGroup M]
    (f : (Fin 2 → α) → M) (t a : Fin 1 → α) :
    prismSum f t a = f (Fin.cons (t 0) a) := by
  simp [prismSum, prismTuple]

private theorem prismSum_succ {α M : Type*} [AddCommGroup M] {n : ℕ}
    (f : (Fin (n + 3) → α) → M) (t a : Fin (n + 2) → α) :
    prismSum f t a =
      f (Fin.cons (t 0) a) -
        prismSum (fun y ↦ f (Fin.cons (t 0) y)) (Fin.tail t) (Fin.tail a) := by
  rw [prismSum, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg_one, neg_smul,
    Finset.sum_neg_distrib, ← sub_eq_add_neg]
  rfl

private theorem prismSum_sub {α M : Type*} [AddCommGroup M] {n : ℕ}
    (f g : (Fin (n + 2) → α) → M) (t a : Fin (n + 1) → α) :
    prismSum (fun x ↦ f x - g x) t a = prismSum f t a - prismSum g t a := by
  simp [prismSum, smul_sub, Finset.sum_sub_distrib]

private theorem comp_succAbove_zero {α : Type*} {n : ℕ} (u : Fin (n + 2) → α) :
    u ∘ (0 : Fin (n + 2)).succAbove = Fin.tail u := by
  ext i
  simp [Fin.tail]

private theorem comp_succAbove_succ {α : Type*} {n : ℕ} (u : Fin (n + 2) → α)
    (k : Fin (n + 1)) :
    u ∘ k.succ.succAbove = Fin.cons (u 0) (Fin.tail u ∘ k.succAbove) := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp
  · simp [Fin.succ_succAbove_succ, Fin.tail]

private theorem cons_comp_succAbove_succ {α : Type*} {n : ℕ} (x : α)
    (y : Fin (n + 2) → α) (k : Fin (n + 2)) :
    Fin.cons x y ∘ k.succ.succAbove = Fin.cons x (y ∘ k.succAbove) := by
  rw [comp_succAbove_succ (Fin.cons x y) k, Fin.cons_zero, Fin.tail_cons]

private theorem altFace_cons {α M : Type*} [AddCommGroup M] {n : ℕ}
    (f : (Fin (n + 2) → α) → M) (x : α) (y : Fin (n + 2) → α) :
    altFace f (Fin.cons x y) = f y - altFace (fun z ↦ f (Fin.cons x z)) y := by
  rw [altFace, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg_one, neg_smul,
    Finset.sum_neg_distrib, ← sub_eq_add_neg, comp_succAbove_zero, Fin.tail_cons]
  congr 1
  dsimp only [altFace]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 2
  exact cons_comp_succAbove_succ x y k

private theorem prismSum_altFace_zero {α M : Type*} [AddCommGroup M]
    (f : (Fin 1 → α) → M) (t a : Fin 1 → α) :
    prismSum (altFace f) t a = f a - f t := by
  rw [prismSum_zero, altFace, Fin.sum_univ_two]
  have h1 : Fin.cons (t 0) a ∘ (1 : Fin 2).succAbove = t := by
    ext i
    fin_cases i
    simp [Fin.succAbove]
  simp [h1, ← sub_eq_add_neg]

private theorem altSum_prismSum_succ {α M : Type*} [AddCommGroup M] {n : ℕ}
    (f : (Fin (n + 3) → α) → M) (t a : Fin (n + 3) → α) :
    (∑ j : Fin (n + 3), (-1 : ℤ) ^ (j : ℕ) •
        prismSum f (t ∘ j.succAbove) (a ∘ j.succAbove)) =
      (prismSum f (Fin.tail t) (Fin.tail a) +
        ∑ k : Fin (n + 2), (-1 : ℤ) ^ (k + 1 : ℕ) •
          f (Fin.cons (t 0) (a ∘ k.succ.succAbove))) +
        ∑ k : Fin (n + 2), (-1 : ℤ) ^ (k : ℕ) •
          prismSum (fun y ↦ f (Fin.cons (t 0) y))
            (Fin.tail t ∘ k.succAbove) (Fin.tail a ∘ k.succAbove) := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, comp_succAbove_zero]
  have htail :
      (∑ k : Fin (n + 2), (-1 : ℤ) ^ (k.succ : ℕ) •
          prismSum f (t ∘ k.succ.succAbove) (a ∘ k.succ.succAbove)) =
        (∑ k : Fin (n + 2), (-1 : ℤ) ^ (k + 1 : ℕ) •
            f (Fin.cons (t 0) (a ∘ k.succ.succAbove))) +
          ∑ k : Fin (n + 2), (-1 : ℤ) ^ (k : ℕ) •
            prismSum (fun y ↦ f (Fin.cons (t 0) y))
              (Fin.tail t ∘ k.succAbove) (Fin.tail a ∘ k.succAbove) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [comp_succAbove_succ t k, comp_succAbove_succ a k, prismSum_succ]
    simp only [Fin.cons_zero, Fin.tail_cons, Fin.val_succ, pow_succ, mul_neg_one, neg_smul,
      smul_sub]
    abel
  rw [htail, ← add_assoc]

private theorem prismSum_altFace_succ {α M : Type*} [AddCommGroup M] {n : ℕ}
    (f : (Fin (n + 3) → α) → M) (t a : Fin (n + 3) → α) :
    prismSum (altFace f) t a =
      (f a - f (Fin.cons (t 0) (Fin.tail a))) +
        (∑ k : Fin (n + 2), (-1 : ℤ) ^ (k + 2 : ℕ) •
            f (Fin.cons (t 0) (a ∘ k.succ.succAbove))) -
          prismSum f (Fin.tail t) (Fin.tail a) +
            prismSum (altFace (fun y ↦ f (Fin.cons (t 0) y))) (Fin.tail t) (Fin.tail a) := by
  let f₀ : (Fin (n + 2) → α) → M := fun y ↦ f (Fin.cons (t 0) y)
  rw [prismSum_succ, altFace_cons]
  have hcons :
      (fun y ↦ altFace f (Fin.cons (t 0) y)) = fun y ↦ f y - altFace f₀ y :=
    funext fun y ↦ altFace_cons f (t 0) y
  rw [hcons, prismSum_sub]
  have halt :
      altFace f₀ a = f (Fin.cons (t 0) (Fin.tail a)) +
        ∑ k : Fin (n + 2), (-1 : ℤ) ^ (k + 1 : ℕ) •
          f (Fin.cons (t 0) (a ∘ k.succ.succAbove)) := by
    rw [altFace, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, comp_succAbove_zero, Fin.val_succ]
    rfl
  have hneg :
      -(∑ k : Fin (n + 2), (-1 : ℤ) ^ (k + 1 : ℕ) •
          f (Fin.cons (t 0) (a ∘ k.succ.succAbove))) =
        ∑ k : Fin (n + 2), (-1 : ℤ) ^ (k + 2 : ℕ) •
          f (Fin.cons (t 0) (a ∘ k.succ.succAbove)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ (_ : ℤ) (k + 1), mul_neg_one, neg_smul]
  rw [halt, ← hneg]
  abel

private theorem altFace_prismSum_add_prismSum_altFace {α M : Type*} [AddCommGroup M] :
    ∀ {n : ℕ} (f : (Fin (n + 2) → α) → M) (t a : Fin (n + 2) → α),
      (∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) •
          prismSum f (t ∘ j.succAbove) (a ∘ j.succAbove)) +
        prismSum (altFace f) t a = f a - f t
  | 0, f, t, a => by
    have h0t : t ∘ (0 : Fin 2).succAbove = fun _ ↦ t 1 := by
      ext i; fin_cases i; simp [Fin.succAbove_zero]
    have h1t : t ∘ (1 : Fin 2).succAbove = fun _ ↦ t 0 := by
      ext i; fin_cases i; simp [Fin.succAbove]
    have h0a : a ∘ (0 : Fin 2).succAbove = fun _ ↦ a 1 := by
      ext i; fin_cases i; simp [Fin.succAbove_zero]
    have h1a : a ∘ (1 : Fin 2).succAbove = fun _ ↦ a 0 := by
      ext i; fin_cases i; simp [Fin.succAbove]
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
    rw [prismSum_zero, prismSum_zero, h0t, h1t, h0a, h1a]
    let f₀ : (Fin 1 → α) → M := fun y ↦ f (Fin.cons (t 0) y)
    have hcons :
        (fun y ↦ altFace f (Fin.cons (t 0) y)) = fun y ↦ f y - altFace f₀ y :=
      funext fun y ↦ altFace_cons f (t 0) y
    rw [prismSum_succ, altFace_cons, hcons, prismSum_sub, prismSum_zero, prismSum_altFace_zero]
    have halt :
        altFace f₀ a = f (Fin.cons (t 0) (Fin.tail a)) - f (Fin.cons (t 0) (fun _ ↦ a 0)) := by
      rw [altFace, Fin.sum_univ_two]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
        ← sub_eq_add_neg]
      rw [comp_succAbove_zero, h1a]
    have htail_a : Fin.tail a = fun _ : Fin 1 ↦ a 1 := by
      ext i; fin_cases i; rfl
    have htail_t0 : Fin.tail t 0 = t 1 := rfl
    have hfa : f₀ (Fin.tail a) = f (Fin.cons (t 0) (Fin.tail a)) := rfl
    have hft : f₀ (Fin.tail t) = f t := congrArg f (Fin.cons_self_tail t)
    rw [halt, hfa, hft, htail_t0, htail_a]
    dsimp only
    abel
  | n + 1, f, t, a => by
    let f₀ : (Fin (n + 2) → α) → M := fun y ↦ f (Fin.cons (t 0) y)
    have hcancel :
        (∑ k : Fin (n + 2), (-1 : ℤ) ^ (k + 1 : ℕ) •
            f (Fin.cons (t 0) (a ∘ k.succ.succAbove))) +
          (∑ k : Fin (n + 2), (-1 : ℤ) ^ (k + 2 : ℕ) •
            f (Fin.cons (t 0) (a ∘ k.succ.succAbove))) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [pow_succ (_ : ℤ) (k + 1), mul_neg_one, neg_smul, add_neg_cancel]
    have ih := altFace_prismSum_add_prismSum_altFace f₀ (Fin.tail t) (Fin.tail a)
    have hft : f₀ (Fin.tail t) = f t := congrArg f (Fin.cons_self_tail t)
    have hfa : f₀ (Fin.tail a) = f (Fin.cons (t 0) (Fin.tail a)) := rfl
    rw [hfa, hft] at ih
    rw [altSum_prismSum_succ f t a, prismSum_altFace_succ f t a]
    calc
      (prismSum f (Fin.tail t) (Fin.tail a) +
          ∑ k : Fin (n + 2), (-1 : ℤ) ^ (k + 1 : ℕ) •
            f (Fin.cons (t 0) (a ∘ k.succ.succAbove)) +
          ∑ k : Fin (n + 2), (-1 : ℤ) ^ (k : ℕ) •
            prismSum f₀ (Fin.tail t ∘ k.succAbove) (Fin.tail a ∘ k.succAbove)) +
        ((f a - f (Fin.cons (t 0) (Fin.tail a))) +
          ∑ k : Fin (n + 2), (-1 : ℤ) ^ (k + 2 : ℕ) •
            f (Fin.cons (t 0) (a ∘ k.succ.succAbove)) -
          prismSum f (Fin.tail t) (Fin.tail a) +
          prismSum (altFace f₀) (Fin.tail t) (Fin.tail a))
        = (f a - f (Fin.cons (t 0) (Fin.tail a))) +
            ((∑ k : Fin (n + 2), (-1 : ℤ) ^ (k + 1 : ℕ) •
                f (Fin.cons (t 0) (a ∘ k.succ.succAbove))) +
              (∑ k : Fin (n + 2), (-1 : ℤ) ^ (k + 2 : ℕ) •
                f (Fin.cons (t 0) (a ∘ k.succ.succAbove)))) +
            ((∑ k : Fin (n + 2), (-1 : ℤ) ^ (k : ℕ) •
                prismSum f₀ (Fin.tail t ∘ k.succAbove) (Fin.tail a ∘ k.succAbove)) +
              prismSum (altFace f₀) (Fin.tail t) (Fin.tail a)) := by abel
      _ = (f a - f (Fin.cons (t 0) (Fin.tail a))) + 0 +
            (f (Fin.cons (t 0) (Fin.tail a)) - f t) := by
        rw [hcancel, ih]
      _ = f a - f t := by abel

end SimplicialPrism

/-! ### Resolution currying and evaluation helpers -/

section ResolutionCurry

universe u v w

variable {k : Type u} {G : Type v} [Ring k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private noncomputable def resolutionCurryParam (X : TopRep.{max v w} k G) :
    (n : ℕ) → {T : Type (max v w)} → [TopologicalSpace T] → C(T × (Fin n → G), X.V) →
      C(T, (resolutionX X n).V)
  | 0, _, _, φ => φ.comp ⟨fun t ↦ (t, Fin.elim0), by fun_prop⟩
  | n + 1, _, _, φ => ContinuousMap.curry (resolutionCurryParam X n
      (φ.comp ⟨fun p ↦ (p.1.1, Fin.cons p.1.2 p.2), by fun_prop⟩))

private theorem resolutionEval_resolutionCurryParam (X : TopRep.{max v w} k G) :
    ∀ (n : ℕ) {T : Type (max v w)} [TopologicalSpace T] (φ : C(T × (Fin n → G), X.V))
      (t : T) (x : Fin n → G),
      resolutionEval X n (resolutionCurryParam X n φ t) x = φ (t, x)
  | 0, _, _, φ, t, x => by
    rw [resolutionEval_zero_apply]
    exact congrArg (fun y ↦ φ (t, y)) (Subsingleton.elim _ _)
  | n + 1, _, _, φ, t, x => by
    rw [resolutionEval_succ_apply]
    exact (resolutionEval_resolutionCurryParam X n _ (t, x 0) (Fin.tail x)).trans (by simp)

private theorem continuous_resolutionEval_uncurry (X : TopRep.{max v w} k G)
    [LocallyCompactSpace G] :
    ∀ (n : ℕ) {T : Type (max v w)} [TopologicalSpace T] (Φ : T → (resolutionX X n).V),
      Continuous Φ → Continuous fun p : T × (Fin n → G) ↦ resolutionEval X n (Φ p.1) p.2
  | 0, _, _, Φ, hΦ =>
    (hΦ.comp continuous_fst).congr fun p ↦ (resolutionEval_zero_apply X _ _).symm
  | n + 1, _, _, Φ, hΦ => by
    have hΨ : Continuous fun q : _ × G ↦ (Φ q.1 : C(G, (resolutionX X n).V)) q.2 :=
      (hΦ.comp continuous_fst).eval continuous_snd
    exact ((continuous_resolutionEval_uncurry X n _ hΨ).comp
      (f := fun p : _ × (Fin (n + 1) → G) ↦ ((p.1, p.2 0), Fin.tail p.2)) (by fun_prop)).congr
      fun p ↦ (resolutionEval_succ_apply X n (Φ p.1) p.2).symm

private theorem resolutionEval_resolutionMap_apply {J H : Type v}
    [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (φ : J →ₜ* H) {A : TopRep.{max v w} k H} {C : TopRep.{max v w} k J}
    (f : res (φ : J →* H) A ⟶ C) :
    ∀ (n : ℕ) (F : (resolutionX A n).V) (j : Fin n → J),
      resolutionEval C n ((_root_.ContinuousCohomology.resolutionMap φ f n).hom F) j =
        f.hom (resolutionEval A n F (φ ∘ j))
  | 0, F, j => by
    rw [resolutionEval_zero_apply C, resolutionEval_zero_apply A,
      _root_.ContinuousCohomology.resolutionMap_zero]
  | n + 1, F, j => by
    rw [resolutionEval_succ_apply, _root_.ContinuousCohomology.resolutionMap_succ, hom_ofHom,
      ContRepresentation.coind₁ResMap_apply,
      resolutionEval_resolutionMap_apply φ f n (F (φ (j 0))) (Fin.tail j),
      resolutionEval_succ_apply]
    rfl

end ResolutionCurry

/-! ### Coinduced Shapiro cochain equivalence from an equivariant section -/

section CoindShapiro

universe u v w

section Tau

private def τ {J H : Type v} [Group J] [Group H] (φ : J →* H) (w : H → J) (x h : H) : H :=
  x⁻¹ * φ (w (x * h))

private theorem continuous_τ {J H : Type v} [Group J] [TopologicalSpace J] [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] (φ : J →ₜ* H) (w : C(H, J)) :
    Continuous fun p : H × H ↦ τ (φ : J →* H) w p.1 p.2 :=
  continuous_fst.inv.mul
    (φ.continuous.comp (w.continuous.comp (continuous_fst.mul continuous_snd)))

private theorem τ_mul_left {J H : Type v} [Group J] [Group H] (φ : J →* H) (w : H → J)
    (hw : ∀ (j : J) (h : H), w (φ j * h) = j * w h) (j : J) (x h : H) :
    τ φ w (φ j * x) h = τ φ w x h := by
  rw [τ, τ, mul_assoc, hw j (x * h), map_mul, mul_inv_rev, mul_assoc, ← mul_assoc (φ j)⁻¹,
    inv_mul_cancel, one_mul]

private theorem τ_conj {J H : Type v} [Group J] [Group H] (φ : J →* H) (w : H → J)
    (x g h : H) :
    τ φ w (x * g) (g⁻¹ * h) = g⁻¹ * τ φ w x h := by
  rw [τ, τ, mul_inv_rev, mul_assoc x g (g⁻¹ * h), ← mul_assoc g g⁻¹ h, mul_inv_cancel,
    one_mul, mul_assoc]

end Tau

private theorem locallyCompactSpace_of_equivariant_map
    {J H : Type v} [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
    [Group H] [TopologicalSpace H] [LocallyCompactSpace H]
    (φ : J →ₜ* H) (w : C(H, J)) (hw : ∀ (j : J) (h : H), w (φ j * h) = j * w h) :
    LocallyCompactSpace J := by
  let r : H → J := fun h ↦ w h * (w 1)⁻¹
  have hr : Continuous r := w.continuous.mul continuous_const
  have hri : Function.LeftInverse r φ := fun j ↦ by
    dsimp [r]
    simpa [mul_one] using congrArg (· * (w 1)⁻¹) (hw j 1)
  refine ⟨fun x n hn ↦ ?_⟩
  obtain ⟨K, hK_nhds, hKn, hK_comp⟩ :=
    LocallyCompactSpace.local_compact_nhds (φ x) (r ⁻¹' n)
      (hr.continuousAt.preimage_mem_nhds (by simpa [hri x] using hn))
  exact ⟨r '' K, Filter.mem_of_superset (φ.continuous.continuousAt.preimage_mem_nhds hK_nhds)
    fun y hy ↦ ⟨φ y, hy, hri y⟩, Set.image_subset_iff.mpr hKn, hK_comp.image hr⟩

section InvCochainMap

variable {k : Type u} {J H : Type v} [Ring k] [TopologicalSpace k]
  [Group J] [TopologicalSpace J] [IsTopologicalGroup J] [LocallyCompactSpace J]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (φ : J →ₜ* H) (w : C(H, J)) (hw : ∀ (j : J) (h : H), w (φ j * h) = j * w h)
  (hw1 : w 1 = 1) (X : TopRep.{max v w} k J)

private noncomputable def coindInvCurryPre (n : ℕ) :
    C(((homogeneousCochains X).X n × (Fin (n + 1) → H)) × H, X.V) where
  toFun p := resolutionEval X (n + 1) p.1.1.val fun i ↦ w (p.2 * p.1.2 i)
  continuous_toFun := by
    have hev := continuous_resolutionEval_uncurry X (n + 1)
      (fun G : (homogeneousCochains X).X n ↦ G.val) continuous_subtypeVal
    refine hev.comp (Continuous.prodMk (continuous_fst.comp continuous_fst) ?_)
    exact continuous_pi fun i ↦ w.continuous.comp
      (continuous_snd.mul ((continuous_apply i).comp (continuous_snd.comp continuous_fst)))

private noncomputable def coindInvMapV (n : ℕ) :
    C((homogeneousCochains X).X n, (resolutionX (TopRep.coind φ X) (n + 1)).V) :=
  resolutionCurryParam (TopRep.coind φ X) (n + 1)
    { toFun p :=
        ⟨ContinuousMap.curry (coindInvCurryPre w X n) p, fun j x ↦ by
          have h1 :
              (fun i ↦ w ((φ j * x) * p.2 i)) = fun i ↦ j * w (x * p.2 i) := by
            ext i
            rw [mul_assoc, hw]
          simp only [ContinuousMap.curry_apply]
          dsimp [coindInvCurryPre]
          rw [h1]
          exact resolutionEval_mul_left_of_forall_ρ_eq p.1.property j _⟩
      continuous_toFun :=
        (ContinuousMap.curry (coindInvCurryPre w X n)).continuous.subtype_mk _ }

private theorem resolutionEval_coindInvMapV_apply_val (n : ℕ) (G : (homogeneousCochains X).X n)
    (a : Fin (n + 1) → H) (x : H) :
    (resolutionEval (TopRep.coind φ X) (n + 1) (coindInvMapV φ w hw X n G) a).val x =
      resolutionEval X (n + 1) G.val fun i ↦ w (x * a i) := by
  rw [coindInvMapV, resolutionEval_resolutionCurryParam]
  rfl

private noncomputable def coindShapiroInvComponent (n : ℕ) :
    (homogeneousCochains X).X n ⟶ (homogeneousCochains (TopRep.coind φ X)).X n :=
  TopModuleCat.ofHom
    { toFun G :=
        ⟨coindInvMapV φ w hw X n G, fun g ↦ by
          refine resolutionEval_injective (TopRep.coind φ X) (n + 1) (funext fun a ↦ ?_)
          refine Subtype.ext (ContinuousMap.ext fun x ↦ ?_)
          rw [resolutionEval_ρ_apply, ContRepresentation.coind_apply_coe_apply,
            resolutionEval_coindInvMapV_apply_val, resolutionEval_coindInvMapV_apply_val]
          simp [mul_assoc]⟩
      map_add' G₁ G₂ := by
        refine Subtype.ext
          (resolutionEval_injective (TopRep.coind φ X) (n + 1) (funext fun a ↦ ?_))
        refine Subtype.ext (ContinuousMap.ext fun x ↦ ?_)
        rw [resolutionEval_coindInvMapV_apply_val]
        simp only [AddMemClass.coe_add, map_add, ContinuousMap.coe_add, Pi.add_apply]
        rw [resolutionEval_coindInvMapV_apply_val, resolutionEval_coindInvMapV_apply_val]
      map_smul' c G := by
        refine Subtype.ext
          (resolutionEval_injective (TopRep.coind φ X) (n + 1) (funext fun a ↦ ?_))
        refine Subtype.ext (ContinuousMap.ext fun x ↦ ?_)
        rw [resolutionEval_coindInvMapV_apply_val]
        simp only [SetLike.val_smul, map_smul, ContinuousMap.coe_smul, Pi.smul_apply,
          RingHom.id_apply]
        rw [resolutionEval_coindInvMapV_apply_val]
      cont := (coindInvMapV φ w hw X n).continuous.subtype_mk _ }

private theorem coindShapiroInvComponent_apply_val (n : ℕ)
    (G : (homogeneousCochains X).X n) :
    ((coindShapiroInvComponent φ w hw X n) G).val = coindInvMapV φ w hw X n G :=
  rfl

/-- The homotopy inverse to the Shapiro cochain map `cochainsMap φ (TopRep.coindEvalOne φ X)`,
constructed from a continuous `J`-equivariant map `w : C(H, J)` with `w (φ j * h) = j * w h`. -/
noncomputable def coindShapiroInvCochainMap :
    homogeneousCochains X ⟶ homogeneousCochains (TopRep.coind φ X) where
  f := coindShapiroInvComponent φ w hw X
  comm' i j hij := by
    subst hij
    refine ConcreteCategory.hom_ext _ _ fun G ↦ Subtype.ext <|
      resolutionEval_injective (TopRep.coind φ X) (i + 2) <| funext fun a ↦
        Subtype.ext <| ContinuousMap.ext fun x ↦ ?_
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      homogeneousCochains.d_apply, resolutionEval_d_apply,
      coindShapiroInvComponent_apply_val, coindShapiroInvComponent_apply_val,
      resolutionEval_coindInvMapV_apply_val, homogeneousCochains.d_apply, resolutionEval_d_apply]
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ContinuousMap.coe_sum,
      Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    rw [resolutionEval_coindInvMapV_apply_val]
    rfl

/-- Evaluating `coindShapiroInvCochainMap` at a tuple `a` and point `x` recovers `G` at
`i ↦ w (x * a i)`. -/
theorem resolutionEval_coindShapiroInvCochainMap_apply_val (n : ℕ)
    (G : (homogeneousCochains X).X n) (a : Fin (n + 1) → H) (x : H) :
    (resolutionEval (TopRep.coind φ X) (n + 1)
      ((coindShapiroInvCochainMap φ w hw X).f n G).val a).val x =
      resolutionEval X (n + 1) G.val fun i ↦ w (x * a i) :=
  resolutionEval_coindInvMapV_apply_val φ w hw X n G a x

include hw1 in
/-- The cochain map `coindShapiroInvCochainMap` is a strict right inverse to the Shapiro cochain
map `ContinuousCohomology.cochainsMap φ (TopRep.coindEvalOne φ X)`. -/
theorem coindShapiroInvCochainMap_comp_cochainsMap :
    coindShapiroInvCochainMap φ w hw X ≫
      _root_.ContinuousCohomology.cochainsMap φ (TopRep.coindEvalOne φ X) =
        𝟙 (homogeneousCochains X) := by
  ext n : 1
  refine ConcreteCategory.hom_ext _ _ fun G ↦ Subtype.ext <|
    resolutionEval_injective X (n + 1) <| funext fun j ↦ ?_
  rw [HomologicalComplex.comp_f, ConcreteCategory.comp_apply,
    _root_.ContinuousCohomology.cochainsMap_f]
  dsimp only [invariantsResMap]
  rw [ConcreteCategory.hom_ofHom, ContIntertwiningMap.mapInvariantsOfRes_apply,
    resolutionEval_resolutionMap_apply, TopRep.coindEvalOne_apply,
    resolutionEval_coindShapiroInvCochainMap_apply_val]
  have hwj : (fun i ↦ w (1 * (φ ∘ j) i)) = j := by
    ext i
    simpa [one_mul, mul_one, hw1] using hw (j i) 1
  rw [hwj]
  rfl

private theorem cochainsMap_comp_coindShapiroInv_apply_val (n : ℕ)
    (F : (homogeneousCochains (TopRep.coind φ X)).X n) (a : Fin (n + 1) → H) (x : H) :
    (resolutionEval (TopRep.coind φ X) (n + 1)
      (((_root_.ContinuousCohomology.cochainsMap φ (TopRep.coindEvalOne φ X) ≫
        coindShapiroInvCochainMap φ w hw X).f n) F).val a).val x =
      (resolutionEval (TopRep.coind φ X) (n + 1) F.val
        (fun k ↦ τ (φ : J →* H) w x (a k))).val x := by
  rw [HomologicalComplex.comp_f, ConcreteCategory.comp_apply,
    resolutionEval_coindShapiroInvCochainMap_apply_val,
    _root_.ContinuousCohomology.cochainsMap_f]
  dsimp only [invariantsResMap]
  rw [ConcreteCategory.hom_ofHom, ContIntertwiningMap.mapInvariantsOfRes_apply,
    resolutionEval_resolutionMap_apply, TopRep.coindEvalOne_apply]
  have hinv :
      (resolutionX (TopRep.coind φ X) (n + 1)).ρ x F.val = F.val := F.property x
  have hρ := congrArg
    (fun G ↦
      (resolutionEval (TopRep.coind φ X) (n + 1) G (fun k ↦ φ (w (x * a k)))).val 1) hinv
  rw [resolutionEval_ρ_apply, ContRepresentation.coind_apply_coe_apply, one_mul] at hρ
  exact hρ.symm

end InvCochainMap

/-! #### The prism homotopy on `TopRep.coind φ X` -/

section HomotopyEquiv

variable {k : Type u} {J H : Type v} [Ring k] [TopologicalSpace k]
  [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  (φ : J →ₜ* H) (w : C(H, J)) (hw : ∀ (j : J) (h : H), w (φ j * h) = j * w h)
  (hw1 : w 1 = 1) (X : TopRep.{max v w} k J)

private noncomputable def coindHomotopyCurryPre (n : ℕ) :
    C(((homogeneousCochains (TopRep.coind φ X)).X (n + 1) × (Fin (n + 1) → H)) × H, X.V) where
  toFun p :=
    prismSum (fun b ↦ (resolutionEval (TopRep.coind φ X) (n + 2) p.1.1.val b).val p.2)
      (fun k ↦ τ (φ : J →* H) w p.2 (p.1.2 k)) p.1.2
  continuous_toFun := by
    refine continuous_finsetSum _ fun i _ ↦ ?_
    refine Continuous.const_smul ?_ ((-1 : ℤ) ^ (i : ℕ))
    have hev := continuous_resolutionEval_uncurry (TopRep.coind φ X) (n + 2)
      (fun F : (homogeneousCochains (TopRep.coind φ X)).X (n + 1) ↦ F.val) continuous_subtypeVal
    have hT : Continuous fun p : ((homogeneousCochains (TopRep.coind φ X)).X (n + 1) ×
        (Fin (n + 1) → H)) × H ↦ fun k ↦ τ (φ : J →* H) w p.2 (p.1.2 k) :=
      continuous_pi fun k ↦ (continuous_τ φ w).comp
        (continuous_snd.prodMk ((continuous_apply k).comp (continuous_snd.comp continuous_fst)))
    have hA : Continuous fun p : ((homogeneousCochains (TopRep.coind φ X)).X (n + 1) ×
        (Fin (n + 1) → H)) × H ↦ p.1.2 :=
      continuous_snd.comp continuous_fst
    have hprism := continuous_prismTuple hT hA i
    have hevF : Continuous fun p : ((homogeneousCochains (TopRep.coind φ X)).X (n + 1) ×
        (Fin (n + 1) → H)) × H ↦
        (resolutionEval (TopRep.coind φ X) (n + 2) p.1.1.val
          (prismTuple (fun k ↦ τ (φ : J →* H) w p.2 (p.1.2 k)) p.1.2 i)).val :=
      continuous_subtypeVal.comp (hev.comp ((continuous_fst.comp continuous_fst).prodMk hprism))
    exact hevF.eval continuous_snd

private noncomputable def coindHomotopyMapV (n : ℕ) :
    C((homogeneousCochains (TopRep.coind φ X)).X (n + 1),
      (resolutionX (TopRep.coind φ X) (n + 1)).V) :=
  resolutionCurryParam (TopRep.coind φ X) (n + 1)
    { toFun p :=
        ⟨ContinuousMap.curry (coindHomotopyCurryPre φ w X n) p, fun j x ↦ by
          simp only [ContinuousMap.curry_apply]
          dsimp [coindHomotopyCurryPre, prismSum]
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hτ :
              (fun k ↦ τ (φ : J →* H) w (φ j * x) (p.2 k)) =
                fun k ↦ τ (φ : J →* H) w x (p.2 k) := by
            ext k; exact τ_mul_left (φ : J →* H) w hw j x (p.2 k)
          rw [hτ, map_zsmul]
          congr 1
          exact (resolutionEval (TopRep.coind φ X) (n + 2) p.1.val _).property j x⟩
      continuous_toFun :=
        (ContinuousMap.curry (coindHomotopyCurryPre φ w X n)).continuous.subtype_mk _ }

omit [IsTopologicalGroup J] in
private theorem resolutionEval_coindHomotopyMapV_apply_val (n : ℕ)
    (F : (homogeneousCochains (TopRep.coind φ X)).X (n + 1)) (a : Fin (n + 1) → H) (x : H) :
    (resolutionEval (TopRep.coind φ X) (n + 1) (coindHomotopyMapV φ w hw X n F) a).val x =
      prismSum (fun b ↦ (resolutionEval (TopRep.coind φ X) (n + 2) F.val b).val x)
        (fun k ↦ τ (φ : J →* H) w x (a k)) a := by
  rw [coindHomotopyMapV, resolutionEval_resolutionCurryParam]
  rfl

private noncomputable def coindHomotopyComponent (n : ℕ) :
    (homogeneousCochains (TopRep.coind φ X)).X (n + 1) ⟶
      (homogeneousCochains (TopRep.coind φ X)).X n :=
  TopModuleCat.ofHom
    { toFun F :=
        ⟨coindHomotopyMapV φ w hw X n F, fun g ↦ by
          refine resolutionEval_injective (TopRep.coind φ X) (n + 1) (funext fun a ↦ ?_)
          refine Subtype.ext (ContinuousMap.ext fun x ↦ ?_)
          rw [resolutionEval_ρ_apply, ContRepresentation.coind_apply_coe_apply,
            resolutionEval_coindHomotopyMapV_apply_val,
            resolutionEval_coindHomotopyMapV_apply_val]
          simp only [prismSum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1
          have hτ :
              (fun k ↦ τ (φ : J →* H) w (x * g) (g⁻¹ * a k)) =
                fun k ↦ g⁻¹ * τ (φ : J →* H) w x (a k) := by
            ext k; exact τ_conj (φ : J →* H) w x g (a k)
          rw [hτ, prismTuple_comp (g⁻¹ * ·) (fun k ↦ τ (φ : J →* H) w x (a k)) a i]
          have hinv := resolutionEval_mul_left_of_forall_ρ_eq F.property g⁻¹
            (prismTuple (fun k ↦ τ (φ : J →* H) w x (a k)) a i)
          rw [hinv, ContRepresentation.coind_apply_coe_apply, mul_assoc, mul_inv_cancel, mul_one]⟩
      map_add' F₁ F₂ := by
        refine Subtype.ext
          (resolutionEval_injective (TopRep.coind φ X) (n + 1) (funext fun a ↦ ?_))
        refine Subtype.ext (ContinuousMap.ext fun x ↦ ?_)
        rw [resolutionEval_coindHomotopyMapV_apply_val]
        simp only [AddMemClass.coe_add, map_add, ContinuousMap.coe_add, Pi.add_apply]
        rw [resolutionEval_coindHomotopyMapV_apply_val, resolutionEval_coindHomotopyMapV_apply_val]
        simp [prismSum, smul_add, Finset.sum_add_distrib]
      map_smul' c F := by
        refine Subtype.ext
          (resolutionEval_injective (TopRep.coind φ X) (n + 1) (funext fun a ↦ ?_))
        refine Subtype.ext (ContinuousMap.ext fun x ↦ ?_)
        rw [resolutionEval_coindHomotopyMapV_apply_val]
        simp only [SetLike.val_smul, map_smul, ContinuousMap.coe_smul, Pi.smul_apply]
        rw [resolutionEval_coindHomotopyMapV_apply_val]
        simp [prismSum, smul_comm c, Finset.smul_sum]
      cont := (coindHomotopyMapV φ w hw X n).continuous.subtype_mk _ }

omit [IsTopologicalGroup J] in
private theorem coindHomotopyComponent_apply_val (n : ℕ)
    (F : (homogeneousCochains (TopRep.coind φ X)).X (n + 1)) :
    ((coindHomotopyComponent φ w hw X n) F).val = coindHomotopyMapV φ w hw X n F :=
  rfl

private noncomputable def coindHomotopyIdToComp :
    letI : LocallyCompactSpace J := locallyCompactSpace_of_equivariant_map φ w hw
    Homotopy (𝟙 (homogeneousCochains (TopRep.coind φ X)))
      (_root_.ContinuousCohomology.cochainsMap φ (TopRep.coindEvalOne φ X) ≫
        coindShapiroInvCochainMap φ w hw X) :=
  haveI : LocallyCompactSpace J := locallyCompactSpace_of_equivariant_map φ w hw
  { hom i j :=
      if h : j + 1 = i then
        eqToHom (by subst h; rfl) ≫ coindHomotopyComponent φ w hw X j
      else 0
    zero i j hij := by
      simp only [ComplexShape.up_Rel] at hij
      exact dite_eq_right fun h ↦ absurd h hij
    comm i := by
      cases i with
      | zero =>
        rw [dNext_eq _ rfl, prevD_eq_zero _ 0 (by simp), add_zero]
        refine ConcreteCategory.hom_ext _ _ fun F ↦ Subtype.ext <|
          resolutionEval_injective (TopRep.coind φ X) 1 <| funext fun a ↦
            Subtype.ext <| ContinuousMap.ext fun x ↦ ?_
        simp only [HomologicalComplex.id_f, CategoryTheory.id_apply, TopModuleCat.hom_add,
          add_apply, ConcreteCategory.comp_apply, dite_eq_left rfl, eqToHom_refl,
          Category.id_comp]
        rw [AddMemClass.coe_add, map_add]
        simp only [Pi.add_apply, AddMemClass.coe_add, ContinuousMap.coe_add]
        rw [coindHomotopyComponent_apply_val, resolutionEval_coindHomotopyMapV_apply_val,
          cochainsMap_comp_coindShapiroInv_apply_val]
        have hd :
            altFace (fun b ↦ (resolutionEval (TopRep.coind φ X) 1 F.val b).val x) =
              fun b ↦ (resolutionEval (TopRep.coind φ X) 2
                (((homogeneousCochains (TopRep.coind φ X)).d 0 1) F).val b).val x := by
          ext b
          rw [homogeneousCochains.d_apply, resolutionEval_d_apply]
          simp [altFace]
        have h0 := prismSum_altFace_zero
          (fun b ↦ (resolutionEval (TopRep.coind φ X) 1 F.val b).val x)
          (fun k ↦ τ (φ : J →* H) w x (a k)) a
        rw [hd] at h0
        rw [eq_add_of_sub_eq h0.symm]
        rfl
      | succ n =>
        rw [dNext_eq _ rfl, prevD_eq _ rfl]
        refine ConcreteCategory.hom_ext _ _ fun F ↦ Subtype.ext <|
          resolutionEval_injective (TopRep.coind φ X) (n + 2) <| funext fun a ↦
            Subtype.ext <| ContinuousMap.ext fun x ↦ ?_
        simp only [HomologicalComplex.id_f, CategoryTheory.id_apply, TopModuleCat.hom_add,
          add_apply, ConcreteCategory.comp_apply, dite_eq_left rfl, eqToHom_refl,
          Category.id_comp]
        rw [AddMemClass.coe_add, AddMemClass.coe_add, map_add, map_add]
        simp only [Pi.add_apply, AddMemClass.coe_add, ContinuousMap.coe_add]
        rw [coindHomotopyComponent_apply_val, resolutionEval_coindHomotopyMapV_apply_val,
          cochainsMap_comp_coindShapiroInv_apply_val]
        have hid := altFace_prismSum_add_prismSum_altFace
          (fun b ↦ (resolutionEval (TopRep.coind φ X) (n + 2) F.val b).val x)
          (fun k ↦ τ (φ : J →* H) w x (a k)) a
        have hd1 :
            altFace (fun b ↦ (resolutionEval (TopRep.coind φ X) (n + 2) F.val b).val x) =
              fun b ↦ (resolutionEval (TopRep.coind φ X) (n + 1 + 2)
                (((homogeneousCochains (TopRep.coind φ X)).d
                  (n + 1) (n + 1 + 1)) F).val b).val x := by
          ext b
          rw [homogeneousCochains.d_apply, resolutionEval_d_apply]
          simp [altFace]
        have hd0 :
            (resolutionEval (TopRep.coind φ X) (n + 2)
              (((homogeneousCochains (TopRep.coind φ X)).d n (n + 1))
                ((coindHomotopyComponent φ w hw X n) F)).val a).val x =
              ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) •
                prismSum (fun b ↦ (resolutionEval (TopRep.coind φ X) (n + 2) F.val b).val x)
                  ((fun k ↦ τ (φ : J →* H) w x (a k)) ∘ j.succAbove) (a ∘ j.succAbove) := by
          rw [homogeneousCochains.d_apply, resolutionEval_d_apply]
          simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ContinuousMap.coe_sum,
            Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          congr 1
          rw [coindHomotopyComponent_apply_val, resolutionEval_coindHomotopyMapV_apply_val]
          rfl
        rw [hd1] at hid
        rw [hd0, eq_add_of_sub_eq hid.symm]
        congr 1
        apply add_comm }

/-- **Shapiro's lemma on homogeneous cochain complexes (from a general equivariant section)**:
given `φ : J →ₜ* H` into a locally compact group `H` and a continuous `J`-equivariant map
`w : C(H, J)` with `w (φ j * h) = j * w h` and `w 1 = 1` (which automatically forces `J` to be
locally compact), the Shapiro cochain map
`ContinuousCohomology.cochainsMap φ (TopRep.coindEvalOne φ X)` is part of a homotopy equivalence
of homogeneous cochain complexes. -/
noncomputable def coindShapiroHomotopyEquivOfMap :
    HomotopyEquiv (homogeneousCochains (TopRep.coind φ X)) (homogeneousCochains X) :=
  haveI : LocallyCompactSpace J := locallyCompactSpace_of_equivariant_map φ w hw
  { hom := _root_.ContinuousCohomology.cochainsMap φ (TopRep.coindEvalOne φ X)
    inv := coindShapiroInvCochainMap φ w hw X
    homotopyHomInvId := (coindHomotopyIdToComp φ w hw X).symm
    homotopyInvHomId := Homotopy.ofEq (coindShapiroInvCochainMap_comp_cochainsMap φ w hw hw1 X) }

/-- The forward map of `coindShapiroHomotopyEquivOfMap` is the Shapiro cochain map. -/
@[simp]
theorem coindShapiroHomotopyEquivOfMap_hom :
    (coindShapiroHomotopyEquivOfMap φ w hw hw1 X).hom =
      _root_.ContinuousCohomology.cochainsMap φ (TopRep.coindEvalOne φ X) :=
  (rfl)

/-- The inverse map of `coindShapiroHomotopyEquivOfMap` is `coindShapiroInvCochainMap`. -/
@[simp]
theorem coindShapiroHomotopyEquivOfMap_inv :
    (coindShapiroHomotopyEquivOfMap φ w hw hw1 X).inv =
      haveI : LocallyCompactSpace J := by
        refine ⟨fun x n hn ↦ ?_⟩
        have hri : Function.LeftInverse w φ := fun j ↦ by simpa [mul_one, hw1] using hw j 1
        obtain ⟨K, hK_nhds, hKn, hK_comp⟩ :=
          LocallyCompactSpace.local_compact_nhds (φ x) (w ⁻¹' n)
            (w.continuous.continuousAt.preimage_mem_nhds (by simpa [hri x] using hn))
        exact ⟨w '' K, Filter.mem_of_superset
          (φ.continuous.continuousAt.preimage_mem_nhds hK_nhds)
          fun y hy ↦ ⟨φ y, hy, hri y⟩, Set.image_subset_iff.mpr hKn, hK_comp.image w.continuous⟩
      coindShapiroInvCochainMap φ w hw X :=
  (rfl)

include w hw hw1 in
/-- The Shapiro cochain map `cochainsMap φ (TopRep.coindEvalOne φ X)` is a quasi-isomorphism when
`φ` admits a normalized continuous `J`-equivariant map `w : C(H, J)`. -/
theorem quasiIso_cochainsMap_coindEvalOne_of_section :
    QuasiIso (_root_.ContinuousCohomology.cochainsMap φ (TopRep.coindEvalOne φ X)) :=
  (quasiIso_iff _).2 fun n ↦ (quasiIsoAt_iff_isIso_homologyMap _ n).2 <|
    ((coindShapiroHomotopyEquivOfMap φ w hw hw1 X).toHomologyIso n).isIso_hom

include w hw hw1 in
/-- **Shapiro's lemma for continuous coinduction (from a general equivariant section)**: the map
`ContinuousCohomology.map φ (TopRep.coindEvalOne φ X) n` is an isomorphism in `TopModuleCat k` for
every degree `n`. -/
theorem isIso_map_coindEvalOne_of_section (n : ℕ) :
    IsIso (_root_.ContinuousCohomology.map φ (TopRep.coindEvalOne φ X) n) :=
  ((coindShapiroHomotopyEquivOfMap φ w hw hw1 X).toHomologyIso n).isIso_hom

/-- The Shapiro isomorphism `Hⁿ(H, Coind_φ X) ≅ Hⁿ(J, X)` in `TopModuleCat k` induced by a
normalized continuous `J`-equivariant map `w : C(H, J)`. -/
noncomputable def continuousCohomologyCoindEquivOfSection (n : ℕ) :
    continuousCohomology n (TopRep.coind φ X) ≅ continuousCohomology n X :=
  haveI := isIso_map_coindEvalOne_of_section φ w hw hw1 X n
  asIso (_root_.ContinuousCohomology.map φ (TopRep.coindEvalOne φ X) n)

end HomotopyEquiv

end CoindShapiro

/-! ### Noncompact Shapiro for a subgroup with a continuous quotient section -/

section SubgroupShapiro

universe u v w

variable {k : Type u} {H : Type v} [Ring k] [TopologicalSpace k]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  (J : Subgroup H)

/-- **Shapiro's lemma on homogeneous cochain complexes**: for a subgroup `J ≤ H` of a locally
compact group `H` such that `H → H ⧸ J` admits a continuous section, the Shapiro cochain map
`cochainsMap (subgroupSubtype J) (TopRep.coindEvalOne (subgroupSubtype J) X)` is a
quasi-isomorphism. -/
theorem quasiIso_cochainsMap_coindEvalOne
    (s : H ⧸ J → H) (hs : Continuous s)
    (hsec : ∀ x : H ⧸ J, (QuotientGroup.mk (s x) : H ⧸ J) = x)
    (X : TopRep.{max v w} k J) :
    QuasiIso (_root_.ContinuousCohomology.cochainsMap
      (TauCeti.ContinuousMonoidHom.subgroupSubtype J)
      (TopRep.coindEvalOne (TauCeti.ContinuousMonoidHom.subgroupSubtype J) X)) := by
  obtain ⟨w, -, hw, -, -, hwm, -, hw1⟩ :=
    J.exists_continuous_rightCosetFactorization_of_section s hs hsec
  exact quasiIso_cochainsMap_coindEvalOne_of_section
    (TauCeti.ContinuousMonoidHom.subgroupSubtype J) ⟨w, hw⟩ hwm hw1 X

/-- **Shapiro's lemma for continuous coinduction**: for a subgroup `J ≤ H` of a locally compact
group `H` such that `H → H ⧸ J` admits a continuous section, the compatible-pair map of the
inclusion `J ↪ H` and evaluation at `1` induces an isomorphism
`Hⁿ(H, Coind_J^H X) ≅ Hⁿ(J, X)` in `TopModuleCat k` in every degree `n`. -/
theorem continuousCohomology_coind_iso
    (s : H ⧸ J → H) (hs : Continuous s)
    (hsec : ∀ x : H ⧸ J, (QuotientGroup.mk (s x) : H ⧸ J) = x)
    (X : TopRep.{max v w} k J) (n : ℕ) :
    IsIso (_root_.ContinuousCohomology.map
      (TauCeti.ContinuousMonoidHom.subgroupSubtype J)
      (TopRep.coindEvalOne (TauCeti.ContinuousMonoidHom.subgroupSubtype J) X) n) := by
  obtain ⟨w, -, hw, -, -, hwm, -, hw1⟩ :=
    J.exists_continuous_rightCosetFactorization_of_section s hs hsec
  exact isIso_map_coindEvalOne_of_section
    (TauCeti.ContinuousMonoidHom.subgroupSubtype J) ⟨w, hw⟩ hwm hw1 X n

/-- **Shapiro's lemma for continuous coinduction**, packaged as an isomorphism
`continuousCohomology n (TopRep.coind (subgroupSubtype J) X) ≅ continuousCohomology n X` in
`TopModuleCat k`. -/
noncomputable def continuousCohomologyCoindEquiv
    (s : H ⧸ J → H) (hs : Continuous s)
    (hsec : ∀ x : H ⧸ J, (QuotientGroup.mk (s x) : H ⧸ J) = x)
    (X : TopRep.{max v w} k J) (n : ℕ) :
    continuousCohomology n (TopRep.coind (TauCeti.ContinuousMonoidHom.subgroupSubtype J) X) ≅
      continuousCohomology n X :=
  haveI := continuousCohomology_coind_iso J s hs hsec X n
  asIso (_root_.ContinuousCohomology.map
    (TauCeti.ContinuousMonoidHom.subgroupSubtype J)
    (TopRep.coindEvalOne (TauCeti.ContinuousMonoidHom.subgroupSubtype J) X) n)

/-- The forward morphism of `continuousCohomologyCoindEquiv` is `ContinuousCohomology.map` along
the subgroup inclusion and evaluation at `1`. -/
@[simp]
theorem continuousCohomologyCoindEquiv_hom
    (s : H ⧸ J → H) (hs : Continuous s)
    (hsec : ∀ x : H ⧸ J, (QuotientGroup.mk (s x) : H ⧸ J) = x)
    (X : TopRep.{max v w} k J) (n : ℕ) :
    (continuousCohomologyCoindEquiv J s hs hsec X n).hom =
      _root_.ContinuousCohomology.map
        (TauCeti.ContinuousMonoidHom.subgroupSubtype J)
        (TopRep.coindEvalOne (TauCeti.ContinuousMonoidHom.subgroupSubtype J) X) n :=
  (rfl)

end SubgroupShapiro

/-! ### Naturality of the Shapiro map in coefficients -/

section Naturality

universe u v w

variable {k : Type u} {J H : Type v} [Ring k] [TopologicalSpace k]
  [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- The Shapiro map `ContinuousCohomology.map φ (TopRep.coindEvalOne φ X) n` is natural in `X`
with respect to morphisms in `TopRep k J`, without compactness or section hypotheses. -/
theorem map_coindEvalOne_natural (φ : J →ₜ* H) {X Y : TopRep.{max v w} k J} (f : X ⟶ Y)
    (n : ℕ) :
    _root_.ContinuousCohomology.map (ContinuousMonoidHom.id H)
          ((TopRep.coindFunctor k φ).map f) n ≫
        _root_.ContinuousCohomology.map φ (TopRep.coindEvalOne φ Y) n =
      _root_.ContinuousCohomology.map φ (TopRep.coindEvalOne φ X) n ≫
        _root_.ContinuousCohomology.map (ContinuousMonoidHom.id J) f n := by
  have h1 := _root_.ContinuousCohomology.map_comp
    (ContinuousMonoidHom.id H) φ (X := TopRep.coind φ X)
    ((TopRep.coindFunctor k φ).map f) (TopRep.coindEvalOne φ Y) n
  have h2 := _root_.ContinuousCohomology.map_comp
    φ (ContinuousMonoidHom.id J) (X := TopRep.coind φ X) (TopRep.coindEvalOne φ X) f n
  have hmap : ∀ {ψ₁ ψ₂ : J →ₜ* H} (_ : ψ₁ = ψ₂)
      (g₁ : res (ψ₁ : J →* H) (TopRep.coind φ X) ⟶ Y)
      (g₂ : res (ψ₂ : J →* H) (TopRep.coind φ X) ⟶ Y),
      (∀ x, g₁ x = g₂ x) →
      _root_.ContinuousCohomology.map ψ₁ g₁ n =
        _root_.ContinuousCohomology.map ψ₂ g₂ n := by
    rintro ψ₁ ψ₂ rfl g₁ g₂ hg
    congr 1
    ext x
    exact hg x
  refine h1.symm.trans ((hmap (by ext; rfl) _ _ ?_).trans h2)
  intro x
  exact congrArg (fun k ↦ k x) (TopRep.res_coindFunctor_map_comp_coindEvalOne φ f)

end Naturality

end TauCeti.ContinuousCohomology
