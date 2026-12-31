/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import TauCeti.Algebra.Homology.ModuleCat.Bilinear
import TauCeti.Data.List.OfFn

/-!
# The cup product on inhomogeneous cochains of a group

Let `μ : M ⊗ N ⟶ P` be a morphism of representations of a group `G`, where
`M ⊗ N` carries the diagonal action. On a tuple `(g₁, …, g_{p+q})`, the cup product of
inhomogeneous cochains `φ` and `ψ` of degrees `p` and `q` is
`μ (φ(g₁, …, g_p) ⊗ (g₁ ⋯ g_p) • ψ(g_{p+1}, …, g_{p+q}))`.
It satisfies the graded Leibniz rule
`d (φ ∪ ψ) = d φ ∪ ψ + (-1) ^ p • φ ∪ d ψ`, and therefore induces a
`k`-bilinear product on group cohomology. This product gives the multiplicative
structure of the cohomology of a group.

## Main definitions

* `TauCeti.groupCohomology.cupCochain`: the cup product of inhomogeneous cochains.
* `TauCeti.groupCohomology.cupCycles`: the cup product of cocycles.
* `groupCohomology.cup`: the cup product on group cohomology.

## Main results

* `TauCeti.groupCohomology.d_cupCochain`: the graded Leibniz rule.
* `groupCohomology.cup_π`: the cup product on cohomology is computed on representatives.
* `groupCohomology.H0Iso_cup`: in degree `(0, 0)` it is the pairing of invariants.

## References

* G. Hochschild, J.-P. Serre, *Cohomology of group extensions*, Trans. Amer. Math. Soc. 74 (1953),
  Chapter II, Section 1.
* J. S. Milne, *Class Field Theory*, Chapter II, Proposition 1.38.
-/

public noncomputable section

universe u

open CategoryTheory MonoidalCategory Finset
open scoped TensorProduct

namespace TauCeti.groupCohomology

variable {k G : Type u} [CommRing k] [Group G] {M N P P' : Rep.{u} k G}

/-- The cup product of inhomogeneous cochains along `μ : M ⊗ N ⟶ P`. On a tuple of length
`n = p + q`, the first `p` entries are given to the first cochain, the last `q` entries to the
second cochain, and the ordered product of the first `p` entries acts on the second value. -/
def cupCochain (μ : M ⊗ N ⟶ P) {p q n : ℕ} (h : p + q = n) :
    ((Fin p → G) → M) →ₗ[k] ((Fin q → G) → N) →ₗ[k] ((Fin n → G) → P) :=
  LinearMap.mk₂ k
    (fun φ ψ g ↦ μ.hom
      (φ (fun i : Fin p ↦ g ⟨i.val, by have := i.isLt; omega⟩) ⊗ₜ[k]
        N.ρ (List.ofFn fun i : Fin p ↦ g ⟨i.val, by have := i.isLt; omega⟩).prod
          (ψ fun j : Fin q ↦ g ⟨p + j.val, by have := j.isLt; omega⟩)))
    (fun φ φ' ψ ↦ by ext g; simp [TensorProduct.add_tmul])
    (fun c φ ψ ↦ by ext g; simp [← TensorProduct.smul_tmul'])
    (fun φ ψ ψ' ↦ by ext g; simp [TensorProduct.tmul_add])
    (fun c φ ψ ↦ by ext g; simp [TensorProduct.tmul_smul])

/-- Evaluation of the cup product splits the tuple into its first `p` and last `q` entries. -/
theorem cupCochain_apply (μ : M ⊗ N ⟶ P) {p q n : ℕ} (h : p + q = n)
    (φ : (Fin p → G) → M) (ψ : (Fin q → G) → N) (g : Fin n → G) :
    cupCochain μ h φ ψ g =
      μ.hom (φ (fun i : Fin p ↦ g ⟨i.val, by have := i.isLt; omega⟩) ⊗ₜ[k]
        N.ρ (List.ofFn fun i : Fin p ↦ g ⟨i.val, by have := i.isLt; omega⟩).prod
          (ψ fun j : Fin q ↦ g ⟨p + j.val, by have := j.isLt; omega⟩)) :=
  (rfl)

/-- Evaluation of the cup product on a concatenation of tuples. -/
@[simp]
theorem cupCochain_append (μ : M ⊗ N ⟶ P) {p q : ℕ}
    (φ : (Fin p → G) → M) (ψ : (Fin q → G) → N) (x : Fin p → G) (y : Fin q → G) :
    cupCochain μ (n := p + q) rfl φ ψ (Fin.append x y) =
      μ.hom (φ x ⊗ₜ[k] N.ρ (List.ofFn x).prod (ψ y)) := by
  rw [cupCochain_apply]
  have hx : (fun i : Fin p ↦ Fin.append x y ⟨i.val, by have := i.isLt; omega⟩) = x := by
    funext i
    exact Fin.append_left x y i
  have hy : (fun j : Fin q ↦ Fin.append x y ⟨p + j.val, by have := j.isLt; omega⟩) = y := by
    funext j
    exact Fin.append_right x y j
  rw [hx, hy]

/-- The cup product of cochains is natural in the pairing. -/
theorem cupCochain_comp (μ : M ⊗ N ⟶ P) (f : P ⟶ P') {p q n : ℕ} (h : p + q = n)
    (φ : (Fin p → G) → M) (ψ : (Fin q → G) → N) :
    cupCochain (μ ≫ f) h φ ψ = fun g ↦ f.hom (cupCochain μ h φ ψ g) := by
  funext g
  simp [cupCochain_apply]

/-! ### Lists and the differential -/

private def rd {V : Type*} [Zero V] {n : ℕ} (f : (Fin n → G) → V) (l : List G) : V :=
  if h : l.length = n then f (fun i ↦ l[i.val]'(h ▸ i.isLt)) else 0

omit [Group G] in
private theorem rd_ofFn {V : Type*} [Zero V] {n : ℕ} (f : (Fin n → G) → V)
    {l : List G} {x : Fin n → G} (h : l = List.ofFn x) : rd f l = f x := by
  subst h
  simp [rd]

private def lc (μ : M ⊗ N ⟶ P) {p q : ℕ} (φ : (Fin p → G) → M)
    (ψ : (Fin q → G) → N)
    (l : List G) : P :=
  μ.hom (rd φ (l.take p) ⊗ₜ[k] N.ρ (l.take p).prod (rd ψ (l.drop p)))

private def pr (μ : M ⊗ N ⟶ P) : M →ₗ[k] N →ₗ[k] P :=
  (TensorProduct.mk k M N).compr₂ μ.hom.toLinearMap

private theorem pr_apply (μ : M ⊗ N ⟶ P) (a : M) (b : N) :
    pr μ a b = μ.hom (a ⊗ₜ[k] b) := (rfl)

private theorem pr_ρ (μ : M ⊗ N ⟶ P) (x : G) (a : M) (b : N) :
    P.ρ x (pr μ a b) = pr μ (M.ρ x a) (N.ρ x b) := by
  rw [pr_apply, pr_apply, ← Rep.hom_comm_apply]
  simp [Rep.tensor_ρ, Representation.tprod_apply]

private theorem lc_eq_pr (μ : M ⊗ N ⟶ P) {p q : ℕ} (φ : (Fin p → G) → M)
    (ψ : (Fin q → G) → N) (l : List G) :
    lc μ φ ψ l = pr μ (rd φ (l.take p)) (N.ρ (l.take p).prod (rd ψ (l.drop p))) := (rfl)

private theorem lc_append (μ : M ⊗ N ⟶ P) {p q : ℕ} (φ : (Fin p → G) → M)
    (ψ : (Fin q → G) → N) {U V : List G} (hU : U.length = p) :
    lc μ φ ψ (U ++ V) = pr μ (rd φ U) (N.ρ U.prod (rd ψ V)) := by
  subst hU
  simp [lc_eq_pr]

private theorem cupCochain_eq_lc (μ : M ⊗ N ⟶ P) {p q n : ℕ} (h : p + q = n)
    (φ : (Fin p → G) → M) (ψ : (Fin q → G) → N) (g : Fin n → G) :
    cupCochain μ h φ ψ g = lc μ φ ψ (List.ofFn g) := by
  rw [cupCochain_apply, lc]
  have h1 : (List.ofFn g).take p =
      List.ofFn (fun i : Fin p ↦ g ⟨i.val, by have := i.isLt; omega⟩) := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi hj
      simp
  have h2 : (List.ofFn g).drop p =
      List.ofFn (fun j : Fin q ↦ g ⟨p + j.val, by have := j.isLt; omega⟩) := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi hj
      simp
  rw [rd_ofFn φ h1, rd_ofFn ψ h2, h1]

private theorem rd_cupCochain (μ : M ⊗ N ⟶ P) {p q n : ℕ} (h : p + q = n)
    (φ : (Fin p → G) → M) (ψ : (Fin q → G) → N) {l : List G} (hl : l.length = n) :
    rd (cupCochain μ h φ ψ) l = lc μ φ ψ l := by
  obtain ⟨g, hg⟩ := List.exists_ofFn_eq hl
  subst hg
  rw [rd_ofFn _ rfl, cupCochain_eq_lc]

/-- The inhomogeneous differential, written on lists. -/
private def ld (A : Rep.{u} k G) {n : ℕ} (f : (Fin n → G) → A) : List G → A
  | [] => 0
  | x :: xs =>
      A.ρ x (rd f xs) +
        (∑ j ∈ range n,
          (-1 : k) ^ (j + 1) • rd f (List.contractNth j (· * ·) (x :: xs))) +
        (-1 : k) ^ (n + 1) • rd f ((x :: xs).dropLast)

private theorem d_eq_ld (A : Rep.{u} k G) {n : ℕ} (f : (Fin n → G) → A)
    (g : Fin (n + 1) → G) :
    inhomogeneousCochains.d A n f g = ld A f (List.ofFn g) := by
  have hd : inhomogeneousCochains.d A n f g =
      A.ρ (g 0) (f fun i ↦ g i.succ) + ∑ j : Fin (n + 1),
        (-1 : k) ^ ((j : ℕ) + 1) • f (Fin.contractNth j (· * ·) g) :=
    inhomogeneousCochains.d_hom_apply A n f g
  rw [hd, Fin.sum_univ_castSucc]
  have hlast : Fin.contractNth (Fin.last n) (· * ·) g = fun i ↦ g i.castSucc := by
    funext i
    exact Fin.contractNth_apply_of_lt _ _ _ _ i.isLt
  have hdrop : (List.ofFn g).dropLast = List.ofFn (fun i : Fin n ↦ g i.castSucc) := by
    rw [List.ofFn_succ_last, List.dropLast_concat]
  rw [hlast]
  have hmid : ∀ j : Fin n,
      (-1 : k) ^ (((j.castSucc : Fin (n + 1)) : ℕ) + 1) •
          f (Fin.contractNth j.castSucc (· * ·) g) =
        (-1 : k) ^ ((j : ℕ) + 1) •
          rd f (List.contractNth j (· * ·) (List.ofFn g)) := by
    intro j
    rw [rd_ofFn f (List.ofFn_contractNth _ _ _).symm, Fin.val_castSucc]
  simp_rw [hmid]
  rw [Fin.sum_univ_eq_sum_range
    (fun j ↦ (-1 : k) ^ (j + 1) • rd f (List.contractNth j (· * ·) (List.ofFn g))) n]
  rw [← rd_ofFn f hdrop, ← rd_ofFn f (l := List.ofFn fun i : Fin n ↦ g i.succ) rfl]
  rw [List.ofFn_succ]
  simp [ld, add_assoc]

private theorem rd_d (A : Rep.{u} k G) {n : ℕ} (f : (Fin n → G) → A)
    {l : List G} (hl : l.length = n + 1) :
    rd (inhomogeneousCochains.d A n f : (Fin (n + 1) → G) → A) l = ld A f l := by
  obtain ⟨g, hg⟩ := List.exists_ofFn_eq hl
  subst hg
  rw [rd_ofFn _ rfl, d_eq_ld]

omit [Group G] in
private theorem exists_split (l : List G) (p : ℕ) (hp : p < l.length) :
    ∃ y, l.take (p + 1) = l.take p ++ [y] ∧ l.drop p = y :: l.drop (p + 1) :=
  ⟨l[p], List.take_succ_eq_append_getElem hp, List.drop_eq_getElem_cons hp⟩

private theorem length_contract {l : List G} {j n : ℕ} (hj : j + 1 < l.length)
    (hl : l.length = n + 1) : (List.contractNth j (· * ·) l : List G).length = n := by
  rw [List.length_contractNth_of_lt _ hj, hl]
  omega

private theorem leibniz_zero (μ : M ⊗ N ⟶ P) {q : ℕ}
    (φ : (Fin 0 → G) → M) (ψ : (Fin q → G) → N) (x : G) (xs : List G)
    (hl : xs.length = q) :
    ld P (cupCochain μ (n := 0 + q) rfl φ ψ) (x :: xs) =
      lc μ (inhomogeneousCochains.d M 0 φ : (Fin (0 + 1) → G) → M) ψ (x :: xs) +
        lc μ φ (inhomogeneousCochains.d N q ψ : (Fin (q + 1) → G) → N) (x :: xs) := by
  have hzero : ∀ m : List G, lc μ φ ψ m = pr μ (rd φ []) (rd ψ m) := by
    intro m
    simp [lc_eq_pr]
  have hlen : (x :: xs).length = q + 1 := by simp [hl]
  have hleft :
      lc μ (inhomogeneousCochains.d M 0 φ : (Fin (0 + 1) → G) → M) ψ (x :: xs) =
        pr μ (M.ρ x (rd φ []) - rd φ []) (N.ρ x (rd ψ xs)) := by
    have he : x :: xs = [x] ++ xs := rfl
    rw [he, lc_append μ _ _ (by simp)]
    rw [rd_d M φ (by simp)]
    simp [ld, sub_eq_add_neg]
  have hright :
      lc μ φ (inhomogeneousCochains.d N q ψ : (Fin (q + 1) → G) → N) (x :: xs) =
        pr μ (rd φ []) (ld N ψ (x :: xs)) := by
    simp only [lc_eq_pr, List.take_zero, List.drop_zero, List.prod_nil, map_one,
      one_apply_eq_self]
    rw [rd_d N ψ hlen]
  rw [hleft, hright]
  simp only [ld, map_add, map_sum, map_smul, map_sub, LinearMap.sub_apply]
  have hxs : rd (cupCochain μ (n := 0 + q) rfl φ ψ) xs =
      pr μ (rd φ []) (rd ψ xs) := by
    rw [rd_cupCochain μ _ φ ψ (by omega), hzero]
  have hc : ∀ j ∈ range q,
      rd (cupCochain μ (n := 0 + q) rfl φ ψ)
        (List.contractNth j (· * ·) (x :: xs)) =
      pr μ (rd φ []) (rd ψ (List.contractNth j (· * ·) (x :: xs))) := by
    intro j hj
    rw [rd_cupCochain μ _ φ ψ (length_contract (by simp at hj ⊢; omega) (by omega)), hzero]
  have hdrop : rd (cupCochain μ (n := 0 + q) rfl φ ψ) ((x :: xs).dropLast) =
      pr μ (rd φ []) (rd ψ ((x :: xs).dropLast)) := by
    rw [rd_cupCochain μ _ φ ψ (by simp [hl]), hzero]
  rw [hxs, hdrop, pr_ρ]
  simp only [Nat.zero_add]
  rw [Finset.sum_congr rfl fun j hj ↦ congrArg (fun z ↦ (-1 : k) ^ (j + 1) • z) (hc j hj)]
  abel

private theorem rd_cup_contract_left (μ : M ⊗ N ⟶ P) {r q : ℕ}
    (φ : (Fin (r + 1) → G) → M) (ψ : (Fin q → G) → N) (l : List G)
    (hl : l.length = r + 1 + q + 1) {j : ℕ} (hj : j < r + 1) :
    rd (cupCochain μ (n := r + 1 + q) rfl φ ψ) (List.contractNth j (· * ·) l) =
      pr μ (rd φ (List.contractNth j (· * ·) (l.take (r + 1 + 1))))
        (N.ρ (l.take (r + 1 + 1)).prod (rd ψ (l.drop (r + 1 + 1)))) := by
  set U := l.take (r + 1 + 1) with hUdef
  set V := l.drop (r + 1 + 1)
  have hU : U.length = r + 1 + 1 := by simp [hUdef]; omega
  have hUV : U ++ V = l := List.take_append_drop _ _
  rw [rd_cupCochain μ _ φ ψ (length_contract (by omega) hl)]
  conv_lhs => rw [← hUV]
  rw [List.contractNth_append_of_lt _ _ (by omega),
    lc_append μ _ _ (length_contract (by omega) hU), List.prod_contractNth]

private theorem rd_cup_contract_right (μ : M ⊗ N ⟶ P) {r q : ℕ}
    (φ : (Fin (r + 1) → G) → M) (ψ : (Fin q → G) → N) (l : List G)
    (hl : l.length = r + 1 + q + 1) {t : ℕ} (ht : t < q) :
    rd (cupCochain μ (n := r + 1 + q) rfl φ ψ)
        (List.contractNth (r + 1 + t) (· * ·) l) =
      pr μ (rd φ (l.take (r + 1)))
        (N.ρ (l.take (r + 1)).prod
          (rd ψ (List.contractNth t (· * ·) (l.drop (r + 1))))) := by
  set A := l.take (r + 1) with hAdef
  set B := l.drop (r + 1)
  have hA : A.length = r + 1 := by simp [hAdef]; omega
  have hAB : A ++ B = l := List.take_append_drop _ _
  rw [rd_cupCochain μ _ φ ψ (length_contract (by omega) hl)]
  conv_lhs => rw [← hAB]
  have hct : List.contractNth (r + 1 + t) (· * ·) (A ++ B) =
      A ++ List.contractNth t (· * ·) B := by
    rw [← List.contractNth_append_length_add, hA]
  rw [hct, lc_append μ _ _ hA]

private theorem rd_cup_dropLast (μ : M ⊗ N ⟶ P) {r q : ℕ}
    (φ : (Fin (r + 1) → G) → M) (ψ : (Fin q → G) → N) (l : List G)
    (hl : l.length = r + 1 + q + 1) :
    rd (cupCochain μ (n := r + 1 + q) rfl φ ψ) l.dropLast =
      pr μ (rd φ (l.take (r + 1)))
        (N.ρ (l.take (r + 1)).prod (rd ψ (l.drop (r + 1)).dropLast)) := by
  set A := l.take (r + 1) with hAdef
  set B := l.drop (r + 1) with hBdef
  have hA : A.length = r + 1 := by simp [hAdef]; omega
  have hAB : A ++ B = l := List.take_append_drop _ _
  rw [rd_cupCochain μ _ φ ψ (by simp [hl])]
  have hBne : B ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [hBdef] at this
    omega
  conv_lhs => rw [← hAB]
  rw [List.dropLast_append_of_ne_nil hBne, lc_append μ _ _ hA]

private theorem ld_cons_eq (A : Rep.{u} k G) {n : ℕ} (f : (Fin n → G) → A)
    {l : List G} {x : G} {xs : List G} (h : l = x :: xs) :
    ld A f l =
      A.ρ x (rd f xs) +
        (∑ j ∈ range n,
          (-1 : k) ^ (j + 1) • rd f (List.contractNth j (· * ·) l)) +
        (-1 : k) ^ (n + 1) • rd f l.dropLast := by
  subst h
  rfl

private theorem lc_d_left (μ : M ⊗ N ⟶ P) {p q : ℕ}
    (φ : (Fin p → G) → M) (ψ : (Fin q → G) → N) (l : List G) (hl : p + 1 ≤ l.length) :
    lc μ (inhomogeneousCochains.d M p φ : (Fin (p + 1) → G) → M) ψ l =
      pr μ (ld M φ (l.take (p + 1)))
        (N.ρ (l.take (p + 1)).prod (rd ψ (l.drop (p + 1)))) := by
  conv_lhs => rw [← List.take_append_drop (p + 1) l]
  rw [lc_append μ _ _ (by simp; omega), rd_d M φ (by simp; omega)]

private theorem lc_d_right (μ : M ⊗ N ⟶ P) {p q : ℕ}
    (φ : (Fin p → G) → M) (ψ : (Fin q → G) → N) (l : List G) (hl : l.length = p + q + 1) :
    lc μ φ (inhomogeneousCochains.d N q ψ : (Fin (q + 1) → G) → N) l =
      pr μ (rd φ (l.take p)) (N.ρ (l.take p).prod (ld N ψ (l.drop p))) := by
  conv_lhs => rw [← List.take_append_drop p l]
  rw [lc_append μ _ _ (by simp; omega), rd_d N ψ (by simp; omega)]

private theorem ρ_rd_cup_tail (μ : M ⊗ N ⟶ P) {r q : ℕ}
    (φ : (Fin (r + 1) → G) → M) (ψ : (Fin q → G) → N) (x : G) (xs : List G)
    (hl : (x :: xs).length = r + 1 + q + 1) :
    P.ρ x (rd (cupCochain μ (n := r + 1 + q) rfl φ ψ) xs) =
      pr μ (M.ρ x (rd φ (xs.take (r + 1))))
        (N.ρ ((x :: xs).take (r + 1 + 1)).prod (rd ψ ((x :: xs).drop (r + 1 + 1)))) := by
  have hUs : (x :: xs).take (r + 1 + 1) = x :: xs.take (r + 1) := by simp
  have hVs : (x :: xs).drop (r + 1 + 1) = xs.drop (r + 1) := by simp
  rw [rd_cupCochain μ _ φ ψ (by simp only [List.length_cons] at hl; omega),
    lc_eq_pr, pr_ρ, hUs, hVs]
  simp [map_mul, mul_apply_eq_comp]

private theorem leibniz_succ (μ : M ⊗ N ⟶ P) {r q : ℕ}
    (φ : (Fin (r + 1) → G) → M) (ψ : (Fin q → G) → N) (x : G) (xs : List G)
    (hl : (x :: xs).length = r + 1 + q + 1) :
    ld P (cupCochain μ (n := r + 1 + q) rfl φ ψ) (x :: xs) =
      lc μ (inhomogeneousCochains.d M (r + 1) φ : (Fin (r + 1 + 1) → G) → M) ψ (x :: xs) +
        (-1 : k) ^ (r + 1) •
          lc μ φ (inhomogeneousCochains.d N q ψ : (Fin (q + 1) → G) → N) (x :: xs) := by
  set l : List G := x :: xs with hldef
  set U := l.take (r + 1 + 1) with hUdef
  set V := l.drop (r + 1 + 1) with hVdef
  set A := l.take (r + 1) with hAdef
  set B := l.drop (r + 1) with hBdef
  have hB : B.length = q + 1 := by simp [hBdef]; omega
  obtain ⟨y, hyA, hyB⟩ := exists_split l (r + 1) (by omega)
  rw [← hUdef, ← hAdef] at hyA
  rw [← hBdef, ← hVdef] at hyB
  have hUs : U = x :: xs.take (r + 1) := by simp [hUdef, hldef]
  rw [lc_d_left μ φ ψ l (by omega), lc_d_right μ φ ψ l hl]
  have hinit := ρ_rd_cup_tail μ φ ψ x xs hl
  have hcontrL := fun (j : ℕ) (hj : j ∈ range (r + 1)) ↦
    rd_cup_contract_left μ φ ψ l hl (mem_range.1 hj)
  have hcontrR := fun (t : ℕ) (ht : t ∈ range q) ↦
    rd_cup_contract_right μ φ ψ l hl (mem_range.1 ht)
  have hfinal := rd_cup_dropLast μ φ ψ l hl
  -- Expand the differentials.
  rw [hldef, ld_cons_eq P _ (l := x :: xs) rfl, ← hldef]
  rw [Finset.sum_range_add, hinit, hfinal]
  rw [Finset.sum_congr rfl fun j hj ↦
      congrArg (fun z ↦ (-1 : k) ^ (j + 1) • z) (hcontrL j hj)]
  rw [Finset.sum_congr rfl fun t ht ↦
      congrArg (fun z ↦ (-1 : k) ^ (r + 1 + t + 1) • z) (hcontrR t ht)]
  have hdropU : U.dropLast = A := by rw [hyA, List.dropLast_concat]
  have hdU := ld_cons_eq M φ hUs
  have hdB := ld_cons_eq N ψ hyB
  rw [hdropU] at hdU
  rw [hdU, hdB]
  simp only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_add, Finset.smul_sum, smul_smul]
  have hcancel : N.ρ U.prod (rd ψ V) = N.ρ A.prod (N.ρ y (rd ψ V)) := by
    rw [hyA]
    simp [map_mul, mul_apply_eq_comp]
  rw [hcancel]
  have hs1 : ∀ t : ℕ, (-1 : k) ^ (r + 1 + t + 1) =
      (-1 : k) ^ (r + 1) * (-1 : k) ^ (t + 1) := by
    intro t
    rw [← pow_add, Nat.add_assoc]
  simp_rw [hs1]
  rw [pow_succ (-1 : k) (r + 1)]
  module

/-- **The graded Leibniz rule** for the cup product of inhomogeneous cochains:
`d (φ ∪ ψ) = d φ ∪ ψ + (-1) ^ p • φ ∪ d ψ`. -/
theorem d_cupCochain (μ : M ⊗ N ⟶ P) {p q n : ℕ} (h : p + q = n)
    (φ : (Fin p → G) → M) (ψ : (Fin q → G) → N) :
    (inhomogeneousCochains.d P n (cupCochain μ h φ ψ) : (Fin (n + 1) → G) → P) =
      cupCochain μ (p := p + 1) (q := q) (n := n + 1) (by omega)
          (inhomogeneousCochains.d M p φ) ψ +
        (-1 : ℤ) ^ p •
          cupCochain μ (p := p) (q := q + 1) (n := n + 1) (by omega)
            φ (inhomogeneousCochains.d N q ψ) := by
  subst h
  funext g
  rw [Pi.add_apply, Pi.smul_apply, d_eq_ld, cupCochain_eq_lc, cupCochain_eq_lc,
    List.ofFn_succ]
  have hsign : ∀ z : P, (-1 : ℤ) ^ p • z = (-1 : k) ^ p • z := by
    intro z
    rw [← Int.cast_smul_eq_zsmul k]
    simp
  rw [hsign]
  cases p with
  | zero =>
    have hh := leibniz_zero μ φ ψ (g 0) (List.ofFn fun i ↦ g i.succ) (by simp)
    rw [pow_zero, one_smul]
    exact hh
  | succ r =>
    have hh := leibniz_succ μ φ ψ (g 0) (List.ofFn fun i ↦ g i.succ) (by
      rw [← List.ofFn_succ, List.length_ofFn])
    simpa using hh

/-! ### Descent to cohomology -/

open _root_.groupCohomology in
private def cupFamily (μ : M ⊗ N ⟶ P) :
    ∀ p q n : ℕ, p + q = n →
      (inhomogeneousCochains M).X p →ₗ[k] (inhomogeneousCochains N).X q →ₗ[k]
        (inhomogeneousCochains P).X n :=
  fun _ _ _ h ↦ cupCochain μ h

open _root_.groupCohomology in
private theorem cupFamily_leibniz (μ : M ⊗ N ⟶ P) :
    ∀ (p q n : ℕ) (h : p + q = n)
      (a : (inhomogeneousCochains M).X p) (b : (inhomogeneousCochains N).X q),
    ((inhomogeneousCochains P).d n (n + 1)).hom (cupFamily μ p q n h a b) =
      cupFamily μ (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          (((inhomogeneousCochains M).d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p •
          cupFamily μ p (q + 1) (n + 1) ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
            (((inhomogeneousCochains N).d q (q + 1)).hom b) := by
  intro p q n h a b
  rw [_root_.groupCohomology.inhomogeneousCochains.d_def P n,
    _root_.groupCohomology.inhomogeneousCochains.d_def M p,
    _root_.groupCohomology.inhomogeneousCochains.d_def N q]
  exact d_cupCochain μ h a b

open _root_.groupCohomology

/-- The cup product of two cocycles, as a cocycle. -/
def cupCycles (μ : M ⊗ N ⟶ P) (p q n : ℕ) (h : p + q = n) :
    cocycles M p →ₗ[k] cocycles N q →ₗ[k] cocycles P n :=
  TauCeti.CochainComplex.moduleCatCyclesMap₂ (cupFamily μ) (cupFamily_leibniz μ) p q n h

/-- On underlying cochains, the cup product of cocycles is the cup product of cochains. -/
@[simp]
theorem iCocycles_cupCycles (μ : M ⊗ N ⟶ P) {p q n : ℕ} (h : p + q = n)
    (a : cocycles M p) (b : cocycles N q) :
    iCocycles P n (cupCycles μ p q n h a b) =
      cupCochain μ h (iCocycles M p a) (iCocycles N q b) :=
  TauCeti.CochainComplex.iCycles_moduleCatCyclesMap₂ _ _ p q n h a b

end TauCeti.groupCohomology

namespace groupCohomology

open TauCeti.groupCohomology

variable {k G : Type u} [CommRing k] [Group G] {M N P P' : Rep.{u} k G}

/-- The cup product `Hᵖ(G, M) × H^q(G, N) → Hⁿ(G, P)` induced by a pairing
`μ : M ⊗ N ⟶ P`. -/
def cup (μ : M ⊗ N ⟶ P) (p q n : ℕ) (h : p + q = n) :
    groupCohomology M p →ₗ[k] groupCohomology N q →ₗ[k] groupCohomology P n :=
  TauCeti.CochainComplex.moduleCatHomologyMap₂ (cupFamily μ) (cupFamily_leibniz μ) p q n h

/-- The cup product of the classes of two cocycles is the class of their cup product. -/
@[simp]
theorem cup_π (μ : M ⊗ N ⟶ P) {p q n : ℕ} (h : p + q = n)
    (a : cocycles M p) (b : cocycles N q) :
    cup μ p q n h (π M p a) (π N q b) = π P n (cupCycles μ p q n h a b) :=
  TauCeti.CochainComplex.moduleCatHomologyMap₂_homologyπ _ _ p q n h a b

/-- The cup product on cohomology is natural in the pairing. -/
theorem cup_comp (μ : M ⊗ N ⟶ P) (f : P ⟶ P') {p q n : ℕ} (h : p + q = n)
    (x : groupCohomology M p) (y : groupCohomology N q) :
    cup (μ ≫ f) p q n h x y = map (MonoidHom.id G) f n (cup μ p q n h x y) := by
  have H := TauCeti.CochainComplex.homologyMap_moduleCatHomologyMap₂
    (cupFamily μ) (cupFamily_leibniz μ) (cupFamily (μ ≫ f)) (cupFamily_leibniz (μ ≫ f))
    (𝟙 (inhomogeneousCochains M)) (𝟙 (inhomogeneousCochains N))
    (cochainsMap (MonoidHom.id G) f)
    (fun _ _ _ hh a b ↦ by
      have hc := cupCochain_comp μ f hh a b
      ext g
      simp only [cupFamily, HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply]
      rw [hc]
      simp [cochainsMap])
    p q n h x y
  simpa [cup] using H.symm

/-- In degree `(0, 0)`, the cup product on cohomology is the pairing applied to the corresponding
invariants. -/
theorem H0Iso_cup (μ : M ⊗ N ⟶ P) (x : groupCohomology M 0) (y : groupCohomology N 0) :
    (((H0Iso P).hom (cup μ 0 0 0 rfl x y) : P.ρ.invariants) : P) =
      μ.hom ((((H0Iso M).hom x : M.ρ.invariants) : M) ⊗ₜ[k]
        (((H0Iso N).hom y : N.ρ.invariants) : N)) := by
  induction x using groupCohomology_induction_on with
  | h a =>
    induction y using groupCohomology_induction_on with
    | h b =>
      let g : Fin 0 → G := default
      rw [cup_π, H0Iso_hom_π P _ g, H0Iso_hom_π M _ g, H0Iso_hom_π N _ g, iCocycles_cupCycles,
        cupCochain_apply]
      simp only [List.ofFn_zero, List.prod_nil, map_one, one_apply_eq_self]
      have he : ∀ u v : Fin 0 → G, u = v := fun _ _ ↦ Subsingleton.elim _ _
      rw [he (fun i : Fin 0 ↦ g ⟨i.val, by have := i.isLt; omega⟩) g,
        he (fun j : Fin 0 ↦ g ⟨0 + j.val, by have := j.isLt; omega⟩) g]

end groupCohomology

