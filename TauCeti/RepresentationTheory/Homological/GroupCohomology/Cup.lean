/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import TauCeti.Algebra.Homology.ModuleCat.Bilinear
import Mathlib.Tactic.Module
import TauCeti.Algebra.BigOperators.Group.List
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.RepresentationTheory.Rep.Tensor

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
* `groupCohomology.H0Iso_hom_cup`: in degree `(0, 0)` it is the pairing of invariants.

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

-- The blocks of a tuple of length p + q + 1 used by the two terms of the Leibniz rule:
-- cupLeftFront and cupLeftBack for degrees (p + 1, q), cupRightFront and cupRightBack for
-- degrees (p, q + 1).
private abbrev cupLeftFront {α : Type*} {p q : ℕ} (g : Fin (p + q + 1) → α) : Fin (p + 1) → α :=
  fun i ↦ g (Fin.cast (Nat.add_right_comm p 1 q) (Fin.castAdd q i))

private abbrev cupLeftBack {α : Type*} {p q : ℕ} (g : Fin (p + q + 1) → α) : Fin q → α :=
  fun j ↦ g (Fin.cast (Nat.add_right_comm p 1 q) (Fin.natAdd (p + 1) j))

private abbrev cupRightFront {α : Type*} {p q : ℕ} (g : Fin (p + q + 1) → α) : Fin p → α :=
  fun i ↦ g (Fin.cast (Nat.add_assoc p q 1).symm (Fin.castAdd (q + 1) i))

private abbrev cupRightBack {α : Type*} {p q : ℕ} (g : Fin (p + q + 1) → α) : Fin (q + 1) → α :=
  fun j ↦ g (Fin.cast (Nat.add_assoc p q 1).symm (Fin.natAdd p j))

private theorem cup_succ_left {α : Type*} {p q : ℕ} (g : Fin (p + q + 1) → α) :
    (fun i : Fin p ↦ g (Fin.succ ⟨i.val, by have := i.isLt; omega⟩)) =
      (fun i : Fin p ↦ cupLeftFront (p := p) (q := q) g i.succ) :=
  rfl

private theorem cup_succ_right {α : Type*} {p q : ℕ} (g : Fin (p + q + 1) → α) :
    (fun j : Fin q ↦ g (Fin.succ ⟨p + j.val, by have := j.isLt; omega⟩)) =
      cupLeftBack (p := p) (q := q) g := by
  funext z
  apply congrArg g
  apply Fin.ext
  simp only [Fin.val_succ, Fin.val_cast, Fin.val_natAdd]
  omega

private theorem cup_contractNth_left_left {α : Type*} {p q : ℕ} [Mul α]
    (g : Fin (p + q + 1) → α) (ii : Fin p) :
    (fun i : Fin p ↦ (Fin.contractNth (Fin.castAdd q ii).castSucc (· * ·) g)
      ⟨i.val, by have := i.isLt; omega⟩) =
        Fin.contractNth ii.castSucc (· * ·) (cupLeftFront (p := p) (q := q) g) :=
  funext fun z ↦ Fin.contractNth_castSucc_castAdd_apply_castAdd (op := (· * ·)) g ii z

private theorem cup_contractNth_left_right {α : Type*} {p q : ℕ} [Mul α]
    (g : Fin (p + q + 1) → α) (ii : Fin p) :
    (fun j : Fin q ↦ (Fin.contractNth (Fin.castAdd q ii).castSucc (· * ·) g)
      ⟨p + j.val, by have := j.isLt; omega⟩)
    = cupLeftBack (p := p) (q := q) g :=
  funext fun z ↦ Fin.contractNth_castSucc_castAdd_apply_natAdd (op := (· * ·)) g ii z

private theorem cup_contractNth_right_left {α : Type*} {p q : ℕ} [Mul α]
    (g : Fin (p + q + 1) → α) (jj : Fin q) :
    (fun i : Fin p ↦ (Fin.contractNth (Fin.natAdd p jj).castSucc (· * ·) g)
      ⟨i.val, by have := i.isLt; omega⟩) = cupRightFront (p := p) (q := q) g :=
  funext fun z ↦ Fin.contractNth_castSucc_natAdd_apply_castAdd (op := (· * ·)) g jj z

private theorem cup_contractNth_right_right {α : Type*} {p q : ℕ} [Mul α]
    (g : Fin (p + q + 1) → α) (jj : Fin q) :
    (fun j : Fin q ↦ (Fin.contractNth (Fin.natAdd p jj).castSucc (· * ·) g)
      ⟨p + j.val, by have := j.isLt; omega⟩)
    = Fin.contractNth jj.castSucc (· * ·) (cupRightBack (p := p) (q := q) g) :=
  funext fun z ↦ Fin.contractNth_castSucc_natAdd_apply_natAdd (op := (· * ·)) g jj z

private theorem cup_init_left {α : Type*} {p q : ℕ} (g : Fin (p + q + 1) → α) :
    (fun i : Fin p ↦ (Fin.init g) ⟨i.val, by have := i.isLt; omega⟩) =
      cupRightFront (p := p) (q := q) g :=
  rfl

private theorem cup_init_right {α : Type*} {p q : ℕ} (g : Fin (p + q + 1) → α) :
    (fun j : Fin q ↦ (Fin.init g) ⟨p + j.val, by have := j.isLt; omega⟩) =
      Fin.init (cupRightBack (p := p) (q := q) g) :=
  rfl

private theorem cup_prefix_succ {α : Type*} {p q : ℕ} (g : Fin (p + q + 1) → α) :
    (fun i : Fin (p + 1) ↦ g ⟨i.val, by have := i.isLt; omega⟩) =
      cupLeftFront (p := p) (q := q) g :=
  rfl

private theorem cup_suffix_after_succ {α : Type*} {p q : ℕ} (g : Fin (p + q + 1) → α) :
    (fun j : Fin q ↦ g ⟨p + 1 + j.val, by have := j.isLt; omega⟩) =
      cupLeftBack (p := p) (q := q) g :=
  rfl

private theorem cup_prefix {α : Type*} {p q : ℕ} (g : Fin (p + q + 1) → α) :
    (fun i : Fin p ↦ g ⟨i.val, by have := i.isLt; omega⟩) =
      cupRightFront (p := p) (q := q) g :=
  rfl

private theorem cup_suffix {α : Type*} {p q : ℕ} (g : Fin (p + q + 1) → α) :
    (fun j : Fin (q + 1) ↦ g ⟨p + j.val, by have := j.isLt; omega⟩) =
      cupRightBack (p := p) (q := q) g :=
  rfl

section Monoid

variable {k G : Type u} [CommRing k] [Monoid G] {M N P P' : Rep.{u} k G}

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

/-! ### The differential -/

-- The last term of d φ ∪ ψ and the leading term of (-1) ^ p • φ ∪ d ψ cancel.
private theorem d_cupCochain_boundary {p q : ℕ} (μ : M ⊗ N ⟶ P)
    (φ : (Fin p → G) → M) (ψ : (Fin q → G) → N) (g : Fin (p + q + 1) → G) :
    (-1 : k) ^ (p + 1) •
        μ.hom (φ (Fin.init (cupLeftFront g)) ⊗ₜ[k]
          N.ρ (List.ofFn (cupLeftFront g)).prod (ψ (cupLeftBack g))) +
      (-1 : k) ^ p •
        μ.hom (φ (cupRightFront g) ⊗ₜ[k] N.ρ (List.ofFn (cupRightFront g)).prod
          (N.ρ (cupRightBack g 0) (ψ fun j : Fin q ↦ cupRightBack g j.succ))) = 0 := by
  have e1 : Fin.init (cupLeftFront g) = cupRightFront g :=
    funext fun z ↦ congrArg g (Fin.ext (by dsimp [Fin.init]))
  have e2 : (fun j : Fin q ↦ cupRightBack g j.succ) = cupLeftBack g :=
    funext fun z ↦ congrArg g (Fin.ext (by dsimp; omega))
  have e3 : cupLeftFront g (Fin.last p) = cupRightBack g 0 :=
    congrArg g (Fin.ext (by dsimp))
  have hprod : (List.ofFn (cupLeftFront g)).prod =
      (List.ofFn (cupRightFront g)).prod * cupRightBack g 0 := by
    rw [List.ofFn_succ']
    simp only [List.concat_eq_append, List.prod_append, List.prod_singleton, e3]
    rw [← e1]
    rfl
  rw [e1, e2, hprod, map_mul, mul_apply_eq_comp, pow_succ]
  simp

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
  have hsign (z : P) : (-1 : ℤ) ^ p • z = (-1 : k) ^ p • z := by
    rw [← Int.cast_smul_eq_zsmul k]
    simp
  -- Separate the first entry of the first p + 1 entries of g.
  have e0 : cupLeftFront (p := p) (q := q) g 0 = g 0 := congrArg g (Fin.ext rfl)
  have hp : (List.ofFn (cupLeftFront (p := p) (q := q) g)).prod =
      g 0 * (List.ofFn fun i : Fin p ↦ cupLeftFront g i.succ).prod := by
    rw [List.ofFn_succ, List.prod_cons, e0]
  -- Evaluate both sides on g and split g into the blocks read by the right-hand side.
  rw [Pi.add_apply, Pi.smul_apply, hsign]
  simp only [cupCochain_apply]
  rw [cup_prefix_succ g, cup_suffix_after_succ g, cup_prefix g, cup_suffix g]
  -- Expand the differentials and split the sum into contractions in the first and second blocks.
  simp only [inhomogeneousCochains.d_hom_apply, Fin.sum_univ_castSucc,
    Fin.contractNth_last]
  rw [Fin.sum_univ_add]
  -- Restrict each term to its block. Contractions in the first p + 1 entries give the
  -- contractions of d φ ∪ ψ; those in the last q + 1 entries give the contractions of φ ∪ d ψ.
  -- The last term of d (φ ∪ ψ) is the last term of φ ∪ d ψ.
  simp only [cupCochain_apply, cup_contractNth_left_left g, cup_contractNth_left_right g,
    cup_contractNth_right_left g, cup_contractNth_right_right g, cup_init_left g,
    cup_init_right g, cup_succ_left g, cup_succ_right g,
    List.prod_ofFn_contractNth,
    TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.sum_tmul,
    TensorProduct.tmul_sum, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
    map_add, map_sum, map_smul, Fin.val_castSucc, Fin.val_castAdd, Fin.val_natAdd,
    Fin.val_last]
  -- Match the leading terms: by equivariance of μ, the action of g 0 combines with the
  -- product over the next p entries to give the leading term of d φ ∪ ψ.
  rw [Rep.ρ_hom_tmul, ← mul_apply_eq_comp, ← map_mul, ← hp, ← e0]
  -- Collect the signs of the terms in φ ∪ d ψ.
  simp only [smul_add, Finset.smul_sum, smul_smul, ← pow_add]
  have hs₁ (j : Fin q) : p + ((j : ℕ) + 1) = p + (j : ℕ) + 1 := by omega
  have hs₂ : p + (q + 1) = p + q + 1 := by omega
  simp only [hs₁, hs₂]
  -- Cancel the two remaining boundary terms: the last term of d φ ∪ ψ and the leading term
  -- of (-1) ^ p • φ ∪ d ψ.
  linear_combination (norm := module) -d_cupCochain_boundary μ φ ψ g

end Monoid

variable {k G : Type u} [CommRing k] [Group G] {M N P P' : Rep.{u} k G}

/-! ### Descent to cohomology -/

open _root_.groupCohomology in
/-- The cup products of inhomogeneous cochains in all degrees, viewed as bilinear maps between
the terms of the inhomogeneous cochain complexes. -/
def cupCochainFamily (μ : M ⊗ N ⟶ P) :
    ∀ p q n : ℕ, p + q = n →
      (inhomogeneousCochains M).X p →ₗ[k] (inhomogeneousCochains N).X q →ₗ[k]
        (inhomogeneousCochains P).X n :=
  fun _ _ _ h ↦ cupCochain μ h

/-- The cup product family evaluates to the cup product of cochains. -/
@[simp]
theorem cupCochainFamily_apply (μ : M ⊗ N ⟶ P) (p q n : ℕ) (h : p + q = n)
    (φ : (Fin p → G) → M) (ψ : (Fin q → G) → N) :
    (cupCochainFamily μ p q n h φ ψ : (Fin n → G) → P) = cupCochain μ h φ ψ :=
  (rfl)

open _root_.groupCohomology in
/-- The cup product family satisfies the graded Leibniz rule for the differentials of the
inhomogeneous cochain complexes. -/
theorem d_cupCochainFamily (μ : M ⊗ N ⟶ P) :
    ∀ (p q n : ℕ) (h : p + q = n)
      (a : (inhomogeneousCochains M).X p) (b : (inhomogeneousCochains N).X q),
    ((inhomogeneousCochains P).d n (n + 1)).hom (cupCochainFamily μ p q n h a b) =
      cupCochainFamily μ (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          (((inhomogeneousCochains M).d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p •
          cupCochainFamily μ p (q + 1) (n + 1) ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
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
  TauCeti.CochainComplex.moduleCatCyclesMap₂ (cupCochainFamily μ) (d_cupCochainFamily μ) p q n h

/-- The cup product of cocycles is the descent of the cup product family to cycles. -/
theorem cupCycles_def (μ : M ⊗ N ⟶ P) (p q n : ℕ) (h : p + q = n) :
    cupCycles μ p q n h =
      TauCeti.CochainComplex.moduleCatCyclesMap₂ (cupCochainFamily μ) (d_cupCochainFamily μ)
        p q n h :=
  (rfl)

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
  TauCeti.CochainComplex.moduleCatHomologyMap₂ (cupCochainFamily μ) (d_cupCochainFamily μ) p q n
      h

/-- The cup product on cohomology is the descent of the cup product family to homology. -/
theorem cup_def (μ : M ⊗ N ⟶ P) (p q n : ℕ) (h : p + q = n) :
    cup μ p q n h =
      TauCeti.CochainComplex.moduleCatHomologyMap₂ (cupCochainFamily μ) (d_cupCochainFamily μ)
        p q n h :=
  (rfl)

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
    (cupCochainFamily μ) (d_cupCochainFamily μ) (cupCochainFamily (μ ≫ f))
    (d_cupCochainFamily (μ ≫ f))
    (𝟙 (inhomogeneousCochains M)) (𝟙 (inhomogeneousCochains N))
    (cochainsMap (MonoidHom.id G) f)
    (fun _ _ _ hh a b ↦ by
      have hc := cupCochain_comp μ f hh a b
      ext g
      simp only [cupCochainFamily, HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply]
      rw [hc]
      simp [cochainsMap])
    p q n h x y
  simpa [cup] using H.symm

/-- In degree `(0, 0)`, the cup product on cohomology is the pairing applied to the corresponding
invariants. -/
theorem H0Iso_hom_cup (μ : M ⊗ N ⟶ P) (x : groupCohomology M 0) (y : groupCohomology N 0) :
    (((H0Iso P).hom (cup μ 0 0 0 rfl x y) : P.ρ.invariants) : P) =
      μ.hom ((((H0Iso M).hom x : M.ρ.invariants) : M) ⊗ₜ[k]
        (((H0Iso N).hom y : N.ρ.invariants) : N)) := by
  induction x using groupCohomology_induction_on with
  | h a =>
    induction y using groupCohomology_induction_on with
    | h b =>
      rw [cup_π, H0Iso_hom_π, H0Iso_hom_π, H0Iso_hom_π, iCocycles_cupCycles,
        cupCochain_apply]
      simp only [List.ofFn_zero, List.prod_nil, map_one, one_apply_eq_self]
      have he : ∀ u v : Fin 0 → G, u = v := fun _ _ ↦ Subsingleton.elim _ _
      rw [he (fun i : Fin 0 ↦ Fin.elim0 ⟨i.val, by have := i.isLt; omega⟩) Fin.elim0,
        he (fun j : Fin 0 ↦ Fin.elim0 ⟨0 + j.val, by have := j.isLt; omega⟩) Fin.elim0]

end groupCohomology

