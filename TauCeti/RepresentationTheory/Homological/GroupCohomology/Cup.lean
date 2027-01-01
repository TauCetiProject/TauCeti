/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import TauCeti.Algebra.Homology.ModuleCat.Bilinear
import Mathlib.Tactic.Module
import TauCeti.Algebra.BigOperators.Group.List
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.Data.List.ProdOfFn
import TauCeti.RepresentationTheory.Homological.GroupCohomology.LowDegree
import TauCeti.RepresentationTheory.Rep.Tensor.Basic

/-!
# The cup product on inhomogeneous cochains of a group

Let `μ : M ⊗ N ⟶ P` be a morphism of representations of a monoid `G`, where
`M ⊗ N` carries the diagonal action. On a tuple `(g₁, …, g_{p+q})`, the cup product of
inhomogeneous cochains `φ` and `ψ` of degrees `p` and `q` is
`μ (φ(g₁, …, g_p) ⊗ (g₁ ⋯ g_p) • ψ(g_{p+1}, …, g_{p+q}))`.
It satisfies the graded Leibniz rule
`d (φ ∪ ψ) = d φ ∪ ψ + (-1) ^ p • φ ∪ d ψ`, and, when `G` is a group, induces a
`k`-bilinear pairing on group cohomology.

## Main definitions

* `TauCeti.groupCohomology.cupCochain`: the cup product of inhomogeneous cochains.
* `TauCeti.groupCohomology.cupCocycles`: the cup product of cocycles.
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

universe u v

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace TauCeti.groupCohomology

section Cochains

variable {k : Type u} {G : Type v} [CommRing k] [Monoid G] {M N P P' : Rep.{u} k G}

/-- The cup product of inhomogeneous cochains along `μ : M ⊗ N ⟶ P`. On a tuple of length
`n = p + q`, the first `p` entries are given to the first cochain, the last `q` entries to the
second cochain, and the ordered product of the first `p` entries acts on the second value. -/
def cupCochain (μ : M ⊗ N ⟶ P) {p q n : ℕ} (h : p + q = n) :
    ((Fin p → G) → M) →ₗ[k] ((Fin q → G) → N) →ₗ[k] ((Fin n → G) → P) :=
  LinearMap.mk₂ k
    (fun φ ψ g ↦ μ.hom
      (φ (fun i : Fin p ↦ g (Fin.cast h (Fin.castAdd q i))) ⊗ₜ[k]
        N.ρ (List.ofFn fun i : Fin p ↦ g (Fin.cast h (Fin.castAdd q i))).prod
          (ψ fun j : Fin q ↦ g (Fin.cast h (Fin.natAdd p j)))))
    (fun φ φ' ψ ↦ by ext g; simp [TensorProduct.add_tmul])
    (fun c φ ψ ↦ by ext g; simp [← TensorProduct.smul_tmul'])
    (fun φ ψ ψ' ↦ by ext g; simp [TensorProduct.tmul_add])
    (fun c φ ψ ↦ by ext g; simp [TensorProduct.tmul_smul])

/-- For `p + q = n`, evaluate the cup product along `μ` by splitting the tuple into its first
`p` and last `q` entries. The ordered product of the first block acts on the second value. -/
theorem cupCochain_apply (μ : M ⊗ N ⟶ P) {p q n : ℕ} (h : p + q = n)
    (φ : (Fin p → G) → M) (ψ : (Fin q → G) → N) (g : Fin n → G) :
    cupCochain μ h φ ψ g =
      μ.hom (φ (fun i : Fin p ↦ g (Fin.cast h (Fin.castAdd q i))) ⊗ₜ[k]
        N.ρ (List.ofFn fun i : Fin p ↦ g (Fin.cast h (Fin.castAdd q i))).prod
          (ψ fun j : Fin q ↦ g (Fin.cast h (Fin.natAdd p j)))) :=
  (rfl)

/-- The product along `μ` on a concatenation of lengths `p` and `q` evaluates each cochain
on its own tuple. The product of the first tuple acts on the second value. -/
@[simp]
theorem cupCochain_append (μ : M ⊗ N ⟶ P) {p q : ℕ}
    (φ : (Fin p → G) → M) (ψ : (Fin q → G) → N) (x : Fin p → G) (y : Fin q → G) :
    cupCochain μ (n := p + q) rfl φ ψ (Fin.append x y) =
      μ.hom (φ x ⊗ₜ[k] N.ρ (List.ofFn x).prod (ψ y)) := by
  simp only [cupCochain_apply, Fin.cast_refl, id, Fin.append_left, Fin.append_right]

/-- In total degree `n = p + q`, the cup product commutes with postcomposition of the pairing
`μ : M ⊗ N ⟶ P` by `f : P ⟶ P'`. -/
theorem cupCochain_comp (μ : M ⊗ N ⟶ P) (f : P ⟶ P') {p q n : ℕ} (h : p + q = n)
    (φ : (Fin p → G) → M) (ψ : (Fin q → G) → N) :
    cupCochain (μ ≫ f) h φ ψ = fun g ↦ f.hom (cupCochain μ h φ ψ g) := by
  funext g
  simp [cupCochain_apply]

end Cochains

/-! ### The differential -/

section Monoid

-- The last term of d φ ∪ ψ and the leading term of (-1) ^ p • φ ∪ d ψ cancel.
private theorem d_cupCochain_boundary {k : Type u} {G : Type v} [CommRing k] [Monoid G]
    {M N P : Rep.{u} k G} {p q : ℕ} (μ : M ⊗ N ⟶ P)
    (φ : (Fin p → G) → M) (ψ : (Fin q → G) → N) (g : Fin (p + q + 1) → G) :
    let x := fun i : Fin (p + 1) ↦ g (Fin.cast (Nat.add_right_comm p 1 q) (Fin.castAdd q i))
    let y := fun j : Fin (q + 1) ↦ g (Fin.cast (Nat.add_assoc p q 1).symm (Fin.natAdd p j))
    (-1 : k) ^ (p + 1) •
        μ.hom (φ (Fin.init x) ⊗ₜ[k] N.ρ (List.ofFn x).prod
          (ψ fun j : Fin q ↦ g (Fin.cast (Nat.add_right_comm p 1 q) (Fin.natAdd (p + 1) j)))) +
      (-1 : k) ^ p •
        μ.hom (φ (fun i : Fin p ↦
          g (Fin.cast (Nat.add_assoc p q 1).symm (Fin.castAdd (q + 1) i)))
          ⊗ₜ[k] N.ρ (List.ofFn fun i : Fin p ↦
            g (Fin.cast (Nat.add_assoc p q 1).symm (Fin.castAdd (q + 1) i))).prod
          (N.ρ (y 0) (ψ (Fin.tail y)))) = 0 := by
  dsimp only
  have hprod : (List.ofFn fun i : Fin (p + 1) ↦
      g (Fin.cast (Nat.add_right_comm p 1 q) (Fin.castAdd q i))).prod =
      (List.ofFn (Fin.init fun i : Fin (p + 1) ↦
        g (Fin.cast (Nat.add_right_comm p 1 q) (Fin.castAdd q i)))).prod *
      g (Fin.cast (Nat.add_right_comm p 1 q) (Fin.castAdd q (Fin.last p))) := by
    rw [List.ofFn_succ', List.prod_concat]
    rfl
  rw [hprod, Fin.init_comp_cast_castAdd (p := p) (q := q) g,
    Fin.tail_comp_cast_natAdd (p := p) (q := q) g,
    Fin.apply_cast_castAdd_last (p := p) (q := q) g, map_mul, mul_apply_eq_comp, pow_succ]
  simp

variable {k G : Type u} [CommRing k] [Monoid G] {M N P : Rep.{u} k G}

/-- **The graded Leibniz rule** for the cup product along `μ` of inhomogeneous cochains
of a monoid, in total degree `n = p + q`: `d (φ ∪ ψ) = d φ ∪ ψ + (-1) ^ p • φ ∪ d ψ`. -/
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
  -- Separate the initial entry of the enlarged first block.
  have e0 : g (Fin.cast (Nat.add_right_comm p 1 q) (Fin.castAdd q 0)) = g 0 :=
    congrArg g (Fin.ext (by simp))
  have hp : (List.ofFn fun i : Fin (p + 1) ↦
      g (Fin.cast (Nat.add_right_comm p 1 q) (Fin.castAdd q i))).prod =
      g 0 * (List.ofFn fun i : Fin p ↦
        g (Fin.cast (Nat.add_right_comm p 1 q) (Fin.castAdd q i.succ))).prod := by
    rw [List.prod_ofFn_succ, e0]
    rfl
  -- Evaluate both sides on g and split g into the blocks read by the right-hand side.
  rw [Pi.add_apply, Pi.smul_apply, hsign]
  simp only [cupCochain_apply, Fin.cast_refl, id]
  -- Expand the differentials and split the sum into contractions in the first and second blocks.
  simp only [inhomogeneousCochains.d_hom_apply, Fin.sum_univ_castSucc,
    Fin.contractNth_last]
  rw [Fin.sum_univ_add]
  -- The differential writes the tail as an explicit lambda.
  have ht := Fin.tail_comp_castAdd (p := p) (q := q) g
  have hs := Fin.tail_comp_natAdd (p := p) (q := q) g
  simp only [Fin.tail_def] at ht hs
  -- Restrict each term to its block. Contractions in the first p + 1 entries give the
  -- contractions of d φ ∪ ψ; those in the last q + 1 entries give the contractions of φ ∪ d ψ.
  -- The last term of d (φ ∪ ψ) is the last term of φ ∪ d ψ.
  simp only [cupCochain_apply, Fin.cast_refl, id,
    Fin.contractNth_castSucc_castAdd_apply_castAdd, Fin.contractNth_castSucc_castAdd_apply_natAdd,
    Fin.contractNth_castSucc_natAdd_apply_castAdd, Fin.contractNth_castSucc_natAdd_apply_natAdd,
    Fin.init_comp_castAdd, Fin.init_comp_natAdd, ht, hs,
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
  simp only [← Nat.add_assoc]
  -- Cancel the two remaining boundary terms: the last term of d φ ∪ ψ and the leading term
  -- of (-1) ^ p • φ ∪ d ψ.
  have hboundary := d_cupCochain_boundary μ φ ψ g
  simp only [Fin.tail_def, Fin.cast_refl, id] at hboundary
  linear_combination (norm := module) -hboundary

end Monoid

variable {k G : Type u} [CommRing k] [Group G] {M N P P' : Rep.{u} k G}

/-! ### Descent to cohomology -/

open _root_.groupCohomology in
/-- The cup products along `μ` as bilinear maps between the terms of the inhomogeneous
cochain complexes, in every total degree `n = p + q`. -/
def cupCochainFamily (μ : M ⊗ N ⟶ P) :
    ∀ p q n : ℕ, p + q = n →
      (inhomogeneousCochains M).X p →ₗ[k] (inhomogeneousCochains N).X q →ₗ[k]
        (inhomogeneousCochains P).X n :=
  fun _ _ _ h ↦ cupCochain μ h

/-- In degree `n = p + q`, the family for `μ` evaluates to the cup product of cochains. -/
@[simp]
theorem cupCochainFamily_apply (μ : M ⊗ N ⟶ P) (p q n : ℕ) (h : p + q = n)
    (φ : (Fin p → G) → M) (ψ : (Fin q → G) → N) :
    (cupCochainFamily μ p q n h φ ψ : (Fin n → G) → P) = cupCochain μ h φ ψ :=
  (rfl)

open _root_.groupCohomology in
/-- In degree `n = p + q`, the cup product family for `μ` satisfies the Leibniz rule for the
inhomogeneous cochain differentials, with sign `(-1) ^ p` on the second term. -/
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
  -- The differential uses bundled ModuleCat morphisms. Their applications reduce to
  -- concrete cochains, whereas the family evaluation lemma is stated on those functions.
  exact d_cupCochain μ h a b

open _root_.groupCohomology

/-- The cup product of two cocycles along `μ`, as a cocycle of total degree `n = p + q`. -/
def cupCocycles (μ : M ⊗ N ⟶ P) (p q n : ℕ) (h : p + q = n) :
    cocycles M p →ₗ[k] cocycles N q →ₗ[k] cocycles P n :=
  TauCeti.CochainComplex.moduleCatCyclesMap₂ (cupCochainFamily μ) (d_cupCochainFamily μ) p q n h

/-- In degree `n = p + q`, the cup product of cocycles along `μ` is the cup product family
induced on the cocycle modules. -/
theorem cupCocycles_def (μ : M ⊗ N ⟶ P) (p q n : ℕ) (h : p + q = n) :
    cupCocycles μ p q n h =
      TauCeti.CochainComplex.moduleCatCyclesMap₂ (cupCochainFamily μ) (d_cupCochainFamily μ)
        p q n h :=
  (rfl)

/-- For `n = p + q`, the underlying cochain of the cup product of cocycles along `μ` is
the cup product of their underlying cochains. -/
@[simp]
theorem iCocycles_cupCocycles (μ : M ⊗ N ⟶ P) {p q n : ℕ} (h : p + q = n)
    (a : cocycles M p) (b : cocycles N q) :
    iCocycles P n (cupCocycles μ p q n h a b) =
      cupCochain μ h (iCocycles M p a) (iCocycles N q b) := by
  rw [cupCocycles_def]
  exact TauCeti.CochainComplex.iCycles_moduleCatCyclesMap₂ _ _ p q n h a b

end TauCeti.groupCohomology

namespace groupCohomology

open TauCeti.groupCohomology

variable {k G : Type u} [CommRing k] [Group G] {M N P P' : Rep.{u} k G}

/-- The `k`-bilinear cup product `Hᵖ(G, M) × H^q(G, N) → Hⁿ(G, P)` induced by a pairing
`μ : M ⊗ N ⟶ P` when `p + q = n`. -/
def cup (μ : M ⊗ N ⟶ P) (p q n : ℕ) (h : p + q = n) :
    groupCohomology M p →ₗ[k] groupCohomology N q →ₗ[k] groupCohomology P n :=
  TauCeti.CochainComplex.moduleCatHomologyMap₂ (cupCochainFamily μ) (d_cupCochainFamily μ) p q n
      h

/-- In degree `n = p + q`, the cup product along `μ` on cohomology is the map induced by
the cup product family on homology of the inhomogeneous cochain complexes. -/
theorem cup_def (μ : M ⊗ N ⟶ P) (p q n : ℕ) (h : p + q = n) :
    cup μ p q n h =
      TauCeti.CochainComplex.moduleCatHomologyMap₂ (cupCochainFamily μ) (d_cupCochainFamily μ)
        p q n h :=
  (rfl)

/-- In degree `n = p + q`, the cup product along `μ` of two cocycle classes is the class
of their cup product. -/
@[simp]
theorem cup_π (μ : M ⊗ N ⟶ P) {p q n : ℕ} (h : p + q = n)
    (a : cocycles M p) (b : cocycles N q) :
    cup μ p q n h (π M p a) (π N q b) = π P n (cupCocycles μ p q n h a b) := by
  simpa only [cup_def, cupCocycles_def] using
    TauCeti.CochainComplex.moduleCatHomologyMap₂_homologyπ
      (cupCochainFamily μ) (d_cupCochainFamily μ) p q n h a b

/-- In total degree `n = p + q`, the cup product on cohomology commutes with
postcomposition of the pairing `μ : M ⊗ N ⟶ P` by `f : P ⟶ P'`. -/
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
      -- The complex map uses the bundled ModuleCat action. Reducing the family here
      -- exposes the concrete cochains needed by the postcomposition lemma.
      simp only [cupCochainFamily, HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply]
      rw [hc]
      simp [cochainsMap])
    p q n h x y
  simpa [cup_def] using H.symm

/-- In degree `(0, 0)`, the cup product on cohomology along `μ` is `μ` applied to the
pure tensor of the corresponding invariant vectors. -/
@[simp]
theorem H0Iso_hom_cup (μ : M ⊗ N ⟶ P) (x : groupCohomology M 0) (y : groupCohomology N 0) :
    (((H0Iso P).hom (cup μ 0 0 0 rfl x y) : P.ρ.invariants) : P) =
      μ.hom ((((H0Iso M).hom x : M.ρ.invariants) : M) ⊗ₜ[k]
        (((H0Iso N).hom y : N.ρ.invariants) : N)) := by
  induction x using groupCohomology_induction_on with
  | h a =>
    induction y using groupCohomology_induction_on with
    | h b =>
      rw [cup_π, P.H0Iso_hom_π, M.H0Iso_hom_π, N.H0Iso_hom_π, iCocycles_cupCocycles,
        cupCochain_apply]
      simp only [List.ofFn_zero, List.prod_nil, map_one, one_apply_eq_self]
      have he : ∀ u v : Fin 0 → G, u = v := fun _ _ ↦ Subsingleton.elim _ _
      rw [he (fun i : Fin 0 ↦ Fin.elim0 (Fin.cast rfl (Fin.castAdd 0 i))) Fin.elim0,
        he (fun j : Fin 0 ↦ Fin.elim0 (Fin.cast rfl (Fin.natAdd 0 j))) Fin.elim0]

end groupCohomology
