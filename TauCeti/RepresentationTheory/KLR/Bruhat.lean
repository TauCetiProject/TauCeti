/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Basis
import TauCeti.GroupTheory.Perm.LongestElement

/-!
# Bruhat straightening in quiver Hecke algebras

The normal form of a product of crossings uses only permutations below the Demazure product
of its crossing word. For a reduced word, this bound is its ordinary permutation product.
The resulting Bruhat filtration is independent of the choice of reduced expressions used for
the basis. It gives the straightening bound needed for the double-coset filtration in the
quiver Hecke Mackey theorem.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  Propositions 2.16 and 2.18.
* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.3.
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

open _root_.MvPolynomial BraidGroup

variable {I k : Type*} [Fintype I] [decI : DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) {n : ℕ}

private theorem sum_polynomialCrossingWord_apply_of_eq [LinearOrder I]
    (ω : Equiv.Perm (Fin n) → List (Fin (n - 1)))
    (g : Equiv.Perm (Fin n) → (Fin n → I) → MvPolynomial (Fin n) k)
    (τ : List (Fin (n - 1)))
    (hg : ∑ w, ((ω w).map psi).prod * polynomialFamilyMap P n (g w) =
      (τ.map psi).prod) (c : Fin n → I) (f : MvPolynomial (Fin n) k) :
    ∑ w, polynomialCrossingWord P.crossingFactor (ω w) c (g w c * f) =
      polynomialCrossingWord P.crossingFactor τ c f := by
  classical
  let ρ := polynomialRepresentation P n P.crossingFactor
    (fun i j _ ↦ P.crossingFactor_mul_rename_swap i j)
  have h := congrArg (fun x ↦ ρ x (Pi.single c f)) hg
  simp only [map_sum, LinearMap.sum_apply, map_mul, mul_apply_eq_comp, ρ,
    polynomialRepresentation_polynomialFamilyMap_apply, ← Pi.single_mul_right,
    polynomialRepresentation_psi_prod_single] at h
  have hs := congrArg (fun p : (Fin n → I) → MvPolynomial (Fin n) k ↦ ∑ j, p j) h
  simp only [Finset.sum_apply] at hs
  rw [Finset.sum_comm] at hs
  simpa [Pi.single_apply] using hs

/-- The coefficient of a permutation outside the Bruhat interval of the Demazure product
vanishes in the reduced-word expansion of a crossing word. -/
theorem crossingPolynomialFamilyEquiv_symm_psi_prod_eq_zero
    (ω : Equiv.Perm (Fin n) → List (Fin (n - 1)))
    (hω : ∀ w, (permCoxeterSystem n).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem n).wordProd (ω w) = w)
    (τ : List (Fin (n - 1))) {v : Equiv.Perm (Fin n)}
    (hv : ¬(permCoxeterSystem n).BruhatLE v ((permCoxeterSystem n).demazureProd τ)) :
    (crossingPolynomialFamilyEquiv P ω hω hprod).symm ((τ.map psi).prod) v = 0 := by
  let g := (crossingPolynomialFamilyEquiv P ω hω hprod).symm ((τ.map psi).prod)
  have hg : ∑ w, ((ω w).map psi).prod * polynomialFamilyMap P n (g w) =
      (τ.map psi).prod := by
    rw [← crossingPolynomialFamilyEquiv_apply P ω hω hprod, LinearEquiv.apply_symm_apply]
  let ord : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  funext c
  have h := sum_polynomialCrossingWord_apply_of_eq P ω g τ hg c
  have hvan := P.crossingWord_coefficients_eq_zero_of_not_bruhatLE ω hω hprod c
    (fun w ↦ g w c) τ (v := v)
  rw [Subsingleton.elim ord.toDecidableEq decI] at hvan
  exact hvan h hv

/-- The submodule spanned by crossing words whose Demazure products are below the bound
in Bruhat order, each followed by an arbitrary polynomial family. -/
def bruhatFiltration (w : Equiv.Perm (Fin n)) : Submodule k (QuiverHeckeAlgebra P n) :=
  Submodule.span k {z | ∃ (τ : List (Fin (n - 1)))
    (f : (Fin n → I) → MvPolynomial (Fin n) k),
      (permCoxeterSystem n).BruhatLE ((permCoxeterSystem n).demazureProd τ) w ∧
        (τ.map psi).prod * polynomialFamilyMap P n f = z}

theorem psi_prod_mul_polynomialFamilyMap_mem_bruhatFiltration
    (τ : List (Fin (n - 1))) (f : (Fin n → I) → MvPolynomial (Fin n) k)
    {w : Equiv.Perm (Fin n)}
    (hw : (permCoxeterSystem n).BruhatLE ((permCoxeterSystem n).demazureProd τ) w) :
    (τ.map psi).prod * polynomialFamilyMap P n f ∈ bruhatFiltration P w :=
  Submodule.subset_span ⟨τ, f, hw, rfl⟩

theorem bruhatFiltration_mono {u w : Equiv.Perm (Fin n)}
    (h : (permCoxeterSystem n).BruhatLE u w) :
    bruhatFiltration P u ≤ bruhatFiltration P w :=
  Submodule.span_mono fun _ ⟨τ, f, hτ, hz⟩ ↦ ⟨τ, f, hτ.trans h, hz⟩

/-- Membership in the Bruhat filtration means that all coefficients at permutations outside
the interval vanish, for any choice of reduced expressions. -/
theorem mem_bruhatFiltration_iff
    (ω : Equiv.Perm (Fin n) → List (Fin (n - 1)))
    (hω : ∀ w, (permCoxeterSystem n).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem n).wordProd (ω w) = w)
    {x : QuiverHeckeAlgebra P n} {w : Equiv.Perm (Fin n)} :
    x ∈ bruhatFiltration P w ↔
      ∀ v, ¬(permCoxeterSystem n).BruhatLE v w →
        (crossingPolynomialFamilyEquiv P ω hω hprod).symm x v = 0 := by
  constructor
  · intro hx v hv
    induction hx using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨τ, f, hτ, rfl⟩ := h
      simp [crossingPolynomialFamilyEquiv_symm_psi_prod_eq_zero P ω hω hprod τ
        (fun h ↦ hv (h.trans hτ))]
    | zero => simp
    | add _ _ _ _ ha hb => simp [ha, hb]
    | smul a x _ hx =>
      rw [← (crossingPolynomialFamilyEquiv P ω hω hprod).symm.restrictScalars_apply k x]
        at hx
      rw [← (crossingPolynomialFamilyEquiv P ω hω hprod).symm.restrictScalars_apply k,
        map_smul, Pi.smul_apply, hx, smul_zero]
  · intro hx
    rw [← (crossingPolynomialFamilyEquiv P ω hω hprod).apply_symm_apply x,
      crossingPolynomialFamilyEquiv_apply]
    refine Submodule.sum_mem _ fun v _ ↦ ?_
    by_cases hv : (permCoxeterSystem n).BruhatLE v w
    · apply psi_prod_mul_polynomialFamilyMap_mem_bruhatFiltration
      rwa [(permCoxeterSystem n).demazureProd_eq_wordProd_of_isReduced (hω v), hprod]
    · simp [hx v hv]

/-- The Bruhat filtration is exhaustive at the reversing permutation. -/
@[simp]
theorem bruhatFiltration_revPerm : bruhatFiltration P (@Fin.revPerm n) = ⊤ := by
  let cs := permCoxeterSystem n
  refine top_unique fun x _ ↦
    (mem_bruhatFiltration_iff P cs.reducedWord cs.isReduced_reducedWord
      cs.wordProd_reducedWord).mpr fun v hv ↦ (hv (permCoxeterSystem_bruhatLE_revPerm v)).elim

private theorem psi_prod_mul_mem_bruhatFiltration
    (τ : List (Fin (n - 1))) {w : Equiv.Perm (Fin n)} {x : QuiverHeckeAlgebra P n}
    (hx : x ∈ bruhatFiltration P w) :
    (τ.map psi).prod * x ∈
      bruhatFiltration P ((permCoxeterSystem n).demazureMul
        ((permCoxeterSystem n).demazureProd τ) w) := by
  refine (show bruhatFiltration P w ≤ (bruhatFiltration P
    ((permCoxeterSystem n).demazureMul ((permCoxeterSystem n).demazureProd τ) w)).comap
      (LinearMap.mulLeft k (τ.map psi).prod) from ?_) hx
  conv_lhs => rw [bruhatFiltration]
  rw [Submodule.span_le]
  rintro _ ⟨σ, f, hσ, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply, ← mul_assoc,
    ← List.prod_append, ← List.map_append]
  exact psi_prod_mul_polynomialFamilyMap_mem_bruhatFiltration P _ _ (by
    rw [(permCoxeterSystem n).demazureProd_append]
    exact (permCoxeterSystem n).demazureMul_mono ((permCoxeterSystem n).bruhatLE_refl _) hσ)

private theorem polynomialFamilyMap_mul_psi_eq
    (r : Fin (n - 1)) (f : (Fin n → I) → MvPolynomial (Fin n) k) :
    ∃ g h, polynomialFamilyMap P n f * psi r =
      psi r * polynomialFamilyMap P n g + polynomialFamilyMap P n h := by
  let s := Equiv.swap (strand r) (strandSucc r)
  let g : (Fin n → I) → MvPolynomial (Fin n) k := fun i ↦ rename s (f (i ∘ s))
  have hss : (s : Fin n → Fin n) ∘ s = id := by
    funext i
    simp [s]
  have hswap (i : Fin n → I) : rename s (g (i ∘ s)) = f i := by
    simp only [g, rename_rename, Function.comp_assoc, hss, Function.comp_id, rename_id_apply]
  have hg := psi_mul_polynomialFamilyMap (P := P) r g
  simp only [s, hswap] at hg
  exact ⟨g, _, (eq_sub_iff_add_eq.mp hg).symm⟩

private theorem polynomialFamilyMap_mul_psi_prod_mul_polynomialFamilyMap_mem
    (f : (Fin n → I) → MvPolynomial (Fin n) k) (τ : List (Fin (n - 1)))
    (g : (Fin n → I) → MvPolynomial (Fin n) k) :
    polynomialFamilyMap P n f * ((τ.map psi).prod * polynomialFamilyMap P n g) ∈
      bruhatFiltration P ((permCoxeterSystem n).demazureProd τ) := by
  induction τ generalizing f with
  | nil =>
    simp only [List.map_nil, List.prod_nil, one_mul, ← map_mul]
    simpa using psi_prod_mul_polynomialFamilyMap_mem_bruhatFiltration P [] (f * g)
      ((permCoxeterSystem n).bruhatLE_refl _)
  | cons r τ ih =>
    obtain ⟨a, b, hab⟩ := polynomialFamilyMap_mul_psi_eq P r f
    simp only [List.map_cons, List.prod_cons, mul_assoc]
    rw [← mul_assoc (polynomialFamilyMap P n f), hab, add_mul, mul_assoc]
    refine add_mem ?_ (bruhatFiltration_mono P
      ((permCoxeterSystem n).bruhatLE_demazureProd_cons r τ) (ih b))
    have h := (permCoxeterSystem n).demazureProd_append [r] τ
    rw [List.singleton_append] at h
    rw [h]
    simpa only [List.map_singleton, List.prod_singleton] using
      psi_prod_mul_mem_bruhatFiltration P [r] (ih a)

private theorem polynomialFamilyMap_mul_mem_bruhatFiltration
    (f : (Fin n → I) → MvPolynomial (Fin n) k) {w : Equiv.Perm (Fin n)}
    {x : QuiverHeckeAlgebra P n} (hx : x ∈ bruhatFiltration P w) :
    polynomialFamilyMap P n f * x ∈ bruhatFiltration P w := by
  refine (show bruhatFiltration P w ≤ (bruhatFiltration P w).comap
    (LinearMap.mulLeft k (polynomialFamilyMap P n f)) from ?_) hx
  conv_lhs => rw [bruhatFiltration]
  rw [Submodule.span_le]
  rintro _ ⟨τ, g, hτ, rfl⟩
  exact bruhatFiltration_mono P hτ
    (polynomialFamilyMap_mul_psi_prod_mul_polynomialFamilyMap_mem P f τ g)

/-- Multiplication respects the Demazure product bound on the Bruhat filtration. -/
theorem bruhatFiltration_mul_le (u v : Equiv.Perm (Fin n)) :
    bruhatFiltration P u * bruhatFiltration P v ≤
      bruhatFiltration P ((permCoxeterSystem n).demazureMul u v) := by
  refine Submodule.mul_le.mpr fun x hx y hy ↦ ?_
  refine (show bruhatFiltration P u ≤ (bruhatFiltration P
    ((permCoxeterSystem n).demazureMul u v)).comap (LinearMap.mulRight k y) from ?_) hx
  conv_lhs => rw [bruhatFiltration]
  rw [Submodule.span_le]
  rintro _ ⟨τ, f, hτ, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulRight_apply, mul_assoc]
  exact bruhatFiltration_mono P ((permCoxeterSystem n).demazureMul_mono hτ
    ((permCoxeterSystem n).bruhatLE_refl v))
    (psi_prod_mul_mem_bruhatFiltration P τ (polynomialFamilyMap_mul_mem_bruhatFiltration P f hy))

end TauCeti.KLR.QuiverHeckeAlgebra
