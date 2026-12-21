/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Basis
public import TauCeti.RepresentationTheory.KLR.Concatenation.Spanning
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The quiver Hecke algebra is free over a concatenation

Let `ι : Rₙ ⊗ Rₘ → Rₙ₊ₘ` be the concatenation map of finite-colour quiver Hecke algebras
(`TauCeti.KLR.QuiverHeckeAlgebra.concat`), and fix a reduced expression `û` of each
`(n, m)`-shuffle `u`, the minimal left coset representatives of `Sₙ × Sₘ` in `Sₙ₊ₘ`. This file
proves that `Rₙ₊ₘ` is a free right `Rₙ ⊗ Rₘ`-module, acting through `ι`, with basis the `ψ_û`:
every element of `Rₙ₊ₘ` is uniquely a sum `∑_u ψ_û ι(x_u)` with `x_u ∈ Rₙ ⊗ Rₘ`
(`TauCeti.KLR.QuiverHeckeAlgebra.shuffleConcatEquiv` and
`TauCeti.KLR.QuiverHeckeAlgebra.existsUnique_sum_psi_mul_concat_eq`). The coordinates are right
linear (`TauCeti.KLR.QuiverHeckeAlgebra.shuffleConcatEquiv_symm_mul_concat`), so an element
`z` with `z ι(c) = z` for an idempotent `c` has coordinates with `x_u c = x_u`. For
`c = e_ν ⊗ e_ν′`, with `ι(c) = e(ν, ν′)`, this is the all-content form of the freeness of
`R(ν + ν′)e(ν, ν′)` over `R(ν) ⊗ R(ν′)` on the `ψ_û e(ν, ν′)` (Khovanov–Lauda, Proposition 2.16),
the input for exactness of induction.

The coefficient ring is any commutative ring, and the parameters need not be homogeneous.

## Implementation notes

Concatenation sends a tensor product of normal forms `ψ_ω y^a e(i) ⊗ ψ_ω′ y^b e(j)` to the normal
form of the shifted concatenated word, the concatenated exponent and the concatenated sequence
(`TauCeti.KLR.QuiverHeckeAlgebra.concat_tmul_psi_mul_monomial_mul_e`). Every permutation of
`Fin (n + m)` is uniquely `u (σ ⊕ τ)` with `u` a shuffle
(`TauCeti.minimalCosetRepProdFinSumPermEquiv`), with lengths adding, so `û` followed by reduced
words of `σ` and `τ` on the two blocks is reduced. Hence the map `x ↦ ∑_u ψ_û ι(x_u)` sends the
product of the tensor product bases of `Rₙ ⊗ Rₘ` bijectively onto the quiver Hecke basis of
`Rₙ₊ₘ` for these reduced expressions (`TauCeti.KLR.QuiverHeckeAlgebra.basisOfReducedWords`).

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  Proposition 2.16.
* R. Rouquier, *2-Kac–Moody algebras*, Proposition 3.12.
-/

public section

noncomputable section

open scoped TensorProduct

open MvPolynomial

namespace TauCeti.KLR

namespace QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n m : ℕ}

/-- **Concatenation of normal forms.** Concatenation sends `ψ_ω y^a e(i) ⊗ ψ_ω′ y^b e(j)` to the
normal form `ψ_(ω ω′) y^(a b) e(i j)`, where `ω` acts on the first `n` strands, `ω′` on the last
`m` strands, and exponents and colour sequences are concatenated. -/
theorem concat_tmul_psi_mul_monomial_mul_e (ω₁ : List (Fin (n - 1))) (a : Fin n →₀ ℕ)
    (i : Fin n → I) (ω₂ : List (Fin (m - 1))) (b : Fin m →₀ ℕ) (j : Fin m → I) :
    concat P n m ((((ω₁.map psi).prod * orderedProdEval y (monomial a (1 : k)) * e i) ⊗ₜ
        ((ω₂.map psi).prod * orderedProdEval y (monomial b (1 : k)) * e j))) =
      ((ω₁.map (fun r : Fin (n - 1) ↦ (⟨r, by omega⟩ : Fin (n + m - 1))) ++
          ω₂.map (fun r : Fin (m - 1) ↦ (⟨n + r, by omega⟩ : Fin (n + m - 1)))).map psi).prod *
        orderedProdEval y
          (monomial ((a.sumElim b).mapDomain finSumFinEquiv) (1 : k)) *
        e (Fin.append i j) := by
  have hy₁ : blockMap P 0 n (n + m) (by omega) ∘ y = y ∘ Fin.castAdd m :=
    funext fun r ↦ by
      rw [Function.comp_apply, blockMap_y]
      exact congrArg y (Fin.ext (by simp))
  have hy₂ : blockMap P n m (n + m) (by omega) ∘ y = y ∘ Fin.natAdd n :=
    funext fun r ↦ by
      rw [Function.comp_apply, blockMap_y]
      exact congrArg y (Fin.ext (by simp))
  have hexp : (a.sumElim b).mapDomain finSumFinEquiv =
      a.mapDomain (Fin.castAdd m) + b.mapDomain (Fin.natAdd n) := by
    rw [Finsupp.sumElim_eq_add, Finsupp.mapDomain_add, ← Finsupp.mapDomain_comp,
      ← Finsupp.mapDomain_comp]
    simp only [Function.comp_def, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  rw [hexp, ← Algebra.TensorProduct.tmul_mul_tmul, ← Algebra.TensorProduct.tmul_mul_tmul, map_mul,
    map_mul, concat_e_tmul_e, concat_tmul, concat_tmul, AlgHom.map_orderedProdEval,
    AlgHom.map_orderedProdEval, hy₁, hy₂, ← orderedProdEval_y_rename, ← orderedProdEval_y_rename,
    ← orderedProdEval_y_mul, rename_monomial, rename_monomial, monomial_mul_monomial, mul_one,
    map_list_prod, map_list_prod, List.map_append, List.prod_append]
  simp only [List.map_map]
  congr 4 <;> refine List.map_congr_left fun r _ ↦ ?_ <;>
    exact (blockMap_psi r).trans (congrArg psi (Fin.ext (by simp)))

/-- The reduced expression of `u (σ ⊕ τ)`: the chosen word of the shuffle `u`, followed by the
standard reduced words of `σ` and `τ` placed on the two blocks. -/
private def shuffleBlockWord (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (w : Equiv.Perm (Fin (n + m))) : List (Fin (n + m - 1)) :=
  let p := (minimalCosetRepProdFinSumPermEquiv n m).symm w
  ω p.1 ++ (((permCoxeterSystem n).reducedWord p.2.1).map
      (fun r : Fin (n - 1) ↦ (⟨r, by omega⟩ : Fin (n + m - 1))) ++
    ((permCoxeterSystem m).reducedWord p.2.2).map
      (fun r : Fin (m - 1) ↦ (⟨n + r, by omega⟩ : Fin (n + m - 1))))

private theorem shuffleBlockWord_spec (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (hω : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).IsReduced (ω u))
    (hprod : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).wordProd (ω u) = u) (w : Equiv.Perm (Fin (n + m))) :
    (permCoxeterSystem (n + m)).IsReduced (shuffleBlockWord ω w) ∧
      (permCoxeterSystem (n + m)).wordProd (shuffleBlockWord ω w) = w := by
  set p := (minimalCosetRepProdFinSumPermEquiv n m).symm w with hp
  have hw : w = p.1.val * Equiv.Perm.finSumPerm p.2.1 p.2.2 := by
    rw [← minimalCosetRepProdFinSumPermEquiv_apply, hp, Equiv.apply_symm_apply]
  have hblock := permCoxeterSystem_wordProd_append_map (k := n) (l := m)
    ((permCoxeterSystem n).reducedWord p.2.1) ((permCoxeterSystem m).reducedWord p.2.2)
  simp only [CoxeterSystem.wordProd_reducedWord] at hblock
  have hmem : Equiv.Perm.finSumPerm p.2.1 p.2.2 ∈
      (permCoxeterSystem (n + m)).parabolic (blockParabolicSet n m) := by
    rw [permCoxeterSystem_parabolic_blockParabolicSet]
    exact ⟨p.2, Equiv.Perm.finSumPermHom_apply _⟩
  refine ⟨?_, ?_⟩
  · refine (hω _ p.1.property).append_of_length_mul (permCoxeterSystem_isReduced_append_map
      ((permCoxeterSystem n).isReduced_reducedWord _)
      ((permCoxeterSystem m).isReduced_reducedWord _)) ?_
    rw [hprod _ p.1.property, hblock]
    exact (permCoxeterSystem (n + m)).length_mul_of_isMinimalCosetRep p.1.property hmem
  · rw [shuffleBlockWord, CoxeterSystem.wordProd_append, hprod _ p.1.property, ← hp, hblock, hw]

omit [Fintype I] [DecidableEq I] in
/-- The index equivalence matching the product of the tensor product bases with the quiver Hecke
basis: `(u, (σ, a, i), (τ, b, j)) ↦ (u (σ ⊕ τ), (a, b), (i, j))`. -/
private def shuffleBasisIndexEquiv :
    (Σ _ : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u},
      (Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × (Fin n → I)) ×
        (Equiv.Perm (Fin m) × (Fin m →₀ ℕ) × (Fin m → I))) ≃
      Equiv.Perm (Fin (n + m)) × (Fin (n + m) →₀ ℕ) × (Fin (n + m) → I) :=
  (Equiv.sigmaEquivProd _ _).trans <|
    ({ toFun := fun p ↦ ((p.1, (p.2.1.1, p.2.2.1)), (p.2.1.2.1, p.2.2.2.1), (p.2.1.2.2, p.2.2.2.2))
       invFun := fun q ↦ (q.1.1, (q.1.2.1, q.2.1.1, q.2.2.1), (q.1.2.2, q.2.1.2, q.2.2.2))
       left_inv := fun _ ↦ rfl
       right_inv := fun _ ↦ rfl } :
      _ ≃ (_ × (Equiv.Perm (Fin n) × Equiv.Perm (Fin m))) ×
        ((Fin n →₀ ℕ) × (Fin m →₀ ℕ)) × ((Fin n → I) × (Fin m → I))).trans <|
    (minimalCosetRepProdFinSumPermEquiv n m).prodCongr <|
      (Finsupp.sumFinsuppEquivProdFinsupp.symm.trans
        (Finsupp.domCongr finSumFinEquiv).toEquiv).prodCongr
        (Fin.appendEquiv n m)

omit [Fintype I] [DecidableEq I] in
private theorem shuffleBasisIndexEquiv_apply
    (u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u})
    (x : Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × (Fin n → I))
    (x' : Equiv.Perm (Fin m) × (Fin m →₀ ℕ) × (Fin m → I)) :
    shuffleBasisIndexEquiv (I := I) ⟨u, x, x'⟩ =
      (minimalCosetRepProdFinSumPermEquiv n m (u, x.1, x'.1),
        (x.2.1.sumElim x'.2.1).mapDomain finSumFinEquiv,
        Fin.append x.2.2 x'.2.2) := by
  simp only [shuffleBasisIndexEquiv, Equiv.trans_apply, Equiv.sigmaEquivProd_apply,
    Equiv.coe_fn_mk, Equiv.prodCongr_apply, Prod.map_apply,
    Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv,
    Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_eq_mapDomain]
  exact Prod.ext rfl (Prod.ext rfl (funext fun t ↦ Fin.appendEquiv_apply n m _ t))

/-- **The quiver Hecke algebra is free over a concatenation.** For any choice of reduced
expressions `ω u` of the `(n, m)`-shuffles `u`, the map `x ↦ ∑_u ψ_(ω u) ι(x_u)` is bijective. -/
theorem shuffleConcatMap_bijective (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (hω : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).IsReduced (ω u))
    (hprod : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).wordProd (ω u) = u) :
    Function.Bijective (shuffleConcatMap P ω) := by
  classical
  let bn := basisOfReducedWords P n (permCoxeterSystem n).reducedWord
    (permCoxeterSystem n).isReduced_reducedWord (permCoxeterSystem n).wordProd_reducedWord
  let bm := basisOfReducedWords P m (permCoxeterSystem m).reducedWord
    (permCoxeterSystem m).isReduced_reducedWord (permCoxeterSystem m).wordProd_reducedWord
  let B := Pi.basis fun _ :
    {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u} ↦
      bn.tensorProduct bm
  let big := basisOfReducedWords P (n + m) (shuffleBlockWord ω)
    (fun w ↦ (shuffleBlockWord_spec ω hω hprod w).1)
    (fun w ↦ (shuffleBlockWord_spec ω hω hprod w).2)
  -- The map sends each product basis vector to the corresponding quiver Hecke basis vector.
  have h : shuffleConcatMap P ω = (B.equiv big shuffleBasisIndexEquiv).toLinearMap := by
    refine B.ext fun ⟨u, x, x'⟩ ↦ ?_
    rw [LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply, shuffleBasisIndexEquiv_apply,
      basisOfReducedWords_apply, Pi.basis_apply, shuffleConcatMap_apply,
      Finset.sum_eq_single u (fun v _ hv ↦ by simp [hv]) (by simp)]
    simp only [Pi.single_eq_same, Module.Basis.tensorProduct_apply, bn, bm,
      basisOfReducedWords_apply, concat_tmul_psi_mul_monomial_mul_e, shuffleBlockWord,
      Equiv.symm_apply_apply]
    simp only [List.map_append, List.prod_append, mul_assoc]
  rw [h]
  exact (B.equiv big shuffleBasisIndexEquiv).bijective

variable (P) in
/-- **The quiver Hecke algebra `Rₙ₊ₘ` is free as a right `Rₙ ⊗ Rₘ`-module on the shuffle
crossings.** For any choice of reduced expressions `ω u` of the `(n, m)`-shuffles `u`, the
`k`-linear equivalence `x ↦ ∑_u ψ_(ω u) ι(x_u)` from families indexed by the shuffles. It is
right linear over `Rₙ ⊗ Rₘ` acting through `ι`
(`TauCeti.KLR.QuiverHeckeAlgebra.shuffleConcatEquiv_symm_mul_concat`). -/
def shuffleConcatEquiv (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (hω : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).IsReduced (ω u))
    (hprod : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).wordProd (ω u) = u) :
    ({u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u} →
      QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m) ≃ₗ[k] QuiverHeckeAlgebra P (n + m) :=
  LinearEquiv.ofBijective (shuffleConcatMap P ω) (shuffleConcatMap_bijective ω hω hprod)

@[simp]
theorem shuffleConcatEquiv_apply (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (hω : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).IsReduced (ω u))
    (hprod : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).wordProd (ω u) = u)
    (x : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u} →
      QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m) :
    shuffleConcatEquiv P ω hω hprod x = shuffleConcatMap P ω x :=
  LinearEquiv.ofBijective_apply _ _

/-- The coordinates of `z ι(c)` over the shuffle crossings are those of `z` multiplied on the
right by `c`. -/
theorem shuffleConcatEquiv_symm_mul_concat
    (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (hω : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).IsReduced (ω u))
    (hprod : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).wordProd (ω u) = u)
    (z : QuiverHeckeAlgebra P (n + m)) (c : QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m)
    (u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u}) :
    (shuffleConcatEquiv P ω hω hprod).symm (z * concat P n m c) u =
      (shuffleConcatEquiv P ω hω hprod).symm z u * c := by
  have h : (shuffleConcatEquiv P ω hω hprod).symm (z * concat P n m c) =
      fun u ↦ (shuffleConcatEquiv P ω hω hprod).symm z u * c := by
    rw [LinearEquiv.symm_apply_eq, shuffleConcatEquiv_apply, shuffleConcatMap_mul_concat,
      ← shuffleConcatEquiv_apply ω hω hprod, LinearEquiv.apply_symm_apply]
  exact congrFun h u

open scoped Classical in
/-- **Unique expansion over the shuffle crossings.** For any choice of reduced expressions `ω u`
of the `(n, m)`-shuffles `u`, every element of `Rₙ₊ₘ` is uniquely a sum `∑_u ψ_(ω u) ι(x_u)` with
`x_u ∈ Rₙ ⊗ Rₘ`. -/
theorem existsUnique_sum_psi_mul_concat_eq
    (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (hω : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).IsReduced (ω u))
    (hprod : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).wordProd (ω u) = u)
    (z : QuiverHeckeAlgebra P (n + m)) :
    ∃! x : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u} →
        QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m,
      ∑ u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u},
        ((ω u).map psi).prod * concat P n m (x u) = z := by
  simpa only [shuffleConcatMap_apply] using
    (shuffleConcatMap_bijective (P := P) ω hω hprod).existsUnique z

end QuiverHeckeAlgebra

end TauCeti.KLR
