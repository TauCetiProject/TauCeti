/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Concatenation.Basic
public import TauCeti.RepresentationTheory.KLR.Spanning
public import TauCeti.GroupTheory.Perm.Parabolic

/-!
# Shuffle crossings span the quiver Hecke algebra over a concatenation

Let `ι : Rₙ ⊗ Rₘ → Rₙ₊ₘ` be the concatenation map of finite-colour quiver Hecke algebras
(`TauCeti.KLR.QuiverHeckeAlgebra.concat`). The minimal left coset representatives of the
parabolic subgroup `Sₙ × Sₘ` of `Sₙ₊ₘ` are the `(n, m)`-shuffles `u`, the permutations increasing
on `{0, …, n - 1}` and on `{n, …, n + m - 1}` (`TauCeti.isMinimalCosetRep_blockParabolicSet_iff`).
Fix a reduced expression `û` of each shuffle `u`. This file proves that

`Rₙ₊ₘ = ∑_u ψ_û ι(Rₙ ⊗ Rₘ)`,

so `Rₙ₊ₘ` is generated as a right `Rₙ ⊗ Rₘ`-module through `ι` by the elements `ψ_û`, one for
each of the `binom(n + m, n)` shuffles (`TauCeti.KLR.QuiverHeckeAlgebra.span_psi_mul_concat_eq_top`
and `TauCeti.KLR.QuiverHeckeAlgebra.exists_sum_psi_mul_concat_eq`). Since `ι` is multiplicative,
multiplying on the right by the idempotent `e(ν, ν′) = ι(e_ν ⊗ e_ν′)` of a pair of content blocks
shows that the `ψ_û e(ν, ν′)` generate `R(ν + ν′)e(ν, ν′)` as a right `R(ν) ⊗ R(ν′)`-module. These
are the generators of the basis of `R(ν + ν′)e(ν, ν′)` over `R(ν) ⊗ R(ν′)` in the ungraded
right-module counterpart of Khovanov–Lauda, Proposition 2.16, which is stated for left modules
`e(ν, ν′)R(ν + ν′)` and is obtained from this one by reflecting diagrams horizontally. Their
independence follows by restricting to the idempotent `e(ν, ν′)` the all-content independence
of the `ψ_û` over `Rₙ ⊗ Rₘ`, which is proved in
`TauCeti.RepresentationTheory.KLR.Concatenation.Basis`. The cyclotomic version is
`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.span_psi_mul_concat_eq_top`.

The left-module counterpart is the map `x ↦ ∑_u ι(x_u) ψ_(ûʳᵉᵛ)`
(`TauCeti.KLR.QuiverHeckeAlgebra.concatShuffleMap`), which horizontal reflection turns into the
right-module map (`TauCeti.KLR.QuiverHeckeAlgebra.unop_reverseOpEquiv_concatShuffleMap`).
This file also proves left generation:

`Rₙ₊ₘ = ∑_u ι(Rₙ ⊗ Rₘ) ψ_(ûʳᵉᵛ)`

(`TauCeti.KLR.QuiverHeckeAlgebra.span_concat_mul_psi_eq_top` and
`TauCeti.KLR.QuiverHeckeAlgebra.exists_sum_concat_mul_psi_eq`).

## Implementation notes

The proof applies straightening
(`TauCeti.KLR.QuiverHeckeAlgebra.span_psi_mul_monomial_mul_e_eq_top`) to the reduced
expressions `û v̂` of the permutations `w = uv` with `u` a shuffle and `v = σ ⊕ τ ∈ Sₙ × Sₘ`, where
`v̂` places reduced words of `σ` and `τ` on the two blocks (`TauCeti.shuffleBlockWord`, reduced by
`TauCeti.isReduced_shuffleBlockWord`). The equivalence
`TauCeti.KLR.QuiverHeckeAlgebra.shuffleBasisIndexEquiv` splits the index `(w, a, i)` of a normal
form into a shuffle and the indices of normal forms on the two blocks; it also matches the bases
in the freeness proof. Then `ψ_v̂ y^a e(i)` is the concatenation of two normal forms
(`TauCeti.KLR.QuiverHeckeAlgebra.concat_tmul_psi_mul_monomial_mul_e`). Only the presentation is
used.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  Proposition 2.16.
* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.
-/

public section

noncomputable section

open scoped TensorProduct

open MvPolynomial

namespace TauCeti.KLR

namespace QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n m : ℕ}

/-- A crossing inside one of the two blocks lies in the image of concatenation. -/
theorem psi_mem_range_concat {r : Fin (n + m - 1)} (hr : r ∈ blockParabolicSet n m) :
    psi (P := P) r ∈ (concat P n m).range := by
  rcases mem_blockParabolicSet.mp hr with hr | hr
  · refine (AlgHom.mem_range _).mpr ⟨psi ⟨r, by omega⟩ ⊗ₜ 1, ?_⟩
    rw [concat_tmul, map_one, mul_one, blockMap_psi]
    exact congrArg psi (Fin.ext (by simp))
  · refine (AlgHom.mem_range _).mpr ⟨1 ⊗ₜ psi ⟨r - n, by omega⟩, ?_⟩
    rw [concat_tmul, map_one, one_mul, blockMap_psi]
    exact congrArg psi (Fin.ext (by simp; omega))

/-- Every dot lies in the image of concatenation. -/
theorem y_mem_range_concat (r : Fin (n + m)) : y (P := P) r ∈ (concat P n m).range := by
  rcases Nat.lt_or_ge r n with hr | hr
  · refine (AlgHom.mem_range _).mpr ⟨y ⟨r, hr⟩ ⊗ₜ 1, ?_⟩
    rw [concat_tmul, map_one, mul_one, blockMap_y]
    exact congrArg y (Fin.ext (by simp))
  · refine (AlgHom.mem_range _).mpr ⟨1 ⊗ₜ y ⟨r - n, by omega⟩, ?_⟩
    rw [concat_tmul, map_one, one_mul, blockMap_y]
    exact congrArg y (Fin.ext (by simp; omega))

/-- Every sequence idempotent is the concatenation of the idempotents of its two blocks. -/
theorem e_mem_range_concat (i : Fin (n + m) → I) : e (P := P) i ∈ (concat P n m).range :=
  (AlgHom.mem_range _).mpr ⟨e (fun r ↦ i (Fin.castAdd m r)) ⊗ₜ e (fun r ↦ i (Fin.natAdd n r)), by
    exact concat_e_comp_castAdd_tmul_e_comp_natAdd i⟩

/-- Every diagonal element lies in the image of concatenation. -/
theorem diagonal_mem_range_concat (f : (Fin (n + m) → I) → k) :
    diagonal (P := P) f ∈ (concat P n m).range := by
  rw [diagonal_def]
  exact sum_mem fun i _ ↦ Subalgebra.smul_mem _ (e_mem_range_concat i) _

omit [Fintype I] [DecidableEq I] in
/-- The equivalence splitting the index `(w, a, i)` of a normal form `ψ_w y^a e(i)` of `Rₙ₊ₘ`
into an `(n, m)`-shuffle `u` and the indices of normal forms of `Rₙ` and `Rₘ`:
`(u, (σ, a, i), (τ, b, j)) ↦ (u (σ ⊕ τ), (a, b), (i, j))` (`shuffleBasisIndexEquiv_apply`). -/
def shuffleBasisIndexEquiv :
    (Σ _ : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u},
      (Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × (Fin n → I)) ×
        (Equiv.Perm (Fin m) × (Fin m →₀ ℕ) × (Fin m → I))) ≃
      Equiv.Perm (Fin (n + m)) × (Fin (n + m) →₀ ℕ) × (Fin (n + m) → I) :=
  (Equiv.sigmaEquivProd _ _).trans <|
    (((Equiv.refl _).prodCongr ((Equiv.prodProdProdComm _ _ _ _).trans
      ((Equiv.refl _).prodCongr (Equiv.prodProdProdComm _ _ _ _)))).trans
      (Equiv.prodAssoc _ _ _).symm).trans <|
    (minimalCosetRepProdFinSumPermEquiv n m).prodCongr <|
      (Finsupp.sumFinsuppEquivProdFinsupp.symm.trans
        (Finsupp.domCongr finSumFinEquiv).toEquiv).prodCongr
        (Fin.appendEquiv n m)

omit [Fintype I] [DecidableEq I] in
@[simp]
theorem shuffleBasisIndexEquiv_apply
    (u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u})
    (x : Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × (Fin n → I))
    (x' : Equiv.Perm (Fin m) × (Fin m →₀ ℕ) × (Fin m → I)) :
    shuffleBasisIndexEquiv (I := I) ⟨u, x, x'⟩ =
      (minimalCosetRepProdFinSumPermEquiv n m (u, x.1, x'.1),
        (x.2.1.sumElim x'.2.1).mapDomain finSumFinEquiv,
        Fin.append x.2.2 x'.2.2) := by
  simp only [shuffleBasisIndexEquiv, Equiv.trans_apply, Equiv.sigmaEquivProd_apply,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Equiv.prodProdProdComm_apply,
    Equiv.prodAssoc_symm_apply,
    Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv,
    Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_eq_mapDomain]
  exact Prod.ext rfl (Prod.ext rfl (funext fun t ↦ Fin.appendEquiv_apply n m _ t))

/-- **Shuffle crossings span over the concatenation.** For any choice of reduced expressions `ω u`
of the `(n, m)`-shuffles `u`, the minimal left coset representatives of `Sₙ × Sₘ` in `Sₙ₊ₘ`, the
elements `ψ_(ω u) ι(x)`, `x ∈ Rₙ ⊗ Rₘ`, span `Rₙ₊ₘ` over the coefficient ring. -/
theorem span_psi_mul_concat_eq_top (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (hω : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).IsReduced (ω u))
    (hprod : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).wordProd (ω u) = u) :
    Submodule.span k {z : QuiverHeckeAlgebra P (n + m) |
      ∃ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u ∧
        ∃ x, ((ω u).map psi).prod * concat P n m x = z} = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← span_psi_mul_monomial_mul_e_eq_top (P := P) (shuffleBlockWord ω)
    (isReduced_shuffleBlockWord ω hω hprod)
    (wordProd_shuffleBlockWord ω hprod)]
  refine Submodule.span_mono ?_
  rintro _ ⟨⟨w, a, i⟩, rfl⟩
  -- Split `w = u (σ ⊕ τ)`, the exponent and the sequence along the two blocks.
  obtain ⟨⟨u, ⟨σ, a₁, i₁⟩, ⟨τ, a₂, i₂⟩⟩, h⟩ := shuffleBasisIndexEquiv.surjective (w, a, i)
  rw [shuffleBasisIndexEquiv_apply, Prod.mk.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine ⟨_, u.property,
    ((((permCoxeterSystem n).reducedWord σ).map psi).prod *
        orderedProdEval y (monomial a₁ (1 : k)) * e i₁) ⊗ₜ
      ((((permCoxeterSystem m).reducedWord τ).map psi).prod *
        orderedProdEval y (monomial a₂ (1 : k)) * e i₂), ?_⟩
  rw [concat_tmul_psi_mul_monomial_mul_e]
  simp only [minimalCosetRepProdFinSumPermEquiv_apply, shuffleBlockWord_mul_finSumPerm,
    List.map_append, List.prod_append, mul_assoc]

open scoped Classical in
variable (P) in
/-- The `k`-linear map `x ↦ ∑_u ψ_(ω u) ι(x_u)`, for a choice of words `ω u` of the
`(n, m)`-shuffles `u`, the minimal left coset representatives of `Sₙ × Sₘ` in `Sₙ₊ₘ`. It is
right linear over `Rₙ ⊗ Rₘ` acting through `ι` (`shuffleConcatMap_mul_concat`). -/
def shuffleConcatMap (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1))) :
    ({u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u} →
      QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m) →ₗ[k] QuiverHeckeAlgebra P (n + m) :=
  LinearMap.lsum k _ k fun u ↦
    LinearMap.mulLeft k ((ω u).map psi).prod ∘ₗ (concat P n m).toLinearMap

open scoped Classical in
@[simp]
theorem shuffleConcatMap_apply (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (x : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u} →
      QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m) :
    shuffleConcatMap P ω x =
      ∑ u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u},
        ((ω u).map psi).prod * concat P n m (x u) := by
  simp [shuffleConcatMap]

open scoped Classical in
/-- `shuffleConcatMap` sends the family that is `x` at the shuffle `u` and zero elsewhere to
`ψ_(ω u) ι(x)`. It is a `simp↓` lemma so that it fires before `shuffleConcatMap_apply` expands the
map into a sum. -/
@[simp↓]
theorem shuffleConcatMap_single (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u})
    (x : QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m) :
    shuffleConcatMap P ω (Pi.single u x) = ((ω u).map psi).prod * concat P n m x := by
  rw [shuffleConcatMap, LinearMap.lsum_piSingle, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    AlgHom.toLinearMap_apply]

/-- `shuffleConcatMap` is right linear over `Rₙ ⊗ Rₘ`, acting on `Rₙ₊ₘ` through
concatenation. -/
theorem shuffleConcatMap_mul_concat (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (x : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u} →
      QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m)
    (c : QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m) :
    shuffleConcatMap P ω (fun u ↦ x u * c) = shuffleConcatMap P ω x * concat P n m c := by
  classical
  simp only [shuffleConcatMap_apply, map_mul, Finset.sum_mul, mul_assoc]

/-- For any choice of reduced expressions `ω u` of the `(n, m)`-shuffles, `shuffleConcatMap` is
surjective. -/
theorem shuffleConcatMap_surjective (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (hω : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).IsReduced (ω u))
    (hprod : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).wordProd (ω u) = u) :
    Function.Surjective (shuffleConcatMap P ω) := by
  classical
  rw [← LinearMap.range_eq_top, eq_top_iff, ← span_psi_mul_concat_eq_top ω hω hprod,
    Submodule.span_le]
  rintro _ ⟨u, hu, x, rfl⟩
  exact ⟨Pi.single ⟨u, hu⟩ x, shuffleConcatMap_single ω ⟨u, hu⟩ x⟩

open scoped Classical in
/-- **`Rₙ₊ₘ` is generated over `Rₙ ⊗ Rₘ` by the shuffle crossings.** For any choice of reduced
expressions `ω u` of the `(n, m)`-shuffles `u`, every element of `Rₙ₊ₘ` is a sum
`∑_u ψ_(ω u) ι(x_u)` with `x_u ∈ Rₙ ⊗ Rₘ`. -/
theorem exists_sum_psi_mul_concat_eq (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (hω : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).IsReduced (ω u))
    (hprod : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).wordProd (ω u) = u)
    (z : QuiverHeckeAlgebra P (n + m)) :
    ∃ x : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u} →
        QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m,
      ∑ u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u},
        ((ω u).map psi).prod * concat P n m (x u) = z := by
  obtain ⟨x, hx⟩ := shuffleConcatMap_surjective (P := P) ω hω hprod z
  exact ⟨x, by rwa [shuffleConcatMap_apply] at hx⟩

open scoped Classical in
variable (P) in
/-- The `k`-linear map `x ↦ ∑_u ι(x_u) ψ_((ω u)ʳᵉᵛ)`, for a choice of words `ω u` of the
`(n, m)`-shuffles `u`, the minimal left coset representatives of `Sₙ × Sₘ` in `Sₙ₊ₘ`. It is
left linear over `Rₙ ⊗ Rₘ` acting through `ι` (`concat_mul_concatShuffleMap`). The construction
transports `shuffleConcatMap` through horizontal reflection. -/
def concatShuffleMap (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1))) :
    ({u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u} →
      QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m) →ₗ[k] QuiverHeckeAlgebra P (n + m) :=
  ((reverseOpEquiv P (n + m)).toLinearEquiv.trans
      (MulOpposite.opLinearEquiv k).symm).toLinearMap ∘ₗ
    shuffleConcatMap P ω ∘ₗ
      (LinearEquiv.piCongrRight fun _ ↦ tensorReverse P n m).toLinearMap

open scoped Classical in
@[simp]
theorem concatShuffleMap_apply (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (x : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u} →
      QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m) :
    concatShuffleMap P ω x =
      ∑ u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u},
        concat P n m (x u) * ((ω u).map psi).reverse.prod := by
  simp [concatShuffleMap, shuffleConcatMap_apply, MulOpposite.unop_mul]

/-- Horizontal reflection turns the left shuffle map into the right one, applied to the
reflected coordinates. -/
@[simp↓]
theorem unop_reverseOpEquiv_concatShuffleMap
    (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (x : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u} →
      QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m) :
    MulOpposite.unop (reverseOpEquiv P (n + m) (concatShuffleMap P ω x)) =
      shuffleConcatMap P ω fun u ↦ tensorReverse P n m (x u) := by
  classical
  simp only [concatShuffleMap_apply, shuffleConcatMap_apply, ← unop_reverseOpEquiv_psi_prod,
    map_sum, Finset.unop_sum, map_mul, MulOpposite.unop_mul, reverseOpEquiv_unop_reverseOpEquiv,
    MulOpposite.unop_op, unop_reverseOpEquiv_concat]

open scoped Classical in
/-- `concatShuffleMap` sends the family that is `x` at the shuffle `u` and zero elsewhere to
`ι(x) ψ_((ω u)ʳᵉᵛ)`. It is a `simp↓` lemma so that it fires before `concatShuffleMap_apply`
expands the map into a sum. -/
@[simp↓]
theorem concatShuffleMap_single (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u})
    (x : QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m) :
    concatShuffleMap P ω (Pi.single u x) = concat P n m x * ((ω u).map psi).reverse.prod := by
  apply MulOpposite.unop_injective.comp (reverseOpEquiv P (n + m)).injective
  simp only [Function.comp_apply, unop_reverseOpEquiv_concatShuffleMap,
    ← unop_reverseOpEquiv_psi_prod, map_mul, MulOpposite.unop_mul,
    reverseOpEquiv_unop_reverseOpEquiv, MulOpposite.unop_op, unop_reverseOpEquiv_concat]
  rw [← shuffleConcatMap_single ω u]
  congr 1
  ext v
  exact LinearMap.apply_single (fun _ ↦ (tensorReverse P n m).toLinearMap) u v x

/-- `concatShuffleMap` is left linear over `Rₙ ⊗ Rₘ`, acting on `Rₙ₊ₘ` through
concatenation. -/
theorem concat_mul_concatShuffleMap (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (c : QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m)
    (x : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u} →
      QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m) :
    concatShuffleMap P ω (fun u ↦ c * x u) = concat P n m c * concatShuffleMap P ω x := by
  apply MulOpposite.unop_injective.comp (reverseOpEquiv P (n + m)).injective
  simp only [Function.comp_apply, unop_reverseOpEquiv_concatShuffleMap, map_mul,
    MulOpposite.unop_mul, unop_reverseOpEquiv_concat, tensorReverse_mul,
    shuffleConcatMap_mul_concat]

/-- For any choice of reduced expressions `ω u` of the `(n, m)`-shuffles,
`concatShuffleMap` is surjective. -/
theorem concatShuffleMap_surjective (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (hω : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).IsReduced (ω u))
    (hprod : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).wordProd (ω u) = u) :
    Function.Surjective (concatShuffleMap P ω) := by
  intro z
  obtain ⟨x, hx⟩ := shuffleConcatMap_surjective (P := P) ω hω hprod
    (MulOpposite.unop (reverseOpEquiv P (n + m) z))
  refine ⟨fun u ↦ tensorReverse P n m (x u), ?_⟩
  apply MulOpposite.unop_injective.comp (reverseOpEquiv P (n + m)).injective
  simpa only [Function.comp_apply, unop_reverseOpEquiv_concatShuffleMap,
    tensorReverse_tensorReverse] using hx

open scoped Classical in
/-- **`Rₙ₊ₘ` is generated as a left module over `Rₙ ⊗ Rₘ` by the reversed shuffle crossings.**
For any choice of reduced expressions `ω u` of the `(n, m)`-shuffles `u`, every element of
`Rₙ₊ₘ` is a sum `∑_u ι(x_u) ψ_((ω u)ʳᵉᵛ)` with `x_u ∈ Rₙ ⊗ Rₘ`. -/
theorem exists_sum_concat_mul_psi_eq (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (hω : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).IsReduced (ω u))
    (hprod : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).wordProd (ω u) = u)
    (z : QuiverHeckeAlgebra P (n + m)) :
    ∃ x : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u} →
        QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m,
      ∑ u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u},
        concat P n m (x u) * ((ω u).map psi).reverse.prod = z := by
  obtain ⟨x, hx⟩ := concatShuffleMap_surjective (P := P) ω hω hprod z
  exact ⟨x, by rwa [concatShuffleMap_apply] at hx⟩

/-- Reversed shuffle crossings, multiplied on the left by the concatenation image, span the
whole algebra. -/
theorem span_concat_mul_psi_eq_top
    (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (hω : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).IsReduced (ω u))
    (hprod : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).wordProd (ω u) = u) :
    Submodule.span k {z : QuiverHeckeAlgebra P (n + m) |
      ∃ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u ∧
        ∃ x, concat P n m x * ((ω u).map psi).reverse.prod = z} = ⊤ := by
  classical
  apply eq_top_iff.mpr
  intro z _
  obtain ⟨x, hx⟩ := exists_sum_concat_mul_psi_eq (P := P) ω hω hprod z
  rw [← hx]
  exact Submodule.sum_mem _ fun u _ ↦ Submodule.subset_span ⟨u, u.property, x u, rfl⟩

end QuiverHeckeAlgebra

end TauCeti.KLR
