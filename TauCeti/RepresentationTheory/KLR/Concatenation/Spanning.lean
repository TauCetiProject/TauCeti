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
are the generators of the basis of `R(ν + ν′)e(ν, ν′)` over `R(ν) ⊗ R(ν′)` (Khovanov–Lauda,
Proposition 2.16); their independence is proved in
`TauCeti.RepresentationTheory.KLR.Concatenation.Basis`. The cyclotomic version is
`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.span_psi_mul_concat_eq_top`.

## Implementation notes

The proof applies straightening
(`TauCeti.KLR.QuiverHeckeAlgebra.span_psi_mul_monomial_mul_e_eq_top`) to the reduced
expressions `û v̂` of the permutations `w = uv` with `u` a shuffle and `v ∈ Sₙ × Sₘ`, where `v̂`
uses only the crossings inside the two blocks. Lengths add along this factorization
(`CoxeterSystem.length_mul_of_isMinimalCosetRep`), so `û v̂` is reduced, and `ψ_v̂ y^a e(i)` lies
in the image of `ι`. Only the presentation is used.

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
    rw [concat_e_tmul_e, Fin.append_castAdd_natAdd]⟩

/-- Every diagonal element lies in the image of concatenation. -/
theorem diagonal_mem_range_concat (f : (Fin (n + m) → I) → k) :
    diagonal (P := P) f ∈ (concat P n m).range := by
  rw [diagonal_def]
  exact sum_mem fun i _ ↦ Subalgebra.smul_mem _ (e_mem_range_concat i) _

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
  set cs := permCoxeterSystem (n + m)
  set J := blockParabolicSet n m
  -- Spell each element of `Sₙ × Sₘ` by a reduced word with letters inside the two blocks.
  choose ω' hω'red hω'J hω'prod using fun v : cs.parabolic J ↦
    cs.exists_isReduced_wordProd_eq_of_mem_parabolic v.property
  -- The reduced expression `û v̂` of `w = uv`, with `u` a shuffle and `v ∈ Sₙ × Sₘ`.
  let F := cs.minimalCosetRepProdParabolicEquiv J
  let Ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)) :=
    fun w ↦ ω (F.symm w).1 ++ ω' (F.symm w).2
  have hΩprod (w) : cs.wordProd (Ω w) = w := by
    rw [cs.wordProd_append, hprod _ (F.symm w).1.property, hω'prod,
      ← cs.minimalCosetRepProdParabolicEquiv_apply]
    exact F.apply_symm_apply w
  have hΩred (w) : cs.IsReduced (Ω w) := by
    apply (hω _ (F.symm w).1.property).append_of_length_mul (hω'red _)
    rw [hprod _ (F.symm w).1.property, hω'prod]
    exact cs.length_mul_of_isMinimalCosetRep (F.symm w).1.property (F.symm w).2.property
  refine eq_top_iff.mpr ?_
  rw [← span_psi_mul_monomial_mul_e_eq_top (P := P) Ω hΩred hΩprod]
  refine Submodule.span_mono ?_
  rintro _ ⟨⟨w, a, i⟩, rfl⟩
  -- The factor `ψ_v̂ y^a e(i)` lies in the image of concatenation.
  have hmem : ((ω' (F.symm w).2).map psi).prod * orderedProdEval y (monomial a (1 : k)) *
      e i ∈ (concat P n m).range :=
    mul_mem (mul_mem (Subalgebra.list_prod_mem _ fun _ h ↦ by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
        exact psi_mem_range_concat (hω'J _ r hr))
      ((concat P n m).range.orderedProdEval_mem (fun r ↦ y_mem_range_concat r) _))
      (e_mem_range_concat i)
  obtain ⟨x, hx⟩ := (AlgHom.mem_range _).mp hmem
  refine ⟨_, (F.symm w).1.property, x, ?_⟩
  simp only [Ω, List.map_append, List.prod_append, hx, mul_assoc]

open scoped Classical in
variable (P) in
/-- The `k`-linear map `x ↦ ∑_u ψ_(ω u) ι(x_u)`, for a choice of words `ω u` of the
`(n, m)`-shuffles `u`, the minimal left coset representatives of `Sₙ × Sₘ` in `Sₙ₊ₘ`. It is
right linear over `Rₙ ⊗ Rₘ` acting through `ι` (`shuffleConcatMap_mul_concat`). -/
def shuffleConcatMap (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1))) :
    ({u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u} →
      QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m) →ₗ[k] QuiverHeckeAlgebra P (n + m) :=
  ∑ u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u},
    LinearMap.mulLeft k ((ω u).map psi).prod ∘ₗ (concat P n m).toLinearMap ∘ₗ LinearMap.proj u

open scoped Classical in
@[simp]
theorem shuffleConcatMap_apply (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (x : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u} →
      QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m) :
    shuffleConcatMap P ω x =
      ∑ u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u},
        ((ω u).map psi).prod * concat P n m (x u) := by
  simp [shuffleConcatMap]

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
  refine ⟨Pi.single ⟨u, hu⟩ x, ?_⟩
  simp [Pi.single_apply, apply_ite]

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

end QuiverHeckeAlgebra

end TauCeti.KLR
