/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.Parabolic.LastLetter
public import TauCeti.RepresentationTheory.KLR.Concatenation.Basis
public import TauCeti.RepresentationTheory.KLR.Concatenation.Crossing

/-!
# The Mackey isomorphism `FⱼEᵢ ≅ EᵢFⱼ` for distinct colours

Let `e(n, i)` be the idempotent of `Rₙ₊₁` selecting the colour sequences whose last colour is `i`
(`TauCeti.KLR.QuiverHeckeAlgebra.lastColorIdempotent`). Placing `Rₙ` on the first `n` strands and
cutting by `e(n, i)` is a unital map `Rₙ → e(n, i) Rₙ₊₁ e(n, i)`
(`TauCeti.KLR.QuiverHeckeAlgebra.lastColorMap`). Along it,

* restriction `Eᵢ M = e(n, i)M` takes `Rₙ₊₁`-modules to `Rₙ`-modules
  (`TauCeti.KLR.QuiverHeckeAlgebra.colorRestrictionFunctor`), and
* induction `Fᵢ N = Rₙ₊₁ e(n, i) ⊗_{Rₙ} N` takes `Rₙ`-modules to `Rₙ₊₁`-modules
  (`TauCeti.KLR.QuiverHeckeAlgebra.colorInductionFunctor`),

the functors `Eᵢ` and `Fᵢ` on all colour sequences at once, without grading shifts. The main
result is that for distinct colours `i ≠ j` they commute:
`FⱼEᵢ ≅ EᵢFⱼ` as functors on `Rₙ₊₁`-modules
(`TauCeti.KLR.QuiverHeckeAlgebra.colorRestrictionCompColorInductionIso`), through the map
`b ⊗ v ↦ b e(n + 1, i) ψₙ ⊗ v` crossing the new strand of colour `j` with the last strand of
colour `i`. This is the Mackey theorem for restriction to `(n + 1, 1)` after induction from
`(n + 1, 1)` with distinct last colours: of the two double cosets of `Sₙ₊₁ × S₁` in `Sₙ₊₂`, the
trivial one contributes nothing, as no strand of colour `i` can run straight down to a strand of
colour `j`, and the other one contributes all of `e(n + 1, i) Rₙ₊₂ e(n + 1, j)`. It is the
non-cyclotomic input to Kang–Kashiwara's `FⱼEᵢ ≅ EᵢFⱼ` on cyclotomic modules, whose cyclotomic
half is `TauCeti.KLR.QuiverHeckeAlgebra.mkAlgHom_blockMap_e_mul_mul_blockMap_e_eq_zero_iff`.

Everything holds over every commutative coefficient ring and for all parameters.

## Proof

The forward map comes from the universal property of induction. Its inverse is built from the
freeness of `Rₙ₊₂` over `Rₙ₊₁ ⊗ R₁` on the crossings `ψ_û` of the `(n + 1, 1)`-shuffles `u`
(`TauCeti.KLR.QuiverHeckeAlgebra.shuffleConcatEquiv`). Every shuffle other than the identity is
`(x ⊕ 1) s_n` for an `(n, 1)`-shuffle `x`
(`TauCeti.exists_eq_finSumPerm_mul_transposition_of_isMinimalCosetRep_blockParabolicSet`), so its
crossing word can be chosen as that of `x` followed by `ψₙ`. An element of
`e(n + 1, i) Rₙ₊₂ e(n + 1, j)` has zero coordinate at the identity, and its coordinate `r ⊗ p` at
`(x ⊕ 1) s_n` is sent to `ψ_x̂ pₙ ⊗ e(n, i) r v`. A one-strand element `p` on strand `n` passes
through the crossing `ψₙ` of two distinct colours to strand `n + 1`
(`TauCeti.KLR.QuiverHeckeAlgebra.blockMap_mul_psi_mul_concat_lastColorIdempotent_tmul_e`),
which identifies the two composites with the identity.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  Proposition 2.18.
* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, Invent. Math. **190** (2012), proof of Theorem 5.1.
-/

public section

noncomputable section

open CategoryTheory MulOpposite
open scoped TensorProduct Pointwise

universe u₁ u₂ v

namespace TauCeti.KLR.QuiverHeckeAlgebra

open BraidGroup Equiv Equiv.Perm

variable {I : Type u₁} {k : Type u₂} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k}

/-! ### Moving the last two strands through the last crossing -/

section Crossing

variable {n : ℕ}

/-- **A dot on strand `n` passes through the cut crossing.** For distinct colours `i ≠ j`,
`yₙ ψₙ (e(n, i) ⊗ e(j)) = ψₙ (e(n, i) ⊗ e(j)) yₙ₊₁`. -/
private theorem y_mul_psi_mul_concat {i j : I} (hij : i ≠ j) :
    y (P := P) ⟨n, by omega⟩ * (psi ⟨n, by omega⟩ *
        concat P (n + 1) 1 (lastColorIdempotent P n i ⊗ₜ[k] e fun _ ↦ j)) =
      psi (P := P) (n := n + 1 + 1) ⟨n, by omega⟩ *
          concat P (n + 1) 1 (lastColorIdempotent P n i ⊗ₜ[k] e fun _ ↦ j) *
        y ⟨n + 1, by omega⟩ := by
  refine eq_of_forall_mul_e_eq fun s ↦ ?_
  simp only [mul_assoc, (commute_y_e (⟨n + 1, by omega⟩ : Fin (n + 1 + 1)) s).eq]
  rw [← mul_assoc (concat P (n + 1) 1 _) (e s), concat_lastColorIdempotent_tmul_e_mul_e]
  split_ifs with hs
  · have hne : s ⟨n, by omega⟩ ≠ s ⟨n + 1, by omega⟩ := by rw [hs.1, hs.2]; exact hij
    rw [← (commute_y_e (⟨n + 1, by omega⟩ : Fin (n + 1 + 1)) s).eq, ← mul_assoc, ← mul_assoc]
    exact (psi_mul_y_mul_e_of_ne (P := P) (n := n + 1 + 1) ⟨n, by omega⟩ s hne).symm
  · simp

/-- **One strand of colour `j` passes through the crossing from a strand of colour `i ≠ j`.**
Placing `p ∈ R₁` on strand `n` before the cut crossing `ψₙ (e(n, i) ⊗ e(j))` is placing it on
strand `n + 1` after it. -/
theorem blockMap_mul_psi_mul_concat_lastColorIdempotent_tmul_e {i j : I} (hij : i ≠ j)
    (p : QuiverHeckeAlgebra P 1) :
    blockMap P n 1 (n + 1 + 1) (by omega) p * (psi ⟨n, by omega⟩ *
        concat P (n + 1) 1 (lastColorIdempotent P n i ⊗ₜ[k] e fun _ ↦ j)) =
      psi (P := P) (n := n + 1 + 1) ⟨n, by omega⟩ *
          concat P (n + 1) 1 (lastColorIdempotent P n i ⊗ₜ[k] e fun _ ↦ j) *
        blockMap P (n + 1) 1 (n + 1 + 1) (by omega) p := by
  refine map_mul_eq_mul_map_of_generators _ _ _ (fun l ↦ ?_) (fun r ↦ ?_) (fun r ↦ r.elim0) p
  · have hc : Commute (concat P (n + 1) 1 (lastColorIdempotent P n i ⊗ₜ[k] e fun _ ↦ j))
        (blockMap P (n + 1) 1 (n + 1 + 1) (by omega) (e l)) := by
      rw [concat_lastColorIdempotent_tmul_e]
      refine Commute.mul_left (commute_blockMap _ _ (by omega) _ _) ?_
      rw [commute_iff_eq, ← map_mul, ← map_mul, (commute_oneStrand _ _).eq]
    rw [← mul_assoc, blockMap_e_mul_psi_last, mul_assoc, ← hc.eq, mul_assoc]
  · rw [Fin.fin_one_eq_zero r, blockMap_y, blockMap_y]
    exact y_mul_psi_mul_concat hij

/-- Moving a one-strand element and an element of the first `n + 1` strands across the cut
crossing assembles them into the image of concatenation. -/
private theorem blockMap_mul_psi_mul_concat_mul_blockMap {i j : I} (hij : i ≠ j)
    (p : QuiverHeckeAlgebra P 1) (Y : QuiverHeckeAlgebra P (n + 1)) :
    blockMap P n 1 (n + 1 + 1) (by omega) p * (psi ⟨n, by omega⟩ *
        concat P (n + 1) 1 (lastColorIdempotent P n i ⊗ₜ[k] e fun _ ↦ j)) *
        blockMap P 0 (n + 1) (n + 1 + 1) (by omega) Y =
      psi (P := P) (n := n + 1 + 1) ⟨n, by omega⟩ *
        concat P (n + 1) 1 ((lastColorIdempotent P n i * Y) ⊗ₜ[k] ((e fun _ ↦ j) * p)) := by
  have hp : blockMap P (n + 1) 1 (n + 1 + 1) (by omega) p = concat P (n + 1) 1 (1 ⊗ₜ[k] p) := by
    rw [concat_tmul, map_one, one_mul]
  have hY : blockMap P 0 (n + 1) (n + 1 + 1) (by omega) Y = concat P (n + 1) 1 (Y ⊗ₜ[k] 1) := by
    rw [concat_tmul, map_one, mul_one]
  rw [blockMap_mul_psi_mul_concat_lastColorIdempotent_tmul_e hij, hp, hY]
  simp only [mul_assoc, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]

/-- The algebraic identity behind `Ψ ∘ Φ = id`. -/
private theorem lastColorIdempotent_mul_blockMap_mul_concat {i j : I} (hij : i ≠ j)
    (X : QuiverHeckeAlgebra P (n + 1)) (r : QuiverHeckeAlgebra P n) (p : QuiverHeckeAlgebra P 1) :
    lastColorIdempotent P (n + 1) i * (blockMap P 0 (n + 1) (n + 1 + 1) (by omega)
        (X * concat P n 1 (r ⊗ₜ[k] p)) * (lastColorIdempotent P (n + 1) i * psi ⟨n, by omega⟩)) *
        lastColorIdempotent P (n + 1) j =
      blockMap P 0 (n + 1) (n + 1 + 1) (by omega) X * psi ⟨n, by omega⟩ *
        concat P (n + 1) 1 ((blockMap P 0 n (n + 1) (by omega) r * lastColorIdempotent P n i) ⊗ₜ[k]
          ((e fun _ ↦ j) * p)) := by
  have hZ := (commute_blockMap_lastColorIdempotent (n := n + 1) (X * concat P n 1 (r ⊗ₜ[k] p)) i)
  have hγ : Commute (blockMap P 0 n (n + 1 + 1) (by omega) r)
      (blockMap P n 1 (n + 1 + 1) (by omega) p * (psi ⟨n, by omega⟩ *
        concat P (n + 1) 1 (lastColorIdempotent P n i ⊗ₜ[k] e fun _ ↦ j))) := by
    refine (commute_blockMap _ _ (by omega) _ _).mul_right
      ((commute_blockMap_psi_last r).mul_right ?_)
    rw [concat_lastColorIdempotent_tmul_e]
    exact (commute_blockMap _ _ (by omega) _ _).mul_right (commute_blockMap _ _ (by omega) _ _)
  calc _ = blockMap P 0 (n + 1) (n + 1 + 1) (by omega) (X * concat P n 1 (r ⊗ₜ[k] p)) *
        (lastColorIdempotent P (n + 1) i * psi ⟨n, by omega⟩ *
          lastColorIdempotent P (n + 1) j) := by
        rw [← mul_assoc, ← hZ.eq]
        simp only [mul_assoc]
        rw [← mul_assoc (lastColorIdempotent P (n + 1) i) (lastColorIdempotent P (n + 1) i),
          (isIdempotentElem_lastColorIdempotent P (n + 1) i).eq]
    _ = blockMap P 0 (n + 1) (n + 1 + 1) (by omega) X *
        (blockMap P 0 n (n + 1 + 1) (by omega) r * (blockMap P n 1 (n + 1 + 1) (by omega) p *
          (psi ⟨n, by omega⟩ *
            concat P (n + 1) 1 (lastColorIdempotent P n i ⊗ₜ[k] e fun _ ↦ j)))) := by
        rw [lastColorIdempotent_mul_psi_mul_lastColorIdempotent, map_mul, concat_tmul, map_mul,
          blockMap_blockMap, blockMap_blockMap]
        simp only [Nat.zero_add, mul_assoc]
    _ = _ := by
        rw [hγ.eq, show blockMap P 0 n (n + 1 + 1) (by omega) r =
          blockMap P 0 (n + 1) (n + 1 + 1) (by omega) (blockMap P 0 n (n + 1) (by omega) r) by
            rw [blockMap_blockMap], blockMap_mul_psi_mul_concat_mul_blockMap hij,
          (commute_blockMap_lastColorIdempotent r i).eq, mul_assoc]

/-- The algebraic identity behind `Φ ∘ Ψ = id`. -/
private theorem blockMap_mul_lastColorIdempotent_mul_psi_mul_blockMap {i j : I} (hij : i ≠ j)
    (X r : QuiverHeckeAlgebra P (n + 1)) (p : QuiverHeckeAlgebra P 1) :
    blockMap P 0 (n + 1) (n + 1 + 1) (by omega) (X * blockMap P n 1 (n + 1) (by omega) p) *
        (lastColorIdempotent P (n + 1) i * psi ⟨n, by omega⟩) *
        (blockMap P 0 (n + 1) (n + 1 + 1) (by omega) (lastColorIdempotent P n i * r) *
          lastColorIdempotent P (n + 1) j) =
      blockMap P 0 (n + 1) (n + 1 + 1) (by omega) X * psi ⟨n, by omega⟩ *
        concat P (n + 1) 1 ((lastColorIdempotent P n i ⊗ₜ[k] e fun _ ↦ j) * (r ⊗ₜ[k] p)) := by
  have hc := (commute_blockMap_lastColorIdempotent (n := n + 1) (lastColorIdempotent P n i * r) j)
  calc _ = blockMap P 0 (n + 1) (n + 1 + 1) (by omega) X *
        (blockMap P n 1 (n + 1 + 1) (by omega) p * (lastColorIdempotent P (n + 1) i *
          psi ⟨n, by omega⟩ * lastColorIdempotent P (n + 1) j) *
          blockMap P 0 (n + 1) (n + 1 + 1) (by omega) (lastColorIdempotent P n i * r)) := by
        rw [hc.eq, map_mul _ X, blockMap_blockMap]
        simp only [Nat.zero_add, mul_assoc]
    _ = _ := by
        rw [lastColorIdempotent_mul_psi_mul_lastColorIdempotent,
          blockMap_mul_psi_mul_concat_mul_blockMap hij,
          ← mul_assoc (lastColorIdempotent P n i) (lastColorIdempotent P n i),
          (isIdempotentElem_lastColorIdempotent P n i).eq, Algebra.TensorProduct.tmul_mul_tmul,
          mul_assoc]

end Crossing

/-! ### Reduced words for the `(n + 1, 1)`-shuffles through the last crossing -/

section Words

variable (n : ℕ)

/-- The crossing word of a crossing shuffle `(x ⊕ 1) s_n` is the crossing word of `x` on the
first `n + 1` strands followed by `ψₙ`. -/
private theorem psi_prod_lastLetterShuffleWord {u : Perm (Fin (n + 1 + 1))}
    (h : IsLastLetterCrossingShuffle n u) :
    ((lastLetterShuffleWord n u).map (psi (P := P))).prod =
      blockMap P 0 (n + 1) (n + 1 + 1) (by omega)
          ((((permCoxeterSystem (n + 1)).reducedWord h.choose).map (psi (P := P))).prod) *
        psi ⟨n, by omega⟩ := by
  rw [lastLetterShuffleWord_of_isLastLetterCrossingShuffle n h, List.map_append, List.prod_append,
    map_list_prod, List.map_map, List.map_map]
  congr 2
  · refine List.map_congr_left fun r _ ↦ ?_
    simp only [Function.comp_apply, blockMap_psi, Nat.zero_add]
  · simp

end Words

section Mackey

variable {n : ℕ} {i j : I}


-- Explicit module carriers let the coordinate proofs use the induction API without
-- unfolding categorical functor objects during rewriting.
variable (j) in
private abbrev inducedModule (M : ModuleCat.{v} (QuiverHeckeAlgebra P (n + 1))) :
    ModuleCat.{max u₁ u₂ v} (QuiverHeckeAlgebra P (n + 1 + 1)) :=
  ModuleCat.of _ (IsIdempotentElem.Induction (isIdempotentElem_lastColorIdempotent P (n + 1) j)
    (lastColorMap P (n + 1) j).toRingHom M)

variable (i j) in
private abbrev crossingHom (M : ModuleCat.{v} (QuiverHeckeAlgebra P (n + 1))) :
    IsIdempotentElem.Induction (isIdempotentElem_lastColorIdempotent P n j)
        (lastColorMap P n j).toRingHom ((colorRestrictionFunctor P n i).obj M) →ₗ[
          QuiverHeckeAlgebra P (n + 1)]
      (colorRestrictionFunctor P (n + 1) i).obj (inducedModule j M) :=
  ((colorRestrictionCompColorInductionHom P n i j).app M).hom

section Inverse

/-! #### Coordinates over the shuffle crossings -/

variable (n) in
/-- The coordinates of `Rₙ₊₂` over the shuffle crossings `ψ_û`, for the reduced words
`lastLetterShuffleWord`. -/
private abbrev mackeyCoords :
    QuiverHeckeAlgebra P (n + 1 + 1) ≃ₗ[k]
      ({u // (permCoxeterSystem (n + 1 + 1)).IsMinimalCosetRep (blockParabolicSet (n + 1) 1) u} →
        QuiverHeckeAlgebra P (n + 1) ⊗[k] QuiverHeckeAlgebra P 1) :=
  (shuffleConcatEquiv P (lastLetterShuffleWord n) (fun u _ ↦ isReduced_lastLetterShuffleWord n u)
    (fun u _ ↦ wordProd_lastLetterShuffleWord n u)).symm

open scoped Classical in
private theorem eq_sum_mackeyCoords (z : QuiverHeckeAlgebra P (n + 1 + 1)) :
    z = ∑ u, ((lastLetterShuffleWord n u.val).map psi).prod *
      concat P (n + 1) 1 (mackeyCoords n z u) := by
  rw [← shuffleConcatMap_apply, ← shuffleConcatEquiv_apply (lastLetterShuffleWord n)
    (fun u _ ↦ isReduced_lastLetterShuffleWord n u) (fun u _ ↦ wordProd_lastLetterShuffleWord n u),
    LinearEquiv.apply_symm_apply]

open Classical in
variable (n i) in
/-- The left action of `e(n + 1, i)` on the shuffle coordinates. -/
private def mackeyCoordsFactor (u : Perm (Fin (n + 1 + 1))) :
    QuiverHeckeAlgebra P (n + 1) ⊗[k] QuiverHeckeAlgebra P 1 :=
  if IsLastLetterCrossingShuffle n u then lastColorIdempotent P n i ⊗ₜ[k] 1 else 1 ⊗ₜ[k] e fun _ ↦ i

private theorem lastColorIdempotent_mul_psi_prod_lastLetterShuffleWord {u : Perm (Fin (n + 1 + 1))}
    (hu : (permCoxeterSystem (n + 1 + 1)).IsMinimalCosetRep (blockParabolicSet (n + 1) 1) u) :
    lastColorIdempotent P (n + 1) i * ((lastLetterShuffleWord n u).map psi).prod =
      ((lastLetterShuffleWord n u).map psi).prod *
        concat P (n + 1) 1 (mackeyCoordsFactor n i u) := by
  unfold mackeyCoordsFactor
  split_ifs with h
  · rw [psi_prod_lastLetterShuffleWord n h]
    simp only [concat_tmul, map_one, mul_one, blockMap_lastColorIdempotent, mul_assoc,
      (commute_blockMap_lastColorIdempotent (n := n + 1) _ i).symm.left_comm]
    rw [lastColorIdempotent_def, blockMap_last_e_mul_psi]
  · rw [lastLetterShuffleWord_of_not_isLastLetterCrossingShuffle n hu h]
    simp only [List.map_nil, List.prod_nil, one_mul, mul_one, concat_tmul, map_one,
      lastColorIdempotent_def]

open scoped Classical in
private theorem mackeyCoords_lastColorIdempotent_mul (z : QuiverHeckeAlgebra P (n + 1 + 1)) :
    mackeyCoords n (lastColorIdempotent P (n + 1) i * z) =
      fun u ↦ mackeyCoordsFactor n i u.val * mackeyCoords n z u := by
  refine (LinearEquiv.symm_apply_eq _).mpr ?_
  rw [shuffleConcatEquiv_apply, shuffleConcatMap_apply]
  conv_lhs => rw [eq_sum_mackeyCoords z]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [map_mul, ← mul_assoc, ← mul_assoc,
    lastColorIdempotent_mul_psi_prod_lastLetterShuffleWord u.property]

/-- The shuffle coordinates of an element of the corner `e(n + 1, i) Rₙ₊₂ e(n + 1, j)`: at a
crossing shuffle they are fixed by `e(n, i) ⊗ e(j)`, and at the identity they vanish. -/
private theorem mackeyCoords_of_mem_corner (hij : i ≠ j) {z : QuiverHeckeAlgebra P (n + 1 + 1)}
    (hl : lastColorIdempotent P (n + 1) i * z = z) (hr : z * lastColorIdempotent P (n + 1) j = z)
    (u : {u // (permCoxeterSystem (n + 1 + 1)).IsMinimalCosetRep (blockParabolicSet (n + 1) 1) u}) :
    (IsLastLetterCrossingShuffle n u.val →
      (lastColorIdempotent P n i ⊗ₜ[k] e fun _ ↦ j) * mackeyCoords n z u = mackeyCoords n z u) ∧
    (¬ IsLastLetterCrossingShuffle n u.val → mackeyCoords n z u = 0) := by
  have hR : mackeyCoords n z u = mackeyCoords n z u * (1 ⊗ₜ[k] e fun _ ↦ j) := by
    have h := congrFun (shuffleConcatEquiv_symm_mul_concat (P := P) (lastLetterShuffleWord n)
      (fun u _ ↦ isReduced_lastLetterShuffleWord n u)
      (fun u _ ↦ wordProd_lastLetterShuffleWord n u) z
      (1 ⊗ₜ[k] e fun _ ↦ j)) u
    rwa [concat_tmul, map_one, one_mul, ← lastColorIdempotent_def, hr] at h
  have hL := congrFun (mackeyCoords_lastColorIdempotent_mul (i := i) z) u
  rw [hl] at hL
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simp only [mackeyCoordsFactor, h, ↓reduceIte] at hL
    have hsplit : (lastColorIdempotent P n i ⊗ₜ[k] e fun _ ↦ j) =
        (lastColorIdempotent P n i ⊗ₜ[k] (1 : QuiverHeckeAlgebra P 1)) *
          ((1 : QuiverHeckeAlgebra P (n + 1)) ⊗ₜ[k] e fun _ ↦ j) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hsplit, mul_assoc, (commute_one_tmul _ _).eq, ← mul_assoc, ← hL, ← hR]
  · simp only [mackeyCoordsFactor, h, ↓reduceIte] at hL
    rw [hL, hR, (commute_one_tmul _ _).left_comm,
      Algebra.TensorProduct.tmul_mul_tmul]
    have hne : (fun _ : Fin 1 ↦ i) ≠ (fun _ ↦ j) := fun h' ↦ hij (congrFun h' 0)
    simp only [mul_one, e_mul_e, ite_eq_right hne, TensorProduct.tmul_zero, mul_zero]

/-! #### The inverse map -/

variable (M : ModuleCat.{v} (QuiverHeckeAlgebra P (n + 1)))

variable (i j) in
/-- `(r, p, m) ↦ ψ_x̂ pₙ ⊗ e(n, i) r m`, the inverse Mackey map on the coordinate `r ⊗ p` at the
crossing shuffle `(x ⊕ 1) s_n`. -/
private def mackeyInvAux (x : Perm (Fin (n + 1))) :
    QuiverHeckeAlgebra P (n + 1) →+ QuiverHeckeAlgebra P 1 →+ M →+
      IsIdempotentElem.Induction (isIdempotentElem_lastColorIdempotent P n j)
        (lastColorMap P n j).toRingHom ((colorRestrictionFunctor P n i).obj M) :=
  AddMonoidHom.mk' (fun r ↦ AddMonoidHom.mk' (fun p ↦ AddMonoidHom.mk' (fun m ↦
      IsIdempotentElem.Induction.tmul _ _
        ((((permCoxeterSystem (n + 1)).reducedWord x).map psi).prod *
          blockMap P n 1 (n + 1) (by omega) p)
        (colorRestrictionMk (lastColorIdempotent P n i • r • m)
          (by rw [smul_smul, (isIdempotentElem_lastColorIdempotent P n i).eq])))
      (fun m m' ↦ by
        rw [← IsIdempotentElem.Induction.tmul_add]
        congr 1
        ext
        simp only [colorRestrictionInclusion_colorRestrictionMk, map_add, smul_add]))
    (fun p p' ↦ by
      ext m
      simp only [map_add, mul_add, IsIdempotentElem.Induction.add_tmul, AddMonoidHom.mk'_apply,
        add_apply]))
  (fun r r' ↦ by
    ext p m
    simp only [AddMonoidHom.mk'_apply, add_apply]
    rw [← IsIdempotentElem.Induction.tmul_add]
    congr 1
    ext
    simp only [colorRestrictionInclusion_colorRestrictionMk, map_add, add_smul, smul_add])

private theorem mackeyInvAux_apply (x : Perm (Fin (n + 1))) (r : QuiverHeckeAlgebra P (n + 1))
    (p : QuiverHeckeAlgebra P 1) (m : M) :
    mackeyInvAux i j M x r p m = IsIdempotentElem.Induction.tmul _ _
      ((((permCoxeterSystem (n + 1)).reducedWord x).map psi).prod *
        blockMap P n 1 (n + 1) (by omega) p)
      (colorRestrictionMk (lastColorIdempotent P n i • r • m)
        (by rw [smul_smul, (isIdempotentElem_lastColorIdempotent P n i).eq])) :=
  rfl

variable (i j) in
/-- The inverse Mackey map on the coordinates at the crossing shuffle `(x ⊕ 1) s_n`. -/
private def mackeyInvPiece (x : Perm (Fin (n + 1))) :
    QuiverHeckeAlgebra P (n + 1) ⊗[k] QuiverHeckeAlgebra P 1 →+ M →+
      IsIdempotentElem.Induction (isIdempotentElem_lastColorIdempotent P n j)
        (lastColorMap P n j).toRingHom ((colorRestrictionFunctor P n i).obj M) :=
  TensorProduct.liftAddHom (mackeyInvAux i j M x) fun c r p ↦ by
    ext m
    have hmk : colorRestrictionMk (lastColorIdempotent P n i • (c • r) • m)
        (by rw [smul_smul, (isIdempotentElem_lastColorIdempotent P n i).eq]) =
        algebraMap k (QuiverHeckeAlgebra P n) c • colorRestrictionMk
          (lastColorIdempotent P n i • r • m)
          (by rw [smul_smul, (isIdempotentElem_lastColorIdempotent P n i).eq]) := by
      ext
      rw [colorRestrictionInclusion_smul, AlgHom.commutes,
        colorRestrictionInclusion_colorRestrictionMk, colorRestrictionInclusion_colorRestrictionMk]
      simp only [Algebra.smul_def, smul_smul, ← mul_assoc]
      rw [Algebra.commutes]
    rw [mackeyInvAux_apply, mackeyInvAux_apply, hmk, IsIdempotentElem.Induction.tmul_smul]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
      IsIdempotentElem.Corner.val_algebraMap, mul_smul_comm, ← smul_mul_assoc,
      IsIdempotentElem.Induction.tmul_mul_self, map_smul]

private theorem mackeyInvPiece_tmul (x : Perm (Fin (n + 1)))
    (r : QuiverHeckeAlgebra P (n + 1)) (p : QuiverHeckeAlgebra P 1) (m : M) :
    mackeyInvPiece i j M x (r ⊗ₜ[k] p) m = IsIdempotentElem.Induction.tmul _ _
      ((((permCoxeterSystem (n + 1)).reducedWord x).map psi).prod *
        blockMap P n 1 (n + 1) (by omega) p)
      (colorRestrictionMk (lastColorIdempotent P n i • r • m)
        (by rw [smul_smul, (isIdempotentElem_lastColorIdempotent P n i).eq])) := by
  rw [mackeyInvPiece, TensorProduct.liftAddHom_tmul, mackeyInvAux_apply]

open Classical in
variable (i j) in
/-- The inverse Mackey map on the coordinate at a shuffle: zero at the identity. -/
private def mackeyInvSummand (u : Perm (Fin (n + 1 + 1))) :
    QuiverHeckeAlgebra P (n + 1) ⊗[k] QuiverHeckeAlgebra P 1 →+ M →+
      IsIdempotentElem.Induction (isIdempotentElem_lastColorIdempotent P n j)
        (lastColorMap P n j).toRingHom ((colorRestrictionFunctor P n i).obj M) :=
  if h : IsLastLetterCrossingShuffle n u then mackeyInvPiece i j M h.choose else 0

/-- The inverse pieces are right linear over `Rₙ₊₁ ⊗ 1`. -/
private theorem mackeyInvSummand_mul_tmul_one (u : Perm (Fin (n + 1 + 1)))
    (c : QuiverHeckeAlgebra P (n + 1) ⊗[k] QuiverHeckeAlgebra P 1)
    (a : QuiverHeckeAlgebra P (n + 1)) (m : M) :
    mackeyInvSummand i j M u (c * (a ⊗ₜ[k] 1)) m = mackeyInvSummand i j M u c (a • m) := by
  unfold mackeyInvSummand
  split_ifs with h
  · induction c using TensorProduct.inductionOn with
    | tmul r p =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, mackeyInvPiece_tmul, mackeyInvPiece_tmul]
      simp only [mul_smul]
    | add c c' hc hc' => rw [add_mul, map_add, map_add, add_apply, add_apply, hc, hc']
  · rfl

open scoped Classical in
variable (i j) in
/-- The balanced biadditive map `(b e(n + 1, j), m) ↦ ∑ᵤ Ψᵤ(coordinates of e(n + 1, i) b)(m)`. -/
private def mackeyInvBilin :
    IsIdempotentElem.InductionBimodule (isIdempotentElem_lastColorIdempotent P (n + 1) j)
        (lastColorMap P (n + 1) j).toRingHom →+ M →+
      IsIdempotentElem.Induction (isIdempotentElem_lastColorIdempotent P n j)
        (lastColorMap P n j).toRingHom ((colorRestrictionFunctor P n i).obj M) :=
  AddMonoidHom.mk' (fun b ↦ ∑ u, mackeyInvSummand i j M u.val
      (mackeyCoords n (lastColorIdempotent P (n + 1) i * b.val) u))
    (fun b b' ↦ by
      simp only [IsIdempotentElem.InductionBimodule.val_add, mul_add, map_add, Pi.add_apply,
        Finset.sum_add_distrib])

open scoped Classical in
private theorem mackeyInvBilin_apply
    (b : IsIdempotentElem.InductionBimodule (isIdempotentElem_lastColorIdempotent P (n + 1) j)
      (lastColorMap P (n + 1) j).toRingHom) (m : M) :
    mackeyInvBilin i j M b m = ∑ u, mackeyInvSummand i j M u.val
      (mackeyCoords n (lastColorIdempotent P (n + 1) i * b.val) u) m := by
  rw [mackeyInvBilin, AddMonoidHom.mk'_apply]
  exact map_sum (AddMonoidHom.eval m) _ _

private theorem mackeyInvBilin_balanced (a : QuiverHeckeAlgebra P (n + 1))
    (b : IsIdempotentElem.InductionBimodule (isIdempotentElem_lastColorIdempotent P (n + 1) j)
      (lastColorMap P (n + 1) j).toRingHom) (m : M) :
    mackeyInvBilin i j M (op a • b) m = mackeyInvBilin i j M b (a • m) := by
  have hb : lastColorIdempotent P (n + 1) i * (op a • b).val =
      lastColorIdempotent P (n + 1) i * b.val * concat P (n + 1) 1 (a ⊗ₜ[k] 1) := by
    have hφ : ((lastColorMap P (n + 1) j).toRingHom a).val =
        blockMap P 0 (n + 1) (n + 1 + 1) (by omega) a * lastColorIdempotent P (n + 1) j :=
      val_lastColorMap_apply P (n + 1) j a
    rw [IsIdempotentElem.InductionBimodule.val_op_smul, hφ, concat_tmul, map_one, mul_one,
      (commute_blockMap_lastColorIdempotent (n := n + 1) a j).eq, ← mul_assoc b.val,
      IsIdempotentElem.InductionBimodule.val_mul_self, mul_assoc]
  rw [mackeyInvBilin_apply, mackeyInvBilin_apply, hb, shuffleConcatEquiv_symm_mul_concat]
  exact Finset.sum_congr rfl fun u _ ↦ mackeyInvSummand_mul_tmul_one M _ _ a m

variable (i j) in
/-- The inverse Mackey map on all of `FⱼM`; it factors through `e(n + 1, i)`. -/
private def mackeyInvTensor :
    (inducedModule j M) →+
      IsIdempotentElem.Induction (isIdempotentElem_lastColorIdempotent P n j)
        (lastColorMap P n j).toRingHom ((colorRestrictionFunctor P n i).obj M) :=
  BalancedTensorProduct.liftAddHom (mackeyInvBilin i j M) (mackeyInvBilin_balanced M)

private theorem mackeyInvTensor_tmul (c : QuiverHeckeAlgebra P (n + 1 + 1)) (m : M) :
    mackeyInvTensor i j M (IsIdempotentElem.Induction.tmul
        (isIdempotentElem_lastColorIdempotent P (n + 1) j) (lastColorMap P (n + 1) j).toRingHom
        c m) =
      mackeyInvBilin i j M (IsIdempotentElem.InductionBimodule.mk c) m := by
  rw [mackeyInvTensor, IsIdempotentElem.Induction.tmul_def,
    BalancedTensorProduct.liftAddHom_tmul]

variable (i j) in
/-- **The inverse Mackey map** `EᵢFⱼM → FⱼEᵢM`, through the shuffle coordinates of `Rₙ₊₂`. -/
private def mackeyInv :
    (colorRestrictionFunctor P (n + 1) i).obj (inducedModule j M) →+
      IsIdempotentElem.Induction (isIdempotentElem_lastColorIdempotent P n j)
        (lastColorMap P n j).toRingHom ((colorRestrictionFunctor P n i).obj M) :=
  (mackeyInvTensor i j M).comp (colorRestrictionInclusion P (n + 1) i (inducedModule j M))

/-! #### The two composites -/

/-- `Ψ` on a pure tensor of `EᵢFⱼM`. -/
private theorem mackeyInv_mk (y : (colorRestrictionFunctor P (n + 1) i).obj (inducedModule j M))
    {c : QuiverHeckeAlgebra P (n + 1 + 1)} {m : M}
    (hy : colorRestrictionInclusion P (n + 1) i _ y =
      IsIdempotentElem.Induction.tmul (isIdempotentElem_lastColorIdempotent P (n + 1) j)
        (lastColorMap P (n + 1) j).toRingHom c m) :
    mackeyInv i j M y = mackeyInvBilin i j M (IsIdempotentElem.InductionBimodule.mk c) m := by
  rw [mackeyInv, AddMonoidHom.comp_apply, hy, mackeyInvTensor_tmul]

/-- The algebra behind `Ψ (Φ (ψ_x̂ ι(r ⊗ p) ⊗ w)) = ψ_x̂ ι(r ⊗ p) ⊗ w`. -/
private theorem psi_prod_mul_blockMap_mul_blockMap_mul_lastColorIdempotent
    (X : QuiverHeckeAlgebra P (n + 1)) (r : QuiverHeckeAlgebra P n) (p : QuiverHeckeAlgebra P 1) :
    X * blockMap P n 1 (n + 1) (by omega) ((e fun _ ↦ j) * p) *
        (blockMap P 0 n (n + 1) (by omega) r * lastColorIdempotent P n j) *
          lastColorIdempotent P n j =
      X * concat P n 1 (r ⊗ₜ[k] p) * lastColorIdempotent P n j := by
  have hRL := commute_blockMap_lastColorIdempotent r j
  have hRQ : Commute (blockMap P 0 n (n + 1) (by omega) r) (blockMap P n 1 (n + 1) (by omega) p) :=
    commute_blockMap _ _ (by omega) _ _
  have hQL : Commute (blockMap P n 1 (n + 1) (by omega) p) (lastColorIdempotent P n j) := by
    rw [lastColorIdempotent_def, commute_iff_eq, ← map_mul, ← map_mul, (commute_oneStrand _ _).eq]
  have hL := (isIdempotentElem_lastColorIdempotent P n j).eq
  rw [concat_tmul, map_mul, ← lastColorIdempotent_def]
  simp only [mul_assoc, hRL.symm.left_comm, hQL.symm.left_comm, hL, hRQ.symm.left_comm]

/-- `Ψ ∘ Φ` fixes `ψ_x̂ ι(r ⊗ p) ⊗ w` for an `(n, 1)`-shuffle `x`. -/
private theorem mackeyInv_mackeyHom_tmul_psi_prod_mul_concat (hij : i ≠ j)
    {x : Perm (Fin (n + 1))}
    (hx : (permCoxeterSystem (n + 1)).IsMinimalCosetRep (blockParabolicSet n 1) x)
    (r : QuiverHeckeAlgebra P n) (p : QuiverHeckeAlgebra P 1)
    (w : (colorRestrictionFunctor P n i).obj M) :
    mackeyInv i j M (crossingHom i j M (IsIdempotentElem.Induction.tmul
        (isIdempotentElem_lastColorIdempotent P n j) (lastColorMap P n j).toRingHom
        ((((permCoxeterSystem (n + 1)).reducedWord x).map psi).prod * concat P n 1 (r ⊗ₜ[k] p))
        w)) =
      IsIdempotentElem.Induction.tmul (isIdempotentElem_lastColorIdempotent P n j)
        (lastColorMap P n j).toRingHom
        ((((permCoxeterSystem (n + 1)).reducedWord x).map psi).prod * concat P n 1 (r ⊗ₜ[k] p))
        w := by
  classical
  have h₀ : IsLastLetterCrossingShuffle n
      (finSumPerm x (1 : Perm (Fin 1)) * transposition ⟨n, by omega⟩) :=
    ⟨x, hx, rfl⟩
  set u₀ : {u // (permCoxeterSystem (n + 1 + 1)).IsMinimalCosetRep
      (blockParabolicSet (n + 1) 1) u} :=
    ⟨_, isMinimalCosetRep_blockParabolicSet_finSumPerm_mul_transposition hx⟩
  have hcoords : mackeyCoords n (lastColorIdempotent P (n + 1) i *
      (IsIdempotentElem.InductionBimodule.mk (φ := (lastColorMap P (n + 1) j).toRingHom)
        (blockMap P 0 (n + 1) (n + 1 + 1) (by omega)
          ((((permCoxeterSystem (n + 1)).reducedWord x).map psi).prod * concat P n 1 (r ⊗ₜ[k] p)) *
          (lastColorIdempotent P (n + 1) i * psi ⟨n, by omega⟩))).val) =
      Pi.single u₀ ((blockMap P 0 n (n + 1) (by omega) r * lastColorIdempotent P n i) ⊗ₜ[k]
        ((e fun _ ↦ j) * p)) := by
    rw [IsIdempotentElem.InductionBimodule.val_mk, ← mul_assoc,
      lastColorIdempotent_mul_blockMap_mul_concat hij, ← isLastLetterCrossingShuffle_choose_eq n h₀,
      ← psi_prod_lastLetterShuffleWord n h₀]
    exact shuffleConcatEquiv_symm_psi_mul_concat _ _ _ u₀ _
  have hf := colorRestrictionInclusion_colorRestrictionCompColorInductionHom_app_tmul
    (P := P) (n := n) (i := i) (j := j) M
    ((((permCoxeterSystem (n + 1)).reducedWord x).map psi).prod * concat P n 1 (r ⊗ₜ[k] p)) w
  -- Present the public tensor formula on the explicit induction carriers used by the inverse.
  change colorRestrictionInclusion P (n + 1) i (inducedModule j M)
    (crossingHom i j M _) = _ at hf
  rw [mackeyInv_mk M _ hf, mackeyInvBilin_apply,
    hcoords, Finset.sum_eq_single u₀ (fun u _ hu ↦ by
      rw [Pi.single_eq_of_ne hu, map_zero, zero_apply]) (by simp),
    Pi.single_eq_same, mackeyInvSummand, dite_eq_left_of_eq_true (eq_true h₀),
    isLastLetterCrossingShuffle_choose_eq n h₀]
  rw [mackeyInvPiece_tmul]
  have hw : colorRestrictionMk (lastColorIdempotent P n i •
      (blockMap P 0 n (n + 1) (by omega) r * lastColorIdempotent P n i) •
        colorRestrictionInclusion P n i M w)
      (by rw [smul_smul, (isIdempotentElem_lastColorIdempotent P n i).eq]) = r • w := by
    ext
    rw [colorRestrictionInclusion_colorRestrictionMk]
    simp only [mul_smul, lastColorIdempotent_smul_colorRestrictionInclusion,
      ← colorRestrictionInclusion_smul]
  have hφ : ((lastColorMap P n j).toRingHom r).val =
      blockMap P 0 n (n + 1) (by omega) r * lastColorIdempotent P n j :=
    val_lastColorMap_apply P n j r
  rw [hw, IsIdempotentElem.Induction.tmul_smul, hφ]
  exact IsIdempotentElem.Induction.tmul_eq_tmul_of_mul_eq _
    (psi_prod_mul_blockMap_mul_blockMap_mul_lastColorIdempotent _ r p)

open scoped Classical in
/-- **`Ψ ∘ Φ = id`.** -/
private theorem mackeyInv_mackeyHom (hij : i ≠ j)
    (x : IsIdempotentElem.Induction (isIdempotentElem_lastColorIdempotent P n j)
      (lastColorMap P n j).toRingHom ((colorRestrictionFunctor P n i).obj M)) :
    mackeyInv i j M (crossingHom i j M x) = x := by
  induction x using IsIdempotentElem.Induction.induction_on with
  | tmul b w =>
    -- Expand `b` over the `(n, 1)`-shuffle crossings and each coefficient into pure tensors.
    obtain ⟨d, hd⟩ := exists_sum_psi_mul_concat_eq (P := P) (n := n) (m := 1)
      (permCoxeterSystem (n + 1)).reducedWord
      (fun u _ ↦ (permCoxeterSystem _).isReduced_reducedWord u)
      (fun u _ ↦ (permCoxeterSystem _).wordProd_reducedWord u) b
    rw [← hd, IsIdempotentElem.Induction.sum_tmul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    generalize d x = c
    induction c using TensorProduct.inductionOn with
    | tmul r p => exact mackeyInv_mackeyHom_tmul_psi_prod_mul_concat M hij x.property r p w
    | add c c' hc hc' => simp only [map_add, mul_add, IsIdempotentElem.Induction.add_tmul, hc, hc']
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- `Φ` after the inverse piece at a crossing shuffle. -/
private theorem colorRestrictionInclusion_mackeyHom_mackeyInvPiece (hij : i ≠ j)
    {u : Perm (Fin (n + 1 + 1))} (h : IsLastLetterCrossingShuffle n u)
    (c : QuiverHeckeAlgebra P (n + 1) ⊗[k] QuiverHeckeAlgebra P 1) (m : M) :
    colorRestrictionInclusion P (n + 1) i _
        (crossingHom i j M (mackeyInvPiece i j M h.choose c m)) =
      IsIdempotentElem.Induction.tmul (isIdempotentElem_lastColorIdempotent P (n + 1) j)
        (lastColorMap P (n + 1) j).toRingHom (((lastLetterShuffleWord n u).map psi).prod *
          concat P (n + 1) 1 ((lastColorIdempotent P n i ⊗ₜ[k] e fun _ ↦ j) * c)) m := by
  induction c using TensorProduct.inductionOn with
  | tmul r p =>
    have hφ : ((lastColorMap P (n + 1) j).toRingHom (lastColorIdempotent P n i * r)).val =
        blockMap P 0 (n + 1) (n + 1 + 1) (by omega) (lastColorIdempotent P n i * r) *
          lastColorIdempotent P (n + 1) j :=
      val_lastColorMap_apply P (n + 1) j _
    rw [mackeyInvPiece_tmul]
    have hf := colorRestrictionInclusion_colorRestrictionCompColorInductionHom_app_tmul
      (P := P) (n := n) (i := i) (j := j) M
      ((((permCoxeterSystem (n + 1)).reducedWord h.choose).map psi).prod *
        blockMap P n 1 (n + 1) (by omega) p)
      (colorRestrictionMk (lastColorIdempotent P n i • r • m)
        (by rw [smul_smul, (isIdempotentElem_lastColorIdempotent P n i).eq]))
    -- Present the public tensor formula on the explicit induction carriers used by the inverse.
    change colorRestrictionInclusion P (n + 1) i (inducedModule j M)
      (crossingHom i j M _) = _ at hf
    rw [hf, colorRestrictionInclusion_colorRestrictionMk,
      ← mul_smul, IsIdempotentElem.Induction.tmul_smul, hφ,
      blockMap_mul_lastColorIdempotent_mul_psi_mul_blockMap hij, psi_prod_lastLetterShuffleWord n h]
  | add c c' hc hc' =>
    simp only [map_add, add_apply, mul_add, hc, hc', IsIdempotentElem.Induction.add_tmul]

open scoped Classical in
/-- **`Φ ∘ Ψ = id`.** -/
private theorem mackeyHom_mackeyInv (hij : i ≠ j)
    (y : (colorRestrictionFunctor P (n + 1) i).obj (inducedModule j M)) :
    crossingHom i j M (mackeyInv i j M y) = y := by
  ext
  suffices h : ∀ w : (inducedModule j M), colorRestrictionInclusion P (n + 1) i _
      (crossingHom i j M (mackeyInvTensor i j M w)) = lastColorIdempotent P (n + 1) i • w by
    rw [mackeyInv, AddMonoidHom.comp_apply, h, lastColorIdempotent_smul_colorRestrictionInclusion]
  intro w
  induction w using IsIdempotentElem.Induction.induction_on with
  | tmul c m =>
    set z := lastColorIdempotent P (n + 1) i * (c * lastColorIdempotent P (n + 1) j) with hz
    have hl : lastColorIdempotent P (n + 1) i * z = z := by
      rw [hz, ← mul_assoc, (isIdempotentElem_lastColorIdempotent P (n + 1) i).eq]
    have hr : z * lastColorIdempotent P (n + 1) j = z := by
      rw [hz, mul_assoc, mul_assoc, (isIdempotentElem_lastColorIdempotent P (n + 1) j).eq]
    rw [mackeyInvTensor_tmul, mackeyInvBilin_apply, IsIdempotentElem.InductionBimodule.val_mk,
      map_sum, map_sum, IsIdempotentElem.Induction.smul_tmul,
      ← IsIdempotentElem.Induction.tmul_mul_self, mul_assoc, ← hz]
    conv_rhs => rw [eq_sum_mackeyCoords z, IsIdempotentElem.Induction.sum_tmul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    obtain ⟨hcross, hzero⟩ := mackeyCoords_of_mem_corner hij hl hr u
    by_cases h : IsLastLetterCrossingShuffle n u.val
    · rw [mackeyInvSummand, dite_eq_left_of_eq_true (eq_true h),
        colorRestrictionInclusion_mackeyHom_mackeyInvPiece M hij h, hcross h]
    · rw [mackeyInvSummand, dite_eq_right_of_eq_false (eq_false h), hzero h]
      simp only [zero_apply, map_zero, mul_zero, IsIdempotentElem.Induction.zero_tmul]
  | add w w' hw hw' => rw [map_add, map_add, map_add, hw, hw', smul_add]

end Inverse

variable (i j) in
/-- The Mackey map and its inverse, as a linear equivalence `FⱼEᵢM ≃ EᵢFⱼM`. -/
private def mackeyEquiv (hij : i ≠ j) :
    IsIdempotentElem.Induction (isIdempotentElem_lastColorIdempotent P n j)
        (lastColorMap P n j).toRingHom ((colorRestrictionFunctor P n i).obj M) ≃ₗ[
          QuiverHeckeAlgebra P (n + 1)]
      (colorRestrictionFunctor P (n + 1) i).obj (inducedModule j M) :=
  { crossingHom i j M with
    invFun := mackeyInv i j M
    left_inv := mackeyInv_mackeyHom M hij
    right_inv := mackeyHom_mackeyInv M hij }

/-! ### The Mackey isomorphism -/

variable (P n i j) in
/-- **The Mackey isomorphism for distinct colours.** For `i ≠ j` and every `Rₙ₊₁`-module `M`,
`FⱼEᵢM ≅ EᵢFⱼM`: the map `Rₙ₊₁ e(n, j) ⊗_{Rₙ} e(n, i)M → e(n + 1, i)(Rₙ₊₂ e(n + 1, j) ⊗_{Rₙ₊₁} M)`,
`b ⊗ v ↦ b e(n + 1, i) ψₙ ⊗ v`, crossing the new strand of colour `j` with the last strand of
colour `i`, is bijective, naturally in `M`. -/
def colorRestrictionCompColorInductionIso (hij : i ≠ j) :
    colorRestrictionFunctor.{u₁, u₂, v} P n i ⋙ colorInductionFunctor P n j ≅
      colorInductionFunctor.{u₁, u₂, v} P (n + 1) j ⋙ colorRestrictionFunctor P (n + 1) i :=
  NatIso.ofComponents
    (fun M ↦ (mackeyEquiv (M := M) i j hij).toModuleIso)
    (fun f ↦ (colorRestrictionCompColorInductionHom P n i j).naturality f)

/-- For distinct colours the crossing is the forward map of the Mackey isomorphism. -/
theorem colorRestrictionCompColorInductionIso_hom (hij : i ≠ j) :
    (colorRestrictionCompColorInductionIso P n i j hij).hom =
      colorRestrictionCompColorInductionHom P n i j := by
  rfl

/-- **The Mackey isomorphism on pure tensors.** `b ⊗ v ↦ b e(n + 1, i) ψₙ ⊗ v`, where `b ∈ Rₙ₊₁` is
placed on the first `n + 1` strands of `Rₙ₊₂`. -/
@[simp↓]
theorem colorRestrictionInclusion_colorRestrictionCompColorInductionIso_hom_app_tmul
    (hij : i ≠ j)
    (M : ModuleCat.{v} (QuiverHeckeAlgebra P (n + 1))) (b : QuiverHeckeAlgebra P (n + 1))
    (v : (colorRestrictionFunctor P n i).obj M) :
    colorRestrictionInclusion P (n + 1) i ((colorInductionFunctor P (n + 1) j).obj M)
        (((colorRestrictionCompColorInductionIso P n i j hij).hom.app M).hom
          (IsIdempotentElem.Induction.tmul (isIdempotentElem_lastColorIdempotent P n j)
            (lastColorMap P n j).toRingHom b v)) =
      IsIdempotentElem.Induction.tmul (isIdempotentElem_lastColorIdempotent P (n + 1) j)
        (lastColorMap P (n + 1) j).toRingHom
        (blockMap P 0 (n + 1) (n + 1 + 1) (by omega) b *
          (lastColorIdempotent P (n + 1) i * psi ⟨n, by omega⟩))
        (colorRestrictionInclusion P n i M v) := by
  rw [colorRestrictionCompColorInductionIso_hom]
  exact colorRestrictionInclusion_colorRestrictionCompColorInductionHom_app_tmul M b v

end Mackey

end TauCeti.KLR.QuiverHeckeAlgebra
