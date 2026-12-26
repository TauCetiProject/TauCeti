/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Modules
public import TauCeti.RepresentationTheory.KLR.Concatenation.Spanning
import TauCeti.Algebra.BigOperators.Finset.OrderedProd
import TauCeti.Algebra.BigOperators.Group.List
import TauCeti.Data.Finset.Sort
import TauCeti.RepresentationTheory.KLR.NatGenerators
import TauCeti.Data.List.TakeDrop

/-!
# The differential of the cyclotomic induction resolution

On `n + 1` strands, let `K₁` and `K₀` be the partial cyclotomic quotients with the cyclotomic
relations imposed on the last `n` strands and on the first `n` strands respectively. Right
multiplication by `a^Λ(y₁) ψ₁ ψ₂ ⋯ ψₙ`, where `a^Λ(y₁) = ∑ᵢ y₁ ^ Λ(i₁) e(i)` is the sum of the
cyclotomic generators, descends to a left module map `K₁ → K₀`. The crossing word carries the
first strand to the last one, so it intertwines the right actions of the cyclotomic algebra
`R^Λₙ` on the two blocks, and it intertwines right multiplication by the first-strand algebra on
`K₁` with right multiplication by the last-strand algebra on `K₀`. Neither statement holds
exactly in the quiver Hecke algebra: the dot–crossing and braid relations produce correction
terms. Each correction carries the cyclotomic factor on a strand of the initial block, so it lies
in the relations of `K₀`.

The cokernel of this differential is the cyclotomic quotient `R^Λₙ₊₁`: the image of the
differential is the kernel of the projection `K₀ → R^Λₙ₊₁`. The proof writes an element of
`Rₙ₊₁` as a sum of shuffle crossings times the image of `Rₙ ⊗ R₁`. The cyclotomic factor commutes
with every shuffle except the one moving the last strand to the front, whose crossing word is
`ψ₁ ⋯ ψₙ`.

Everything holds over every commutative coefficient ring and for all parameters. The fixed-content
summands of these modules and maps are Kang–Kashiwara's presentation `K₁ → K₀ → F → 0` of the
cyclotomic induction module.

## Main results

* `TauCeti.KLR.QuiverHeckeAlgebra.crossingPrefix`: the prefixes `ψ₁ ⋯ ψᵣ` of the crossing word.
* `TauCeti.KLR.QuiverHeckeAlgebra.blockMap_shift_mul_sub_mul_blockMap_mem`: the element
  `a^Λ(y₁) ψ₁ ⋯ ψₙ` intertwines the two placements of `Rₙ` modulo the initial-block relations.
* `TauCeti.KLR.QuiverHeckeAlgebra.exists_cyclotomicFactor_mul_eq_add`: modulo the initial-block
  relations, `a^Λ(y₁) b` is `a^Λ(y₁) ψ₁ ⋯ ψₙ` times an element of the image of `Rₙ ⊗ R₁`.
* `TauCeti.KLR.BlockCyclotomicModule.resolutionDifferential`: the differential `K₁ → K₀`.
* `TauCeti.KLR.BlockCyclotomicModule.resolutionDifferential_op_smul`: it is linear for the right
  actions of `R^Λₙ`.
* `TauCeti.KLR.BlockCyclotomicModule.resolutionDifferential_disjointBlockRight`: it intertwines
  right multiplication by `R₁` on the first strand of `K₁` and on the last strand of `K₀`.
* `TauCeti.KLR.BlockCyclotomicModule.range_resolutionDifferential`: its image is the kernel of
  the projection `K₀ → R^Λₙ₊₁`.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.3: the presenting modules (4.11) and the map `P`
  between them.
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

open BraidGroup

open Finset (Ico)

open scoped TensorProduct

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {Λ : I → ℕ} {n : ℕ}

section Word

variable (P n) in
/-- The crossing word `ψ₁ ψ₂ ⋯ ψₙ` on `n + 1` strands. Reading products from top to bottom, it
carries the strand at the first position to the last position. -/
def resolutionCrossingWord : QuiverHeckeAlgebra P (n + 1) :=
  ((List.finRange (n + 1 - 1)).map psi).prod

variable (P n) in
/-- Unfolds the crossing word to its defining product. -/
theorem resolutionCrossingWord_def :
    resolutionCrossingWord P n = ((List.finRange (n + 1 - 1)).map psi).prod := (rfl)

variable (P) in
/-- The crossing word on a single strand is the identity. -/
@[simp]
theorem resolutionCrossingWord_zero : resolutionCrossingWord P 0 = 1 := by
  simp [resolutionCrossingWord_def]

/-- The product `ψ₁ ⋯ ψᵣ` of the first `r` crossings on `n + 1` strands: the first `r` letters
of the crossing word. -/
def crossingPrefix (P : Parameters A k) (n r : ℕ) : QuiverHeckeAlgebra P (n + 1) :=
  (((List.finRange (n + 1 - 1)).take r).map psi).prod

variable (P n) in
/-- Unfolds the crossing prefix to its defining product. -/
theorem crossingPrefix_def (r : ℕ) :
    crossingPrefix P n r = (((List.finRange (n + 1 - 1)).take r).map psi).prod := (rfl)

/-- A crossing prefix at least as long as the crossing word is the whole crossing word. -/
theorem crossingPrefix_of_le (r : ℕ) (hr : n ≤ r) :
    crossingPrefix P n r = resolutionCrossingWord P n := by
  rw [crossingPrefix, resolutionCrossingWord, List.take_of_length_le (by simp; omega)]

/-- The crossing word after its first `r` letters is the product `ψᵣ₊₁ ⋯ ψₙ`. -/
private theorem orderedProd_crossingAt_eq_prod_map_drop (r : ℕ) :
    orderedProd (crossingAt P n) (Ico r n) =
      (((List.finRange (n + 1 - 1)).drop r).map psi).prod := by
  have hr : (List.range (n + 1 - 1)).drop r = List.range' r (n - r) := by
    rw [List.range_eq_range', List.drop_range']
    simp
  rw [orderedProd_def, Nat.sort_Ico, ← hr, ← List.map_coe_finRange_eq_range, List.map_drop,
    List.map_map, ← List.map_drop]
  congr 1
  apply List.map_congr_left
  intro j _
  exact crossingAt_of_lt P (Nat.lt_of_lt_of_le j.isLt (by omega))

private theorem crossingPrefix_mul_orderedProd (r : ℕ) :
    crossingPrefix P n r * orderedProd (crossingAt P n) (Ico r n) =
      resolutionCrossingWord P n := by
  rw [orderedProd_crossingAt_eq_prod_map_drop, resolutionCrossingWord, crossingPrefix]
  exact List.prod_map_take_mul_prod_map_drop _ _ _

/-- Adding a letter to the crossing prefix multiplies it by the next crossing on the right. -/
theorem crossingPrefix_succ (r : ℕ) (hr : r < n) :
    crossingPrefix P n (r + 1) = crossingPrefix P n r * psi ⟨r, by omega⟩ := by
  rw [crossingPrefix, crossingPrefix, List.take_add_one, List.getElem?_eq_getElem (by simp; omega),
    Option.toList_some, List.map_append, List.prod_append, List.map_singleton,
    List.prod_singleton, List.getElem_finRange, Fin.cast_mk]

/-- The empty crossing prefix is the identity. -/
@[simp]
theorem crossingPrefix_zero : crossingPrefix P n 0 = 1 := by
  simp [crossingPrefix]

/-- The crossing prefix of full length is the crossing word. -/
@[simp]
theorem crossingPrefix_self : crossingPrefix P n n = resolutionCrossingWord P n :=
  crossingPrefix_of_le n le_rfl

private theorem orderedProd_crossingAt_Ico_zero :
    orderedProd (crossingAt P n) (Ico 0 n) = resolutionCrossingWord P n := by
  rw [← crossingPrefix_mul_orderedProd 0, crossingPrefix_zero, one_mul]

/-- A dot to the right of the crossing prefix commutes with it. -/
theorem commute_y_crossingPrefix (r : ℕ) (s : Fin (n + 1)) (hs : r < (s : ℕ)) :
    Commute (y s) (crossingPrefix P n r) :=
  commute_psi_prod fun j hj ↦ by
    have := List.val_lt_of_mem_take_finRange hj
    exact (commute_psi_y j s (by omega) (by omega)).symm

private theorem commute_y_orderedProd (r : ℕ) (s : Fin (n + 1)) (hs : (s : ℕ) < r) :
    Commute (y s) (orderedProd (crossingAt P n) (Ico r n)) :=
  commute_orderedProd fun j hj ↦ by
    obtain ⟨hrj, hjn⟩ := Finset.mem_Ico.1 hj
    rw [crossingAt_of_lt P hjn]
    exact (commute_psi_y _ s (by simp; omega) (by simp; omega)).symm

/-- A crossing to the right of the crossing prefix commutes with it. -/
theorem commute_psi_crossingPrefix (r : ℕ) (s : Fin (n + 1 - 1)) (hs : r < (s : ℕ)) :
    Commute (psi s) (crossingPrefix P n r) :=
  commute_psi_prod fun j hj ↦ by
    have := List.val_lt_of_mem_take_finRange hj
    exact commute_psi (.inr (by omega))

private theorem commute_psi_orderedProd (r : ℕ) (s : Fin (n + 1 - 1)) (hs : (s : ℕ) + 2 ≤ r) :
    Commute (psi s) (orderedProd (crossingAt P n) (Ico r n)) :=
  commute_orderedProd fun j hj ↦ by
    obtain ⟨hrj, hjn⟩ := Finset.mem_Ico.1 hj
    rw [crossingAt_of_lt P hjn]
    exact commute_psi (.inl (by simp; omega))

private theorem commute_crossingPrefix_orderedProd (r t : ℕ) (hrt : r + 1 ≤ t) :
    Commute (crossingPrefix P n r) (orderedProd (crossingAt P n) (Ico t n)) :=
  Commute.list_prod_left _ _ fun _ hz ↦ by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz
    have := List.val_lt_of_mem_take_finRange hj
    exact (commute_psi_orderedProd t j (by omega))

private theorem commute_cyclotomicFactor_orderedProd (r : ℕ) (hr : 0 < r) :
    Commute (cyclotomicFactor P Λ n) (orderedProd (crossingAt P n) (Ico r n)) :=
  commute_orderedProd fun j hj ↦ by
    obtain ⟨hrj, hjn⟩ := Finset.mem_Ico.1 hj
    rw [crossingAt_of_lt P hjn]
    exact commute_cyclotomicFactor_psi _ (by simp; omega)

private theorem crossingPrefix_mem_range_concat (r : ℕ) (hr : r < n) :
    crossingPrefix P n r ∈ (concat P n 1).range :=
  Subalgebra.list_prod_mem _ fun _ hz ↦ by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz
    have := List.val_lt_of_mem_take_finRange hj
    exact psi_mem_range_concat (mem_blockParabolicSet.mpr (.inl (by omega)))

end Word

section Transport

/-- A sequence idempotent moves through the crossing word with its colours rotated: the colour
at the first position of the top becomes the colour at the last position of the bottom. -/
theorem e_mul_resolutionCrossingWord (i : Fin (n + 1) → I) :
    e i * resolutionCrossingWord P n = resolutionCrossingWord P n * e (i ∘ finRotate (n + 1)) := by
  have hs : (fun r : Fin (n + 1 - 1) ↦
      Equiv.swap (⟨r, by omega⟩ : Fin (n + 1)) ⟨r + 1, by omega⟩) = transposition :=
    funext fun r ↦ by
      rw [transposition_eq_swap]
      exact congrArg₂ Equiv.swap (Fin.ext (by simp)) (Fin.ext (by simp))
  rw [resolutionCrossingWord, e_mul_psi_prod, hs, ← permCoxeterSystem_wordProd,
    permCoxeterSystem_wordProd_finRange]

private theorem e_mul_orderedProd (r : ℕ) (i : Fin (n + 1) → I) :
    ∃ j, e i * orderedProd (crossingAt P n) (Ico r n) =
      orderedProd (crossingAt P n) (Ico r n) * e j := by
  rw [orderedProd_crossingAt_eq_prod_map_drop]
  exact ⟨_, e_mul_psi_prod _ i⟩

private theorem exists_diagonal_mul_orderedProd (r : ℕ) (f : (Fin (n + 1) → I) → k) :
    ∃ g, diagonal f * orderedProd (crossingAt P n) (Ico r n) =
      orderedProd (crossingAt P n) (Ico r n) * diagonal g := by
  rw [orderedProd_crossingAt_eq_prod_map_drop]
  exact ⟨_, diagonal_mul_psi_prod f _⟩

/-- Block idempotents move through the crossing word when the rotation matches the blocks. -/
theorem blockMap_e_mul_resolutionCrossingWord {a b l : ℕ} (ha : a + l ≤ n + 1)
    (hb : b + l ≤ n + 1) (i : Fin l → I)
    (hab : ∀ r : Fin l, finRotate (n + 1) ⟨b + r, by omega⟩ = ⟨a + r, by omega⟩) :
    blockMap P a l (n + 1) ha (e i) * resolutionCrossingWord P n =
      resolutionCrossingWord P n * blockMap P b l (n + 1) hb (e i) := by
  refine eq_of_forall_e_mul_eq fun j ↦ ?_
  rw [← mul_assoc, e_mul_blockMap_e, ← mul_assoc, e_mul_resolutionCrossingWord, mul_assoc,
    e_mul_blockMap_e]
  have hj : (fun r : Fin l ↦ (j ∘ finRotate (n + 1)) ⟨b + r, by omega⟩) =
      fun r : Fin l ↦ j ⟨a + r, by omega⟩ := funext fun r ↦ by
    simp only [Function.comp_apply, hab r]
  rw [hj]
  split_ifs <;> simp [e_mul_resolutionCrossingWord]

/-- The first-strand idempotent moves through the crossing word to the last strand. -/
theorem blockMap_first_e_mul_resolutionCrossingWord (i : Fin 1 → I) :
    blockMap P 0 1 (n + 1) (by omega) (e i) * resolutionCrossingWord P n =
      resolutionCrossingWord P n * blockMap P n 1 (n + 1) (by omega) (e i) :=
  blockMap_e_mul_resolutionCrossingWord (by omega) (by omega) i fun r ↦ by
    rw [Fin.fin_one_eq_zero r]
    exact finRotate_last'

open MulOpposite in
/-- The last-strand idempotent moves through the reflected crossing word to the first strand. -/
theorem blockMap_last_e_mul_reflect_resolutionCrossingWord (i : Fin 1 → I) :
    blockMap P n 1 (n + 1) (by omega) (e i) *
        unop (reverseOpEquiv P (n + 1) (resolutionCrossingWord P n)) =
      unop (reverseOpEquiv P (n + 1) (resolutionCrossingWord P n)) *
        blockMap P 0 1 (n + 1) (by omega) (e i) := by
  simpa using (congrArg (fun t ↦ unop (reverseOpEquiv P (n + 1) t))
    (blockMap_first_e_mul_resolutionCrossingWord (P := P) (n := n) i)).symm

end Transport

section Relations

/-- The cyclotomic factor times an element commuting with it times an element of the image of
concatenation is an initial-block relation. -/
private theorem cyclotomicFactor_mul_mul_mem (hn : 0 < n) {u v : QuiverHeckeAlgebra P (n + 1)}
    (hu : Commute (cyclotomicFactor P Λ n) u) (hv : v ∈ (concat P n 1).range) :
    cyclotomicFactor P Λ n * (u * v) ∈
      blockCyclotomicRelations P Λ 0 n (n + 1) (by omega) := by
  obtain ⟨x, rfl⟩ := hv
  rw [← mul_assoc, hu.eq, mul_assoc]
  exact Submodule.smul_mem _ u (mul_concat_mem_blockCyclotomicRelations
    (cyclotomicFactor_mem_blockCyclotomicRelations P Λ hn) x)

/-- The correction term of moving a dot through the crossing word. -/
private theorem cyclotomicFactor_mul_crossingPrefix_mul_sameColorIdempotent_mem (r : ℕ)
    (hr : r < n) :
    cyclotomicFactor P Λ n * (crossingPrefix P n r * sameColorIdempotent P ⟨r, by omega⟩ *
      orderedProd (crossingAt P n) (Ico (r + 1) n)) ∈
        blockCyclotomicRelations P Λ 0 n (n + 1) (by omega) := by
  obtain ⟨g, hg⟩ := exists_diagonal_mul_orderedProd (P := P) (n := n) (r + 1)
    (fun i ↦ if i ⟨r, by omega⟩ = i ⟨r + 1, by omega⟩ then 1 else 0)
  rw [sameColorIdempotent_eq_diagonal, mul_assoc (crossingPrefix P n r), hg,
    ← mul_assoc (crossingPrefix P n r), (commute_crossingPrefix_orderedProd r (r + 1) le_rfl).eq,
    mul_assoc]
  exact cyclotomicFactor_mul_mul_mem (by omega) (commute_cyclotomicFactor_orderedProd _ (by omega))
    (mul_mem (crossingPrefix_mem_range_concat r hr) (diagonal_mem_range_concat g))

/-- Moving a dot of the shifted block through the crossing word. -/
private theorem y_succ_mul_resolutionCrossingWord (r : ℕ) (hr : r < n) :
    y ⟨r + 1, by omega⟩ * resolutionCrossingWord P n =
      resolutionCrossingWord P n * y ⟨r, by omega⟩ +
        crossingPrefix P n r * sameColorIdempotent P ⟨r, by omega⟩ *
          orderedProd (crossingAt P n) (Ico (r + 1) n) := by
  have h := y_succ_mul_psi (P := P) (n := n + 1) ⟨r, by omega⟩
  dsimp only at h
  have hU := (commute_y_crossingPrefix (P := P) (n := n) r ⟨r + 1, by omega⟩ (by simp)).eq
  have hV := (commute_y_orderedProd (P := P) (n := n) (r + 1) ⟨r, by omega⟩ (by simp)).eq
  rw [← crossingPrefix_mul_orderedProd r, orderedProd_Ico_of_lt _ hr, crossingAt_of_lt P hr]
  calc y ⟨r + 1, by omega⟩ * (crossingPrefix P n r * (psi ⟨r, by omega⟩ *
        orderedProd (crossingAt P n) (Ico (r + 1) n)))
      = crossingPrefix P n r * (y ⟨r + 1, by omega⟩ * psi ⟨r, by omega⟩) *
          orderedProd (crossingAt P n) (Ico (r + 1) n) := by
        rw [← mul_assoc, hU]
        simp only [mul_assoc]
    _ = _ := by
        rw [h, mul_add, add_mul]
        congr 1
        rw [mul_assoc, mul_assoc, hV]
        simp only [mul_assoc]

/-- Consecutive positions of a dot along the crossing word differ by a correction term. -/
private theorem crossingPrefix_mul_y_mul_orderedProd_sub (r : ℕ) (hr : r < n) :
    crossingPrefix P n (r + 1) * y ⟨r + 1, by omega⟩ *
          orderedProd (crossingAt P n) (Ico (r + 1) n) -
        crossingPrefix P n r * y ⟨r, by omega⟩ * orderedProd (crossingAt P n) (Ico r n) =
      crossingPrefix P n r * sameColorIdempotent P ⟨r, by omega⟩ *
        orderedProd (crossingAt P n) (Ico (r + 1) n) := by
  have h := y_mul_psi_eq_sub (P := P) (n := n + 1) ⟨r, by omega⟩
  dsimp only at h
  have hassoc : crossingPrefix P n r * y ⟨r, by omega⟩ *
      (psi ⟨r, by omega⟩ * orderedProd (crossingAt P n) (Ico (r + 1) n)) =
      crossingPrefix P n r * (y ⟨r, by omega⟩ * psi ⟨r, by omega⟩) *
        orderedProd (crossingAt P n) (Ico (r + 1) n) := by
    simp only [mul_assoc]
  rw [crossingPrefix_succ r hr, orderedProd_Ico_of_lt _ hr,
    crossingAt_of_lt P hr, hassoc, h]
  noncomm_ring

/-- Moving the first dot through the crossing word to the last strand. -/
private theorem cyclotomicFactor_mul_sub_mem :
    cyclotomicFactor P Λ n * (resolutionCrossingWord P n * y (Fin.last n) -
      y 0 * resolutionCrossingWord P n) ∈
        blockCyclotomicRelations P Λ 0 n (n + 1) (by omega) := by
  have key : ∀ r (hr : r ≤ n), cyclotomicFactor P Λ n *
      (crossingPrefix P n r * y ⟨r, by omega⟩ * orderedProd (crossingAt P n) (Ico r n) -
        crossingPrefix P n 0 * y 0 * orderedProd (crossingAt P n) (Ico 0 n)) ∈
          blockCyclotomicRelations P Λ 0 n (n + 1) (by omega) := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      rw [← sub_add_sub_cancel _ (crossingPrefix P n r * y ⟨r, by omega⟩ *
          orderedProd (crossingAt P n) (Ico r n)),
        crossingPrefix_mul_y_mul_orderedProd_sub r (by omega), mul_add]
      exact add_mem (cyclotomicFactor_mul_crossingPrefix_mul_sameColorIdempotent_mem r (by omega))
        (ih (by omega))
  have h := key n le_rfl
  have hlast : (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (Fin.val_last n).symm
  rwa [crossingPrefix_zero, Finset.Ico_self, orderedProd_empty, one_mul, mul_one,
    crossingPrefix_self, orderedProd_crossingAt_Ico_zero, hlast] at h

/-- Moving a crossing of the shifted block through the crossing word leaves a braid defect. -/
private theorem psi_succ_mul_resolutionCrossingWord_sub (r : ℕ) (hr : r + 1 < n) :
    psi ⟨r + 1, by omega⟩ * resolutionCrossingWord P n -
        resolutionCrossingWord P n * psi ⟨r, by omega⟩ =
      crossingPrefix P n r * ((psi ⟨r + 1, by omega⟩ * psi ⟨r, by omega⟩ * psi ⟨r + 1, by omega⟩ -
        psi ⟨r, by omega⟩ * psi ⟨r + 1, by omega⟩ * psi ⟨r, by omega⟩) *
          orderedProd (crossingAt P n) (Ico (r + 1 + 1) n)) := by
  have hU := (commute_psi_crossingPrefix (P := P) (n := n) r ⟨r + 1, by omega⟩ (by simp)).eq
  have hV := (commute_psi_orderedProd (P := P) (n := n) (r + 1 + 1) ⟨r, by omega⟩ (by simp)).eq
  rw [← crossingPrefix_mul_orderedProd r, orderedProd_Ico_of_lt _ (by omega),
    orderedProd_Ico_of_lt _ hr, crossingAt_of_lt P (by omega), crossingAt_of_lt P hr]
  have h₁ : psi ⟨r + 1, by omega⟩ * (crossingPrefix P n r * (psi ⟨r, by omega⟩ *
      (psi ⟨r + 1, by omega⟩ * orderedProd (crossingAt P n) (Ico (r + 1 + 1) n)))) =
        crossingPrefix P n r * (psi ⟨r + 1, by omega⟩ * psi ⟨r, by omega⟩ * psi ⟨r + 1, by omega⟩ *
          orderedProd (crossingAt P n) (Ico (r + 1 + 1) n)) := by
    rw [← mul_assoc, hU]
    simp only [mul_assoc]
  have h₂ : crossingPrefix P n r * (psi ⟨r, by omega⟩ *
      (psi ⟨r + 1, by omega⟩ * orderedProd (crossingAt P n) (Ico (r + 1 + 1) n))) *
        psi ⟨r, by omega⟩ =
        crossingPrefix P n r * (psi ⟨r, by omega⟩ * psi ⟨r + 1, by omega⟩ * psi ⟨r, by omega⟩ *
          orderedProd (crossingAt P n) (Ico (r + 1 + 1) n)) := by
    simp only [mul_assoc, ← hV]
  rw [h₁, h₂, ← mul_sub, ← sub_mul]

/-- A polynomial in the three dots of a braid defect, between the two halves of the crossing
word, gives an initial-block relation. -/
private theorem cyclotomicFactor_mul_orderedProdEval_mem (r : ℕ) (hr : r + 1 < n)
    (q : MvPolynomial (Fin 3) k) (i : Fin (n + 1) → I) :
    cyclotomicFactor P Λ n * (crossingPrefix P n r *
      (orderedProdEval ![y ⟨r, by omega⟩, y ⟨r + 1 + 1, by omega⟩, y ⟨r + 1, by omega⟩] q *
        e i * orderedProd (crossingAt P n) (Ico (r + 1 + 1) n))) ∈
      blockCyclotomicRelations P Λ 0 n (n + 1) (by omega) := by
  induction q using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, add_mul, add_mul, mul_add, mul_add]
    exact add_mem hp hq
  | monomial d a =>
    obtain ⟨j, hj⟩ := e_mul_orderedProd (P := P) (n := n) (r + 1 + 1) i
    have hU := ((commute_y_crossingPrefix (P := P) (n := n) r ⟨r + 1 + 1, by omega⟩
      (by simp)).pow_left (d 1)).eq
    have hc := ((commute_cyclotomicFactor_y (P := P) (Λ := Λ) (n := n)
      ⟨r + 1 + 1, by omega⟩).pow_right (d 1)).eq
    have hV := (((commute_y_orderedProd (P := P) (n := n) (r + 1 + 1) ⟨r, by omega⟩
      (by simp)).pow_left (d 0)).mul_left ((commute_y_orderedProd (P := P) (n := n) (r + 1 + 1)
        ⟨r + 1, by omega⟩ (by simp)).pow_left (d 2))).eq
    have hy := ((commute_y (P := P) (n := n + 1) ⟨r, by omega⟩ ⟨r + 1 + 1, by omega⟩).pow_pow
      (d 0) (d 1)).eq
    rw [orderedProdEval_monomial]
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
    set Y₀ := y (P := P) (n := n + 1) ⟨r, by omega⟩ ^ d 0
    set Y₁ := y (P := P) (n := n + 1) ⟨r + 1, by omega⟩ ^ d 2
    set Y₂ := y (P := P) (n := n + 1) ⟨r + 1 + 1, by omega⟩ ^ d 1
    set U := crossingPrefix P n r
    set V := orderedProd (crossingAt P n) (Ico (r + 1 + 1) n)
    set c := cyclotomicFactor P Λ n
    have key : c * (U * (a • (Y₀ * (Y₂ * Y₁)) * e i * V)) =
        a • (Y₂ * (c * (V * (U * (Y₀ * Y₁ * e j))))) := by
      calc _ = a • (c * (U * (Y₂ * ((Y₀ * Y₁) * (e i * V))))) := by
            rw [← mul_assoc Y₀ Y₂ Y₁, hy]
            simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
        _ = a • (c * (U * (Y₂ * (V * ((Y₀ * Y₁) * e j))))) := by
            rw [hj, ← mul_assoc (Y₀ * Y₁) V, hV, mul_assoc]
        _ = _ := by
            rw [← mul_assoc U Y₂, ← hU, mul_assoc, ← mul_assoc c Y₂, hc, mul_assoc,
              ← mul_assoc U V, (commute_crossingPrefix_orderedProd r (r + 1 + 1) (by omega)).eq,
              mul_assoc]
    rw [key]
    refine Submodule.smul_of_tower_mem _ a (Submodule.smul_mem _ _ ?_)
    refine cyclotomicFactor_mul_mul_mem (by omega)
      (commute_cyclotomicFactor_orderedProd _ (by omega))
      (mul_mem (crossingPrefix_mem_range_concat r (by omega)) (mul_mem (mul_mem ?_ ?_) ?_))
    · exact pow_mem (y_mem_range_concat _) _
    · exact pow_mem (y_mem_range_concat _) _
    · exact e_mem_range_concat j

/-- The braid defect of moving a crossing through the crossing word is an initial-block
relation after multiplication by the cyclotomic factor. -/
private theorem cyclotomicFactor_mul_braid_mem (r : ℕ) (hr : r + 1 < n) :
    cyclotomicFactor P Λ n * (crossingPrefix P n r *
      ((psi ⟨r + 1, by omega⟩ * psi ⟨r, by omega⟩ * psi ⟨r + 1, by omega⟩ -
        psi ⟨r, by omega⟩ * psi ⟨r + 1, by omega⟩ * psi ⟨r, by omega⟩) *
          orderedProd (crossingAt P n) (Ico (r + 1 + 1) n))) ∈
      blockCyclotomicRelations P Λ 0 n (n + 1) (by omega) := by
  rw [← mul_one (_ - _), ← sum_e (P := P), Finset.mul_sum, Finset.sum_mul, Finset.mul_sum,
    Finset.mul_sum]
  refine sum_mem fun i _ ↦ ?_
  rw [psi_braid (r := ⟨r, by omega⟩) (s := ⟨r + 1, by omega⟩) rfl i]
  split_ifs
  · exact cyclotomicFactor_mul_orderedProdEval_mem r hr _ i
  · simp

end Relations

section Intertwining

/-- Intertwining by `X` modulo the initial-block relations is closed under products, so it is
enough to check it on the generators. -/
private theorem mul_sub_mul_mem_of_generators {l : ℕ}
    (f g : QuiverHeckeAlgebra P l →ₐ[k] QuiverHeckeAlgebra P (n + 1))
    (X : QuiverHeckeAlgebra P (n + 1))
    (hg : ∀ s ∈ blockCyclotomicRelations P Λ 0 n (n + 1) (by omega), ∀ z,
      s * g z ∈ blockCyclotomicRelations P Λ 0 n (n + 1) (by omega))
    (he : ∀ i, f (e i) * X - X * g (e i) ∈ blockCyclotomicRelations P Λ 0 n (n + 1) (by omega))
    (hy : ∀ r, f (y r) * X - X * g (y r) ∈ blockCyclotomicRelations P Λ 0 n (n + 1) (by omega))
    (hpsi : ∀ r,
      f (psi r) * X - X * g (psi r) ∈ blockCyclotomicRelations P Λ 0 n (n + 1) (by omega))
    (z : QuiverHeckeAlgebra P l) :
    f z * X - X * g z ∈ blockCyclotomicRelations P Λ 0 n (n + 1) (by omega) := by
  have hz : z ∈ Algebra.adjoin k
      (Set.range (e (P := P) (n := l)) ∪ Set.range y ∪ Set.range psi) := by
    rw [adjoin_range_e_union_range_y_union_range_psi]
    trivial
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with (⟨i, rfl⟩ | ⟨r, rfl⟩) | ⟨r, rfl⟩
    · exact he i
    · exact hy r
    · exact hpsi r
  | algebraMap a => simp [Algebra.commutes]
  | add a b _ _ ha hb =>
    have hsplit : (f a + f b) * X - X * (g a + g b) =
        (f a * X - X * g a) + (f b * X - X * g b) := by noncomm_ring
    rw [map_add, map_add, hsplit]
    exact add_mem ha hb
  | mul a b _ _ ha hb =>
    have hsplit : f a * f b * X - X * (g a * g b) =
        f a * (f b * X - X * g b) + (f a * X - X * g a) * g b := by noncomm_ring
    rw [map_mul, map_mul, hsplit]
    exact add_mem (Submodule.smul_mem _ _ hb) (hg _ ha b)

variable (P Λ n) in
/-- **The crossing word intertwines the two block placements.** Modulo the relations imposed
on the initial block, right multiplication by `a^Λ(y₁) ψ₁ ⋯ ψₙ` turns the placement of `Rₙ` on
the last `n` strands into its placement on the first `n` strands. -/
theorem blockMap_shift_mul_sub_mul_blockMap_mem (z : QuiverHeckeAlgebra P n) :
    blockMap P 1 n (n + 1) (by omega) z *
        (cyclotomicFactor P Λ n * resolutionCrossingWord P n) -
      cyclotomicFactor P Λ n * resolutionCrossingWord P n * blockMap P 0 n (n + 1) (by omega) z ∈
        blockCyclotomicRelations P Λ 0 n (n + 1) (by omega) := by
  refine mul_sub_mul_mem_of_generators _ _ _
    (fun s hs z ↦ mul_blockMap_mem_blockCyclotomicRelations P Λ 0 n (n + 1) _ hs z)
    (fun i ↦ ?_) (fun r ↦ ?_) (fun r ↦ ?_) z
  · have hW := blockMap_e_mul_resolutionCrossingWord (P := P) (n := n) (a := 1) (b := 0)
      (by omega) (by omega) i fun r ↦ by
        simp only [Nat.zero_add, finRotate_of_lt r.isLt, Nat.add_comm 1]
    rw [← mul_assoc, ← (commute_cyclotomicFactor_blockMap_e _ i).eq, mul_assoc, hW,
      ← mul_assoc, sub_self]
    exact zero_mem _
  · have h₁ : y (P := P) (⟨1 + r, by omega⟩ : Fin (n + 1)) = y ⟨(r : ℕ) + 1, by omega⟩ :=
      congrArg y (Fin.ext (Nat.add_comm _ _))
    have h₀ : y (P := P) (⟨0 + r, by omega⟩ : Fin (n + 1)) = y ⟨r, by omega⟩ :=
      congrArg y (Fin.ext (Nat.zero_add _))
    rw [blockMap_y, blockMap_y, h₁, h₀, ← mul_assoc, ← (commute_cyclotomicFactor_y _).eq,
      mul_assoc, mul_assoc, ← mul_sub, y_succ_mul_resolutionCrossingWord r r.isLt,
      add_sub_cancel_left]
    exact cyclotomicFactor_mul_crossingPrefix_mul_sameColorIdempotent_mem r r.isLt
  · have h₁ : psi (P := P) (⟨1 + r, by omega⟩ : Fin (n + 1 - 1)) = psi ⟨(r : ℕ) + 1, by omega⟩ :=
      congrArg psi (Fin.ext (Nat.add_comm _ _))
    have h₀ : psi (P := P) (⟨0 + r, by omega⟩ : Fin (n + 1 - 1)) = psi ⟨r, by omega⟩ :=
      congrArg psi (Fin.ext (Nat.zero_add _))
    rw [blockMap_psi, blockMap_psi, h₁, h₀, ← mul_assoc,
      ← (commute_cyclotomicFactor_psi _ (by simp)).eq, mul_assoc, mul_assoc, ← mul_sub,
      psi_succ_mul_resolutionCrossingWord_sub r (by omega)]
    exact cyclotomicFactor_mul_braid_mem r (by omega)

variable (P Λ n) in
/-- **The crossing word moves the first strand to the last.** Modulo the relations imposed on
the initial block, right multiplication by `a^Λ(y₁) ψ₁ ⋯ ψₙ` turns the placement of `R₁` on the
first strand into its placement on the last strand. -/
theorem blockMap_first_mul_sub_mul_blockMap_last_mem (z : QuiverHeckeAlgebra P 1) :
    blockMap P 0 1 (n + 1) (by omega) z *
        (cyclotomicFactor P Λ n * resolutionCrossingWord P n) -
      cyclotomicFactor P Λ n * resolutionCrossingWord P n * blockMap P n 1 (n + 1) (by omega) z ∈
        blockCyclotomicRelations P Λ 0 n (n + 1) (by omega) := by
  refine mul_sub_mul_mem_of_generators _ _ _
    (fun s hs z ↦ mul_disjoint_blockMap_mem_blockCyclotomicRelations P Λ 0 n (n + 1) _ hs
      (b := n) (l := 1) _ (.inl (by omega)) z)
    (fun i ↦ ?_) (fun r ↦ ?_) (fun r ↦ r.elim0) z
  · have hW := blockMap_e_mul_resolutionCrossingWord (P := P) (n := n) (a := 0) (b := n)
      (by omega) (by omega) i fun r ↦ by
        rw [Fin.fin_one_eq_zero r]
        exact finRotate_last'
    rw [← mul_assoc, ← (commute_cyclotomicFactor_blockMap_e _ i).eq, mul_assoc, hW,
      ← mul_assoc, sub_self]
    exact zero_mem _
  · have h₀ : y (P := P) (⟨0 + r, by omega⟩ : Fin (n + 1)) = y 0 :=
      congrArg y (Fin.ext (by simp))
    have hl : y (P := P) (⟨n + r, by omega⟩ : Fin (n + 1)) = y (Fin.last n) :=
      congrArg y (Fin.ext (by simp))
    rw [blockMap_y, blockMap_y, h₀, hl, ← mul_assoc, ← (commute_cyclotomicFactor_y _).eq,
      mul_assoc, mul_assoc, ← mul_sub, ← neg_sub, mul_neg]
    exact neg_mem cyclotomicFactor_mul_sub_mem

end Intertwining

section Shuffle

variable (Λ) in
/-- **Moving the cyclotomic factor to the last strand.** Modulo the relations imposed on the
initial block, the cyclotomic factor times any element of `Rₙ₊₁` equals `a^Λ(y₁) ψ₁ ⋯ ψₙ` times an
element of the image of `Rₙ ⊗ R₁`. Expand the element over the `(n, 1)`-shuffles: the
cyclotomic factor commutes with every shuffle except the one moving the last strand to the front,
whose crossing word is `ψ₁ ⋯ ψₙ`. -/
theorem exists_cyclotomicFactor_mul_eq_add (b : QuiverHeckeAlgebra P (n + 1)) :
    ∃ l ∈ blockCyclotomicRelations P Λ 0 n (n + 1) (by omega), ∃ c ∈ (concat P n 1).range,
      cyclotomicFactor P Λ n * b = l + cyclotomicFactor P Λ n * resolutionCrossingWord P n * c := by
  classical
  set cs := permCoxeterSystem (n + 1)
  let ω : Equiv.Perm (Fin (n + 1)) → List (Fin (n + 1 - 1)) := fun u ↦
    if u = finRotate (n + 1) then List.finRange (n + 1 - 1)
    else if h : u ∈ cs.parabolic {i | 1 ≤ (i : ℕ) ∧ (i : ℕ) + 1 ≤ n} then
      (cs.exists_isReduced_wordProd_eq_of_mem_parabolic h).choose
    else []
  have hω (u) (hu : cs.IsMinimalCosetRep (blockParabolicSet n 1) u) (hne : u ≠ finRotate (n + 1)) :
      cs.IsReduced (ω u) ∧ (∀ i ∈ ω u, 1 ≤ (i : ℕ) ∧ (i : ℕ) + 1 ≤ n) ∧
        cs.wordProd (ω u) = u := by
    have hJ := (mem_parabolic_of_isMinimalCosetRep_blockParabolicSet hu hne).2
    simp only [ω, hne, ↓reduceIte]
    rw [dite_eq_left_of_eq_true (eq_true hJ)]
    exact (cs.exists_isReduced_wordProd_eq_of_mem_parabolic hJ).choose_spec
  obtain ⟨x, hx⟩ := exists_sum_psi_mul_concat_eq (P := P) (n := n) (m := 1) ω
    (fun u hu ↦ by
      by_cases hne : u = finRotate (n + 1)
      · simpa [ω, hne] using permCoxeterSystem_isReduced_finRange (n := n + 1)
      · exact (hω u hu hne).1)
    (fun u hu ↦ by
      by_cases hne : u = finRotate (n + 1)
      · simpa [ω, hne] using permCoxeterSystem_wordProd_finRange (n := n + 1)
      · exact (hω u hu hne).2.2) b
  rw [← hx, Finset.mul_sum]
  refine Finset.sum_induction _ (fun t ↦ ∃ l ∈ blockCyclotomicRelations P Λ 0 n (n + 1) _,
      ∃ c ∈ (concat P n 1).range, t = l + cyclotomicFactor P Λ n * resolutionCrossingWord P n * c)
    (fun _ _ ⟨l, hl, c, hc, ht⟩ ⟨l', hl', c', hc', ht'⟩ ↦
      ⟨l + l', add_mem hl hl', c + c', add_mem hc hc', by rw [ht, ht', mul_add]; abel⟩)
    ⟨0, zero_mem _, 0, zero_mem _, by simp⟩ fun u _ ↦ ?_
  by_cases hne : u.val = finRotate (n + 1)
  · have hω' : ω u = List.finRange (n + 1 - 1) := by simp [ω, hne]
    refine ⟨0, zero_mem _, _, AlgHom.mem_range_self _ (x u), ?_⟩
    rw [hω', ← resolutionCrossingWord, zero_add, mul_assoc]
  · obtain ⟨-, hJ, -⟩ := hω u u.property hne
    have hn := (mem_parabolic_of_isMinimalCosetRep_blockParabolicSet u.property hne).1
    have hc : Commute (cyclotomicFactor P Λ n) ((ω u).map psi).prod :=
      commute_psi_prod fun j hj ↦ commute_cyclotomicFactor_psi j (hJ j hj).1
    exact ⟨_, cyclotomicFactor_mul_mul_mem hn hc (AlgHom.mem_range_self _ (x u)), 0, zero_mem _,
      by simp⟩

open MulOpposite in
variable (Λ) in
/-- **Moving the cyclotomic factor to the first strand.** Modulo the right ideal generated by
the cyclotomic ideal of the first `n` strands, any element of `Rₙ₊₁` times the cyclotomic factor
equals an element of the image of `Rₙ ⊗ R₁` times `ψₙ ⋯ ψ₁ a^Λ(y₁)`, where `ψₙ ⋯ ψ₁` is the
reflection of the crossing word `ψ₁ ⋯ ψₙ`. -/
theorem exists_mul_cyclotomicFactor_eq_add (b : QuiverHeckeAlgebra P (n + 1)) :
    ∃ r ∈ blockCyclotomicRightRelations P Λ 0 n (n + 1) (by omega), ∃ c ∈ (concat P n 1).range,
      b * cyclotomicFactor P Λ n =
        r + c * unop (reverseOpEquiv P (n + 1) (resolutionCrossingWord P n)) *
          cyclotomicFactor P Λ n := by
  obtain ⟨l, hl, c, hc, hb⟩ :=
    exists_cyclotomicFactor_mul_eq_add Λ (unop (reverseOpEquiv P (n + 1) b))
  refine ⟨_, unop_reverseOpEquiv_mem_blockCyclotomicRightRelations hl, _,
    unop_reverseOpEquiv_mem_range_concat hc, ?_⟩
  simpa [mul_assoc] using congrArg (fun t ↦ unop (reverseOpEquiv P (n + 1) t)) hb

end Shuffle

end TauCeti.KLR.QuiverHeckeAlgebra

namespace TauCeti.KLR.BlockCyclotomicModule

open QuiverHeckeAlgebra

open scoped TensorProduct

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ) (n : ℕ)

/-- The differential `K₁ → K₀` of the cyclotomic induction resolution on `n + 1` strands: right
multiplication by `a^Λ(y₁) ψ₁ ⋯ ψₙ`, from the module with the cyclotomic relations on the last
`n` strands to the module with the cyclotomic relations on the first `n` strands. -/
def resolutionDifferential :
    BlockCyclotomicModule P Λ 1 n (n + 1) (by omega) →ₗ[QuiverHeckeAlgebra P (n + 1)]
      BlockCyclotomicModule P Λ 0 n (n + 1) (by omega) :=
  lift P Λ 1 n (n + 1) _ ((mk P Λ 0 n (n + 1) _).comp
    (LinearMap.mulRight _ (cyclotomicFactor P Λ n * resolutionCrossingWord P n))) fun z hz ↦ by
    rw [LinearMap.comp_apply, LinearMap.mulRight_apply, mk_eq_zero_iff,
      ← sub_add_cancel (blockMap P 1 n (n + 1) _ z * _)
        (cyclotomicFactor P Λ n * resolutionCrossingWord P n *
          blockMap P 0 n (n + 1) (by omega) z)]
    exact add_mem (blockMap_shift_mul_sub_mul_blockMap_mem P Λ n z)
      (Submodule.smul_mem _ _ (blockMap_mem_blockCyclotomicRelations P Λ 0 n (n + 1) _ hz))

/-- The differential is right multiplication by `a^Λ(y₁) ψ₁ ⋯ ψₙ` on representatives. -/
@[simp]
theorem resolutionDifferential_mk (x : QuiverHeckeAlgebra P (n + 1)) :
    resolutionDifferential P Λ n (mk P Λ 1 n (n + 1) (by omega) x) =
      mk P Λ 0 n (n + 1) (by omega) (x * (cyclotomicFactor P Λ n * resolutionCrossingWord P n)) :=
  lift_mk _ _ _ _ _ _ _ _ x

/-- The differential is linear for the right actions of the cyclotomic algebra `R^Λₙ`, placed on
the last `n` strands of the source and on the first `n` strands of the target. -/
theorem resolutionDifferential_op_smul (z : (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ)
    (v : BlockCyclotomicModule P Λ 1 n (n + 1) (by omega)) :
    resolutionDifferential P Λ n (z • v) = z • resolutionDifferential P Λ n v := by
  obtain ⟨w, hw⟩ := CyclotomicQuiverHeckeAlgebra.mkAlgHom_surjective z.unop
  obtain ⟨x, rfl⟩ := mk_surjective P Λ 1 n (n + 1) _ v
  rw [← MulOpposite.op_unop z, ← hw, op_mkAlgHom_smul_mk, resolutionDifferential_mk,
    resolutionDifferential_mk, op_mkAlgHom_smul_mk, mk_eq_mk_iff, mul_assoc x, mul_assoc x,
    ← mul_sub]
  exact Submodule.smul_mem _ x (blockMap_shift_mul_sub_mul_blockMap_mem P Λ n w)

/-- The differential intertwines right multiplication by `R₁` on the first strand of the source
with right multiplication by `R₁` on the last strand of the target. In particular it intertwines
the actions of the extra dot variable on the two presenting modules. -/
theorem resolutionDifferential_disjointBlockRight (z : QuiverHeckeAlgebra P 1)
    (v : BlockCyclotomicModule P Λ 1 n (n + 1) (by omega)) :
    resolutionDifferential P Λ n (disjointBlockRight P Λ 1 n (n + 1) (by omega) (b := 0)
        (l := 1) (by omega) (.inr (by omega)) z v) =
      disjointBlockRight P Λ 0 n (n + 1) (by omega) (b := n) (l := 1) (by omega)
        (.inl (by omega)) z (resolutionDifferential P Λ n v) := by
  obtain ⟨x, rfl⟩ := mk_surjective P Λ 1 n (n + 1) _ v
  rw [disjointBlockRight_mk, resolutionDifferential_mk, resolutionDifferential_mk,
    disjointBlockRight_mk, mk_eq_mk_iff, mul_assoc x, mul_assoc x, ← mul_sub]
  exact Submodule.smul_mem _ x (blockMap_first_mul_sub_mul_blockMap_last_mem P Λ n z)

/-- The differential followed by the projection to the cyclotomic quotient is zero. -/
@[simp]
theorem toCyclotomic_resolutionDifferential
    (v : BlockCyclotomicModule P Λ 1 n (n + 1) (by omega)) :
    toCyclotomic P Λ (n := n) (m := n + 1) (by omega) (resolutionDifferential P Λ n v) = 0 := by
  obtain ⟨x, rfl⟩ := mk_surjective P Λ 1 n (n + 1) _ v
  rw [resolutionDifferential_mk, toCyclotomic_mk, map_mul, map_mul,
    (CyclotomicQuiverHeckeAlgebra.mkAlgHom_eq_zero_iff _).mpr
      (cyclotomicFactor_mem_cyclotomicIdeal P Λ n), zero_mul, mul_zero]

/-- The class of `a^Λ(y₁) ψ₁ ⋯ ψₙ` times an element of the image of concatenation lies in the
image of the differential. -/
private theorem mk_mul_concat_mem_range (x : QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P 1) :
    mk P Λ 0 n (n + 1) _
        (cyclotomicFactor P Λ n * resolutionCrossingWord P n * concat P n 1 x) ∈
      LinearMap.range (resolutionDifferential P Λ n) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    set X := cyclotomicFactor P Λ n * resolutionCrossingWord P n
    refine ⟨mk P Λ 1 n (n + 1) (by omega)
      (blockMap P 1 n (n + 1) (by omega) a * blockMap P 0 1 (n + 1) (by omega) b), ?_⟩
    have hsplit :
        blockMap P 1 n (n + 1) (by omega) a * blockMap P 0 1 (n + 1) (by omega) b * X -
          X * (blockMap P 0 n (n + 1) (by omega) a * blockMap P n 1 (n + 1) (by omega) b) =
        blockMap P 1 n (n + 1) (by omega) a * (blockMap P 0 1 (n + 1) (by omega) b * X -
          X * blockMap P n 1 (n + 1) (by omega) b) + (blockMap P 1 n (n + 1) (by omega) a * X -
            X * blockMap P 0 n (n + 1) (by omega) a) * blockMap P n 1 (n + 1) (by omega) b := by
      noncomm_ring
    rw [resolutionDifferential_mk, concat_tmul, mk_eq_mk_iff, hsplit]
    exact add_mem (Submodule.smul_mem _ _ (blockMap_first_mul_sub_mul_blockMap_last_mem P Λ n b))
      (mul_disjoint_blockMap_mem_blockCyclotomicRelations P Λ 0 n (n + 1) _
        (blockMap_shift_mul_sub_mul_blockMap_mem P Λ n a) (b := n) (l := 1) _
        (.inl (by omega)) b)
  | add x x' hx hx' =>
    rw [map_add, mul_add, map_add]
    exact add_mem hx hx'

/-- The cyclotomic factor times any element has its class in the image of the differential. -/
private theorem mk_cyclotomicFactor_mul_mem_range (b : QuiverHeckeAlgebra P (n + 1)) :
    mk P Λ 0 n (n + 1) _ (cyclotomicFactor P Λ n * b) ∈
      LinearMap.range (resolutionDifferential P Λ n) := by
  obtain ⟨l, hl, c, ⟨x, rfl⟩, hb⟩ := exists_cyclotomicFactor_mul_eq_add (Λ := Λ) b
  rw [hb, map_add, (mk_eq_zero_iff _ _ _ _ _ _ _).mpr hl, zero_add]
  exact mk_mul_concat_mem_range P Λ n x

/-- **The cokernel of the resolution differential is the cyclotomic quotient.** The image of
`K₁ → K₀` is exactly the kernel of the projection `K₀ → R^Λₙ₊₁`, so
`K₁ → K₀ → R^Λₙ₊₁ → 0` is exact. -/
theorem range_resolutionDifferential :
    LinearMap.range (resolutionDifferential P Λ n) =
      LinearMap.ker (toCyclotomic P Λ (n := n) (m := n + 1) (by omega)) := by
  refine le_antisymm ?_ fun x hx ↦ ?_
  · rintro _ ⟨v, rfl⟩
    exact toCyclotomic_resolutionDifferential P Λ n v
  obtain ⟨z, hz, rfl⟩ := (toCyclotomic_eq_zero_iff P Λ _ x).mp hx
  have h : ∀ b, mk P Λ 0 n (n + 1) _ (z * b) ∈ LinearMap.range (resolutionDifferential P Λ n) := by
    clear hx
    rw [cyclotomicIdeal_def] at hz
    induction hz using TwoSidedIdeal.span_induction with
    | mem z hz =>
      obtain ⟨r, hr, i, rfl⟩ := hz
      obtain rfl : r = 0 := Fin.ext hr
      intro b
      rw [← cyclotomicFactor_mul_e, (commute_cyclotomicFactor_e i).eq, mul_assoc, ← smul_eq_mul,
        map_smul]
      exact Submodule.smul_mem _ _ (mk_cyclotomicFactor_mul_mem_range P Λ n b)
    | zero => simp
    | add a c _ _ ha hc =>
      intro b
      rw [add_mul, map_add]
      exact add_mem (ha b) (hc b)
    | neg a _ ha =>
      intro b
      rw [neg_mul, map_neg]
      exact neg_mem (ha b)
    | left_absorb a c _ hc =>
      intro b
      rw [mul_assoc, ← smul_eq_mul, map_smul]
      exact Submodule.smul_mem _ a (hc b)
    | right_absorb c a _ ha =>
      intro b
      rw [mul_assoc]
      exact ha (c * b)
  simpa using h 1

end TauCeti.KLR.BlockCyclotomicModule
