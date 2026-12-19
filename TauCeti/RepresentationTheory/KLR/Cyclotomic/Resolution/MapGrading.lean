/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.RootForm
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Grading
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Differential
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.ReverseMap
public import TauCeti.RepresentationTheory.KLR.ResolutionIntertwiner.Grading
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Content.Basic
import TauCeti.Data.Fin.Basic

/-!
# Degrees of the cyclotomic resolution maps

The differential `P : K₁ → K₀` multiplies on the right by `a^Λ(y₁) ψ₁ ⋯ ψₙ`.
On a right colour summand with first colour `c`, its degree is
`2d_c Λ_c + ∑_(r > 0) -(α_c, α_(i_r))`.
The reverse map `Q : K₀ → K₁` moves the last colour `c` to the front. Its degree is the
sum of the resolution intertwiner degrees with the preceding colours: an equal colour
contributes `2d_c`, and a different colour contributes `-(α_c, α_(i_r))`.

This file proves these formulas both for the multiplying elements and for the induced maps
on homogeneous representatives in the partial cyclotomic quotients. The multiplying elements
belong to the prescribed coloured word spans for all parameters; the quotient degree statements
require homogeneous parameters. These shifts allow the presenting maps to be used in graded
cyclotomic induction resolutions. On a fixed-content summand, both shifts are
expressed by additive content weights, independently of the choice of sequence. The reverse
shift corrects the crossing weight by `4d_c β_c`, and the sum of the two shifts is
`2d_c(⟨h_c, Λ − β⟩ + 2β_c)`, the degree of the scalar composite.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.3, (4.11)–(4.15).
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

open BraidGroup

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ) {n : ℕ}

/-- The crossing word moves the last source colour past all preceding colours. -/
theorem resolutionCrossingWord_mul_e_mem_gradedPiece (i : Fin (n + 1) → I) :
    resolutionCrossingWord P n * e i ∈ gradedPiece P (n + 1)
      (∑ r : Fin n, A.crossingDegree (i r.castSucc) (i (Fin.last n))) := by
  simpa only [resolutionCrossingWord_def, SymmetrizableDatum.wordDegree_def,
    coloredWordDegree_finRange A.crossingDegree] using
    psi_prod_mul_e_mem_gradedPiece P (List.finRange (n + 1 - 1)) i

/-- The coloured element defining the differential has the dot degree of its cyclotomic
factor plus the degrees of the crossings of the last source strand. -/
theorem cyclotomicFactor_mul_resolutionCrossingWord_mul_e_mem_gradedPiece
    (i : Fin (n + 1) → I) :
    cyclotomicFactor P Λ n * resolutionCrossingWord P n * e i ∈ gradedPiece P (n + 1)
      (Λ (i (Fin.last n)) • (2 * (A.symmetrizer (i (Fin.last n)) : ℤ)) +
        ∑ r : Fin n, A.crossingDegree (i r.castSucc) (i (Fin.last n))) := by
  let j := i ∘ ((finRotate (n + 1))⁻¹ : Equiv.Perm (Fin (n + 1)))
  have he : e j * (resolutionCrossingWord P n * e i) =
      resolutionCrossingWord P n * e i := by
    rw [← mul_assoc, e_mul_resolutionCrossingWord, mul_assoc]
    have hj : j ∘ finRotate (n + 1) = i := by ext r; simp [j]
    rw [hj, e_mul_e, ite_eq_left rfl]
  have h := SetLike.mul_mem_graded
    (y_pow_mul_e_mem_gradedPiece P 0 j (Λ (j 0)))
    (resolutionCrossingWord_mul_e_mem_gradedPiece P i)
  have hj0 : j 0 = i (Fin.last n) := by
    simp only [j, Function.comp_apply, Equiv.Perm.inv_def, Fin.finRotate_symm_zero]
  rw [← cyclotomicFactor_mul_e] at h
  simpa only [mul_assoc, he, hj0] using h

/-- With the source idempotent on the left, the differential has degree determined by the
first colour, which becomes the last colour after multiplying by the crossing word. -/
theorem e_mul_cyclotomicFactor_mul_resolutionCrossingWord_mem_gradedPiece
    (i : Fin (n + 1) → I) :
    e i * (cyclotomicFactor P Λ n * resolutionCrossingWord P n) ∈ gradedPiece P (n + 1)
      (Λ (i 0) • (2 * (A.symmetrizer (i 0) : ℤ)) +
        ∑ r : Fin n, A.crossingDegree (i r.succ) (i 0)) := by
  have h := cyclotomicFactor_mul_resolutionCrossingWord_mul_e_mem_gradedPiece P Λ
    (i ∘ finRotate (n + 1))
  rw [mul_assoc, ← e_mul_resolutionCrossingWord, ← mul_assoc,
    (commute_cyclotomicFactor_e i).eq, mul_assoc] at h
  simpa only [Function.comp_apply, Fin.finRotate_castSucc, finRotate_last] using h

end TauCeti.KLR.QuiverHeckeAlgebra

namespace TauCeti.KLR.BlockCyclotomicModule

open QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ) {n : ℕ}
  [Fact P.IsHomogeneous]

/-- The differential sends a homogeneous representative in a right colour summand to the
degree shifted by its cyclotomic dot factor and the crossings of its first strand. -/
theorem resolutionDifferential_mk_mul_e_mem_grading_piece {d : ℤ}
    {x : QuiverHeckeAlgebra P (n + 1)} (hx : x ∈ gradedPiece P (n + 1) d)
    (i : Fin (n + 1) → I) :
    resolutionDifferential P Λ n (mk P Λ 1 n (n + 1) (by omega) (x * e i)) ∈
      (grading P Λ 0 n (n + 1) (by omega)).piece
        (d + (Λ (i 0) • (2 * (A.symmetrizer (i 0) : ℤ)) +
          ∑ r : Fin n, A.crossingDegree (i r.succ) (i 0))) := by
  rw [resolutionDifferential_mk, mul_assoc]
  exact mk_mem_grading_piece P Λ 0 n (n + 1) _
    (SetLike.mul_mem_graded hx
      (e_mul_cyclotomicFactor_mul_resolutionCrossingWord_mem_gradedPiece P Λ i))

/-- The reverse map shifts the degree on a right colour summand by the sum of the local
intertwiner degrees between the last strand and the strands it passes. -/
theorem resolutionIntertwinerMap_mk_mul_e_mem_grading_piece {d : ℤ}
    {x : QuiverHeckeAlgebra P (n + 1)} (hx : x ∈ gradedPiece P (n + 1) d)
    (i : Fin (n + 1) → I) :
    resolutionIntertwinerMap P Λ n (mk P Λ 0 n (n + 1) (by omega) (x * e i)) ∈
      (grading P Λ 1 n (n + 1) (by omega)).piece
        (d + ∑ r : Fin n, A.resolutionIntertwinerDegree (i (Fin.last n)) (i r.castSucc)) := by
  rw [resolutionIntertwinerMap_mk, mul_assoc]
  exact mk_mem_grading_piece P Λ 1 n (n + 1) _
    (SetLike.mul_mem_graded hx (e_mul_resolutionIntertwinerWord_mem_gradedPiece P i))

end TauCeti.KLR.BlockCyclotomicModule

namespace TauCeti.KLR.BlockCyclotomicModule

open QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ)

variable (A) in
/-- The degree of the cyclotomic differential on the summand with first colour `c` and
remaining content `β`: the cyclotomic dot power followed by crossing `c` past `β`. -/
def resolutionDifferentialDegree (β : I →₀ ℕ) (c : I) : ℤ :=
  Λ c • (2 * (A.symmetrizer c : ℤ)) + Finsupp.weight (fun j => A.crossingDegree j c) β

omit [Fintype I] [DecidableEq I] in
/-- The differential degree is the sum of the cyclotomic dot degree and the crossing degree. -/
theorem resolutionDifferentialDegree_def (β : I →₀ ℕ) (c : I) :
    resolutionDifferentialDegree A Λ β c =
      Λ c • (2 * (A.symmetrizer c : ℤ)) +
        Finsupp.weight (fun j => A.crossingDegree j c) β := (rfl)

omit [Fintype I] [DecidableEq I] in
/-- The differential degree expressed through the simple-coroot pairing on `Λ - β`. -/
theorem resolutionDifferentialDegree_eq_symmetrizer_mul (β : I →₀ ℕ) (c : I) :
    resolutionDifferentialDegree A Λ β c =
      (A.symmetrizer c : ℤ) * (Λ c + A.corootPairing Λ β c) := by
  rw [resolutionDifferentialDegree_def, A.weight_crossingDegree, A.corootPairing_def]
  simp only [nsmul_eq_mul]
  ring

private theorem selected_differential_mem (β : I →₀ ℕ) (c : I) :
    blockMap P 0 1 (β.degree + 1) (by omega) (contentIdempotent (Finsupp.single c 1)) *
        blockMap P 1 β.degree (β.degree + 1) (by omega) (contentIdempotent β) *
        (cyclotomicFactor P Λ β.degree * resolutionCrossingWord P β.degree) ∈
      gradedPiece P (β.degree + 1) (resolutionDifferentialDegree A Λ β c) := by
  classical
  -- Transport the consecutive-block expansion to the differential's strand count.
  have hsum (m : ℕ) (h : 1 + β.degree = m) :
      blockMap P 0 1 m (by omega) (contentIdempotent (Finsupp.single c 1)) *
          blockMap P 1 β.degree m (by omega) (contentIdempotent β) =
        ∑ i : Fin 1 → I with content i = Finsupp.single c 1,
          ∑ j : Fin β.degree → I with content j = β,
            e (P := P) (Fin.append i j ∘ Fin.cast h.symm) := by
    subst m
    simpa only [Fin.cast_refl, Function.comp_id, concatIdempotent_def, concat_tmul] using
      concatIdempotent_eq_sum P 1 β.degree (Finsupp.single c 1) β
  rw [hsum _ (Nat.add_comm 1 β.degree), Finset.sum_mul]
  apply Submodule.sum_mem
  intro i hi
  rw [Finset.sum_mul]
  apply Submodule.sum_mem
  intro j hj
  have hi0 : i 0 = c := apply_eq_of_content_eq_single (Finset.mem_filter.mp hi).2 0
  have hs := sum_comp_eq_weight_of_content_eq (Finset.mem_filter.mp hj).2
    (fun t => A.crossingDegree t c)
  have hzero : (Fin.append i j ∘ Fin.cast (Nat.add_comm β.degree 1)) 0 = c := by
    simpa only [Fin.append_left_eq_cons, Function.comp_apply, Fin.cast_cast, Fin.cast_refl, id_eq,
      Fin.cons_zero] using hi0
  have hsucc (r : Fin β.degree) :
      (Fin.append i j ∘ Fin.cast (Nat.add_comm β.degree 1)) r.succ = j r := by
    simp only [Fin.append_left_eq_cons, Function.comp_apply, Fin.cast_cast, Fin.cast_refl, id_eq,
      Fin.cons_succ]
  simpa only [resolutionDifferentialDegree_def, hzero, hsucc, hs] using
    e_mul_cyclotomicFactor_mul_resolutionCrossingWord_mem_gradedPiece P Λ
      (Fin.append i j ∘ Fin.cast (Nat.add_comm β.degree 1))

variable [Fact P.IsHomogeneous]

/-- On a homogeneous source element, first projecting to `(c, β)` and applying the
resolution differential raises degree by `resolutionDifferentialDegree A Λ β c`. -/
theorem resolutionDifferential_blockContentProjection_mem_grading_piece
    (β : I →₀ ℕ) (c : I) {d : ℤ}
    {x : BlockCyclotomicModule P Λ 1 β.degree (β.degree + 1) (by omega)}
    (hx : x ∈ (grading P Λ 1 β.degree (β.degree + 1) (by omega)).piece d) :
    resolutionDifferential P Λ β.degree
        (blockContentProjection P Λ 1 β.degree (β.degree + 1) (by omega) β
          (b := 0) (l := 1) (by omega) (.inr (by omega)) (Finsupp.single c 1) x) ∈
      (grading P Λ 0 β.degree (β.degree + 1) (by omega)).piece
        (d + resolutionDifferentialDegree A Λ β c) := by
  obtain ⟨z, hz, rfl⟩ := (mem_grading_piece_iff P Λ _ _ _ _).mp hx
  rw [blockContentProjection_mk, resolutionDifferential_mk]
  simpa only [mul_assoc] using mk_mem_grading_piece P Λ 0 β.degree (β.degree + 1) _
    (SetLike.mul_mem_graded hz (selected_differential_mem P Λ β c))

end TauCeti.KLR.BlockCyclotomicModule

namespace TauCeti.KLR.BlockCyclotomicModule

open QuiverHeckeAlgebra

variable {I : Type*} [DecidableEq I] (A : SymmetrizableDatum I)

/-- The degree of the reverse cyclotomic resolution map on right content `(β,c)`. -/
def resolutionIntertwinerMapDegree (β : I →₀ ℕ) (c : I) : ℤ :=
  Finsupp.weight (A.resolutionIntertwinerDegree c) β

/-- The reverse-map degree counts the local intertwiner degrees with content multiplicities. -/
theorem resolutionIntertwinerMapDegree_def (β : I →₀ ℕ) (c : I) :
    resolutionIntertwinerMapDegree A β c =
      Finsupp.weight (A.resolutionIntertwinerDegree c) β := (rfl)

/-- The equal-colour contributions correct the crossing weight by `4d_c β_c`. -/
theorem resolutionIntertwinerMapDegree_eq_weight_add (β : I →₀ ℕ) (c : I) :
    resolutionIntertwinerMapDegree A β c =
      Finsupp.weight (fun j => A.crossingDegree j c) β +
        4 * (A.symmetrizer c : ℤ) * β c := by
  classical
  induction β using Finsupp.induction_linear with
  | zero => simp [resolutionIntertwinerMapDegree_def]
  | add β γ hβ hγ =>
    simp only [resolutionIntertwinerMapDegree_def, map_add, add_apply,
      Nat.cast_add] at hβ hγ ⊢
    rw [hβ, hγ]
    ring
  | single j m =>
    by_cases hj : j = c
    · subst j
      simp [resolutionIntertwinerMapDegree_def, Finsupp.weight_single]
      ring
    · simp [resolutionIntertwinerMapDegree_def, Finsupp.weight_single,
        A.resolutionIntertwinerDegree_of_ne (Ne.symm hj), A.crossingDegree_comm c j, hj]

/-- The two resolution shifts add to the degree of their polynomial scalar composite. -/
theorem resolutionDifferentialDegree_add_resolutionIntertwinerMapDegree
    (Λ : I → ℕ) (β : I →₀ ℕ) (c : I) :
    resolutionDifferentialDegree A Λ β c + resolutionIntertwinerMapDegree A β c =
      2 * (A.symmetrizer c : ℤ) * (A.corootPairing Λ β c + 2 * β c) := by
  rw [resolutionIntertwinerMapDegree_eq_weight_add, resolutionDifferentialDegree_def,
    A.weight_crossingDegree, A.corootPairing_def]
  simp only [nsmul_eq_mul]
  ring

variable {A} {k : Type*} [Fintype I] [CommRing k] (P : Parameters A k) (Λ : I → ℕ)

private theorem selected_intertwiner_mem (β : I →₀ ℕ) (c : I) :
    blockMap P β.degree 1 (β.degree + 1) (by omega) (contentIdempotent (Finsupp.single c 1)) *
        blockMap P 0 β.degree (β.degree + 1) (by omega) (contentIdempotent β) *
        resolutionIntertwinerWord P β.degree (by omega) ∈
      gradedPiece P (β.degree + 1) (resolutionIntertwinerMapDegree A β c) := by
  classical
  have hsum :
      blockMap P β.degree 1 (β.degree + 1) (by omega) (contentIdempotent (Finsupp.single c 1)) *
          blockMap P 0 β.degree (β.degree + 1) (by omega) (contentIdempotent β) =
        ∑ i : Fin β.degree → I with content i = β,
          ∑ j : Fin 1 → I with content j = Finsupp.single c 1,
            e (P := P) (Fin.append i j) := by
    rw [← (commute_blockMap (P := P) (a := 0) (b := β.degree)
      (n := β.degree) (n' := 1) (m := β.degree + 1) (by omega) (by omega)
      (by omega) _ _).eq]
    simpa only [concatIdempotent_def, concat_tmul] using
      concatIdempotent_eq_sum P β.degree 1 β (Finsupp.single c 1)
  rw [hsum, Finset.sum_mul]
  apply Submodule.sum_mem
  intro i hi
  rw [Finset.sum_mul]
  apply Submodule.sum_mem
  intro j hj
  have hj0 : j 0 = c := apply_eq_of_content_eq_single (Finset.mem_filter.mp hj).2 0
  have hs := sum_comp_eq_weight_of_content_eq (Finset.mem_filter.mp hi).2
    (A.resolutionIntertwinerDegree c)
  simpa only [Fin.append_right_eq_snoc, Fin.snoc_last, Fin.snoc_castSucc, hj0, hs,
    resolutionIntertwinerMapDegree_def] using
    e_mul_resolutionIntertwinerWord_mem_gradedPiece P (Fin.append i j)

variable [Fact P.IsHomogeneous]

/-- On a homogeneous element, cutting to right content `(β,c)` and applying the reverse
resolution map adds the content-dependent reverse-map degree. -/
theorem resolutionIntertwinerMap_blockContentProjection_mem_grading_piece
    (β : I →₀ ℕ) (c : I) {d : ℤ}
    {x : BlockCyclotomicModule P Λ 0 β.degree (β.degree + 1) (by omega)}
    (hx : x ∈ (grading P Λ 0 β.degree (β.degree + 1) (by omega)).piece d) :
    resolutionIntertwinerMap P Λ β.degree
        (blockContentProjection P Λ 0 β.degree (β.degree + 1) (by omega) β
          (b := β.degree) (l := 1) (by omega) (.inl (by omega)) (Finsupp.single c 1) x) ∈
      (grading P Λ 1 β.degree (β.degree + 1) (by omega)).piece
        (d + resolutionIntertwinerMapDegree A β c) := by
  obtain ⟨z, hz, rfl⟩ := (mem_grading_piece_iff P Λ _ _ _ _).mp hx
  rw [blockContentProjection_mk, resolutionIntertwinerMap_mk]
  simpa only [mul_assoc] using mk_mem_grading_piece P Λ 1 β.degree (β.degree + 1) _
    (SetLike.mul_mem_graded hz (selected_intertwiner_mem P β c))

end TauCeti.KLR.BlockCyclotomicModule
