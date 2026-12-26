/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Operations
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.MapGrading
import Mathlib.Tactic.NoncommRing
import TauCeti.RepresentationTheory.KLR.Symmetries.Grading
import TauCeti.RingTheory.TwoSidedIdeal.Span

/-!
# Cyclotomic relations after adding one strand

Let `S = Rₙ₊₁ I^Λₙ + I^Λₙ Rₙ₊₁`, where the smaller ideal is placed on the first `n`
strands. As a module over the coefficient ring, the cyclotomic ideal on `n + 1` strands is
the sum of `S` and the span of the products `c W' a W d`. Here `a` is the sum of the
cyclotomic generators, `W = ψ₁ ⋯ ψₙ`, `W'` is its reflection, and `c, d` come from
`Rₙ ⊗ R₁`. This isolates the extra relations by sending the last strand through the first
`n` strands to apply the cyclotomic factor and then back.

The last-colour projectors commute with `W' a W` and with the coefficients `c, d`.
Consequently the extra relation in an equal-last-colour corner is obtained by cutting this
single element down to that colour. On a full colour sequence, its degree is the degree
of the cyclotomic dot power plus the crossing degree of each of the two trips. The
relations hold over every commutative coefficient ring and for all parameters on a finite
colour set.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §5, especially the reduction in the proof of Theorem 5.1
  preceding the equal-colour calculation of Theorem 5.2.
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

open MulOpposite

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ) (n : ℕ)

local notation "R" => QuiverHeckeAlgebra P (n + 1)
local notation "W" => resolutionCrossingWord P n
local notation "W'" => unop (reverseOpEquiv P (n + 1) W)
local notation "a" => cyclotomicFactor P Λ n
local notation "L" => blockCyclotomicRelations P Λ 0 n (n + 1) (by omega)
local notation "J" => blockCyclotomicRightRelations P Λ 0 n (n + 1) (by omega)
local notation "q" => CyclotomicQuiverHeckeAlgebra.mkAlgHom (P := P) (n := n + 1) (Λ := Λ)
local notation "C" => Subalgebra.toSubmodule (AlgHom.range (concat P n 1))
local notation "S" =>
  (Submodule.restrictScalars k L ⊔ Submodule.restrictScalars k J : Submodule k R)
local notation "E[" i "]" => blockMap P n 1 (n + 1) (by omega) (e i)

/-- The cyclotomic factor on the first strand between the word bringing the last strand to the
first position and its reflection bringing that strand back. -/
def transportedCyclotomicFactor : R := W' * a * W

/-- Expand the transported cyclotomic factor as a product of the crossing words and the
cyclotomic factor on the first strand. -/
theorem transportedCyclotomicFactor_def :
    transportedCyclotomicFactor P Λ n = W' * a * W := (rfl)

/-- The transported factor vanishes in the cyclotomic quotient. -/
@[simp]
theorem mkAlgHom_transportedCyclotomicFactor :
    q (transportedCyclotomicFactor P Λ n) = 0 := by
  have ha := (CyclotomicQuiverHeckeAlgebra.mkAlgHom_eq_zero_iff _).2
    (cyclotomicFactor_mem_cyclotomicIdeal P Λ n)
  simp [transportedCyclotomicFactor_def, map_mul, ha]

/-- The transported factor preserves each full colour sequence. -/
theorem commute_e_transportedCyclotomicFactor (i : Fin (n + 1) → I) :
    Commute (e i) (transportedCyclotomicFactor P Λ n) := by
  let j := i ∘ (finRotate (n + 1)).symm
  have hj : j ∘ finRotate (n + 1) = i := by ext r; simp [j]
  have hW : e j * W = W * e i := by
    rw [e_mul_resolutionCrossingWord, hj]
  have hW' : e i * W' = W' * e j := by
    simpa using (congrArg (fun t => unop (reverseOpEquiv P (n + 1) t)) hW).symm
  rw [commute_iff_eq, transportedCyclotomicFactor_def]
  simp only [mul_assoc]
  rw [← mul_assoc (e i) W', hW', mul_assoc, ← mul_assoc (e j) a,
    (commute_cyclotomicFactor_e j).eq.symm, mul_assoc a, hW]

/-- A last-strand sequence idempotent commutes with the transported cyclotomic factor. -/
theorem commute_blockMap_last_e_transportedCyclotomicFactor (i : Fin 1 → I) :
    Commute E[i] (transportedCyclotomicFactor P Λ n) := by
  rw [blockMap_e]
  exact Commute.sum_left _ _ _ fun j _ => commute_e_transportedCyclotomicFactor P Λ n j

/-- The transported factor has only diagonal last-colour components. Cutting it on both
sides by the same idempotent gives its component in that colour. -/
@[simp]
theorem blockMap_last_e_mul_transportedCyclotomicFactor_mul_blockMap_last_e
    (i j : Fin 1 → I) :
    E[i] * transportedCyclotomicFactor P Λ n * E[j] =
      if i = j then E[i] * transportedCyclotomicFactor P Λ n else 0 := by
  rw [(commute_blockMap_last_e_transportedCyclotomicFactor P Λ n i).eq, mul_assoc,
    ← map_mul, e_mul_e]
  split_ifs
  · rfl
  · simp

/-- On a fixed sequence the transported factor has the degree of the cyclotomic dot power
plus twice the crossing degree of moving the last strand past the initial block. -/
theorem transportedCyclotomicFactor_mul_e_mem_gradedPiece (i : Fin (n + 1) → I) :
    transportedCyclotomicFactor P Λ n * e i ∈ gradedPiece P (n + 1)
      (Λ (i (Fin.last n)) • (2 * (A.symmetrizer (i (Fin.last n)) : ℤ)) +
        2 * ∑ r : Fin n, A.crossingDegree (i r.castSucc) (i (Fin.last n))) := by
  have hW : e i * W' ∈ gradedPiece P (n + 1)
      (∑ r : Fin n, A.crossingDegree (i r.castSucc) (i (Fin.last n))) := by
    simpa using unop_reverseOpEquiv_mem_gradedPiece
      (resolutionCrossingWord_mul_e_mem_gradedPiece P i)
  have h := SetLike.mul_mem_graded hW
    (cyclotomicFactor_mul_resolutionCrossingWord_mul_e_mem_gradedPiece P Λ i)
  have he : (e i * W') * (a * W * e i) = transportedCyclotomicFactor P Λ n * e i := by
    calc
      _ = (e i * transportedCyclotomicFactor P Λ n) * e i := by
        simp only [transportedCyclotomicFactor_def, mul_assoc]
      _ = _ := by
        rw [(commute_e_transportedCyclotomicFactor P Λ n i).eq, mul_assoc, e_mul_e, ite_eq_left rfl]
  rw [he] at h
  simpa only [two_mul, add_left_comm, add_assoc] using h

private theorem mul_cyclotomicFactor_mul_mem_sup (u v : R) :
    u * a * v ∈ S ⊔ C * Submodule.span k {transportedCyclotomicFactor P Λ n} * C := by
  obtain ⟨l, hl, d, hd, hv⟩ := exists_cyclotomicFactor_mul_eq_add Λ v
  obtain ⟨r, hr, c, hc, hu⟩ := exists_mul_cyclotomicFactor_eq_add Λ u
  have hsplit : u * a * v = (u * l + r * (W * d)) + c * (W' * a * W) * d := by
    rw [mul_assoc u, hv, mul_add, ← mul_assoc u, ← mul_assoc u, hu]
    noncomm_ring
  rw [hsplit, ← transportedCyclotomicFactor_def]
  refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · have hul : u * l ∈ L := by
      simpa only [smul_eq_mul] using Submodule.smul_mem L u hl
    exact add_mem (Submodule.mem_sup_left ((Submodule.restrictScalars_mem k L _).mpr hul))
      (Submodule.mem_sup_right ((Submodule.restrictScalars_mem k J _).mpr
        (mul_mem_blockCyclotomicRightRelations P Λ 0 n (n + 1) _ hr _)))
  · exact Submodule.mul_mem_mul
      (Submodule.mul_mem_mul hc (Submodule.mem_span_singleton_self _)) hd

private theorem sup_span_le_ker_mkAlgHom {x : R} (hx : q x = 0) :
    S ⊔ C * Submodule.span k {x} * C ≤ LinearMap.ker (AlgHom.toLinearMap q) := by
  refine sup_le (sup_le ?_ ?_) ?_
  · intro z hz
    rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply]
    exact mkAlgHom_eq_zero_of_mem_blockCyclotomicRelations P Λ _
      ((Submodule.restrictScalars_mem k L z).mp hz)
  · intro z hz
    rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply]
    exact mkAlgHom_eq_zero_of_mem_blockCyclotomicRightRelations P Λ _
      ((Submodule.restrictScalars_mem k J z).mp hz)
  · rw [Submodule.mul_le]
    intro z hz d _
    obtain ⟨c, _, rfl⟩ := Submodule.mem_mul_span_singleton.mp hz
    simp [LinearMap.mem_ker, map_mul, hx]

/-- The initial left and right cyclotomic relations, together with the two-sided
concatenation span of the transported cyclotomic factor, give exactly the kernel of the
cyclotomic quotient on `n + 1` strands. -/
theorem ker_mkAlgHom_eq_sup_span_transportedCyclotomicFactor :
    LinearMap.ker (AlgHom.toLinearMap q) =
      S ⊔ C * Submodule.span k {transportedCyclotomicFactor P Λ n} * C := by
  refine le_antisymm ?_ (sup_span_le_ker_mkAlgHom P Λ n
    (mkAlgHom_transportedCyclotomicFactor P Λ n))
  intro z hz
  rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply,
    CyclotomicQuiverHeckeAlgebra.mkAlgHom_eq_zero_iff, cyclotomicIdeal_def] at hz
  refine (TauCeti.TwoSidedIdeal.coe_span_subset_addSubgroup_iff
    (H := (S ⊔ C * Submodule.span k {transportedCyclotomicFactor P Λ n} * C).toAddSubgroup)).2
    ?_ hz
  rintro u _ ⟨r, hr, s, rfl⟩ v
  obtain rfl : r = 0 := Fin.ext hr
  rw [← cyclotomicFactor_mul_e, ← mul_assoc u, mul_assoc (u * a)]
  exact mul_cyclotomicFactor_mul_mem_sup P Λ n u (e s * v)

variable (i j : Fin 1 → I)

local notation "cut[" u "," v "]" => LinearMap.mulLeftRight k (E[u], E[v])

private theorem map_mulLeftRight_blockCyclotomicRelations_sup_le :
    Submodule.map cut[i,j] S ≤ S := by
  rw [Submodule.map_sup, sup_le_iff]
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    rw [LinearMap.mulLeftRight_apply]
    have hix : E[i] * x ∈ L := by
      simpa only [smul_eq_mul] using
        Submodule.smul_mem L E[i] ((Submodule.restrictScalars_mem k L x).mp hx)
    exact Submodule.mem_sup_left ((Submodule.restrictScalars_mem k L _).mpr
      (mul_disjoint_blockMap_mem_blockCyclotomicRelations P Λ
        0 n (n + 1) _ hix (by omega) (.inl (by omega)) (e j)))
  · rintro _ ⟨x, hx, rfl⟩
    rw [LinearMap.mulLeftRight_apply]
    exact Submodule.mem_sup_right ((Submodule.restrictScalars_mem k J _).mpr
      (mul_mem_blockCyclotomicRightRelations P Λ 0 n (n + 1) _
        (disjoint_blockMap_mul_mem_blockCyclotomicRightRelations
          ((Submodule.restrictScalars_mem k J x).mp hx) (by omega) (.inl (by omega)) (e i)) E[j]))

private theorem map_mulLeftRight_mul_span_mul_le (x : R) :
    (C * Submodule.span k {x} * C).map cut[i,j] ≤
      C * Submodule.span k {E[i] * x * E[j]} * C := by
  rw [Submodule.map_le_iff_le_comap, Submodule.mul_le]
  intro z hz d hd
  obtain ⟨c, hc, rfl⟩ := Submodule.mem_mul_span_singleton.mp hz
  rw [Submodule.mem_comap, LinearMap.mulLeftRight_apply]
  have hleft := commute_blockMap_last_of_mem_range_concat (e i) hc
  have hright := commute_blockMap_last_of_mem_range_concat (e j) hd
  have hcut : E[i] * (c * x * d) * E[j] = c * (E[i] * x * E[j]) * d := by
    simp only [mul_assoc]
    rw [← hright.eq, ← mul_assoc E[i] c, hleft.eq]
    simp only [mul_assoc]
  rw [hcut]
  exact Submodule.mul_mem_mul
    (Submodule.mul_mem_mul hc (Submodule.mem_span_singleton_self _)) hd

/-- In a corner cut out by two last-strand idempotents, the cyclotomic relations are the
initial left and right relations together with the two-sided concatenation span of the
transported factor cut out by those same idempotents. -/
theorem mkAlgHom_blockMap_last_e_mul_mul_blockMap_last_e_eq_zero_iff (z : R) :
    q (E[i] * z * E[j]) = 0 ↔
      E[i] * z * E[j] ∈
        S ⊔ C * Submodule.span k {E[i] * transportedCyclotomicFactor P Λ n * E[j]} * C := by
  constructor
  · intro hz
    have hz' : E[i] * z * E[j] ∈ LinearMap.ker (AlgHom.toLinearMap q) := by
      rwa [LinearMap.mem_ker, AlgHom.toLinearMap_apply]
    have hi := (isIdempotentElem_e P 1 i).map (blockMap P n 1 (n + 1) (by omega))
    have hj := (isIdempotentElem_e P 1 j).map (blockMap P n 1 (n + 1) (by omega))
    have hcut : cut[i,j] (E[i] * z * E[j]) = E[i] * z * E[j] := by
      rw [LinearMap.mulLeftRight_apply, ← mul_assoc, hi.mul_self_mul, hj.mul_mul_self]
    have hle : (LinearMap.ker (AlgHom.toLinearMap q)).map cut[i,j] ≤
        S ⊔ C * Submodule.span k {E[i] * transportedCyclotomicFactor P Λ n * E[j]} * C := by
      rw [ker_mkAlgHom_eq_sup_span_transportedCyclotomicFactor, Submodule.map_sup]
      exact sup_le_sup (map_mulLeftRight_blockCyclotomicRelations_sup_le P Λ n i j)
        (map_mulLeftRight_mul_span_mul_le P n i j _)
    exact hle ⟨_, hz', hcut⟩
  · intro hz
    have h : q (E[i] * transportedCyclotomicFactor P Λ n * E[j]) = 0 := by
      rw [map_mul, map_mul, mkAlgHom_transportedCyclotomicFactor, mul_zero, zero_mul]
    simpa only [LinearMap.mem_ker, AlgHom.toLinearMap_apply] using
      sup_span_le_ker_mkAlgHom P Λ n h hz

end TauCeti.KLR.QuiverHeckeAlgebra
