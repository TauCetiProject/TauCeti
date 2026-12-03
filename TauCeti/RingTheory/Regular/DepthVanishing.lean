/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Regular.Flat
import TauCeti.RingTheory.MvPolynomial.RegularSequence

/-!
# Depth vanishing along weakly regular sequences

This file establishes an abstract depth-vanishing criterion for graded module-valued assignments
along weakly regular sequences, together with weakly regular sequences arising from units and from
diagonal differences of polynomial coordinates under flat extensions.

## Main results

* `RingTheory.Sequence.subsingleton_of_isWeaklyRegular`: if `H : ℕ → ModuleCat R → ModuleCat R`
  is `I`-power torsion in every degree and preserves regularity of any `M`-regular element `r`
  in degree `n` once `H m (M / rM) = 0` for all `m < n`, then `H n M = 0` whenever `I` contains
  a weakly `M`-regular sequence of length greater than `n`.
* `RingTheory.Sequence.isWeaklyRegular_replicate_of_isUnit`: any constant list of copies of a unit
  is weakly regular on every module (yielding vanishing in all degrees when `I = ⊤`).
* `RingTheory.Sequence.isWeaklyRegular_sub_map_inl_inr`: for a duplicate-free list `l : List ι`,
  the diagonal differences `X (.inl i) - X (.inr i)` form a weakly regular sequence in
  `MvPolynomial (ι ⊕ ι) R`.
* `RingTheory.Sequence.isWeaklyRegular_map_sub_of_flat` and
  `RingTheory.Sequence.isWeaklyRegular_ofFn_sub_of_flat`: transporting diagonal differences along
  a flat ring homomorphism `MvPolynomial (ι ⊕ ι) R →+* A` (or flat `aeval x` for
  `x : Fin (d + d) → A`) produces a weakly `A`-regular sequence.
* `RingTheory.Sequence.subsingleton_of_flat_diagonal`: if `I` contains the diagonal differences
  `x (castAdd d i) - x (natAdd d i)` for a flat evaluation `MvPolynomial (Fin (d + d)) R →ₐ[R] A`,
  then `H n A = 0` for all `n < d`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit `cf8d57980d5`, Apache 2.0,
Copyright 2026 Anthropic, PBC), file `src/Lib/Cohomology/Hodge/DepthVanishing.lean`
(`New.Variety.depth_vanishing`, `New.Variety.isCohomEquiv_someUnitLocus_of_span_eq_top`,
`New.Variety.isWeaklyRegular_X_castAdd`, `New.Variety.hodge_vanishing_along_diagonal`).
-/

public section

namespace RingTheory.Sequence

open MvPolynomial

universe u v w t

/-- **Abstract depth vanishing.** Let `H : ℕ → ModuleCat R → ModuleCat R` assign an `R`-module
to each degree and `R`-module such that:
1. every element of `H n M` is annihilated by a power of each element of `I` (`h_torsion`);
2. whenever `r : R` is `M`-regular and `H m (M / rM)` vanishes for all `m < n`, `r` is regular on
   `H n M` (`h_regular`).

If `I` contains a weakly `M`-regular sequence `l` of length strictly greater than `n`, then
`H n M` is subsingleton. -/
theorem subsingleton_of_isWeaklyRegular {R : Type u} [CommRing R]
    (H : ℕ → ModuleCat.{v} R → ModuleCat.{w} R) {I : Ideal R} {l : List R}
    (h_torsion : ∀ (n : ℕ) (M : ModuleCat.{v} R) (x : H n M),
      I ≤ (Ideal.torsionOf R (H n M) x).radical)
    (h_regular : ∀ (n : ℕ) (M : ModuleCat.{v} R) (r : R), IsSMulRegular M r →
      (∀ m < n, Subsingleton (H m (ModuleCat.of R (QuotSMulTop r M)))) →
      IsSMulRegular (H n M) r)
    (h_le : Ideal.ofList l ≤ I) {n : ℕ} (hn : n < l.length)
    (M : ModuleCat.{v} R) (h_weak : IsWeaklyRegular M l) :
    Subsingleton (H n M) := by
  induction l generalizing M n with
  | nil => simp at hn
  | cons r l ih =>
    have h_le' : r ∈ I ∧ Ideal.ofList l ≤ I := by
      simpa [Ideal.ofList_cons, Ideal.span_singleton_le_iff_mem] using h_le
    obtain ⟨hr_mem, hl_le⟩ := h_le'
    obtain ⟨hr_reg, hl_reg⟩ := (isWeaklyRegular_cons_iff M r l).mp h_weak
    have h_quot : ∀ m < n, Subsingleton (H m (ModuleCat.of R (QuotSMulTop r M))) :=
      fun m hm ↦ ih hl_le (Nat.lt_of_lt_of_le hm (Nat.le_of_lt_succ hn)) _ hl_reg
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    obtain ⟨j, hj⟩ : ∃ j : ℕ, r ^ j ∈ Ideal.torsionOf R (H n M) x := h_torsion n M x hr_mem
    exact ((h_regular n M r hr_reg h_quot).pow j).right_eq_zero_of_smul hj

/-- Any finite list of copies of a unit `u : R` is weakly regular on every `R`-module `M`. -/
theorem isWeaklyRegular_replicate_of_isUnit {R : Type u} [CommRing R]
    (M : Type v) [AddCommGroup M] [Module R M] {u : R} (hu : IsUnit u) :
    ∀ n : ℕ, IsWeaklyRegular M (List.replicate n u)
  | 0 => IsWeaklyRegular.nil R M
  | n + 1 => by
    rw [List.replicate_succ, isWeaklyRegular_cons_iff]
    refine ⟨fun a b hab ↦ ?_, isWeaklyRegular_replicate_of_isUnit (QuotSMulTop u M) hu n⟩
    simpa [← mul_smul] using congrArg ((↑hu.unit⁻¹ : R) • ·) hab

/-- For any duplicate-free list `l : List ι`, the diagonal differences
`X (.inl i) - X (.inr i)` form a weakly regular sequence in `MvPolynomial (ι ⊕ ι) R`. -/
theorem isWeaklyRegular_sub_map_inl_inr {R : Type u} [CommRing R] {ι : Type v}
    (l : List ι) (hl : l.Nodup) :
    IsWeaklyRegular (MvPolynomial (ι ⊕ ι) R)
      (l.map fun i ↦ (X (Sum.inl i) - X (Sum.inr i) : MvPolynomial (ι ⊕ ι) R)) := by
  let σ : MvPolynomial (ι ⊕ ι) R →ₐ[R] MvPolynomial (ι ⊕ ι) R :=
    aeval (Sum.elim (fun i ↦ X (Sum.inl i) - X (Sum.inr i)) (fun i ↦ -X (Sum.inr i)))
  have hσσ : σ.comp σ = AlgHom.id R _ := by
    apply algHom_ext
    intro j
    cases j <;> simp [σ]
  let e : MvPolynomial (ι ⊕ ι) R ≃ₐ[R] MvPolynomial (ι ⊕ ι) R := AlgEquiv.ofAlgHom σ σ hσσ hσσ
  have h_vars : IsWeaklyRegular (MvPolynomial (ι ⊕ ι) R)
      ((l.map Sum.inl).map (X (R := R))) :=
    MvPolynomial.isWeaklyRegular_map_X (l.map Sum.inl) (hl.map Sum.inl_injective)
  have hcongr : IsWeaklyRegular (MvPolynomial (ι ⊕ ι) R) ((l.map Sum.inl).map (X (R := R))) ↔
      IsWeaklyRegular (MvPolynomial (ι ⊕ ι) R)
        (((l.map Sum.inl).map (X (R := R))).map e) :=
    e.toRingEquiv.toAddEquiv.isWeaklyRegular_congr <|
      List.forall₂_map_right_iff.mpr <|
        List.forall₂_same.mpr fun _ _ _ ↦ map_mul e _ _
  simpa [e, σ, List.map_map, Function.comp_def] using hcongr.mp h_vars

/-- Transporting the diagonal differences `X (.inl i) - X (.inr i)` along a flat ring
homomorphism `φ : MvPolynomial (ι ⊕ ι) R →+* A` yields a weakly `A`-regular sequence. -/
theorem isWeaklyRegular_map_sub_of_flat {R : Type u} [CommRing R] {A : Type w} [CommRing A]
    {ι : Type v} {φ : MvPolynomial (ι ⊕ ι) R →+* A} (hφ : φ.Flat)
    (l : List ι) (hl : l.Nodup) :
    IsWeaklyRegular A
      (l.map fun i ↦ φ (X (Sum.inl i)) - φ (X (Sum.inr i))) := by
  let _ : Algebra (MvPolynomial (ι ⊕ ι) R) A := φ.toAlgebra
  have _ : Module.Flat (MvPolynomial (ι ⊕ ι) R) A := hφ
  simpa [RingHom.algebraMap_toAlgebra, List.map_map, Function.comp_def, map_sub] using
    (isWeaklyRegular_sub_map_inl_inr (R := R) l hl).of_flat (S := A)

/-- If `x : Fin (d + d) → A` induces a flat evaluation map `MvPolynomial (Fin (d + d)) R →ₐ[R] A`
(for example, when `x` is a tuple of étale coordinates), then the `d` diagonal differences
`x (castAdd d i) - x (natAdd d i)` form a weakly `A`-regular sequence. -/
theorem isWeaklyRegular_ofFn_sub_of_flat {R : Type u} [CommRing R] {A : Type w} [CommRing A]
    [Algebra R A] {d : ℕ} {x : Fin (d + d) → A}
    (hx : (aeval (R := R) x).toRingHom.Flat) :
    IsWeaklyRegular A
      (List.ofFn fun i : Fin d ↦ x (Fin.castAdd d i) - x (Fin.natAdd d i)) := by
  let e : MvPolynomial (Fin d ⊕ Fin d) R ≃ₐ[R] MvPolynomial (Fin (d + d)) R :=
    renameEquiv R finSumFinEquiv
  have hcomp : ((aeval (R := R) x).toRingHom.comp e.toRingHom).Flat :=
    (RingHom.Flat.of_bijective e.bijective).comp hx
  have h := isWeaklyRegular_map_sub_of_flat hcomp (List.finRange d) (List.nodup_finRange d)
  rw [List.ofFn_eq_map]
  simpa [e, RingHom.comp_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] using h

/-- **Depth vanishing along flat diagonal coordinates.** Under the depth-vanishing hypotheses of
`subsingleton_of_isWeaklyRegular`, if `I` contains the diagonal differences
`x (castAdd d i) - x (natAdd d i)` for a flat evaluation `MvPolynomial (Fin (d + d)) R →ₐ[R] A`,
then `H n A` vanishes for all `n < d`. -/
theorem subsingleton_of_flat_diagonal {R : Type u} [CommRing R] {A : Type w} [CommRing A]
    [Algebra R A] (H : ℕ → ModuleCat.{w} A → ModuleCat.{t} A) {I : Ideal A}
    (h_torsion : ∀ (n : ℕ) (M : ModuleCat.{w} A) (x : H n M),
      I ≤ (Ideal.torsionOf A (H n M) x).radical)
    (h_regular : ∀ (n : ℕ) (M : ModuleCat.{w} A) (r : A), IsSMulRegular M r →
      (∀ m < n, Subsingleton (H m (ModuleCat.of A (QuotSMulTop r M)))) →
      IsSMulRegular (H n M) r)
    {d : ℕ} {x : Fin (d + d) → A} (hx : (aeval (R := R) x).toRingHom.Flat)
    (h_mem : ∀ i : Fin d, x (Fin.castAdd d i) - x (Fin.natAdd d i) ∈ I)
    {n : ℕ} (hn : n < d) :
    Subsingleton (H n (ModuleCat.of A A)) := by
  refine subsingleton_of_isWeaklyRegular H h_torsion h_regular ?_ (by simpa using hn)
    (ModuleCat.of A A) (isWeaklyRegular_ofFn_sub_of_flat (R := R) hx)
  rw [Ideal.ofList, Ideal.span_le]
  intro y hy
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
  exact h_mem i

end RingTheory.Sequence
