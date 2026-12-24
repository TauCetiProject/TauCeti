/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ramified.Frobenius
public import TauCeti.RingTheory.WittVector.Ramified.Truncated
public import Mathlib.RingTheory.WittVector.Verschiebung
import TauCeti.RingTheory.Flat.NonZeroDivisors

/-!
# Verschiebung on ramified Witt vectors

The shift `V` of Witt coordinates is linear over the coefficient ring `O`. Its powers give
the truncation filtration, so they can be used to expand vectors even over algebras with
uniformizer torsion. In particular, `existsUnique_verschiebung_expansion` applies to any
section of coordinate zero. Frobenius satisfies `F V = π` over every algebra. Over a residue algebra
we also have `V F = π`, and when the residue Frobenius is surjective the truncation filtration
is the `π`-adic filtration.

This follows Fargues and Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
§1.2.1. The shift and ghost formulas follow Mathlib's `WittVector.verschiebung` and
`WittVector.ghostComponent_verschiebung`. The coordinate formulas for powers follow
`WittVector.iterate_verschiebung_coeff` and `WittVector.iterate_verschiebung_coeff_eq_zero`.
As in `RamifiedWittVector.frobenius`, ghost injectivity is used only over universal polynomial
algebras.
-/

public section

namespace TauCeti.RamifiedWittVector

open IsLocalRing MvPolynomial

variable {O : Type*} [CommRing O] [IsLocalRing O] [Finite (ResidueField O)]
  {π : O} [Fact (maximalIdeal O = Ideal.span {π})] [Fact (π ∈ nonZeroDivisors O)]
  {A B : Type*} [CommRing A] [Algebra O A] [CommRing B] [Algebra O B]

local notation "W" => RamifiedWittVector π
local notation "q" => Nat.card (ResidueField O)

private def shift {A : Type*} [Zero A] (x : W A) : W A :=
  mk (Nat.casesOn · 0 x.coeff)

private theorem map_shift (f : A →ₐ[O] B) (x : W A) : map f (shift x) = shift (map f x) := by
  ext n
  cases n <;> simp [shift]

private theorem ghostComponent_shift (n : ℕ) (x : W A) :
    ghostComponent (n + 1) (shift x) = algebraMap O A π * ghostComponent n x := by
  rw [ghostComponent_apply, ghostComponent_apply, ramifiedGhost_def, ramifiedGhost_def,
    Finset.sum_range_succ', Finset.mul_sum]
  simp [shift, pow_succ', mul_assoc, Nat.card_pos.ne']

private theorem shift_add (x y : W A) : shift (x + y) = shift x + shift y := by
  let u : W (MvPolynomial (ℕ ⊕ ℕ) O) := mk fun i ↦ X (.inl i)
  let v : W (MvPolynomial (ℕ ⊕ ℕ) O) := mk fun i ↦ X (.inr i)
  let f : MvPolynomial (ℕ ⊕ ℕ) O →ₐ[O] A := aeval (Sum.elim x.coeff y.coeff)
  have hx : map f u = x := by ext i; simp [f, u]
  have hy : map f v = y := by ext i; simp [f, v]
  have h : shift (u + v) = shift u + shift v := by
    apply ghostMap_injective (Module.Flat.algebraMap_mem_nonZeroDivisors Fact.out)
    funext n
    cases n with
    | zero => simp [shift]
    | succ n => simp only [ghostMap_apply, ghostComponent_shift, map_add, mul_add]
  simpa only [map_shift, map_add, hx, hy] using congrArg (map f) h

private theorem shift_smul (a : O) (x : W A) : shift (a • x) = a • shift x := by
  let u : W (MvPolynomial ℕ O) := mk X
  have h : shift (a • u) = a • shift u := by
    apply ghostMap_injective (Module.Flat.algebraMap_mem_nonZeroDivisors Fact.out)
    funext n
    rw [ghostMap_apply, ghostMap_apply, map_smul]
    cases n with
    | zero => simp [shift]
    | succ n => rw [ghostComponent_shift, ghostComponent_shift, map_smul, mul_smul_comm]
  simpa only [u, map_shift, map_smul, map_aeval_coeff_mk_X] using
    congrArg (map (aeval x.coeff)) h

/-- The ramified Verschiebung `V`, inserting a zero before the Witt coordinates. -/
noncomputable def verschiebung : Module.End O (W A) where
  toFun := shift
  map_add' := shift_add
  map_smul' := shift_smul

@[simp]
theorem verschiebung_coeff_zero (x : W A) : (verschiebung x).coeff 0 = 0 :=
  (rfl)

@[simp]
theorem verschiebung_coeff_succ (x : W A) (n : ℕ) :
    (verschiebung x).coeff (n + 1) = x.coeff n :=
  (rfl)

@[simp]
theorem map_verschiebung (f : A →ₐ[O] B) (x : W A) :
    map f (verschiebung x) = verschiebung (map f x) :=
  map_shift f x

theorem verschiebung_injective : Function.Injective (verschiebung (π := π) (A := A)) := by
  intro x y h
  ext n
  simpa using congrArg (fun z ↦ z.coeff (n + 1)) h

/-- Verschiebung shifts the ghost components and multiplies them by the uniformizer. -/
@[simp]
theorem ghostComponent_verschiebung (n : ℕ) (x : W A) :
    ghostComponent (n + 1) (verschiebung x) = algebraMap O A π * ghostComponent n x :=
  ghostComponent_shift n x

/-- Frobenius after Verschiebung is multiplication by `π` over any coefficient algebra. -/
@[simp]
theorem frobenius_verschiebung (x : W A) :
    frobenius (verschiebung x) = algebraMap O (W A) π * x := by
  let u : W (MvPolynomial ℕ O) := mk X
  have h : frobenius (verschiebung u) = algebraMap O _ π * u := by
    apply ghostMap_injective (Module.Flat.algebraMap_mem_nonZeroDivisors Fact.out)
    funext n
    rw [ghostMap_apply, ghostMap_apply, ghostComponent_frobenius, ghostComponent_verschiebung,
      map_mul, AlgHom.commutes]
  simpa only [u, map_frobenius, map_verschiebung, map_aeval_coeff_mk_X, map_mul,
    AlgHom.commutes] using congrArg (map (aeval x.coeff)) h

/-- The projection formula for ramified Witt vectors, analogous to
`WittVector.verschiebung_mul_frobenius` in the p-typical case. -/
theorem verschiebung_mul_frobenius (x y : W A) :
    verschiebung (x * frobenius y) = verschiebung x * y := by
  let lift (z : W A) : W (MvPolynomial A O) := mk fun i ↦ X (z.coeff i)
  have hlift (z : W A) : map (aeval id) (lift z) = z := by ext i; simp [lift]
  have h : verschiebung (lift x * frobenius (lift y)) = verschiebung (lift x) * lift y := by
    apply ghostMap_injective (Module.Flat.algebraMap_mem_nonZeroDivisors Fact.out)
    funext n
    rw [ghostMap_apply, ghostMap_apply, map_mul (ghostComponent n)]
    cases n with
    | zero => simp
    | succ n =>
      rw [ghostComponent_verschiebung, ghostComponent_verschiebung, map_mul,
        ghostComponent_frobenius, mul_assoc]
  simpa only [map_verschiebung, map_mul, map_frobenius, hlift] using
    congrArg (map (aeval id)) h

/-- Over a residue algebra the operators commute, so `V F = π` as well. -/
theorem verschiebung_frobenius (hπ : algebraMap O A π = 0) (x : W A) :
    verschiebung (frobenius x) = algebraMap O (W A) π * x := by
  rw [← frobenius_verschiebung]
  ext n
  cases n <;> simp only [coeff_frobenius_of_algebraMap_eq_zero hπ,
    verschiebung_coeff_zero, verschiebung_coeff_succ, zero_pow Nat.card_pos.ne']

/-- The `n`-fold Verschiebung shifts each coordinate up by `n`. -/
@[simp]
theorem verschiebung_pow_coeff_add (n k : ℕ) (x : W A) :
    ((verschiebung ^ n) x).coeff (k + n) = x.coeff k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, Nat.add_succ, verschiebung_coeff_succ, ih]

/-- The first `n` coordinates of the `n`-fold Verschiebung vanish. -/
theorem verschiebung_pow_coeff_of_lt {m n : ℕ} (h : m < n) (x : W A) :
    ((verschiebung ^ n) x).coeff m = 0 := by
  induction n generalizing m with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    cases m with
    | zero => exact verschiebung_coeff_zero _
    | succ m => rw [verschiebung_coeff_succ, ih (Nat.lt_of_succ_lt_succ h)]

/-- The first coordinate after the `n` inserted zeros. -/
@[simp]
theorem verschiebung_pow_coeff_self (n : ℕ) (x : W A) :
    ((verschiebung ^ n) x).coeff n = x.coeff 0 := by
  simpa only [zero_add] using verschiebung_pow_coeff_add n 0 x

/-- The image of the `n`-fold Verschiebung is exactly the kernel of truncation at `n`. -/
theorem truncate_eq_zero_iff_exists_verschiebung_pow (n : ℕ) (x : W A) :
    truncate n x = 0 ↔ ∃ y, (verschiebung ^ n) y = x := by
  constructor
  · intro h
    refine ⟨mk fun k ↦ x.coeff (k + n), ?_⟩
    ext i
    rcases lt_or_ge i n with hi | hi
    · rw [verschiebung_pow_coeff_of_lt hi, (mem_ker_truncate x).mp h i hi]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
      rw [verschiebung_pow_coeff_add, coeff_mk]
  · rintro ⟨y, rfl⟩
    exact (mem_ker_truncate _).mpr fun _ hi ↦ verschiebung_pow_coeff_of_lt hi y

@[simp]
theorem truncate_verschiebung_pow (n : ℕ) (x : W A) :
    truncate n ((verschiebung ^ n) x) = 0 :=
  (truncate_eq_zero_iff_exists_verschiebung_pow n _).mpr ⟨x, rfl⟩

open Finset in
/-- Any section of the zeroth coordinate gives unique Verschiebung digits. The first `n`
terms recover precisely the length-`n` truncation. -/
theorem existsUnique_verschiebung_expansion (s : A → W A) (hs : ∀ a, (s a).coeff 0 = a)
    (x : W A) :
    ∃! a : ℕ → A, ∀ n, truncate n x =
      truncate n (∑ i ∈ range n, (verschiebung ^ i) (s (a i))) := by
  -- Remove a representative and divide the remainder by Verschiebung.
  have step (y : W A) : ∃ z, verschiebung z = y - s (y.coeff 0) := by
    rw [← pow_one (verschiebung (π := π) (A := A)),
      ← truncate_eq_zero_iff_exists_verschiebung_pow, map_sub, sub_eq_zero]
    ext i
    simp [Subsingleton.elim i 0, hs]
  choose r hr using step
  let a (i : ℕ) := (r^[i] x).coeff 0
  have rem_eq (n : ℕ) : x - (∑ i ∈ range n, (verschiebung ^ i) (s (a i))) =
      (verschiebung ^ n) (r^[n] x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ← sub_sub, ih, ← map_sub, pow_succ, mul_apply_eq_comp,
        Function.iterate_succ_apply', hr]
  have ha (n : ℕ) : truncate n x =
      truncate n (∑ i ∈ range n, (verschiebung ^ i) (s (a i))) := by
    rw [← sub_eq_zero, ← map_sub, rem_eq, truncate_verschiebung_pow]
  refine ⟨a, ha, fun b hb ↦ ?_⟩
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    -- Cancel the already determined digits before reading the last coordinate.
    have h := (hb (n + 1)).symm.trans (ha (n + 1))
    have hsum : (∑ i ∈ range n, (verschiebung ^ i) (s (b i))) =
        ∑ i ∈ range n, (verschiebung ^ i) (s (a i)) :=
      sum_congr rfl fun i hi ↦ by rw [ih i (mem_range.mp hi)]
    rw [sum_range_succ, sum_range_succ, hsum, map_add, map_add, add_right_inj] at h
    simpa only [coeff_truncate, Fin.val_last, verschiebung_pow_coeff_self, hs] using
      congrArg (fun z ↦ z.coeff (Fin.last n)) h

/-- The relation `V F = π` for matching powers on residue algebras. -/
theorem verschiebung_pow_frobenius_pow (hπ : algebraMap O A π = 0) (n : ℕ) (x : W A) :
    (verschiebung ^ n) ((frobenius ^ n) x) = algebraMap O (W A) π ^ n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ' frobenius, mul_apply_eq_comp, AlgHom.mul_apply,
      verschiebung_frobenius hπ, ← Algebra.smul_def, map_smul, ih, Algebra.smul_def,
      ← mul_assoc, pow_succ']

/-- When `π` vanishes and the `q`-power map is onto, the `π`-adic filtration on Witt vectors
is the truncation filtration. No injectivity of the power map is needed. -/
theorem pow_dvd_iff_truncate_eq_zero (hπ : algebraMap O A π = 0)
    (hq : Function.Surjective fun a : A ↦ a ^ q) (n : ℕ) (x : W A) :
    algebraMap O (W A) π ^ n ∣ x ↔ truncate n x = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [← verschiebung_pow_frobenius_pow hπ, truncate_verschiebung_pow]
  · rw [truncate_eq_zero_iff_exists_verschiebung_pow]
    rintro ⟨y, rfl⟩
    have hs := hq.iterate n
    rw [pow_iterate] at hs
    choose b hb using fun i ↦ hs (y.coeff i)
    have he : (frobenius ^ n) (mk b : W A) = y := by
      ext i
      rw [coeff_frobenius_pow_of_algebraMap_eq_zero hπ, coeff_mk]
      exact hb i
    exact ⟨mk b, by rw [← he, verschiebung_pow_frobenius_pow hπ]⟩

/-- The coordinate comparison at `π = q = p` intertwines the two Verschiebung operators. -/
theorem ringEquivWittVector_verschiebung {p : ℕ} [Fact p.Prime]
    [Fact (maximalIdeal O = Ideal.span {(p : O)})] [Fact ((p : O) ∈ nonZeroDivisors O)]
    (hq : q = p) (x : RamifiedWittVector (p : O) A) :
    ringEquivWittVector hq (verschiebung x) =
      _root_.WittVector.verschiebung (ringEquivWittVector hq x) := by
  ext n
  cases n <;> simp [coeff_ringEquivWittVector]

end TauCeti.RamifiedWittVector
