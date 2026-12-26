/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.IdealEntries
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.RingTheory.AdicCompletion.Pi
import TauCeti.RingTheory.AdicCompletion.Surjective

/-!
# Diagonal gauges over a complete ring with an endomorphism

Let `W` be a `π`-adically complete ring, let `φ` be an endomorphism of `W` which fixes `π`, and let
`K` be a `W`-algebra in which `π` becomes a unit, with an endomorphism `σ` extending `φ`. For
`W = W(S)`, `π = p` and `φ` a power of the Witt vector Frobenius one can take `K = W(S)[1/p]`.

A `σ`-semilinear map of `K ^ n` with matrix `M` has matrix `U⁻¹ M σ(U)` after the change of basis
`U`. This file shows that a matrix `M = A D`, with `D` the diagonal matrix of the powers `π ^ d i`,
`d i ∈ ℤ`, and `A ≡ 1` modulo `π`, can be brought to the form `D` by a matrix `U ∈ GL_n(W)` with
`U ≡ 1` modulo `π`, as soon as `φ` and `x ↦ x - φ x` are surjective modulo `π`.

## Main results

* `TauCeti.IsAdicComplete.exists_inv_mul_mul_map_eq_diagonal`: the diagonal gauge.

## Implementation notes

Write `A = 1 + π B` and look for `U = 1 + π X`. The equation `A D σ(U) = U D` says that
`A V = U` for a matrix `V = 1 + π Z` with `V D = D σ(U)`. Both relations hold if there is a matrix
`Y` with `X i j = π ^ (d j - d i)⁺ Y i j`, `Z i j = π ^ (d i - d j)⁺ φ (Y i j)` and `X - A Z = B`.
The left hand side of the last equation is additive in `Y`, and modulo `π` its `(i, j)` entry is
`Y i j`, `Y i j - φ (Y i j)` or `-φ (Y i j)`, according to the sign of `d i - d j`. So it is
surjective modulo `π`, and hence surjective by successive approximation. No assumption on zero
divisors is needed.

## References

* K. S. Kedlaya and R. Liu, *Relative `p`-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Lemma 7.4.4.
-/

public section

open Function Ideal Matrix

namespace TauCeti.IsAdicComplete

variable {ι W k K : Type*} [CommRing W] [CommRing k] {π : W} {φ : W →+* W} {ρ : W →+* k}

/-- The equation for one entry modulo `π`: one of the two powers of `π` is `1`, and the other one
vanishes modulo `π` unless `e = 0`. -/
private theorem exists_map_pow_toNat_mul_sub_eq (hπ : ρ π = 0) (hφ : Surjective fun x ↦ ρ (φ x))
    (hφ' : Surjective fun x ↦ ρ (x - φ x)) (e : ℤ) (b : k) :
    ∃ y, ρ (π ^ (-e).toNat * y - π ^ e.toNat * φ y) = b := by
  rcases lt_trichotomy e 0 with he | rfl | he
  · obtain ⟨y, hy⟩ := hφ (-b)
    exact ⟨y, by simp_all [Int.toNat_of_nonpos he.le]⟩
  · obtain ⟨y, hy⟩ := hφ' b
    exact ⟨y, by simpa using hy⟩
  · obtain ⟨y, hy⟩ := hφ b
    exact ⟨φ y, by simp_all [Int.toNat_of_nonpos (neg_nonpos.2 he.le)]⟩

variable [Fintype ι] [DecidableEq ι]

/-- The linear equation `X - A Z = B` for matrices `X` and `Z` with `D φ(X) = Z D`, where `D` is the
diagonal matrix of the `π ^ d i`; the last relation is written without negative powers of `π`. -/
private theorem exists_sub_mul_eq [IsAdicComplete (span {π}) W] (hρ : RingHom.ker ρ = span {π})
    (hφπ : φ π = π) (hφ : Surjective fun x ↦ ρ (φ x)) (hφ' : Surjective fun x ↦ ρ (x - φ x))
    {A : Matrix ι ι W} (hA : A.map ρ = 1) (d : ι → ℤ) (B : Matrix ι ι W) :
    ∃ X Z : Matrix ι ι W, X - A * Z = B ∧
      ∀ i j, π ^ (d j - d i).toNat * Z i j = π ^ (d i - d j).toNat * φ (X i j) := by
  have hπ : ρ π = 0 := RingHom.mem_ker.1 (hρ ▸ mem_span_singleton_self π)
  have : IsAdicComplete (span {π}) (Matrix ι ι W) :=
    inferInstanceAs (IsAdicComplete (span {π}) (ι → ι → W))
  let X (Y : Matrix ι ι W) : Matrix ι ι W := of fun i j ↦ π ^ (d j - d i).toNat * Y i j
  let Z (Y : Matrix ι ι W) : Matrix ι ι W := of fun i j ↦ π ^ (d i - d j).toNat * φ (Y i j)
  let T : Matrix ι ι W →+ Matrix ι ι W := .mk' (fun Y ↦ X Y - A * Z Y) fun Y Y' ↦ by
    have hX : X (Y + Y') = X Y + X Y' := by ext; simp [X, mul_add]
    have hZ : Z (Y + Y') = Z Y + Z Y' := by ext; simp [Z, mul_add]
    rw [hX, hZ, Matrix.mul_add, add_sub_add_comm]
  suffices hT : Surjective T by
    obtain ⟨Y, hY⟩ := hT B
    exact ⟨X Y, Z Y, hY, fun i j ↦ by simp [X, Z, hφπ, mul_left_comm]⟩
  refine T.surjective_of_forall_exists_sub_eq_smul (a := π) (b := π) (fun Y ↦ ?_) fun B ↦ ?_
  · have hX : X (π • Y) = π • X Y := by ext; simp [X, mul_left_comm]
    have hZ : Z (π • Y) = π • Z Y := by ext; simp [Z, hφπ, mul_left_comm]
    simp [T, hX, hZ, smul_sub]
  · -- modulo `π` the equation decouples into one equation for each entry
    choose Y hY using fun i j ↦ exists_map_pow_toNat_mul_sub_eq hπ hφ hφ' (d i - d j) (ρ (B i j))
    have hTY : (T (of Y)).map ρ = B.map ρ := by
      have : (T (of Y)).map ρ = (X (of Y)).map ρ - (Z (of Y)).map ρ := by
        simp [T, Matrix.map_sub, Matrix.map_mul, hA]
      rw [this]
      ext i j
      simpa [X, Z] using hY i j
    exact ⟨of Y, (map_eq_zero_iff_exists_eq_smul (f := ρ) hρ).1 <| by
      rw [Matrix.map_sub ρ (map_sub ρ), hTY, sub_self]⟩

/-- If `U` and `V` satisfy `D φ(U) = V D`, for `D` the diagonal matrix of the `π ^ d i`, written
without negative powers of `π`, then the equation holds in every algebra in which `π` is a unit. -/
private theorem diagonal_mul_map_map_eq [CommRing K] [Algebra W K] {σ : K →+* K}
    (hσ : ∀ x, σ (algebraMap W K x) = algebraMap W K (φ x)) {u : Kˣ}
    (hu : (u : K) = algebraMap W K π) {d : ι → ℤ} {U V : Matrix ι ι W}
    (h : ∀ i j, π ^ (d j - d i).toNat * V i j = π ^ (d i - d j).toNat * φ (U i j)) :
    diagonal (fun i ↦ ((u ^ d i : Kˣ) : K)) * (U.map (algebraMap W K)).map σ =
      V.map (algebraMap W K) * diagonal fun i ↦ ((u ^ d i : Kˣ) : K) := by
  ext i j
  have hK := congr(algebraMap W K $(h i j))
  have hd : u ^ d i * u ^ (d j - d i).toNat = u ^ d j * u ^ (d i - d j).toNat := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add, ← zpow_add]
    congr 1
    omega
  replace hd := congr(($hd : K))
  simp only [map_mul, map_pow, ← hu, Units.val_mul, Units.val_pow_eq_pow_val] at hK hd
  rw [diagonal_mul, mul_diagonal, Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, hσ]
  refine (u ^ (d i - d j).toNat).isUnit.mul_left_cancel ?_
  rw [Units.val_pow_eq_pow_val]
  linear_combination (-((u ^ d i : Kˣ) : K)) * hK + algebraMap W K (V i j) * hd

/-- **Diagonal gauge.** Let `W` be a `π`-adically complete ring and `ρ : W → k` a ring map with
kernel `(π)`. Let `φ` be an endomorphism of `W` which fixes `π`, such that `φ` and `x ↦ x - φ x` are
surjective modulo `π`. Let `K` be a `W`-algebra in which the image `u` of `π` is a unit, and let `σ`
be an endomorphism of `K` compatible with `φ`.

If `A` is a square matrix over `W` which is congruent to `1` modulo `π`, and `D` is a diagonal
matrix with entries `u ^ d i`, `d i ∈ ℤ`, then there is an invertible matrix `U` over `W`, congruent
to `1` modulo `π`, with `U⁻¹ (A D) σ(U) = D` over `K`. -/
theorem exists_inv_mul_mul_map_eq_diagonal [IsAdicComplete (span {π}) W]
    (hρ : RingHom.ker ρ = span {π}) (hφπ : φ π = π) (hφ : Surjective fun x ↦ ρ (φ x))
    (hφ' : Surjective fun x ↦ ρ (x - φ x)) [CommRing K] [Algebra W K] {σ : K →+* K}
    (hσ : ∀ x, σ (algebraMap W K x) = algebraMap W K (φ x)) {u : Kˣ}
    (hu : (u : K) = algebraMap W K π) {A : Matrix ι ι W} (hA : A.map ρ = 1) (d : ι → ℤ) :
    ∃ U : GL ι W, U.val.map ρ = 1 ∧
      (GeneralLinearGroup.map (algebraMap W K) U)⁻¹.val *
          (A.map (algebraMap W K) * diagonal fun i ↦ ((u ^ d i : Kˣ) : K)) *
        (GeneralLinearGroup.map (algebraMap W K) U).val.map σ =
      diagonal fun i ↦ ((u ^ d i : Kˣ) : K) := by
  -- a matrix is congruent to `1` exactly when it is `1 + π C` for some `C`
  have hone (M : Matrix ι ι W) : M.map ρ = 1 ↔ ∃ C, M - 1 = π • C := by
    rw [← map_eq_zero_iff_exists_eq_smul (f := ρ) hρ, Matrix.map_sub ρ (map_sub ρ),
      Matrix.map_one ρ (map_zero ρ) (map_one ρ), sub_eq_zero]
  obtain ⟨B, hB⟩ := (hone A).1 hA
  obtain ⟨X, Z, hXZ, h⟩ := exists_sub_mul_eq hρ hφπ hφ hφ' hA d B
  have hAZ : A * (1 + π • Z) = 1 + π • X := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, sub_eq_iff_eq_add.1 hXZ, smul_add, ← hB]
    abel
  have hX : (1 + π • X).map ρ = 1 := (hone _).2 ⟨X, add_sub_cancel_left _ _⟩
  have hunit : IsUnit (1 + π • X) := by
    have : IsLocalHom ρ :=
      (RingHom.isLocalHom_iff_ker_le_jacobson hφ.of_comp).2 (hρ ▸ IsAdicComplete.le_jacobson _)
    exact (Matrix.isUnit_map_iff ρ _).1 (hX ▸ isUnit_one)
  have hU : (GeneralLinearGroup.map (algebraMap W K) hunit.unit).val =
      (1 + π • X).map (algebraMap W K) := by
    ext i j
    rw [GeneralLinearGroup.map_apply, IsUnit.unit_spec, Matrix.map_apply]
  refine ⟨hunit.unit, by simpa using hX, ?_⟩
  rw [Matrix.mul_assoc, Units.inv_mul_eq_iff_eq_mul, hU, Matrix.mul_assoc,
    diagonal_mul_map_map_eq hσ hu (V := 1 + π • Z) fun i j ↦ ?_, ← Matrix.mul_assoc,
    ← Matrix.map_mul, hAZ]
  rcases eq_or_ne i j with rfl | hij
  · simpa [hφπ] using congr(1 + π * $(h i i))
  · simpa [hφπ, hij, mul_left_comm] using congr(π * $(h i j))

end TauCeti.IsAdicComplete
