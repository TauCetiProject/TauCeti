/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic

import TauCeti.Data.Finset.Pi
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Parahoric

/-!
# Parahoric-invariant vectors and swap sums over local rings

Let `A` be a commutative local ring with maximal ideal `𝔪` and finite residue field `k` of
cardinality `q`, and let `n` be a finite linearly ordered index type. For `m : n`, consider the
parahoric subgroup `P_m := parahoricSubgroup (fun i ↦ OrderDual.toDual (min i m)) 𝔪` of `GL_n(A)`
(matrices with `g i j ∈ 𝔪` whenever `j < i` and `j < m`) and its subgroup `P'_m` where row `m` also
lies in `𝔪` off the diagonal (`parahoricSubgroup (Function.update (fun i ↦
WithBot.some (OrderDual.toDual (min i m))) m ⊥) 𝔪`).

Given an `R`-linear representation `ρ` of `GL_n(A)` on `V`, an Iwahori-invariant `R`-linear map
`φ : V →ₗ[R] W`, and a vector `x : V` fixed by every `p ∈ P_m` whose column `m` lies in `𝔪` off the
diagonal, this file constructs a `P_m`-invariant vector `y` and a `P'_m`-invariant vector `z` whose
values under `φ` (and its twists by the transpositions `(m i)`) are explicit weighted sums of
`a j := ((q - 1) * q ^ #{r : n | r < j}) • φ (ρ (permutationGL (Equiv.swap m j)) x)` for `j ≥ m`:

* `φ y = ∑ j : n with m ≤ j, a j`;
* `q • φ (ρ (permutationGL (Equiv.swap m i)) z) = (q - 1) • ∑ j : n with i < j, a j + q • a i`
  for every `i ≥ m`.

These vectors are obtained by summing `ρ p x` over the residue-field columns `c : n → k` arising as
column `m` mod `𝔪` of elements of `P_m` (all such columns for `y`, and those with `c m ≠ 0` for
`z`), and counting the columns by their last nonzero coordinate
(`TauCeti.sum_by_last_nonzero_coord`).

## Main results

* `Representation.exists_parahoric_invariant_and_swap_sum`: existence of the `P_m`-invariant vector
  `y` and `P'_m`-invariant vector `z` with the swap-sum formulas above.

## References

* W. Casselman, *The unramified principal series of `p`-adic groups. I. The spherical function*,
  Compositio Math. **40** (1980), 387–406.
* Adapted from `src/Lib/LocalGL/Iwahori/SphericalExponents.lean` in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC):
  `New.exists_compactMean_and_swap_eq_sum`, generalized here to any commutative local ring with
  finite residue field, any finite linearly ordered index type, and any `R`-linear representation
  without smoothness or averaging hypotheses.
-/

public section

open Finset Matrix

namespace Representation

private theorem parahoric_residue_col_mul {A n : Type*} [CommRing A] [IsLocalRing A]
    [Fintype n] [LinearOrder n] (m : n)
    (g q : TauCeti.parahoricSubgroup (fun i : n ↦ OrderDual.toDual (min i m))
      (IsLocalRing.maximalIdeal A)) :
    (GeneralLinearGroup.map (IsLocalRing.residue A) g.val).val *ᵥ
        (GeneralLinearGroup.map (IsLocalRing.residue A) q.val).val.col m =
      (GeneralLinearGroup.map (IsLocalRing.residue A) (g * q).val).val.col m := by
  ext r
  simp only [Subgroup.coe_mul, map_mul, Units.val_mul, Matrix.mulVec, dotProduct,
    Matrix.col_apply, Matrix.mul_apply]

private theorem extend_parahoric_col_apply_col {R A n V : Type*} [Semiring R] [CommRing A]
    [IsLocalRing A] [Fintype n] [LinearOrder n] [AddCommMonoid V] [Module R V]
    (ρ : Representation R (GL n A) V) (m : n) (x : V)
    (hx : ∀ p ∈ TauCeti.parahoricSubgroup (fun i : n ↦ OrderDual.toDual (min i m))
      (IsLocalRing.maximalIdeal A),
      (∀ r ≠ m, (p : Matrix n n A) r m ∈ IsLocalRing.maximalIdeal A) → ρ p x = x)
    (p : TauCeti.parahoricSubgroup (fun i : n ↦ OrderDual.toDual (min i m))
      (IsLocalRing.maximalIdeal A)) :
    let P := TauCeti.parahoricSubgroup (fun i : n ↦ OrderDual.toDual (min i m))
      (IsLocalRing.maximalIdeal A)
    let col (q : P) : n → IsLocalRing.ResidueField A :=
      (GeneralLinearGroup.map (IsLocalRing.residue A) q.val).val.col m
    Function.extend col (fun q : P ↦ ρ q.val x) 0 (col p) = ρ p.val x := by
  intro P col
  refine Function.FactorsThrough.extend_apply (fun u t hut ↦ ?_) _ p
  have hcol : col (t⁻¹ * u) = col 1 := by
    dsimp only [col] at hut ⊢
    rw [← parahoric_residue_col_mul, hut, parahoric_residue_col_mul, inv_mul_cancel]
  have hfix : ρ (t⁻¹ * u).val x = x := hx _ (t⁻¹ * u).property fun r hr ↦
    (IsLocalRing.residue_eq_zero_iff _).mp (by simpa [col, hr] using congrFun hcol r)
  calc ρ u.val x = ρ (t * (t⁻¹ * u)).val x := by rw [mul_inv_cancel_left]
    _ = ρ t.val (ρ (t⁻¹ * u).val x) := by rw [Subgroup.coe_mul, map_mul, mul_apply_eq_comp]
    _ = ρ t.val x := congrArg (ρ t.val) hfix

private theorem apply_extend_parahoric_col_mulVec {R A n V : Type*} [Semiring R] [CommRing A]
    [IsLocalRing A] [Fintype n] [LinearOrder n] [AddCommMonoid V] [Module R V]
    (ρ : Representation R (GL n A) V) (m : n) (x : V)
    (hx : ∀ p ∈ TauCeti.parahoricSubgroup (fun i : n ↦ OrderDual.toDual (min i m))
      (IsLocalRing.maximalIdeal A),
      (∀ r ≠ m, (p : Matrix n n A) r m ∈ IsLocalRing.maximalIdeal A) → ρ p x = x)
    (g : TauCeti.parahoricSubgroup (fun i : n ↦ OrderDual.toDual (min i m))
      (IsLocalRing.maximalIdeal A))
    (c : n → IsLocalRing.ResidueField A) :
    let P := TauCeti.parahoricSubgroup (fun i : n ↦ OrderDual.toDual (min i m))
      (IsLocalRing.maximalIdeal A)
    let col (q : P) : n → IsLocalRing.ResidueField A :=
      (GeneralLinearGroup.map (IsLocalRing.residue A) q.val).val.col m
    ρ g.val (Function.extend col (fun q : P ↦ ρ q.val x) 0 c) =
      Function.extend col (fun q : P ↦ ρ q.val x) 0
        ((GeneralLinearGroup.map (IsLocalRing.residue A) g.val).val *ᵥ c) := by
  intro P col
  by_cases hc : ∃ p : P, col p = c
  · obtain ⟨p, rfl⟩ := hc
    rw [extend_parahoric_col_apply_col ρ m x hx p, ← mul_apply_eq_comp, ← map_mul,
      ← Subgroup.coe_mul]
    dsimp only [col]
    rw [parahoric_residue_col_mul]
    exact (extend_parahoric_col_apply_col ρ m x hx (g * p)).symm
  · have hc' : ¬∃ p : P,
        col p = (GeneralLinearGroup.map (IsLocalRing.residue A) g.val).val *ᵥ c := by
      rintro ⟨p, hp⟩
      refine hc ⟨g⁻¹ * p, ?_⟩
      dsimp only [col] at hp ⊢
      rw [← parahoric_residue_col_mul, hp, Matrix.mulVec_mulVec, ← Units.val_mul,
        ← map_mul, ← Subgroup.coe_mul, inv_mul_cancel, Subgroup.coe_one, map_one,
        Units.val_one, Matrix.one_mulVec]
    rw [Function.extend_apply' _ _ c hc, Function.extend_apply' _ _ _ hc',
      Pi.zero_apply, Pi.zero_apply, map_zero]

private theorem apply_extend_parahoric_col {R A n V W : Type*} [Semiring R] [CommRing A]
    [IsLocalRing A] [Fintype n] [LinearOrder n] [AddCommMonoid V] [Module R V] [AddCommMonoid W]
    [Module R W] [DecidableEq (IsLocalRing.ResidueField A)] (ρ : Representation R (GL n A) V)
    (φ : V →ₗ[R] W) (m : n) (x : V)
    (hx : ∀ p ∈ TauCeti.parahoricSubgroup (fun i : n ↦ OrderDual.toDual (min i m))
      (IsLocalRing.maximalIdeal A),
      (∀ r ≠ m, (p : Matrix n n A) r m ∈ IsLocalRing.maximalIdeal A) → ρ p x = x)
    (hφ : ∀ k ∈ TauCeti.iwahori n A, ∀ z : V, φ (ρ k z) = φ z)
    (c : n → IsLocalRing.ResidueField A) :
    let P := TauCeti.parahoricSubgroup (fun i : n ↦ OrderDual.toDual (min i m))
      (IsLocalRing.maximalIdeal A)
    let col (p : P) : n → IsLocalRing.ResidueField A :=
      (GeneralLinearGroup.map (IsLocalRing.residue A) p.val).val.col m
    φ (Function.extend col (fun p : P ↦ ρ p.val x) 0 c) =
      ∑ j : n with m ≤ j ∧ c j ≠ 0 ∧ ∀ r > j, c r = 0,
        φ (ρ (TauCeti.permutationGL (Equiv.swap m j)) x) := by
  intro P col
  let S : Finset n := univ.filter fun r ↦ m ≤ r ∧ c r ≠ 0
  by_cases hS : S.Nonempty
  · let j := S.max' hS
    have ⟨hmj, hcj⟩ : m ≤ j ∧ c j ≠ 0 := (mem_filter.mp (max'_mem S hS)).right
    have hbelow : ∀ r > j, c r = 0 := fun r hr ↦ by
      by_contra hne
      exact not_le_of_gt hr (le_max' S r (mem_filter.mpr ⟨mem_univ r, hmj.trans hr.le, hne⟩))
    obtain ⟨u, hu, hcol⟩ := TauCeti.exists_mem_iwahori_mul_swap_residue_col_eq (m := m) hcj hbelow
    have huP : u ∈ P := Antitone.upperTriangularCongruenceSubgroup_le_parahoricSubgroup
      (τ := fun i : n ↦ OrderDual.toDual (min i m))
      (fun _ _ hab ↦ OrderDual.toDual_le_toDual.mpr (min_le_min_right m hab)) _ hu
    let s : P := ⟨TauCeti.permutationGL (Equiv.swap m j),
      TauCeti.permutationGL_swap_mem_parahoricSubgroup_min _ hmj⟩
    rw [sum_eq_single j]
    · have hcol' : c = col (⟨u, huP⟩ * s) := hcol.symm
      rw [hcol', extend_parahoric_col_apply_col ρ m x hx]
      simpa [s, map_mul, mul_apply_eq_comp] using hφ u hu (ρ s.val x)
    · intro r hr hne
      have hlt := (mem_filter.mp hr).right
      rcases lt_or_gt_of_ne hne with hrj | hjr
      · exact absurd (hlt.right.right j hrj) hcj
      · exact absurd (hbelow r hjr) hlt.right.left
    · intro hnot; exact absurd (mem_filter.mpr ⟨mem_univ j, hmj, hcj, hbelow⟩) hnot
  · have hvan : ∀ r ≥ m, c r = 0 := fun r hr ↦ by
      by_contra hne; exact hS ⟨r, mem_filter.mpr ⟨mem_univ r, hr, hne⟩⟩
    have hnot : ¬∃ p : P, col p = c := fun ⟨p, hp⟩ ↦
      TauCeti.not_exists_mem_parahoricSubgroup_min_residue_col_eq_of_vanish hvan
        ⟨p.val, p.property, hp⟩
    rw [Function.extend_apply' _ _ c hnot, Pi.zero_apply, map_zero]
    exact (sum_eq_zero fun j hj ↦
      absurd (hvan j (mem_filter.mp hj).right.left) (mem_filter.mp hj).right.right.left).symm

private theorem apply_sum_extend_parahoric_col {R A n V : Type*} [Semiring R] [CommRing A]
    [IsLocalRing A] [Fintype (IsLocalRing.ResidueField A)]
    [DecidableEq (IsLocalRing.ResidueField A)] [Fintype n] [LinearOrder n] [AddCommMonoid V]
    [Module R V] (ρ : Representation R (GL n A) V) (m : n) (x : V)
    (hx : ∀ p ∈ TauCeti.parahoricSubgroup (fun i : n ↦ OrderDual.toDual (min i m))
      (IsLocalRing.maximalIdeal A),
      (∀ r ≠ m, (p : Matrix n n A) r m ∈ IsLocalRing.maximalIdeal A) → ρ p x = x)
    (g : TauCeti.parahoricSubgroup (fun i : n ↦ OrderDual.toDual (min i m))
      (IsLocalRing.maximalIdeal A))
    (I : Finset n) (i : n)
    (hrow : ∀ a ∈ I, ∀ r ≠ a, (GeneralLinearGroup.map (IsLocalRing.residue A) g.val).val i r = 0) :
    let P := TauCeti.parahoricSubgroup (fun i : n ↦ OrderDual.toDual (min i m))
      (IsLocalRing.maximalIdeal A)
    let col (p : P) : n → IsLocalRing.ResidueField A :=
      (GeneralLinearGroup.map (IsLocalRing.residue A) p.val).val.col m
    ρ g.val (∑ c : n → IsLocalRing.ResidueField A with ∀ s ∈ I, c s ≠ 0,
        Function.extend col (fun p : P ↦ ρ p.val x) 0 c) =
      ∑ c : n → IsLocalRing.ResidueField A with ∀ s ∈ I.image (fun _ ↦ i), c s ≠ 0,
        Function.extend col (fun p : P ↦ ρ p.val x) 0 c := by
  intro P col
  let red : GL n (IsLocalRing.ResidueField A) :=
    GeneralLinearGroup.map (IsLocalRing.residue A) g.val
  have htoLin (c : n → IsLocalRing.ResidueField A) :
      red.toLin.toLinearEquiv c = red.val *ᵥ c := by
    simp only [LinearMap.GeneralLinearGroup.toLinearEquiv, LinearEquiv.coe_mk,
      GeneralLinearGroup.toLin_apply, Matrix.mulVecLin_apply]
  have hentry (a : n) (ha : a ∈ I) (c : n → IsLocalRing.ResidueField A) :
      (red.val *ᵥ c) i = 0 ↔ c a = 0 := by
    have hne : red.val i a ≠ 0 := fun h0 ↦ red.det_ne_zero
      (Matrix.det_eq_zero_of_row_eq_zero i fun r ↦ if hr : r = a then hr ▸ h0 else hrow a ha r hr)
    rw [mulVec, dotProduct, sum_eq_single a (fun r _ hr ↦ by simp [red, hrow a ha r hr])
      (fun h ↦ absurd (mem_univ a) h), mul_eq_zero, or_iff_right hne]
  rw [map_sum]
  refine sum_equiv red.toLin.toLinearEquiv.toEquiv (fun c ↦ ?_) (fun c _ ↦ ?_)
  · simp only [mem_filter, mem_univ, true_and, mem_image, LinearEquiv.coe_toEquiv, htoLin]
    exact ⟨fun hc _ ⟨a, ha, h⟩ ↦ h ▸ (hentry a ha c).not.mpr (hc a ha),
      fun hc a ha ↦ (hentry a ha c).not.mp (hc i ⟨a, ha, rfl⟩)⟩
  · rw [LinearEquiv.coe_toEquiv, htoLin]
    exact apply_extend_parahoric_col_mulVec ρ m x hx g c

private theorem swap_sum_coeff_mul_eq {n : Type*} [Fintype n] [LinearOrder n] (q : ℕ)
    {i j : n} (hij : i < j) :
    q * ((q - 1) ^ #(insert j ({i} : Finset n)) *
        q ^ #{r : n | r < j ∧ r ∉ ({i} : Finset n)}) =
      (q - 1) * ((q - 1) * q ^ #{r : n | r < j}) := by
  have hsub : (univ.filter fun r : n ↦ r < j ∧ r ∉ ({i} : Finset n)) =
      (univ.filter fun r : n ↦ r < j).erase i := by
    ext r
    simp only [mem_filter, mem_univ, true_and, mem_singleton, mem_erase, and_comm]
  have hcard : #{r : n | r < j ∧ r ∉ ({i} : Finset n)} + 1 = #{r : n | r < j} := by
    rw [hsub]
    exact card_erase_add_one (mem_filter.mpr ⟨mem_univ i, hij⟩)
  rw [card_pair hij.ne', ← hcard]
  ring

/-- Given an `R`-linear representation `ρ` of `GL_n(A)` over a commutative local ring `A` with
finite residue field `k` of cardinality `q`, an Iwahori-invariant `R`-linear map `φ : V →ₗ[R] W`,
and a vector `x : V` fixed by every `p` in the parahoric subgroup
`P_m = parahoricSubgroup (fun i ↦ OrderDual.toDual (min i m)) 𝔪` whose column `m` lies in `𝔪` off
the diagonal, there exist a `P_m`-invariant vector `y` and a `P'_m`-invariant vector `z` (where
`P'_m` additionally requires row `m` to lie in `𝔪` off the diagonal) whose images under `φ` and its
transposition twists `(m i)` are weighted sums of
`a j = ((q - 1) * q ^ #{r : n | r < j}) • φ (ρ (permutationGL (Equiv.swap m j)) x)` over `j ≥ m`.
-/
theorem exists_parahoric_invariant_and_swap_sum {R A n V W : Type*} [CommRing R] [CommRing A]
    [IsLocalRing A] [Finite (IsLocalRing.ResidueField A)] [Fintype n] [LinearOrder n]
    [AddCommGroup V] [Module R V] [AddCommMonoid W] [Module R W]
    (ρ : Representation R (GL n A) V) (φ : V →ₗ[R] W) (m : n) (x : V)
    (hx : ∀ p ∈ TauCeti.parahoricSubgroup (fun i : n ↦ OrderDual.toDual (min i m))
      (IsLocalRing.maximalIdeal A),
      (∀ r ≠ m, (p : Matrix n n A) r m ∈ IsLocalRing.maximalIdeal A) → ρ p x = x)
    (hφ : ∀ k ∈ TauCeti.iwahori n A, ∀ z : V, φ (ρ k z) = φ z) :
    let q := Nat.card (IsLocalRing.ResidueField A)
    let a (j : n) : W := ((q - 1) * q ^ #{r : n | r < j}) •
      φ (ρ (TauCeti.permutationGL (Equiv.swap m j)) x)
    ∃ y ∈ invariants (ρ.comp (TauCeti.parahoricSubgroup
        (fun i : n ↦ OrderDual.toDual (min i m)) (IsLocalRing.maximalIdeal A)).subtype),
      ∃ z ∈ invariants (ρ.comp (TauCeti.parahoricSubgroup
        (Function.update (fun i : n ↦ WithBot.some (OrderDual.toDual (min i m))) m ⊥)
        (IsLocalRing.maximalIdeal A)).subtype),
        φ y = ∑ j : n with m ≤ j, a j ∧
        ∀ i : n, m ≤ i →
          q • φ (ρ (TauCeti.permutationGL (Equiv.swap m i)) z) =
            (q - 1) • ∑ j : n with i < j, a j + q • a i := by
  let : DecidableEq (IsLocalRing.ResidueField A) := Classical.decEq _
  let : Fintype (IsLocalRing.ResidueField A) := Fintype.ofFinite _
  let k := IsLocalRing.ResidueField A
  let P := TauCeti.parahoricSubgroup (fun i : n ↦ OrderDual.toDual (min i m))
    (IsLocalRing.maximalIdeal A)
  let col (p : P) : n → k := (GeneralLinearGroup.map (IsLocalRing.residue A) p.val).val.col m
  let Y (I : Finset n) : V :=
    ∑ c : n → k with ∀ s ∈ I, c s ≠ 0, Function.extend col (fun p : P ↦ ρ p.val x) 0 c
  have hφ_Y (I : Finset n) : φ (Y I) = ∑ j : n with m ≤ j ∧ ∀ s ∈ I, s ≤ j,
      ((Fintype.card k - 1) ^ #(insert j I) * Fintype.card k ^ #{r : n | r < j ∧ r ∉ I}) •
        φ (ρ (TauCeti.permutationGL (Equiv.swap m j)) x) := by
    simp only [Y, col, map_sum]
    rw [sum_congr rfl fun c _ ↦ apply_extend_parahoric_col ρ φ m x hx hφ c]
    exact TauCeti.sum_by_last_nonzero_coord (k := k) m I _
  refine ⟨Y ∅, fun g ↦ ?_, Y {m}, fun g ↦ ?_, ?_, fun i hi ↦ ?_⟩
  · exact (apply_sum_extend_parahoric_col ρ m x hx g ∅ m (by simp)).trans
      (sum_congr (by ext c; simp) fun _ _ ↦ rfl)
  · refine (apply_sum_extend_parahoric_col ρ m x hx
      ⟨g.val, TauCeti.parahoricSubgroup_update_bot_le_min _ m g.property⟩ {m} m ?_).trans
      (sum_congr (by ext c; simp) fun _ _ ↦ rfl)
    rintro a ha r hr; rw [mem_singleton.mp ha] at hr
    exact (IsLocalRing.residue_eq_zero_iff _).mpr ((TauCeti.mem_parahoricSubgroup _ _).mp
      g.property m r (by simp [hr, WithBot.bot_lt_coe]))
  · simp [hφ_Y, Nat.card_eq_fintype_card, k]
  · let s : P := ⟨TauCeti.permutationGL (Equiv.swap m i),
      TauCeti.permutationGL_swap_mem_parahoricSubgroup_min _ hi⟩
    have hswap : ρ (TauCeti.permutationGL (Equiv.swap m i)) (Y {m}) = Y {i} :=
      (apply_sum_extend_parahoric_col ρ m x hx s {m} i fun a ha r hr ↦ by
        rw [mem_singleton.mp ha] at hr
        simp [s, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, hr.symm]).trans
        (sum_congr (by ext c; simp) fun _ _ ↦ rfl)
    have hind : (univ.filter fun j : n ↦ m ≤ j ∧ ∀ s ∈ ({i} : Finset n), s ≤ j) =
        insert i (univ.filter fun j : n ↦ i < j) := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_singleton, forall_eq, mem_insert]; grind
    have hfilt : (univ.filter fun r : n ↦ r < i ∧ r ∉ ({i} : Finset n)) =
        univ.filter fun r : n ↦ r < i := by
      ext r; simp only [mem_filter, mem_univ, true_and, mem_singleton, and_iff_left_of_imp ne_of_lt]
    rw [hswap, hφ_Y, hind, sum_insert (by simp), smul_add, add_comm, smul_sum, smul_sum]
    refine congrArg₂ (· + ·) (sum_congr rfl fun j hj ↦ ?_) ?_
    · rw [smul_smul, smul_smul, Nat.card_eq_fintype_card]
      exact congrArg (· • _) (swap_sum_coeff_mul_eq (Fintype.card k) (mem_filter.mp hj).right)
    · simp only [hfilt, insert_eq_of_mem (mem_singleton_self i), card_singleton, pow_one,
        Nat.card_eq_fintype_card, k]

end Representation
