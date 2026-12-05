/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic

import TauCeti.Data.Fintype.BigOperators
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Parahoric.Basic

/-!
# Parahoric-invariant vectors and swap sums over local rings

Let `A` be a commutative local ring with maximal ideal `𝔪` and residue field `k`, set
`q := Nat.card k` (which is `0` when `k` is infinite), and let `n` be a finite linearly ordered
index type. For `m : n`, consider the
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

When `k` is finite, these vectors are obtained by summing `ρ p x` over the residue-field columns
`c : n → k` arising as column `m` mod `𝔪` of elements of `P_m` (all such columns for `y`, and
those with `c m ≠ 0` for `z`), and counting the columns by their last nonzero coordinate
(`Fintype.sum_by_last_nonzero_coord`); when `k` is infinite, `q = 0` and `y = z = 0` works
trivially.

## Main results

* `Representation.exists_parahoric_invariant_and_swap_sum`: existence of the `P_m`-invariant vector
  `y` and `P'_m`-invariant vector `z` with the swap-sum formulas above.
* `Representation.apply_permutationGL_swap_self`: the trivial transposition `Equiv.swap m m` acts
  as the identity on any `GL_n(A)`-representation.
* `Representation.exists_parahoric_invariant_and_swap_sum_split`: variant taking
  `TauCeti.parahoricSubgroupMinCol`-invariance and splitting the `j = m` term out of `φ y`.

## References

* W. Casselman, *The unramified principal series of `p`-adic groups. I. The spherical function*,
  Compositio Math. **40** (1980), 387–406.
* Adapted from `src/Lib/LocalGL/Iwahori/SphericalExponents.lean` in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC):
  `New.exists_compactMean_and_swap_eq_sum`, generalized here to any commutative local ring, any
  finite linearly ordered index type, and any `R`-linear representation without smoothness or
  averaging hypotheses.
-/

public section

open Finset Matrix

namespace Representation

private abbrev parahoricMin (A : Type*) [CommRing A] [IsLocalRing A] {n : Type*} [Fintype n]
    [LinearOrder n] (m : n) : Subgroup (GL n A) :=
  TauCeti.parahoricSubgroup (fun i : n ↦ OrderDual.toDual (min i m)) (IsLocalRing.maximalIdeal A)

private def parahoricCol {A n : Type*} [CommRing A] [IsLocalRing A] [Fintype n] [LinearOrder n]
    (m : n) (p : parahoricMin A m) : n → IsLocalRing.ResidueField A :=
  (GeneralLinearGroup.map (IsLocalRing.residue A) p.val).val.col m

private noncomputable def extendParahoricCol {R A n V : Type*} [Semiring R] [CommRing A]
    [IsLocalRing A] [Fintype n] [LinearOrder n] [AddCommMonoid V] [Module R V]
    (ρ : Representation R (GL n A) V) (m : n) (x : V) :
    (n → IsLocalRing.ResidueField A) → V :=
  Function.extend (parahoricCol m) (fun p : parahoricMin A m ↦ ρ p.val x) 0

private theorem parahoricCol_mul {A n : Type*} [CommRing A] [IsLocalRing A] [Fintype n]
    [LinearOrder n] (m : n) (g q : parahoricMin A m) :
    (GeneralLinearGroup.map (IsLocalRing.residue A) g.val).val *ᵥ parahoricCol m q =
      parahoricCol m (g * q) := by
  ext r
  simp only [parahoricCol, Subgroup.coe_mul, map_mul, Units.val_mul, Matrix.mulVec, dotProduct,
    Matrix.col_apply, Matrix.mul_apply]

section Helpers

variable {R A n V : Type*} [Semiring R] [CommRing A] [IsLocalRing A] [Fintype n] [LinearOrder n]
  [AddCommMonoid V] [Module R V]

private theorem extendParahoricCol_apply_col (ρ : Representation R (GL n A) V) (m : n) (x : V)
    (hx : ∀ p ∈ parahoricMin A m,
      (∀ r ≠ m, (p : Matrix n n A) r m ∈ IsLocalRing.maximalIdeal A) → ρ p x = x)
    (p : parahoricMin A m) :
    extendParahoricCol ρ m x (parahoricCol m p) = ρ p.val x := by
  refine Function.FactorsThrough.extend_apply (fun u t hut ↦ ?_) _ p
  have hcol : parahoricCol m (t⁻¹ * u) = parahoricCol m 1 := by
    rw [← parahoricCol_mul, hut, parahoricCol_mul, inv_mul_cancel]
  have hfix : ρ (t⁻¹ * u).val x = x := hx _ (t⁻¹ * u).property fun r hr ↦
    (IsLocalRing.residue_eq_zero_iff _).mp (by
      simpa only [parahoricCol, Matrix.col_apply, GeneralLinearGroup.map_apply, Subgroup.coe_one,
        map_one, Units.val_one, Matrix.one_apply_ne hr] using congrFun hcol r)
  calc ρ u.val x = ρ (t * (t⁻¹ * u)).val x := by rw [mul_inv_cancel_left]
    _ = ρ t.val (ρ (t⁻¹ * u).val x) := by rw [Subgroup.coe_mul, map_mul, mul_apply_eq_comp]
    _ = ρ t.val x := congrArg (ρ t.val) hfix

private theorem apply_extendParahoricCol_mulVec (ρ : Representation R (GL n A) V) (m : n) (x : V)
    (hx : ∀ p ∈ parahoricMin A m,
      (∀ r ≠ m, (p : Matrix n n A) r m ∈ IsLocalRing.maximalIdeal A) → ρ p x = x)
    (g : parahoricMin A m) (c : n → IsLocalRing.ResidueField A) :
    ρ g.val (extendParahoricCol ρ m x c) =
      extendParahoricCol ρ m x
        ((GeneralLinearGroup.map (IsLocalRing.residue A) g.val).val *ᵥ c) := by
  by_cases hc : ∃ p : parahoricMin A m, parahoricCol m p = c
  · obtain ⟨p, rfl⟩ := hc
    rw [extendParahoricCol_apply_col ρ m x hx p, ← mul_apply_eq_comp, ← map_mul,
      ← Subgroup.coe_mul, parahoricCol_mul]
    exact (extendParahoricCol_apply_col ρ m x hx (g * p)).symm
  · have hc' : ¬∃ p : parahoricMin A m,
        parahoricCol m p = (GeneralLinearGroup.map (IsLocalRing.residue A) g.val).val *ᵥ c := by
      rintro ⟨p, hp⟩
      refine hc ⟨g⁻¹ * p, ?_⟩
      rw [← parahoricCol_mul, hp, Matrix.mulVec_mulVec, ← Units.val_mul]
      simp
    simp only [extendParahoricCol, Function.extend_apply' _ _ c hc,
      Function.extend_apply' _ _ _ hc', Pi.zero_apply, map_zero]

private theorem apply_extendParahoricCol {W : Type*} [AddCommMonoid W] [Module R W]
    [DecidableEq (IsLocalRing.ResidueField A)] (ρ : Representation R (GL n A) V) (φ : V →ₗ[R] W)
    (m : n) (x : V)
    (hx : ∀ p ∈ parahoricMin A m,
      (∀ r ≠ m, (p : Matrix n n A) r m ∈ IsLocalRing.maximalIdeal A) → ρ p x = x)
    (hφ : ∀ k ∈ TauCeti.iwahori n A, ∀ z : V, φ (ρ k z) = φ z)
    (c : n → IsLocalRing.ResidueField A) :
    φ (extendParahoricCol ρ m x c) =
      ∑ j : n with m ≤ j ∧ c j ≠ 0 ∧ ∀ r > j, c r = 0,
        φ (ρ (TauCeti.permutationGL (Equiv.swap m j)) x) := by
  let S : Finset n := univ.filter fun r ↦ m ≤ r ∧ c r ≠ 0
  by_cases hS : S.Nonempty
  · let j := S.max' hS
    have ⟨hmj, hcj⟩ : m ≤ j ∧ c j ≠ 0 := (mem_filter.mp (max'_mem S hS)).right
    have hbelow : ∀ r > j, c r = 0 := fun r hr ↦ by
      by_contra hne
      exact not_le_of_gt hr (le_max' S r (mem_filter.mpr ⟨mem_univ r, hmj.trans hr.le, hne⟩))
    obtain ⟨u, hu, hcol⟩ := TauCeti.exists_mem_iwahori_mul_swap_residue_col_eq (m := m) hcj hbelow
    have huP : u ∈ parahoricMin A m :=
      Antitone.upperTriangularCongruenceSubgroup_le_parahoricSubgroup
        (τ := fun i : n ↦ OrderDual.toDual (min i m))
        (fun _ _ hab ↦ OrderDual.toDual_le_toDual.mpr (min_le_min_right m hab)) _ hu
    let s : parahoricMin A m := ⟨TauCeti.permutationGL (Equiv.swap m j),
      TauCeti.permutationGL_swap_mem_parahoricSubgroup_min _ hmj⟩
    rw [sum_eq_single j]
    · have hcol' : c = parahoricCol m (⟨u, huP⟩ * s) := by
        simpa [parahoricCol, Subgroup.coe_mul, s] using hcol.symm
      rw [hcol', extendParahoricCol_apply_col ρ m x hx]
      simpa [s, map_mul, mul_apply_eq_comp] using hφ u hu (ρ s.val x)
    · intro r hr hne
      have hlt := (mem_filter.mp hr).right
      rcases lt_or_gt_of_ne hne with hrj | hjr
      · exact absurd (hlt.right.right j hrj) hcj
      · exact absurd (hbelow r hjr) hlt.right.left
    · intro hnot; exact absurd (mem_filter.mpr ⟨mem_univ j, hmj, hcj, hbelow⟩) hnot
  · have hvan : ∀ r ≥ m, c r = 0 := fun r hr ↦ by
      by_contra hne; exact hS ⟨r, mem_filter.mpr ⟨mem_univ r, hr, hne⟩⟩
    have hnot : ¬∃ p : parahoricMin A m, parahoricCol m p = c := fun ⟨p, hp⟩ ↦
      TauCeti.not_exists_mem_parahoricSubgroup_min_residue_col_eq_of_vanish hvan
        ⟨p.val, p.property, hp⟩
    rw [extendParahoricCol, Function.extend_apply' _ _ c hnot, Pi.zero_apply, map_zero]
    exact (sum_eq_zero fun j hj ↦
      absurd (hvan j (mem_filter.mp hj).right.left) (mem_filter.mp hj).right.right.left).symm

private theorem apply_sum_extendParahoricCol [Fintype (IsLocalRing.ResidueField A)]
    (ρ : Representation R (GL n A) V) (m : n) (x : V)
    (hx : ∀ p ∈ parahoricMin A m,
      (∀ r ≠ m, (p : Matrix n n A) r m ∈ IsLocalRing.maximalIdeal A) → ρ p x = x)
    (g : parahoricMin A m) :
    ρ g.val (∑ c : n → IsLocalRing.ResidueField A, extendParahoricCol ρ m x c) =
      ∑ c : n → IsLocalRing.ResidueField A, extendParahoricCol ρ m x c := by
  rw [map_sum]
  exact Fintype.sum_equiv
    (GeneralLinearGroup.toLin
      (GeneralLinearGroup.map (IsLocalRing.residue A) g.val)).toLinearEquiv.toEquiv
    _ _ fun c ↦ by
      simpa only [LinearEquiv.coe_toEquiv, LinearMap.GeneralLinearGroup.coe_toLinearEquiv,
        GeneralLinearGroup.toLin_apply, Matrix.mulVecLin_apply] using
        apply_extendParahoricCol_mulVec ρ m x hx g c

private theorem apply_sum_extendParahoricCol_ne_zero [Fintype (IsLocalRing.ResidueField A)]
    [DecidableEq (IsLocalRing.ResidueField A)] (ρ : Representation R (GL n A) V) (m : n) (x : V)
    (hx : ∀ p ∈ parahoricMin A m,
      (∀ r ≠ m, (p : Matrix n n A) r m ∈ IsLocalRing.maximalIdeal A) → ρ p x = x)
    (g : parahoricMin A m) (a i : n)
    (hrow : ∀ r ≠ a, (GeneralLinearGroup.map (IsLocalRing.residue A) g.val).val i r = 0) :
    ρ g.val (∑ c : n → IsLocalRing.ResidueField A with c a ≠ 0, extendParahoricCol ρ m x c) =
      ∑ c : n → IsLocalRing.ResidueField A with c i ≠ 0, extendParahoricCol ρ m x c := by
  let red : GL n (IsLocalRing.ResidueField A) :=
    GeneralLinearGroup.map (IsLocalRing.residue A) g.val
  have hentry (c : n → IsLocalRing.ResidueField A) : (red.val *ᵥ c) i = 0 ↔ c a = 0 := by
    have hne : red.val i a ≠ 0 := fun h0 ↦ red.det_ne_zero
      (Matrix.det_eq_zero_of_row_eq_zero i fun r ↦ if hr : r = a then hr ▸ h0 else hrow r hr)
    rw [mulVec, dotProduct, sum_eq_single a (fun r _ hr ↦ by simp [red, hrow r hr])
      (fun h ↦ absurd (mem_univ a) h), mul_eq_zero, or_iff_right hne]
  rw [map_sum]
  refine sum_equiv (GeneralLinearGroup.toLin red).toLinearEquiv.toEquiv (fun c ↦ ?_)
    fun c _ ↦ by
      simpa only [LinearEquiv.coe_toEquiv, LinearMap.GeneralLinearGroup.coe_toLinearEquiv,
        GeneralLinearGroup.toLin_apply, Matrix.mulVecLin_apply, red] using
        apply_extendParahoricCol_mulVec ρ m x hx g c
  simp only [mem_filter, mem_univ, true_and, LinearEquiv.coe_toEquiv,
    LinearMap.GeneralLinearGroup.coe_toLinearEquiv, GeneralLinearGroup.toLin_apply,
    Matrix.mulVecLin_apply, (hentry c).not]

end Helpers

/-- Given an `R`-linear representation `ρ` of `GL_n(A)` over a commutative local ring `A` with
residue field `k` of cardinality `q = Nat.card k`, an Iwahori-invariant `R`-linear map
`φ : V →ₗ[R] W`, and a vector `x : V` fixed by every `p` in the parahoric subgroup
`P_m = parahoricSubgroup (fun i ↦ OrderDual.toDual (min i m)) 𝔪` whose column `m` lies in `𝔪` off
the diagonal, there exist a `P_m`-invariant vector `y` and a `P'_m`-invariant vector `z` (where
`P'_m` additionally requires row `m` to lie in `𝔪` off the diagonal) whose images under `φ` and its
transposition twists `(m i)` are weighted sums of
`a j = ((q - 1) * q ^ #{r : n | r < j}) • φ (ρ (permutationGL (Equiv.swap m j)) x)` over `j ≥ m`.
-/
theorem exists_parahoric_invariant_and_swap_sum {R A n V W : Type*} [CommRing R] [CommRing A]
    [IsLocalRing A] [Fintype n] [LinearOrder n] [AddCommGroup V] [Module R V] [AddCommMonoid W]
    [Module R W] (ρ : Representation R (GL n A) V) (φ : V →ₗ[R] W) (m : n) (x : V)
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
  by_cases hfin : Finite (IsLocalRing.ResidueField A)
  swap
  · have : Infinite (IsLocalRing.ResidueField A) := not_finite_iff_infinite.mp hfin
    exact ⟨0, zero_mem _, 0, zero_mem _, by simp, fun _ _ ↦ by simp⟩
  let : DecidableEq (IsLocalRing.ResidueField A) := Classical.decEq _
  let : Fintype (IsLocalRing.ResidueField A) := Fintype.ofFinite _
  let k := IsLocalRing.ResidueField A
  let y : V := ∑ c : n → k, extendParahoricCol ρ m x c
  let zAt (i : n) : V := ∑ c : n → k with c i ≠ 0, extendParahoricCol ρ m x c
  refine ⟨y, ?_, zAt m, ?_, ?_, fun i hi ↦ ?_⟩
  · simp only [Representation.mem_invariants, MonoidHom.comp_apply, Subgroup.coe_subtype]
    exact fun g ↦ apply_sum_extendParahoricCol ρ m x hx g
  · simp only [Representation.mem_invariants, MonoidHom.comp_apply, Subgroup.coe_subtype]
    intro g
    refine apply_sum_extendParahoricCol_ne_zero ρ m x hx
      ⟨g.val, TauCeti.parahoricSubgroup_update_bot_le_min _ m g.property⟩ m m fun r hr ↦ ?_
    exact (IsLocalRing.residue_eq_zero_iff _).mpr ((TauCeti.mem_parahoricSubgroup _ _).mp
      g.property m r (by simp [hr, WithBot.bot_lt_coe]))
  · rw [map_sum, sum_congr rfl fun c _ ↦ apply_extendParahoricCol ρ φ m x hx hφ c]
    simpa [Nat.card_eq_fintype_card, k] using
      Fintype.sum_by_last_nonzero_coord (k := k) m ∅
        fun j ↦ φ (ρ (TauCeti.permutationGL (Equiv.swap m j)) x)
  · let s : parahoricMin A m := ⟨TauCeti.permutationGL (Equiv.swap m i),
      TauCeti.permutationGL_swap_mem_parahoricSubgroup_min _ hi⟩
    have hswap : ρ (TauCeti.permutationGL (Equiv.swap m i)) (zAt m) = zAt i :=
      apply_sum_extendParahoricCol_ne_zero ρ m x hx s m i fun r hr ↦ by
        simp [s, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, hr.symm]
    have hφz : φ (zAt i) = ∑ j : n with m ≤ j ∧ i ≤ j,
        ((Fintype.card k - 1) ^ #(insert j ({i} : Finset n)) *
          Fintype.card k ^ #{r : n | r < j ∧ r ∉ ({i} : Finset n)}) •
          φ (ρ (TauCeti.permutationGL (Equiv.swap m j)) x) := by
      rw [map_sum, sum_congr rfl fun c _ ↦ apply_extendParahoricCol ρ φ m x hx hφ c]
      simpa only [mem_singleton, forall_eq] using
        Fintype.sum_by_last_nonzero_coord (k := k) m {i}
          fun j ↦ φ (ρ (TauCeti.permutationGL (Equiv.swap m j)) x)
    have hind : (univ.filter fun j : n ↦ m ≤ j ∧ i ≤ j) =
        insert i (univ.filter fun j : n ↦ i < j) := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_insert]; grind
    have hfilt : (univ.filter fun r : n ↦ r < i ∧ r ∉ ({i} : Finset n)) =
        univ.filter fun r : n ↦ r < i := by
      ext r; simp only [mem_filter, mem_univ, true_and, mem_singleton, and_iff_left_of_imp ne_of_lt]
    rw [hswap, hφz, hind, sum_insert (by simp), smul_add, add_comm, smul_sum, smul_sum]
    refine congrArg₂ (· + ·) (sum_congr rfl fun j hj ↦ ?_) ?_
    · rw [smul_smul, smul_smul, Nat.card_eq_fintype_card]
      simpa only [card_singleton, pow_one] using congrArg (· • _)
        (Fintype.pow_card_mul_pow_card_insert_mul_pow_card_filter_lt_notMem
          (Fintype.card k) (Fintype.card k - 1) (I := {i})
          (by simpa only [mem_singleton, forall_eq] using (mem_filter.mp hj).right))
    · simp only [hfilt, insert_eq_of_mem (mem_singleton_self i), card_singleton, pow_one,
        Nat.card_eq_fintype_card, k]

/-- The trivial transposition `Equiv.swap m m` acts as the identity on any
`GL_n(A)`-representation. -/
theorem apply_permutationGL_swap_self {R A n V : Type*} [Semiring R] [CommRing A] [Fintype n]
    [DecidableEq n] [AddCommMonoid V] [Module R V] (ρ : Representation R (GL n A) V) (m : n)
    (v : V) :
    ρ (TauCeti.permutationGL (Equiv.swap m m)) v = v := by
  rw [TauCeti.permutationGL_swap_self, map_one, one_apply_eq_self]

/-- Variant of `exists_parahoric_invariant_and_swap_sum` taking invariance under
`TauCeti.parahoricSubgroupMinCol` and splitting the `j = m` term out of the sum for `φ y`. -/
theorem exists_parahoric_invariant_and_swap_sum_split {R A n V W : Type*} [CommRing R]
    [CommRing A] [IsLocalRing A] [Fintype n] [LinearOrder n] [AddCommGroup V] [Module R V]
    [AddCommMonoid W] [Module R W] (ρ : Representation R (GL n A) V) (φ : V →ₗ[R] W) (m : n)
    (x : V)
    (hx : x ∈ invariants (ρ.comp
      (TauCeti.parahoricSubgroupMinCol (IsLocalRing.maximalIdeal A) m).subtype))
    (hφ : ∀ k ∈ TauCeti.iwahori n A, ∀ z : V, φ (ρ k z) = φ z) :
    let q := Nat.card (IsLocalRing.ResidueField A)
    let a (j : n) : W := ((q - 1) * q ^ #{r : n | r < j}) •
      φ (ρ (TauCeti.permutationGL (Equiv.swap m j)) x)
    ∃ y ∈ invariants (ρ.comp (TauCeti.parahoricSubgroup
        (fun i : n ↦ OrderDual.toDual (min i m)) (IsLocalRing.maximalIdeal A)).subtype),
      ∃ z ∈ invariants (ρ.comp (TauCeti.parahoricSubgroup
        (Function.update (fun i : n ↦ WithBot.some (OrderDual.toDual (min i m))) m ⊥)
        (IsLocalRing.maximalIdeal A)).subtype),
        φ y = ((q - 1) * q ^ #{r : n | r < m}) • φ x + ∑ j : n with m < j, a j ∧
        ∀ i : n, m ≤ i →
          q • φ (ρ (TauCeti.permutationGL (Equiv.swap m i)) z) =
            (q - 1) • ∑ j : n with i < j, a j + q • a i := by
  obtain ⟨y, hy, z, hz, hy_sum, hz_sum⟩ := exists_parahoric_invariant_and_swap_sum ρ φ m x
    (fun p hp hp_col ↦ hx ⟨p, (TauCeti.mem_parahoricSubgroupMinCol _ _ _).mpr ⟨hp, hp_col⟩⟩) hφ
  refine ⟨y, hy, z, hz, ?_, hz_sum⟩
  have herase : (univ.filter (m ≤ ·)).erase m = univ.filter (m < ·) := by
    ext i; simp [lt_iff_le_and_ne, ne_comm, and_comm]
  rw [hy_sum, ← add_sum_erase _ _ (by simp : m ∈ univ.filter (m ≤ ·)), herase,
    apply_permutationGL_swap_self]

end Representation
