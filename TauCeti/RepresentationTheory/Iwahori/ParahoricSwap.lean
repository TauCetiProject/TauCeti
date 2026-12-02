/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic

import Mathlib.LinearAlgebra.Matrix.Adjugate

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

* `TauCeti.sum_by_last_nonzero_coord`: summing a function of the last nonzero coordinate of vectors
  `c : ι → k` that are nonzero on a finset `I`.
* `TauCeti.exists_mem_iwahori_updateCol_one`: lifting a column with a unit at `j` and entries in
  `𝔪` below `j` to an element of `iwahori n A`.
* `TauCeti.permutationGL_swap_mem_parahoricSubgroup_min`: for `m ≤ j`, the transposition matrix
  `permutationGL (Equiv.swap m j)` lies in `P_m`.
* `TauCeti.parahoricSubgroup_update_bot_le_min`: `P'_m ≤ P_m`.
* `TauCeti.exists_mem_iwahori_mul_swap_residue_col_eq`: lifting a residue-field column with last
  nonzero coordinate `j ≥ m` to column `m` of `u * permutationGL (Equiv.swap m j)` with `u ∈ Iw`.
* `TauCeti.not_exists_parahoric_min_residue_col_eq_of_vanish`: a residue-field column vanishing on
  `{r | m ≤ r}` cannot be column `m` mod `𝔪` of any element of `P_m`.
* `Representation.apply_extend_parahoric_col`: evaluating an Iwahori-invariant map on the
  column-indexed extension of `p ↦ ρ p x` in terms of the last nonzero coordinate.
* `Representation.apply_sum_extend_parahoric_col`: action of `P_m` on sums of column-indexed
  vectors supported on a finset `I`.
* `Representation.exists_parahoric_invariant_and_swap_sum`: existence of the `P_m`-invariant vector
  `y` and `P'_m`-invariant vector `z` with the swap-sum formulas above.

## References

* W. Casselman, *The unramified principal series of `p`-adic groups. I. The spherical function*,
  Compositio Math. **40** (1980), 387–406.
* Adapted from `src/Lib/LocalGL/Iwahori/SphericalExponents.lean` in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC):
  `New.sum_by_last_nonzero_coord` and `New.exists_compactMean_and_swap_eq_sum`, generalized here to
  any commutative local ring with finite residue field, any finite linearly ordered index type, and
  any `R`-linear representation without smoothness or averaging hypotheses.
-/

public section

open Finset Matrix

namespace TauCeti

/-- Summing `a j` over the last nonzero coordinate `j ≥ m` of all vectors `c : ι → k` that are
nonzero on a finset `I`: each `j ≥ m` bounding `I` from above occurs
`(|k| - 1) ^ #(insert j I) * |k| ^ #{r : ι | r < j ∧ r ∉ I}` times. -/
theorem sum_by_last_nonzero_coord {k ι M : Type*} [Zero k] [Fintype k] [DecidableEq k]
    [Fintype ι] [LinearOrder ι] [AddCommMonoid M] (m : ι) (I : Finset ι) (a : ι → M) :
    ∑ c : ι → k with ∀ s ∈ I, c s ≠ 0,
      ∑ j : ι with m ≤ j ∧ c j ≠ 0 ∧ ∀ r > j, c r = 0, a j =
      ∑ j : ι with m ≤ j ∧ ∀ s ∈ I, s ≤ j,
        ((Fintype.card k - 1) ^ #(insert j I) *
          Fintype.card k ^ #{r : ι | r < j ∧ r ∉ I}) • a j := by
  let allowed (j r : ι) : Finset k :=
    if r ∈ insert j I then univ.erase 0 else if j < r then {0} else univ
  refine (Finset.sum_comm' (s' := fun j ↦ Fintype.piFinset (allowed j)) fun c j ↦ ?_).trans
    (Finset.sum_congr rfl fun j _ ↦ ?_)
  · simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, allowed]; grind
  · rw [sum_const, Fintype.card_piFinset]
    congr 1
    let below : Finset ι := univ.filter fun r ↦ r < j ∧ r ∉ I
    have hdisj : Disjoint (insert j I) below := by rw [disjoint_left]; grind
    calc ∏ r : ι, #(allowed j r)
        = ∏ r ∈ insert j I ∪ below, #(allowed j r) := by
          refine (Finset.prod_subset (subset_univ _) fun r _ hr ↦ ?_).symm
          have hr1 : r ∉ insert j I := fun h ↦ hr (mem_union_left _ h)
          have hjr : j < r := by grind
          simp only [allowed, ite_eq_right hr1, ite_eq_left hjr, card_singleton]
      _ = (∏ r ∈ insert j I, #(allowed j r)) * ∏ r ∈ below, #(allowed j r) := prod_union hdisj
      _ = (Fintype.card k - 1) ^ #(insert j I) * Fintype.card k ^ #below := by
          congr 1
          · rw [← prod_const]
            exact prod_congr rfl fun r hr ↦ by simp only [allowed, ite_eq_left hr,
              card_erase_of_mem (mem_univ (0 : k)), card_univ]
          · rw [← prod_const]
            exact prod_congr rfl fun r hr ↦ by
              have hlt : r < j := (mem_filter.mp hr).right.left
              have hr1 : r ∉ insert j I := by grind
              simp only [allowed, ite_eq_right hr1, ite_eq_right (not_lt.mpr hlt.le), card_univ]

/-- Over a commutative local ring `A`, replacing column `j` of the identity matrix by a column `c`
whose `j`-th entry is a unit and whose entries below `j` lie in the maximal ideal produces an
element of the Iwahori subgroup `iwahori n A`. -/
theorem exists_mem_iwahori_updateCol_one {A n : Type*} [CommRing A] [IsLocalRing A] [Fintype n]
    [LinearOrder n] {c : n → A} {j : n} (hcj : IsUnit (c j))
    (hc_below : ∀ r > j, c r ∈ IsLocalRing.maximalIdeal A) :
    ∃ u ∈ iwahori n A, (u : Matrix n n A) = Matrix.updateCol 1 j c := by
  have hdet : IsUnit (Matrix.updateCol (1 : Matrix n n A) j c).det := by
    simpa [← Matrix.cramer_apply, Matrix.one_apply] using hcj
  refine ⟨GeneralLinearGroup.mk'' (Matrix.updateCol 1 j c) hdet, ?_, rfl⟩
  rw [iwahori, mem_upperTriangularCongruenceSubgroup_iff]
  intro i l hli
  by_cases hlj : l = j
  · subst hlj; simpa [Matrix.updateCol_self] using hc_below i hli
  · simp [Matrix.updateCol_ne hlj, Matrix.one_apply_ne hli.ne']

/-- For `m ≤ j`, the transposition matrix `permutationGL (Equiv.swap m j)` lies in the parahoric
subgroup `parahoricSubgroup (fun i ↦ OrderDual.toDual (min i m)) I`. -/
theorem permutationGL_swap_mem_parahoricSubgroup_min {R n : Type*} [CommRing R] [Fintype n]
    [LinearOrder n] (I : Ideal R) {m j : n} (hmj : m ≤ j) :
    permutationGL (k := R) (Equiv.swap m j) ∈
      parahoricSubgroup (fun i : n ↦ OrderDual.toDual (min i m)) I := by
  rw [mem_parahoricSubgroup]
  intro a b hab
  have hba : min b m < min a m := OrderDual.ofDual_lt_ofDual.mp hab
  have hbm : b < m := by grind
  have hne : Equiv.swap m j a ≠ b := by
    intro h
    have heq : a = Equiv.swap m j b := by rw [← h, Equiv.swap_apply_self]
    rw [Equiv.swap_apply_of_ne_of_ne hbm.ne (lt_of_lt_of_le hbm hmj).ne] at heq
    grind
  simp [permutationGL_coe, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, hne]

/-- Lowering the weight of `m` to `⊥` refines the parahoric subgroup
`parahoricSubgroup (fun i ↦ OrderDual.toDual (min i m)) I`. -/
theorem parahoricSubgroup_update_bot_le_min {R n : Type*} [CommRing R] [Fintype n] [LinearOrder n]
    (I : Ideal R) (m : n) :
    parahoricSubgroup
        (Function.update (fun i : n ↦ WithBot.some (OrderDual.toDual (min i m))) m ⊥) I ≤
      parahoricSubgroup (fun i : n ↦ OrderDual.toDual (min i m)) I := by
  intro g hg
  rw [mem_parahoricSubgroup] at hg ⊢
  intro a b hab
  have hba : min b m < min a m := OrderDual.ofDual_lt_ofDual.mp hab
  have hbm : b ≠ m := by grind
  refine hg a b ?_
  by_cases ham : a = m
  · subst ham; simp [hbm, WithBot.bot_lt_coe]
  · simp [ham, hbm, WithBot.coe_lt_coe]; grind

/-- A residue-field column `c : n → ResidueField A` with last nonzero entry at `j` lifts to
column `m` of `u * permutationGL (Equiv.swap m j)` for some `u ∈ iwahori n A`. -/
theorem exists_mem_iwahori_mul_swap_residue_col_eq {A n : Type*} [CommRing A] [IsLocalRing A]
    [Fintype n] [LinearOrder n] {c : n → IsLocalRing.ResidueField A} {m j : n} (hcj : c j ≠ 0)
    (hbelow : ∀ r > j, c r = 0) :
    ∃ u ∈ iwahori n A,
      (GeneralLinearGroup.map (IsLocalRing.residue A)
        (u * permutationGL (Equiv.swap m j))).val.col m = c := by
  obtain ⟨c', rfl⟩ : ∃ c' : n → A, IsLocalRing.residue A ∘ c' = c :=
    (IsLocalRing.residue_surjective (R := A)).comp_left c
  have hunit : IsUnit (c' j) :=
    IsLocalRing.notMem_maximalIdeal.mp fun h ↦ hcj ((IsLocalRing.residue_eq_zero_iff _).mpr h)
  have hmem : ∀ r > j, c' r ∈ IsLocalRing.maximalIdeal A := fun r hr ↦
    (IsLocalRing.residue_eq_zero_iff _).mp (hbelow r hr)
  obtain ⟨u, hu, hu_eq⟩ := exists_mem_iwahori_updateCol_one hunit hmem
  refine ⟨u, hu, ?_⟩
  ext r
  rw [Matrix.col_apply, GeneralLinearGroup.map_apply, coe_mul_permutationGL_apply, hu_eq]
  simp

/-- A residue-field column vanishing at all indices `r ≥ m` cannot occur as column `m` modulo the
maximal ideal of any element of `parahoricSubgroup (fun i ↦ OrderDual.toDual (min i m)) 𝔪`. -/
theorem not_exists_parahoric_min_residue_col_eq_of_vanish {A n : Type*} [CommRing A] [IsLocalRing A]
    [Fintype n] [LinearOrder n] {m : n} {c : n → IsLocalRing.ResidueField A}
    (hvan : ∀ r ≥ m, c r = 0) :
    ¬∃ p ∈ parahoricSubgroup (fun i : n ↦ OrderDual.toDual (min i m)) (IsLocalRing.maximalIdeal A),
      (GeneralLinearGroup.map (IsLocalRing.residue A) p).val.col m = c := by
  rintro ⟨p, hp, rfl⟩
  let g : GL n (IsLocalRing.ResidueField A) := GeneralLinearGroup.map (IsLocalRing.residue A) p
  have hsum : ∑ r : n, g⁻¹.val m r * g.val r m = 1 := by
    rw [← Matrix.mul_apply, Units.inv_mul, Matrix.one_apply_eq]
  have hzero : ∑ r : n, g⁻¹.val m r * g.val r m = 0 := sum_eq_zero fun r _ ↦ by
    by_cases hr : m ≤ r
    · have hcr : g.val r m = 0 := hvan r hr
      rw [hcr, mul_zero]
    · have hlt : r < m := lt_of_not_ge hr
      have hmem : (p⁻¹.val : Matrix n n A) m r ∈ IsLocalRing.maximalIdeal A :=
        (mem_parahoricSubgroup _ _).mp (inv_mem hp) m r
          (OrderDual.toDual_lt_toDual.mpr (by simpa [min_eq_left hlt.le] using hlt))
      have h0 : g⁻¹.val m r = 0 := by
        simpa [g, ← map_inv, GeneralLinearGroup.map_apply] using
          (IsLocalRing.residue_eq_zero_iff _).mpr hmem
      rw [h0, zero_mul]
  exact zero_ne_one (hzero.symm.trans hsum)

end TauCeti

namespace Representation

/-- Evaluating an Iwahori-invariant linear map `φ` on the column-indexed extension of `p ↦ ρ p x`
(for `x` fixed by column-`m`-in-`𝔪` elements of `P_m`) selects the transposition twist
`φ (ρ (permutationGL (Equiv.swap m j)) x)` at the last nonzero coordinate `j ≥ m` of `c`, and gives
`0` if `c` vanishes on `{r | m ≤ r}`. -/
theorem apply_extend_parahoric_col {R A n V W : Type*} [Semiring R] [CommRing A] [IsLocalRing A]
    [Fintype n] [LinearOrder n] [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    [DecidableEq (IsLocalRing.ResidueField A)] (ρ : Representation R (GL n A) V) (φ : V →ₗ[R] W)
    (m : n) (x : V)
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
  have hcolVec (p : P) : Function.extend col (fun q : P ↦ ρ q.val x) 0 (col p) = ρ p.val x := by
    refine Function.FactorsThrough.extend_apply (fun u t hut ↦ ?_) _ p
    have hmul (g q : P) : (GeneralLinearGroup.map (IsLocalRing.residue A) g.val).val *ᵥ col q =
        col (g * q) := by ext i; simp [col, map_mul, mulVec, dotProduct, Matrix.mul_apply]
    have hcol : col (t⁻¹ * u) = col 1 := by rw [← hmul, hut, hmul, inv_mul_cancel]
    have hfix : ρ (t⁻¹ * u).val x = x := hx _ (t⁻¹ * u).property fun r hr ↦ by
      rw [← IsLocalRing.ker_residue, RingHom.mem_ker]; simpa [col, hr] using congrFun hcol r
    calc ρ u.val x = ρ t.val (ρ (t⁻¹ * u).val x) := by simp [← mul_apply_eq_comp, ← map_mul]
      _ = ρ t.val x := congrArg (ρ t.val) hfix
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
      rw [hcol', hcolVec]; simpa [s, map_mul, mul_apply_eq_comp] using hφ u hu (ρ s.val x)
    · intro r hr hne
      have hlt := (mem_filter.mp hr).right
      rcases lt_or_gt_of_ne hne with hrj | hjr
      · exact absurd (hlt.right.right j hrj) hcj
      · exact absurd (hbelow r hjr) hlt.right.left
    · intro hnot; exact absurd (mem_filter.mpr ⟨mem_univ j, hmj, hcj, hbelow⟩) hnot
  · have hvan : ∀ r ≥ m, c r = 0 := fun r hr ↦ by
      by_contra hne; exact hS ⟨r, mem_filter.mpr ⟨mem_univ r, hr, hne⟩⟩
    have hnot : ¬∃ p : P, col p = c := fun ⟨p, hp⟩ ↦
      TauCeti.not_exists_parahoric_min_residue_col_eq_of_vanish hvan ⟨p.val, p.property, hp⟩
    rw [Function.extend_apply' _ _ c hnot, Pi.zero_apply, map_zero]
    exact (sum_eq_zero fun j hj ↦
      absurd (hvan j (mem_filter.mp hj).right.left) (mem_filter.mp hj).right.right.left).symm

/-- Action of an element `g ∈ P_m` whose reduction modulo `𝔪` has row `i` supported in column `a`
for every `a ∈ I`: it carries the sum of column-indexed vectors over columns nonzero on `I` to the
sum over columns nonzero on `I.image (fun _ ↦ i)`. -/
theorem apply_sum_extend_parahoric_col {R A n V : Type*} [Semiring R] [CommRing A] [IsLocalRing A]
    [Fintype (IsLocalRing.ResidueField A)] [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype n] [LinearOrder n] [AddCommMonoid V] [Module R V]
    (ρ : Representation R (GL n A) V) (m : n) (x : V)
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
  let red : P →* GL n (IsLocalRing.ResidueField A) :=
    (GeneralLinearGroup.map (IsLocalRing.residue A)).comp P.subtype
  have hmul (q₁ q₂ : P) : (red q₁).val *ᵥ col q₂ = col (q₁ * q₂) := by
    ext r; simp [col, red, map_mul, mulVec, dotProduct, Matrix.mul_apply]
  have hcolVec (p : P) : Function.extend col (fun q : P ↦ ρ q.val x) 0 (col p) = ρ p.val x := by
    refine Function.FactorsThrough.extend_apply (fun u t hut ↦ ?_) _ p
    have hcol : col (t⁻¹ * u) = col 1 := by rw [← hmul, hut, hmul, inv_mul_cancel]
    have hfix : ρ (t⁻¹ * u).val x = x := hx _ (t⁻¹ * u).property fun r hr ↦ by
      rw [← IsLocalRing.ker_residue, RingHom.mem_ker]
      simpa [col, hr] using congrFun hcol r
    calc ρ u.val x = ρ t.val (ρ (t⁻¹ * u).val x) := by simp [← mul_apply_eq_comp, ← map_mul]
      _ = ρ t.val x := congrArg (ρ t.val) hfix
  have hact (c : n → IsLocalRing.ResidueField A) :
      ρ g.val (Function.extend col (fun q : P ↦ ρ q.val x) 0 c) =
        Function.extend col (fun q : P ↦ ρ q.val x) 0 ((red g).val *ᵥ c) := by
    by_cases hc : ∃ p : P, col p = c
    · obtain ⟨p, rfl⟩ := hc
      rw [hcolVec, hmul, hcolVec, ← mul_apply_eq_comp, ← map_mul]; rfl
    · have hc' : ¬∃ p : P, col p = (red g).val *ᵥ c := fun ⟨p, hp⟩ ↦
        hc ⟨g⁻¹ * p, by rw [← hmul, hp, mulVec_mulVec, ← Units.val_mul, ← map_mul,
          inv_mul_cancel, map_one, Units.val_one, one_mulVec]⟩
      rw [Function.extend_apply' _ _ c hc, Function.extend_apply' _ _ _ hc',
        Pi.zero_apply, Pi.zero_apply, map_zero]
  have hentry (a : n) (ha : a ∈ I) (c : n → IsLocalRing.ResidueField A) :
      ((red g).val *ᵥ c) i = 0 ↔ c a = 0 := by
    have hne : (red g).val i a ≠ 0 := fun h0 ↦ (red g).det_ne_zero
      (Matrix.det_eq_zero_of_row_eq_zero i fun r ↦ if hr : r = a then hr ▸ h0 else hrow a ha r hr)
    rw [mulVec, dotProduct, sum_eq_single a (fun r _ hr ↦ by simp [red, hrow a ha r hr])
      (fun h ↦ absurd (mem_univ a) h), mul_eq_zero, or_iff_right hne]
  simp only [map_sum, hact]
  refine sum_equiv (red g).toLin.toLinearEquiv (fun c ↦ ?_) (fun _ _ ↦ rfl)
  simp only [mem_filter, mem_univ, true_and, mem_image]
  exact ⟨fun hc _ ⟨a, ha, h⟩ ↦ h ▸ (hentry a ha c).not.mpr (hc a ha),
    fun hc a ha ↦ (hentry a ha c).not.mp (hc i ⟨a, ha, rfl⟩)⟩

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
    rw [hswap, hφ_Y, hind, sum_insert (by simp), smul_add, add_comm, smul_sum, smul_sum]
    refine congrArg₂ (· + ·) (sum_congr rfl fun j hj ↦ ?_) ?_
    · have hij : i < j := (mem_filter.mp hj).right
      have hsub : (univ.filter fun r : n ↦ r < j ∧ r ∉ ({i} : Finset n)) =
          (univ.filter fun r : n ↦ r < j).erase i := by ext r; simp; tauto
      rw [card_pair hij.ne', smul_smul, smul_smul, Nat.card_eq_fintype_card]; congr 1
      have hcard := card_erase_add_one (a := i) (s := univ.filter fun r : n ↦ r < j) (by simp [hij])
      rw [← hsub] at hcard; rw [← hcard]; ring
    · have hfilt : (univ.filter fun r : n ↦ r < i ∧ r ∉ ({i} : Finset n)) =
          univ.filter fun r : n ↦ r < i := by ext r; simp; grind
      rw [hfilt]; simp [Nat.card_eq_fintype_card, k]

end Representation
