/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.DyckWord.Height
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.RankTwo.Neighbor
import TauCeti.Combinatorics.SimpleGraph.Acyclic.LevelChord
import TauCeti.GroupTheory.BruhatTits.LatticeClass.ElementaryDivisors
import TauCeti.GroupTheory.BruhatTits.LatticeClass.Tree
import TauCeti.RingTheory.AffineGrassmannian.Lattice.Degree

/-!
# Closed chains of neighbouring lattices and Dyck words

Let `R` be a discrete valuation ring with uniformizer `ϖ` and fraction field `K`, and let
`Λ₀, Λ₁, …, Λ_d` be lattices in `K²` such that `Λ_i` and `Λ_{i+1}` are in relative position
`(1, 0)`. Up to homothety this is a walk in the Bruhat–Tits tree of `PGL₂`, which is
`TauCeti.LatticeClass.graph` (`TauCeti.LatticeClass.graph_isTree`). Let `h i` be the distance of
`Λ_i` from `Λ₀`. This function starts at `0` and has steps `1` and `-1`; if the walk is closed, that
is, `Λ_d = ϖ^(d/2) Λ₀`, it is the height function of a Dyck word.

A walk in a tree which leaves a vertex and comes back at the same distance without going below it
returns to the same vertex (`SimpleGraph.IsAcyclic.eq_of_isLevelChord_dist`). So every level chord
`(i, j)` of `h` gives an equation `Λ_j = ϖ^((j - i)/2) Λ_i`; here `j - i` is even. The chains
satisfying these equations for a given `h` are the *Dyck chains* of shape `h`. For functions `h`
with other steps there can be level chords of odd length, and then `(j - i)/2` is the quotient in
`ℕ`, rounded down. Every chain is a Dyck chain for its own distance function, so the closed chains
of length `2n` are the union of the sets of Dyck chains for the Dyck words of semilength `n`.
A chain can be a Dyck chain for several functions `h`. But if the residue field is infinite, then
for every `h` which starts at `0` and has steps `1` and `-1` there is a *free* chain, which
satisfies the equation `Λ_j = ϖ^((j - i)/2) Λ_i`, for `j - i` even, only if `(i, j)` is a level
chord of `h`.

## Main definitions

* `TauCeti.ProjectiveLattice.IsDyckChain`: the chains of shape `h`, over an arbitrary ring.

## Main results

* `TauCeti.ProjectiveLattice.isDyckChain_succ_iff_of_up` and
  `TauCeti.ProjectiveLattice.isDyckChain_succ_iff_of_down`: if `h` goes up in the last step,
  the last lattice is an arbitrary neighbour of the one before it; if `h` goes down by one in the
  last step and is a height function of a prefix of a Dyck word before it, the last lattice is
  determined by the rest of the chain.
* `TauCeti.ProjectiveLattice.exists_isDyckChain`: every chain of neighbours is a Dyck chain.
* `TauCeti.ProjectiveLattice.exists_dyckWord_isDyckChain`: closed chains come from Dyck words.
* `TauCeti.ProjectiveLattice.exists_isDyckChain_forall_isLevelChord`: free chains.

## References

* M. Fontaine, J. Kamnitzer and G. Kuperberg, *Buildings, spiders, and geometric Satake*,
  Compos. Math. 149 (2013), where the fibres of convolution maps are described by polygons in
  the affine building.
-/

public section

open Matrix

namespace TauCeti.ProjectiveLattice

section Ring

variable {B K : Type*} [CommRing B] [CommRing K] [Algebra B K] [FaithfulSMul B K]
  {ξ : B} {hξ : IsUnit (algebraMap B K ξ)} {h : ℕ → ℕ} {d : ℕ}

variable (hξ h) in
/-- A chain `Λ₀, …, Λ_d` of lattices in `K²` is a *Dyck chain* of shape `h : ℕ → ℕ` if `Λ_i` and
`Λ_{i+1}` are in relative position `(1, 0)` for all `i < d`, and `Λ_j = ξ^((j - i)/2) Λ_i` for every
level chord `(i, j)` of `h`. The exponent is the quotient in `ℕ`, rounded down; if the steps of `h`
are `1` and `-1`, then `j - i` is even (`TauCeti.even_sub_of_forall_step`). Only the values of `h`
on `0, …, d` matter. -/
structure IsDyckChain (Λ : Fin (d + 1) → ProjectiveLattice B K (Fin 2 → K)) : Prop where
  /-- Successive lattices are neighbours. -/
  step (i : Fin d) : HasRelativePosition hξ (Pi.single 0 1) (Λ i.castSucc) (Λ i.succ)
  /-- The lattices at the ends of a level chord agree up to homothety. -/
  eq_smul (i j : Fin (d + 1)) (hij : IsLevelChord h i j) :
    Λ j = GeneralLinearGroup.scalar (Fin 2) (hξ.unit ^ (((j - i : ℕ) / 2 : ℕ) : ℤ)) • Λ i

section Scalar

variable {i j l : ℕ} {M M' N : ProjectiveLattice B K (Fin 2 → K)}

omit [FaithfulSMul B K] in
/-- Let `i ≤ j ≤ l` with `j - i` even, and `M' = ξ^((j - i)/2) M`, where quotients are taken in `ℕ`.
Then the equation `N = ξ^((l - j)/2) M'` is the equation `N = ξ^((l - i)/2) M`. -/
private theorem eq_scalar_smul_iff_of_eq (hij : i ≤ j) (hjl : j ≤ l) (he : Even (j - i))
    (h : M' = GeneralLinearGroup.scalar (Fin 2) (hξ.unit ^ (((j - i) / 2 : ℕ) : ℤ)) • M) :
    N = GeneralLinearGroup.scalar (Fin 2) (hξ.unit ^ (((l - j) / 2 : ℕ) : ℤ)) • M' ↔
      N = GeneralLinearGroup.scalar (Fin 2) (hξ.unit ^ (((l - i) / 2 : ℕ) : ℤ)) • M := by
  obtain ⟨m, hm⟩ := he
  have hsum : (((l - j) / 2 : ℕ) : ℤ) + ((j - i) / 2 : ℕ) = ((l - i) / 2 : ℕ) := by omega
  rw [h, ← scalar_zpow_add_smul, hsum]

omit [FaithfulSMul B K] in
/-- Let `i ≤ j ≤ l` with `j - i` even, and `N = ξ^((l - i)/2) M`. If also `N = ξ^((l - j)/2) M'`,
then `M' = ξ^((j - i)/2) M`. -/
private theorem eq_scalar_smul_of_eq (hij : i ≤ j) (hjl : j ≤ l) (he : Even (j - i))
    (h : N = GeneralLinearGroup.scalar (Fin 2) (hξ.unit ^ (((l - i) / 2 : ℕ) : ℤ)) • M)
    (h' : N = GeneralLinearGroup.scalar (Fin 2) (hξ.unit ^ (((l - j) / 2 : ℕ) : ℤ)) • M') :
    M' = GeneralLinearGroup.scalar (Fin 2) (hξ.unit ^ (((j - i) / 2 : ℕ) : ℤ)) • M :=
  smul_left_cancel _ (h'.symm.trans ((eq_scalar_smul_iff_of_eq hij hjl he rfl).2 h))

end Scalar

/-- Every chain with no steps is a Dyck chain. -/
@[simp]
theorem isDyckChain_zero (Λ : Fin 1 → ProjectiveLattice B K (Fin 2 → K)) :
    IsDyckChain (d := 0) hξ h Λ :=
  ⟨fun i ↦ i.elim0, fun i j _ ↦ by simp [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]⟩

/-- Only the values of `h` on `0, …, d` matter. -/
theorem IsDyckChain.congr {h' : ℕ → ℕ} {Λ : Fin (d + 1) → ProjectiveLattice B K (Fin 2 → K)}
    (hΛ : IsDyckChain hξ h Λ) (hh : ∀ k ≤ d, h k = h' k) : IsDyckChain hξ h' Λ :=
  ⟨hΛ.step, fun i j hij ↦ hΛ.eq_smul i j (hij.congr fun k hk ↦ (hh k (hk.2.trans j.is_le)).symm)⟩

/-- Translating all lattices by `g ∈ GL₂(K)` does not change whether they form a Dyck chain. -/
@[simp]
theorem isDyckChain_smul_iff {Λ : Fin (d + 1) → ProjectiveLattice B K (Fin 2 → K)}
    (g : GL (Fin 2) K) : IsDyckChain hξ h (fun i ↦ g • Λ i) ↔ IsDyckChain hξ h Λ := by
  have key (u : Kˣ) (M : ProjectiveLattice B K (Fin 2 → K)) :
      GeneralLinearGroup.scalar (Fin 2) u • g • M =
        g • GeneralLinearGroup.scalar (Fin 2) u • M := by
    rw [← mul_smul, ← mul_smul, GeneralLinearGroup.scalar_commute]
  exact ⟨fun H ↦ ⟨fun i ↦ (hasRelativePosition_smul_iff g).1 (H.step i), fun i j hij ↦
      smul_left_cancel g ((H.eq_smul i j hij).trans (key _ _))⟩,
    fun H ↦ ⟨fun i ↦ (hasRelativePosition_smul_iff g).2 (H.step i), fun i j hij ↦
      (congrArg (g • ·) (H.eq_smul i j hij)).trans (key _ _).symm⟩⟩

/-- A Dyck chain remains one if the last lattice is removed. -/
theorem IsDyckChain.init {Λ : Fin (d + 1 + 1) → ProjectiveLattice B K (Fin 2 → K)}
    (hΛ : IsDyckChain hξ h Λ) : IsDyckChain hξ h (Fin.init Λ) where
  step i := by simpa only [Fin.init, Fin.succ_castSucc] using hΛ.step i.castSucc
  eq_smul i j hij := by
    simpa only [Fin.init, Fin.val_castSucc] using hΛ.eq_smul i.castSucc j.castSucc (by simpa)

/-- A chain of `d + 1` steps is a Dyck chain if it is one without its last lattice, the last step is
of type `(1, 0)`, and the equations for the level chords which end at the last place hold. -/
private theorem IsDyckChain.of_init {Λ : Fin (d + 1 + 1) → ProjectiveLattice B K (Fin 2 → K)}
    (hΛ : IsDyckChain hξ h (Fin.init Λ))
    (hl : HasRelativePosition hξ (Pi.single 0 1) (Λ (Fin.last d).castSucc) (Λ (Fin.last (d + 1))))
    (heq : ∀ i : Fin (d + 1), IsLevelChord h i (d + 1) → Λ (Fin.last (d + 1)) =
      GeneralLinearGroup.scalar (Fin 2) (hξ.unit ^ (((d + 1 - i : ℕ) / 2 : ℕ) : ℤ)) •
        Λ i.castSucc) : IsDyckChain hξ h Λ where
  step i := by
    induction i using Fin.lastCases with
    | last => rwa [Fin.succ_last]
    | cast i => simpa only [Fin.init, Fin.succ_castSucc] using hΛ.step i
  eq_smul i j hij := by
    induction i using Fin.lastCases with
    | last =>
      obtain rfl : j = Fin.last (d + 1) := (Fin.last_le_iff.1 hij.le)
      simp
    | cast i =>
      induction j using Fin.lastCases with
      | last => simpa using heq i (by simpa using hij)
      | cast j => simpa only [Fin.init, Fin.val_castSucc] using hΛ.eq_smul i j (by simpa using hij)

/-- **Steps up.** If `h` goes up in the last step, the last lattice of a Dyck chain of shape `h` can
be any neighbour of the lattice before it. -/
theorem isDyckChain_succ_iff_of_up {Λ : Fin (d + 1 + 1) → ProjectiveLattice B K (Fin 2 → K)}
    (hd : h d < h (d + 1)) :
    IsDyckChain hξ h Λ ↔ IsDyckChain hξ h (Fin.init Λ) ∧
      HasRelativePosition hξ (Pi.single 0 1) (Λ (Fin.last d).castSucc) (Λ (Fin.last (d + 1))) := by
  refine ⟨fun hΛ ↦ ⟨hΛ.init, ?_⟩, fun ⟨hΛ, hl⟩ ↦ hΛ.of_init hl fun i hi ↦ ?_⟩
  · simpa only [Fin.succ_last] using hΛ.step (Fin.last d)
  · exact absurd (hi.eq_of_up hd) i.is_lt.ne

/-- **Steps down.** Let `h 0, …, h d` be the heights of a prefix of a Dyck word, and let `h` go down
by one in the step from `d` to `d + 1`. Then the last lattice of a Dyck chain `Λ₀, …, Λ_{d+1}` of
shape `h` is determined by the other lattices: it is the multiple `ξ^((d + 1 - i)/2) Λ_i`, for any
level chord of `h` from a place `i ≤ d` to `d + 1`. Such a chord exists by
`TauCeti.exists_isLevelChord_of_down`. -/
theorem isDyckChain_succ_iff_of_down {Λ : Fin (d + 1 + 1) → ProjectiveLattice B K (Fin 2 → K)}
    (hh : IsDyckHeight h d) (hd : h d = h (d + 1) + 1) {i : Fin (d + 1)}
    (hi : IsLevelChord h i (d + 1)) :
    IsDyckChain hξ h Λ ↔ IsDyckChain hξ h (Fin.init Λ) ∧ Λ (Fin.last (d + 1)) =
      GeneralLinearGroup.scalar (Fin 2) (hξ.unit ^ (((d + 1 - i : ℕ) / 2 : ℕ) : ℤ)) •
        Λ i.castSucc := by
  refine ⟨fun hΛ ↦ ⟨hΛ.init, ?_⟩, fun ⟨hΛ, hl⟩ ↦ ?_⟩
  · simpa using hΛ.eq_smul i.castSucc (Fin.last (d + 1)) (by simpa using hi)
  have heven {a b : ℕ} (hab : IsLevelChord h a b) (hb : b ≤ d) : Even (b - a) :=
    even_sub_of_forall_step hab.eq fun k hk ↦ hh.step k (hk.2.trans_le hb)
  have hsmul (a b : Fin (d + 1)) (hab : IsLevelChord h a b) : Λ b.castSucc =
      GeneralLinearGroup.scalar (Fin 2) (hξ.unit ^ (((b - a : ℕ) / 2 : ℕ) : ℤ)) •
        Λ a.castSucc := by
    simpa only [Fin.init] using hΛ.eq_smul a b hab
  -- The chords from `i` and from `j` to `d + 1` differ by a chord between `i` and `j`.
  have heq (j : Fin (d + 1)) (hj : IsLevelChord h j (d + 1)) : Λ (Fin.last (d + 1)) =
      GeneralLinearGroup.scalar (Fin 2) (hξ.unit ^ (((d + 1 - j : ℕ) / 2 : ℕ) : ℤ)) •
        Λ j.castSucc := by
    obtain hij | hij := le_total (i : ℕ) j
    · have hc := hi.of_trans_right hj hij
      exact (eq_scalar_smul_iff_of_eq hij hj.le (heven hc j.is_le) (hsmul i j hc)).2 hl
    · have hc := hj.of_trans_right hi hij
      exact (eq_scalar_smul_iff_of_eq hij hi.le (heven hc i.is_le) (hsmul j i hc)).1 hl
  refine hΛ.of_init ?_ heq
  -- For the last step, take the step up from `m` to `m + 1` which matches the step down.
  obtain ⟨m, hm, hm₁, hm₂⟩ := exists_isLevelChord_of_down d.zero_le (by simp [hh.zero])
    (fun k hk ↦ by have := hh.step k hk.2; omega) hd
  lift m to Fin d using hm.2
  have h₁ : Λ (Fin.last d).castSucc = GeneralLinearGroup.scalar (Fin 2)
      (hξ.unit ^ (((d - (m + 1) : ℕ) / 2 : ℕ) : ℤ)) • Λ m.succ.castSucc := by
    simpa only [Fin.val_last, Fin.val_succ] using hsmul m.succ (Fin.last d) (by simpa using hm₂)
  -- Here `ξ ^ ((d + 1 - m)/2) Λ_m` is `ξ ^ ((d - (m + 1))/2)` times `ξ Λ_m`.
  have hexp : (((d + 1 - m : ℕ) / 2 : ℕ) : ℤ) = ((d - (m + 1) : ℕ) / 2 : ℕ) + 1 := by
    have := m.is_lt
    omega
  have hs : HasRelativePosition hξ (Pi.single 0 1) (Λ m.castSucc.castSucc) (Λ m.succ.castSucc) := by
    simpa only [Fin.init] using hΛ.step m
  rw [h₁, heq m.castSucc (by simpa only [Fin.val_castSucc] using hm₁),
    Fin.val_castSucc, hexp, scalar_zpow_add_smul, hasRelativePosition_smul_iff]
  exact hs.single_scalar_smul

omit [FaithfulSMul B K] in
/-- Suppose that a chain `Λ₀, …, Λ_d` satisfies the equation `Λ_j = ξ^((j - i)/2) Λ_i` only for the
level chords `(i, j)` of `h`, and that the same holds for the equations between the `Λ_i` and a
further lattice `M`. Then it holds for the chain `Λ₀, …, Λ_d, M`. -/
private theorem isLevelChord_of_snoc {Λ : Fin (d + 1) → ProjectiveLattice B K (Fin 2 → K)}
    {M : ProjectiveLattice B K (Fin 2 → K)}
    (hfree : ∀ i j : Fin (d + 1), i ≤ j → Even (j - i : ℕ) →
      Λ j = GeneralLinearGroup.scalar (Fin 2) (hξ.unit ^ (((j - i : ℕ) / 2 : ℕ) : ℤ)) • Λ i →
      IsLevelChord h i j)
    (hfree' : ∀ i : Fin (d + 1), Even (d + 1 - i : ℕ) →
      M = GeneralLinearGroup.scalar (Fin 2) (hξ.unit ^ (((d + 1 - i : ℕ) / 2 : ℕ) : ℤ)) • Λ i →
      IsLevelChord h i (d + 1)) (i j : Fin (d + 1 + 1)) (hij : i ≤ j) (he : Even (j - i : ℕ))
    (e : (Fin.snoc Λ M : Fin (d + 1 + 1) → _) j =
      GeneralLinearGroup.scalar (Fin 2) (hξ.unit ^ (((j - i : ℕ) / 2 : ℕ) : ℤ)) •
        (Fin.snoc Λ M : Fin (d + 1 + 1) → _) i) : IsLevelChord h i j := by
  induction j using Fin.lastCases with
  | last =>
    induction i using Fin.lastCases with
    | last => rfl
    | cast i =>
      simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last, Fin.val_castSucc] at he e ⊢
      exact hfree' i he e
  | cast j =>
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (hij.trans_lt j.castSucc_lt_last).ne
    simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.castSucc_le_castSucc_iff] at hij he e ⊢
    exact hfree i j hij he e

/-- **Free chains.** Suppose that the lattice `Λ₀` has infinitely many neighbours. Then for every
function `h` with `h 0 = 0` and steps `1` and `-1`, there is a Dyck chain of shape `h`, starting at
`Λ₀`, which satisfies the equation `Λ_j = ξ^((j - i)/2) Λ_i` for `i ≤ j` with `j - i` even only if
`(i, j)` is a level chord of `h`. -/
theorem exists_isDyckChain_forall_isLevelChord {Λ₀ : ProjectiveLattice B K (Fin 2 → K)}
    (hinf : {Λ' | HasRelativePosition hξ (Pi.single 0 1) Λ₀ Λ'}.Infinite)
    (hh : IsDyckHeight h d) :
    ∃ Λ : Fin (d + 1) → ProjectiveLattice B K (Fin 2 → K), Λ 0 = Λ₀ ∧ IsDyckChain hξ h Λ ∧
      ∀ i j : Fin (d + 1), i ≤ j → Even (j - i : ℕ) →
        Λ j = GeneralLinearGroup.scalar (Fin 2) (hξ.unit ^ (((j - i : ℕ) / 2 : ℕ) : ℤ)) • Λ i →
        IsLevelChord h i j := by
  induction d with
  | zero =>
    refine ⟨fun _ ↦ Λ₀, rfl, isDyckChain_zero _, fun i j _ _ _ ↦ ?_⟩
    rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
  | succ d ih =>
    obtain ⟨Λ, h0, hΛ, hfree⟩ := ih (hh.mono d.le_succ)
    have h0' M : (Fin.snoc Λ M : Fin (d + 1 + 1) → _) 0 = Λ₀ := by
      rw [← Fin.castSucc_zero, Fin.snoc_castSucc, h0]
    obtain hd | hd := hh.step d d.lt_succ_self
    · -- Successive lattices are translates, so each of them has infinitely many neighbours.
      have hinf' (i : Fin (d + 1)) :
          {Λ' | HasRelativePosition hξ (Pi.single 0 1) (Λ i) Λ'}.Infinite := by
        induction i using Fin.induction with
        | zero => rwa [h0]
        | succ i ih => exact (hΛ.step i).infinite_setOf_iff.1 ih
      -- Infinitely many lattices are allowed, and finitely many of them are not free.
      obtain ⟨M, hM, hM'⟩ := (hinf' (Fin.last d)).exists_notMem_finite (Set.finite_range
        fun i : Fin (d + 1) ↦ GeneralLinearGroup.scalar (Fin 2)
          (hξ.unit ^ (((d + 1 - i : ℕ) / 2 : ℕ) : ℤ)) • Λ i)
      refine ⟨Fin.snoc Λ M, h0' M, (isDyckChain_succ_iff_of_up (by omega)).2 ⟨?_, ?_⟩,
        isLevelChord_of_snoc hfree fun i _ e ↦ (hM' ⟨i, e.symm⟩).elim⟩
      · rwa [Fin.init_snoc]
      · rwa [Fin.snoc_last, Fin.snoc_castSucc]
    · obtain ⟨i, hid, hi, -⟩ := exists_isLevelChord_of_down d.zero_le (by simp [hh.zero])
        (fun k hk ↦ by have := hh.step k (hk.2.trans d.lt_succ_self); omega) hd
      lift i to Fin (d + 1) using hid.2.trans d.lt_succ_self
      refine ⟨Fin.snoc Λ (GeneralLinearGroup.scalar (Fin 2)
          (hξ.unit ^ (((d + 1 - i : ℕ) / 2 : ℕ) : ℤ)) • Λ i), h0' _,
        (isDyckChain_succ_iff_of_down (hh.mono d.le_succ) hd hi).2
          ⟨by rwa [Fin.init_snoc], by rw [Fin.snoc_last, Fin.snoc_castSucc]⟩,
        isLevelChord_of_snoc hfree fun j he e ↦ ?_⟩
      have hj := j.is_le
      have hi₂ : Even (d + 1 - i : ℕ) := even_sub_of_forall_step hi.eq fun k hk ↦ hh.step k hk.2
      rw [Nat.even_sub (by omega)] at he hi₂
      obtain hij | hij := le_total (i : ℕ) j
      · have hij₂ : Even (j - i : ℕ) := by rw [Nat.even_sub hij]; tauto
        exact (hfree i j hij hij₂
          (eq_scalar_smul_of_eq hij (by omega) hij₂ rfl e)).of_trans_left hi (by omega)
      · have hij₂ : Even (i - j : ℕ) := by rw [Nat.even_sub hij]; tauto
        exact (hfree j i hij hij₂
          (eq_scalar_smul_of_eq hij (by omega) hij₂ e rfl)).trans hi

end Ring

section DiscreteValuationRing

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CommRing K]
  [Algebra R K] [IsFractionRing R K] {ϖ : R} {hξ : IsUnit (algebraMap R K ϖ)}
  {d : ℕ}

/-- If `Λ_i, …, Λ_j` are neighbours in turn and `Λ_j = ϖ^m Λ_i`, then `j - i = 2m`. -/
private theorem two_mul_eq_sub_of_chain (hϖ : Irreducible ϖ)
    {M : ℕ → ProjectiveLattice R K (Fin 2 → K)} {i j : ℕ} (hij : i ≤ j)
    (hM : ∀ k ∈ Set.Ico i j, HasRelativePosition hξ (Pi.single 0 1) (M k) (M (k + 1))) {m : ℤ}
    (hm : M j = GeneralLinearGroup.scalar (Fin 2) (hξ.unit ^ m) • M i) : 2 * m = j - i := by
  -- Each step `(1, 0)` raises the degree by one, and the factor `ϖ^m` raises it by `2m`.
  have hdeg : (M j).degree = (M i).degree + (j - i) := by
    clear hm
    induction j, hij using Nat.le_induction with
    | base => rw [sub_self, add_zero]
    | succ j hij ih =>
      rw [(hM j ⟨hij, j.lt_succ_self⟩).degree_eq hϖ,
        ih fun k hk ↦ hM k ⟨hk.1, hk.2.trans j.lt_succ_self⟩, Fintype.sum_pi_single']
      push_cast
      ring
  rw [hm, degree_GL_smul (nonZeroDivisors R), ← diagonal_const, degree_diagonal hϖ,
    Fin.sum_univ_two] at hdeg
  omega

/-- **Every chain of neighbours is a Dyck chain.** Let `Λ₀, …, Λ_d` be lattices such that `Λ_i` and
`Λ_{i+1}` are in relative position `(1, 0)`. Then there is a function `h` with `h 0 = 0` and steps
`1` and `-1` such that `Λ₀, …, Λ_d` is a Dyck chain of shape `h`, and `h i = 0` exactly when `Λ_i`
is the multiple of `Λ₀` by a power of `ϖ`. -/
theorem exists_isDyckChain (hϖ : Irreducible ϖ)
    {Λ : Fin (d + 1) → ProjectiveLattice R K (Fin 2 → K)}
    (hΛ : ∀ i : Fin d, HasRelativePosition hξ (Pi.single 0 1) (Λ i.castSucc) (Λ i.succ)) :
    ∃ h : ℕ → ℕ, IsDyckHeight h d ∧ IsDyckChain hξ h Λ ∧ ∀ i : Fin (d + 1),
      h i = 0 ↔ ∃ m : ℤ, Λ i = GeneralLinearGroup.scalar (Fin 2) (hξ.unit ^ m) • Λ 0 := by
  let := IsFractionRing.toField R (K := K)
  -- Index the chain by natural numbers: `M k` is its `k`-th lattice, and `L k` is the same lattice
  -- as a full lattice, whose class is a vertex of the tree. The function `h` is the distance from
  -- the class of `L 0` in the tree.
  let M (k : ℕ) := Λ (Fin.ofNat (d + 1) k)
  have hM (i : Fin (d + 1)) : M i = Λ i := congrArg Λ (Fin.ofNat_val_eq_self i)
  have hM0 : M 0 = Λ 0 := by simpa only [Fin.val_zero] using hM 0
  have hstep (k : ℕ) (hk : k < d) : HasRelativePosition hξ (Pi.single 0 1) (M k) (M (k + 1)) := by
    have h := hΛ ⟨k, hk⟩
    rwa [← hM, ← hM, Fin.val_castSucc, Fin.val_succ] at h
  let L (k : ℕ) : fullLattices R K (Fin 2 → K) :=
    ⟨(M k).toSubmodule, mem_fullLattices.2 ((M k).isFullLattice (nonZeroDivisors R))⟩
  let G := LatticeClass.graph R K (Fin 2 → K)
  have hG : G.IsTree := LatticeClass.graph_isTree (by simp)
  have hv (k : ℕ) (hk : k < d) : G.Adj (.mk (L k)) (.mk (L (k + 1))) := by
    refine LatticeClass.graph_adj_mk_iff_latticeElementaryDivisors.2 ⟨0, ?_⟩
    rw [(hstep k hk).latticeElementaryDivisors_eq hϖ]
    simp
  have hmk (i j : ℕ) : LatticeClass.mk (L i) = .mk (L j) ↔
      ∃ m : ℤ, M j = GeneralLinearGroup.scalar (Fin 2) (hξ.unit ^ m) • M i := by
    rw [eq_comm, LatticeClass.mk_eq_mk_iff_exists_zpow hϖ hξ.unit_spec]
    refine exists_congr fun m ↦ ?_
    rw [← toSubmodule_injective.eq_iff, toSubmodule_scalar_units_smul]
  refine ⟨fun k ↦ G.dist (.mk (L 0)) (.mk (L k)), hG.isBipartite.isDyckHeight_dist hv,
    ⟨hΛ, fun i j hij ↦ ?_⟩, fun i ↦ ?_⟩
  · have hj := j.is_le
    obtain ⟨m, hm⟩ := (hmk i j).1 (hG.isAcyclic.eq_of_isLevelChord_dist hv hij hj)
    have h₂ := two_mul_eq_sub_of_chain hϖ hij.le (fun k hk ↦ hstep k (hk.2.trans_le hj)) hm
    have := hij.le
    rw [← hM, ← hM, hm, show m = (((j - i : ℕ) / 2 : ℕ) : ℤ) by omega]
  · rw [hG.connected.dist_eq_zero_iff, hmk, hM, hM0]

/-- **Closed chains and Dyck words.** Let `Λ₀, …, Λ_{2n}` be lattices such that `Λ_i` and `Λ_{i+1}`
are in relative position `(1, 0)`, and `Λ_{2n} = ϖ^n Λ₀`. Then it is a Dyck chain for the height
function of a Dyck word of semilength `n`. -/
theorem exists_dyckWord_isDyckChain (hϖ : Irreducible ϖ) {n : ℕ}
    {Λ : Fin (2 * n + 1) → ProjectiveLattice R K (Fin 2 → K)}
    (hΛ : ∀ i : Fin (2 * n), HasRelativePosition hξ (Pi.single 0 1) (Λ i.castSucc) (Λ i.succ))
    (hl : Λ (Fin.last _) = GeneralLinearGroup.scalar (Fin 2) (hξ.unit ^ (n : ℤ)) • Λ 0) :
    ∃ w : DyckWord, w.semilength = n ∧ IsDyckChain hξ w.height Λ := by
  obtain ⟨h, hh, hΛ', h0⟩ := exists_isDyckChain hϖ hΛ
  obtain ⟨w, hw, hwh⟩ := DyckWord.exists_height_eq_iff.2 ⟨hh, by
    simpa only [Fin.val_last] using (h0 (Fin.last _)).2 ⟨n, hl⟩⟩
  exact ⟨w, hw, hΛ'.congr fun k hk ↦ (hwh k hk).symm⟩

end DiscreteValuationRing

end TauCeti.ProjectiveLattice
