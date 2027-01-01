/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.DyckWord.Height
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.RankTwo.Neighbor

/-!
# Closed chains of neighbouring lattices and Dyck words

Let `R` be a discrete valuation ring with uniformizer `ϖ` and fraction field `K`, and let
`Λ₀, Λ₁, …, Λ_d` be lattices in `K²` such that `Λ_i` and `Λ_{i+1}` are in relative position
`(1, 0)`. Up to homothety this is a walk in the Bruhat–Tits tree of `PGL₂`. Let `h i` be the
distance of `Λ_i` from `Λ₀`. This function starts at `0` and has steps `1` and `-1`; if the walk is
closed, that is, `Λ_d = ϖ^(d/2) Λ₀`, it is the height function of a Dyck word.

A walk in a tree which leaves a vertex and comes back at the same distance without going below it
returns to the same vertex. So every level chord `(i, j)` of `h` gives an equation
`Λ_j = ϖ^((j - i)/2) Λ_i`. The chains satisfying these equations for a given `h` are the
*Dyck chains* of shape `h`. Every chain is a Dyck chain for its own distance function, so the closed
chains of length `2n` are the union of the sets of Dyck chains for the Dyck words of semilength `n`.
A chain can be a Dyck chain for several functions `h`. But if the residue field is infinite, then
for every `h` which starts at `0` and has steps `1` and `-1` there is a *free* chain, which
satisfies the equation `Λ_j = ϖ^((j - i)/2) Λ_i`, for `j - i` even, only if `(i, j)` is a level
chord of `h`.

## Main definitions

* `TauCeti.ProjectiveLattice.IsDyckChain`: the chains of shape `h`, over an arbitrary ring.

## Main results

* `TauCeti.ProjectiveLattice.isDyckChain_succ_iff_of_up` and
  `TauCeti.ProjectiveLattice.exists_isDyckChain_succ_iff_of_down`: if `h` goes up in the last step,
  the last lattice is an arbitrary neighbour of the one before it; if `h` goes down in the last step
  and is the height function of a prefix of a Dyck word, the last lattice is determined by the rest
  of the chain.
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
level chord `(i, j)` of `h`. Only the values of `h` on `0, …, d` matter. -/
structure IsDyckChain (Λ : Fin (d + 1) → ProjectiveLattice B K (Fin 2 → K)) : Prop where
  /-- Successive lattices are neighbours. -/
  step (i : Fin d) : HasRelativePosition hξ (Pi.single 0 1) (Λ i.castSucc) (Λ i.succ)
  /-- The lattices at the ends of a level chord agree up to homothety. -/
  eq_smul (i j : Fin (d + 1)) (hij : IsLevelChord h i j) :
    Λ j = GeneralLinearGroup.scalar (Fin 2) (hξ.unit ^ (((j - i : ℕ) / 2 : ℕ) : ℤ)) • Λ i

omit [FaithfulSMul B K] in
/-- The scalars `ξ ^ ((j - i)/2)` which occur in Dyck chains are multiplicative. -/
private theorem scalar_smul_scalar_smul {i j l : ℕ} (hij : i ≤ j) (hjl : j ≤ l) (he : Even (j - i))
    (Λ : ProjectiveLattice B K (Fin 2 → K)) :
    GeneralLinearGroup.scalar (Fin 2) (hξ.unit ^ (((l - j) / 2 : ℕ) : ℤ)) •
        GeneralLinearGroup.scalar (Fin 2) (hξ.unit ^ (((j - i) / 2 : ℕ) : ℤ)) • Λ =
      GeneralLinearGroup.scalar (Fin 2) (hξ.unit ^ (((l - i) / 2 : ℕ) : ℤ)) • Λ := by
  obtain ⟨m, hm⟩ := he
  have hsum : (((l - j) / 2 : ℕ) : ℤ) + ((j - i) / 2 : ℕ) = ((l - i) / 2 : ℕ) := by omega
  rw [← scalar_zpow_add_smul, hsum]

/-- Every chain with no steps is a Dyck chain. -/
@[simp]
theorem isDyckChain_zero (Λ : Fin 1 → ProjectiveLattice B K (Fin 2 → K)) :
    IsDyckChain (d := 0) hξ h Λ :=
  ⟨fun i ↦ i.elim0, fun i j _ ↦ by simp [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]⟩

/-- Only the values of `h` on `0, …, d` matter. -/
theorem IsDyckChain.congr {h' : ℕ → ℕ} {Λ : Fin (d + 1) → ProjectiveLattice B K (Fin 2 → K)}
    (hΛ : IsDyckChain hξ h Λ) (hh : ∀ k ≤ d, h k = h' k) : IsDyckChain hξ h' Λ :=
  ⟨hΛ.step, fun i j hij ↦ hΛ.eq_smul i j (hij.congr fun k hk ↦ (hh k (hk.2.trans j.is_le)).symm)⟩

/-- A Dyck chain remains one if the last lattice is removed. -/
theorem IsDyckChain.init {Λ : Fin (d + 1 + 1) → ProjectiveLattice B K (Fin 2 → K)}
    (hΛ : IsDyckChain hξ h Λ) : IsDyckChain hξ h (Fin.init Λ) :=
  ⟨fun i ↦ hΛ.step i.castSucc, fun i j hij ↦ hΛ.eq_smul i.castSucc j.castSucc hij⟩

/-- **Steps up.** If `h` goes up in the last step, the last lattice of a Dyck chain of shape `h` can
be any neighbour of the lattice before it. -/
theorem isDyckChain_succ_iff_of_up {Λ : Fin (d + 1 + 1) → ProjectiveLattice B K (Fin 2 → K)}
    (hd : h (d + 1) = h d + 1) :
    IsDyckChain hξ h Λ ↔ IsDyckChain hξ h (Fin.init Λ) ∧
      HasRelativePosition hξ (Pi.single 0 1) (Λ (Fin.last d).castSucc) (Λ (Fin.last (d + 1))) := by
  refine ⟨fun hΛ ↦ ⟨hΛ.init, hΛ.step (Fin.last d)⟩, fun ⟨hΛ, hl⟩ ↦ ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩⟩
  · induction i using Fin.lastCases with
    | last => exact hl
    | cast i => exact hΛ.step i
  · induction j using Fin.lastCases with
    | last =>
      obtain rfl : i = Fin.last (d + 1) := Fin.ext (hij.eq_of_up hd)
      simp
    | cast j =>
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2
        (Fin.ne_of_val_ne (hij.le.trans_lt j.castSucc_lt_last).ne)
      exact hΛ.eq_smul i j hij

/-- **Steps down.** Let `h 0, …, h (d + 1)` be the heights of a prefix of a Dyck word. If `h` goes
down in the last step, the last lattice of a Dyck chain of shape `h` is determined by the other
lattices: it is a multiple of an earlier lattice `Λ_i`, where `h` has a level chord from `i` to the
end. -/
theorem exists_isDyckChain_succ_iff_of_down (hh : IsDyckHeight h (d + 1))
    (hd : h d = h (d + 1) + 1) : ∃ i : Fin d, IsLevelChord h i (d + 1) ∧
      ∀ Λ : Fin (d + 1 + 1) → ProjectiveLattice B K (Fin 2 → K),
        IsDyckChain hξ h Λ ↔ IsDyckChain hξ h (Fin.init Λ) ∧ Λ (Fin.last (d + 1)) =
          GeneralLinearGroup.scalar (Fin 2) (hξ.unit ^ (((d + 1 - i : ℕ) / 2 : ℕ) : ℤ)) •
            Λ i.castSucc.castSucc := by
  obtain ⟨i, hid, hi, hi'⟩ := (hh.mono d.le_succ).exists_isLevelChord_of_down hd
  let i : Fin d := ⟨i, hid⟩
  refine ⟨i, hi, fun Λ ↦ ⟨fun hΛ ↦ ⟨hΛ.init,
    hΛ.eq_smul i.castSucc.castSucc (Fin.last (d + 1)) hi⟩,
    fun ⟨hΛ, hl⟩ ↦ ⟨fun j ↦ ?_, fun j l hjl ↦ ?_⟩⟩⟩
  · induction j using Fin.lastCases with
    | last =>
      have h₁ : Λ (Fin.last d).castSucc = _ := hΛ.eq_smul i.succ (Fin.last d) hi'
      -- Here `ξ ^ ((d + 1 - i)/2) Λ_i` is `ξ ^ ((d - (i + 1))/2)` times `ξ Λ_i`.
      have hexp : (((d + 1 - i : ℕ) / 2 : ℕ) : ℤ) =
          (((Fin.last d : ℕ) - (i.succ : ℕ) : ℕ) / 2 : ℕ) + 1 := by
        have := i.is_lt
        rw [Fin.val_last, Fin.val_succ]
        omega
      rw [Fin.succ_last, h₁, hl, hexp, scalar_zpow_add_smul, hasRelativePosition_smul_iff]
      exact (hΛ.step i).single_scalar_smul
    | cast j => exact hΛ.step j
  · induction l using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simp
      | cast j =>
        rw [hl]
        obtain hij | hij := le_total (i : ℕ) j
        · have hc := hi.of_trans_right hjl hij
          have e : Λ j.castSucc = _ := hΛ.eq_smul i.castSucc j hc
          rw [e]
          exact (scalar_smul_scalar_smul hij hjl.le (hh.even_sub hc (by omega)) _).symm
        · have hc := hjl.of_trans_right hi hij
          have e : Λ i.castSucc.castSucc = _ := hΛ.eq_smul j i.castSucc hc
          rw [e]
          exact scalar_smul_scalar_smul hij hi.le (hh.even_sub hc (by omega)) _
    | cast l =>
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2
        (Fin.ne_of_val_ne (hjl.le.trans_lt l.castSucc_lt_last).ne)
      exact hΛ.eq_smul j l hjl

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
      rw [Fin.snoc_last, Fin.snoc_castSucc] at e
      exact hfree' i he e
  | cast j =>
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (hij.trans_lt j.castSucc_lt_last).ne
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at e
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
      refine ⟨Fin.snoc Λ M, h0' M, (isDyckChain_succ_iff_of_up hd).2 ⟨?_, ?_⟩,
        isLevelChord_of_snoc hfree fun i _ e ↦ (hM' ⟨i, e.symm⟩).elim⟩
      · rwa [Fin.init_snoc]
      · rwa [Fin.snoc_last, Fin.snoc_castSucc]
    · obtain ⟨i, hi, hiff⟩ := exists_isDyckChain_succ_iff_of_down (hξ := hξ) hh hd
      refine ⟨Fin.snoc Λ (GeneralLinearGroup.scalar (Fin 2)
          (hξ.unit ^ (((d + 1 - i : ℕ) / 2 : ℕ) : ℤ)) • Λ i.castSucc), h0' _,
        (hiff _).2
          ⟨by rwa [Fin.init_snoc], by rw [Fin.snoc_last, Fin.snoc_castSucc]⟩,
        isLevelChord_of_snoc hfree fun j he e ↦ ?_⟩
      have hj := j.is_le
      have hi₂ : Even (d + 1 - i : ℕ) := hh.even_sub hi le_rfl
      rw [Nat.even_sub (by omega)] at he hi₂
      obtain hij | hij := le_total (i : ℕ) j
      · have hij₂ : Even (j - i : ℕ) := by rw [Nat.even_sub hij]; tauto
        exact (hfree i.castSucc j hij hij₂ (smul_left_cancel _ (e.symm.trans
          (scalar_smul_scalar_smul hij (by omega) hij₂ _).symm))).of_trans_left hi (by omega)
      · have hij₂ : Even (i - j : ℕ) := by rw [Nat.even_sub hij]; tauto
        exact (hfree j i.castSucc hij hij₂ (smul_left_cancel _ (e.trans
          (scalar_smul_scalar_smul hij (by omega) hij₂ _).symm))).trans hi

end Ring

section DiscreteValuationRing

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CommRing K]
  [Algebra R K] [IsFractionRing R K] {ϖ : R} {hξ : IsUnit (algebraMap R K ϖ)}
  {d : ℕ}

/-- **Every chain of neighbours is a Dyck chain.** Let `Λ₀, …, Λ_d` be lattices such that `Λ_i` and
`Λ_{i+1}` are in relative position `(1, 0)`. Then there is a function `h` with `h 0 = 0` and steps
`1` and `-1` such that `Λ₀, …, Λ_d` is a Dyck chain of shape `h`. One can take for `h i` the
distance of `Λ₀` and `Λ_i`, so that they are in relative position `(v + h i, v)` for
`v = (i - h i)/2`. -/
theorem exists_isDyckChain (hϖ : Irreducible ϖ)
    {Λ : Fin (d + 1) → ProjectiveLattice R K (Fin 2 → K)}
    (hΛ : ∀ i : Fin d, HasRelativePosition hξ (Pi.single 0 1) (Λ i.castSucc) (Λ i.succ)) :
    ∃ h : ℕ → ℕ, IsDyckHeight h d ∧ IsDyckChain hξ h Λ ∧ ∀ i : Fin (d + 1), ∃ v : ℕ,
      2 * v + h i = i ∧ HasRelativePosition hξ ![(v : ℤ) + h i, v] (Λ 0) (Λ i) := by
  -- Index the chain by natural numbers, and choose the numbers `b` and `h`.
  let M (k : ℕ) := Λ (Fin.ofNat (d + 1) k)
  have hM (i : Fin (d + 1)) : M i = Λ i := congrArg Λ (Fin.ofNat_val_eq_self i)
  have hstep (k : ℕ) (hk : k < d) : HasRelativePosition hξ (Pi.single 0 1) (M k) (M (k + 1)) := by
    have h := hΛ ⟨k, hk⟩
    rwa [← hM, ← hM] at h
  choose b h hpos using fun k ↦ exists_hasRelativePosition_fin_two hξ (M 0) (M k) hϖ
  have hb (k : ℕ) (hk : k < d) : b (k + 1) = b k ∧ h (k + 1) = h k + 1 ∨
      b (k + 1) = b k + 1 ∧ h k = h (k + 1) + 1 :=
    (hpos k).fin_two_up_or_down hϖ.not_isUnit (hstep k hk) (hpos (k + 1))
  have h0 : b 0 = 0 ∧ h 0 = 0 := (hpos 0).fin_two_unique hϖ.not_isUnit (by
    rw [show ![(0 : ℤ) + (0 : ℕ), 0] = 0 from funext fun i ↦ by fin_cases i <;> simp]
    exact (hasRelativePosition_zero_iff (nonZeroDivisors R)).2 rfl)
  have hb' (k : ℕ) (hk : k ≤ d) : 2 * b k + h k = k := by
    induction k with
    | zero => simp [h0]
    | succ k ih => have := hb k hk; have := ih (by omega); omega
  have hb0 (k : ℕ) (hk : k ≤ d) : 0 ≤ b k := by
    induction k with
    | zero => exact h0.1.ge
    | succ k ih => have := hb k hk; have := ih (by omega); omega
  refine ⟨h, ⟨h0.2, fun k hk ↦ by have := hb k hk; omega⟩, ⟨hΛ, fun i j hij ↦ ?_⟩, fun i ↦ ?_⟩
  · have hj := j.is_le
    have h₁ := toSubmodule_sup_scalar_smul_eq_of_chain hij.le (fun k _ ↦ hpos k)
      (fun k hk ↦ hstep k (hk.2.trans_le hj)) hij.le_apply
    have h₂ : GeneralLinearGroup.scalar (Fin 2) (hξ.unit ^ (b j + h j)) • M 0 ≤ M j :=
      (hpos j).scalar_smul_le fun l ↦ by fin_cases l <;> simp
    rw [hij.eq, sup_eq_left.2 (toSubmodule_le_toSubmodule.2 h₂), hM, hM] at h₁
    have := hb' i (by omega)
    have := hb' j hj
    have := hij.eq
    have := hij.le
    rw [toSubmodule_injective h₁, show b j - b i = (((j - i : ℕ) / 2 : ℕ) : ℤ) by omega]
  · obtain ⟨v, hv⟩ := Int.eq_ofNat_of_zero_le (hb0 i i.is_le)
    have := hb' i i.is_le
    have h := hpos i
    rw [hv, hM] at h
    exact ⟨v, by omega, h⟩

/-- **Closed chains and Dyck words.** Let `Λ₀, …, Λ_{2n}` be lattices such that `Λ_i` and `Λ_{i+1}`
are in relative position `(1, 0)`, and `Λ_{2n} = ϖ^n Λ₀`. Then it is a Dyck chain for the height
function of a Dyck word of semilength `n`. -/
theorem exists_dyckWord_isDyckChain (hϖ : Irreducible ϖ) {n : ℕ}
    {Λ : Fin (2 * n + 1) → ProjectiveLattice R K (Fin 2 → K)}
    (hΛ : ∀ i : Fin (2 * n), HasRelativePosition hξ (Pi.single 0 1) (Λ i.castSucc) (Λ i.succ))
    (hl : Λ (Fin.last _) = GeneralLinearGroup.scalar (Fin 2) (hξ.unit ^ (n : ℤ)) • Λ 0) :
    ∃ w : DyckWord, w.semilength = n ∧ IsDyckChain hξ w.height Λ := by
  obtain ⟨h, hh, hΛ', hpos⟩ := exists_isDyckChain hϖ hΛ
  obtain ⟨v, -, hv⟩ := hpos (Fin.last _)
  have h0 : HasRelativePosition hξ ![(n : ℤ) + (0 : ℕ), n] (Λ 0) (Λ (Fin.last _)) := by
    rw [hl, show ![(n : ℤ) + (0 : ℕ), n] = fun _ ↦ (n : ℤ) from
      funext fun i ↦ by fin_cases i <;> simp]
    exact hv.self_scalar_smul n
  obtain ⟨w, hw, hwh⟩ := DyckWord.exists_height_eq_iff.2
    ⟨hh, (hv.fin_two_unique hϖ.not_isUnit h0).2⟩
  exact ⟨w, hw, hΛ'.congr fun k hk ↦ (hwh k hk).symm⟩

end DiscreteValuationRing

end TauCeti.ProjectiveLattice
