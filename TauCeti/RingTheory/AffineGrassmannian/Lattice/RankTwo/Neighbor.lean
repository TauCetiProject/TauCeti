/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AffineGrassmannian.Lattice.IwahoriChain.SimpleReflection
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation

/-!
# Neighbouring lattices in rank two

Let `ξ` be an element of a ring `B` which is invertible in `K`, and consider lattices in `K²`. Two
lattices `Λ` and `Λ'` are in relative position `(1, 0)`, in any order of the entries, when `Λ` has a
basis `e₀, e₁` such that `ξ e₀, e₁` is a basis of `Λ'`. Up to homothety this is a symmetric
relation: then `Λ'` and `ξ Λ` are in relative position `(1, 0)` as well. If `ξ` is a uniformizer of
a discrete valuation ring, it is the relation of being neighbours in the Bruhat–Tits tree of `PGL₂`.

This file describes the neighbours of a lattice and their relative positions to another lattice
`Λ₀`. Most results hold for more general rings, but the picture is that of a discrete valuation ring
with uniformizer `ϖ`. There the relative position of `Λ₀` and `Λ` is `(b + h, b)` for unique `b ∈ ℤ`
and `h ∈ ℕ`, and `h` is the distance in the tree. Every neighbour of `Λ` has distance `h + 1` or
`h - 1`. If a neighbour `Λ'` of `Λ` has distance `h + 1`, then `Λ = Λ' + ϖ^(b + h) Λ₀`, so `Λ'` has
only one neighbour with the smaller distance `h`. This is the property which makes the graph a
tree.

## Main results

* `TauCeti.ProjectiveLattice.HasRelativePosition.single_scalar_smul`: neighbours up to homothety are
  a symmetric relation.
* `TauCeti.ProjectiveLattice.hasRelativePosition_single_smul_standard_transvectionUnit_smul` and
  `TauCeti.ProjectiveLattice.smul_standardChain_zero_eq_iff`: the lattices `g ⟨ξ e₀, e₁ + c e₀⟩` for
  `c ∈ B` are neighbours of `g B²`, and two of them are equal if and only if the parameters `c` are
  congruent modulo `ξ`.
* `TauCeti.ProjectiveLattice.infinite_setOf_hasRelativePosition_single`: if `B ⧸ (ξ)` is
  infinite, the lattices `g B²` have infinitely many neighbours.
* `TauCeti.ProjectiveLattice.exists_hasRelativePosition_fin_two` and
  `TauCeti.ProjectiveLattice.HasRelativePosition.fin_two_unique`: the relative position
  `(b + h, b)`.
* `TauCeti.ProjectiveLattice.HasRelativePosition.fin_two_up_or_down` and
  `TauCeti.ProjectiveLattice.HasRelativePosition.up_or_down`: the distances of the neighbours.
* `TauCeti.ProjectiveLattice.HasRelativePosition.toSubmodule_eq_sup`: the neighbour which is closer
  to `Λ₀`.
* `TauCeti.ProjectiveLattice.toSubmodule_sup_scalar_smul_eq_of_chain`: in a chain of neighbours, a
  lattice can be recovered from a later one if the distance to `Λ₀` does not get smaller between
  them.

## References

* J.-P. Serre, *Trees*, Springer (1980), Chapter II, §1.
-/

public section

open Equiv Matrix

namespace TauCeti.ProjectiveLattice

section Ring

variable {B K : Type*} [CommRing B] [CommRing K] [Algebra B K] [FaithfulSMul B K]
  {ξ : B} {hξ : IsUnit (algebraMap B K ξ)} {Λ Λ' : ProjectiveLattice B K (Fin 2 → K)}

/-- In rank two, if `Λ` and `Λ'` are in relative position `(1, 0)`, then so are `Λ'` and `ξ Λ`. -/
theorem HasRelativePosition.single_scalar_smul
    (h : HasRelativePosition hξ (Pi.single 0 1) Λ Λ') :
    HasRelativePosition hξ (Pi.single 0 1) Λ'
      (GeneralLinearGroup.scalar (Fin 2) (hξ.unit ^ (1 : ℤ)) • Λ) := by
  rw [← hasRelativePosition_comp_perm_iff (swap 0 1)]
  convert (hasRelativePosition_scalar_smul_iff 1).2 h.symm using 2 with i
  fin_cases i <;> simp

/-- Exchanging the coordinates maps the lattice `⟨e₀, ξ e₁⟩` to `⟨ξ e₀, e₁⟩`. -/
private theorem permutationGL_swap_smul_standardChain_zero :
    (permutationGL (swap 0 1) : GL (Fin 2) K) • standardChain hξ (0 : Fin 2) =
      diagonal (Pi.single 0 1) hξ := by
  rw [standardChain_def, permutationGL_smul_diagonal]
  congr 1
  ext i
  fin_cases i <;> simp

/-- The lattices `g B²` and `g ⟨e₀, ξ e₁⟩` are neighbours. -/
theorem hasRelativePosition_single_smul_standard_smul_standardChain_zero (g : GL (Fin 2) K) :
    HasRelativePosition hξ (Pi.single 0 1) (g • standard B K (Fin 2))
      (g • standardChain hξ 0) := by
  rw [hasRelativePosition_smul_iff,
    ← hasRelativePosition_standard_map_smul_iff (permutationGL (swap 0 1)), map_permutationGL,
    permutationGL_swap_smul_standardChain_zero]
  exact hasRelativePosition_standard_diagonal hξ _

/-- The matrices `(1 + c E₀₁) s` stabilize the standard lattice. -/
private theorem mul_transvectionUnit_mul_permutationGL_smul_standard (g : GL (Fin 2) K) (c : B) :
    (g * transvectionUnit zero_ne_one (algebraMap B K c) * permutationGL (swap 0 1)) •
      standard B K (Fin 2) = g • standard B K (Fin 2) := by
  rw [mul_assoc, mul_smul, ← map_transvectionUnit, ← map_permutationGL (algebraMap B K),
    ← map_mul, map_smul_standard]

/-- The lattices `g B²` and `g ⟨ξ e₀, e₁ + c e₀⟩` are neighbours. Here `⟨e₀, ξ e₁⟩` is the first
member of the standard chain, and `⟨ξ e₀, e₁ + c e₀⟩` is its image under `(1 + c E₀₁) s`, where `s`
exchanges the coordinates. -/
theorem hasRelativePosition_single_smul_standard_transvectionUnit_smul (g : GL (Fin 2) K) (c : B) :
    HasRelativePosition hξ (Pi.single 0 1) (g • standard B K (Fin 2))
      ((g * transvectionUnit zero_ne_one (algebraMap B K c) * permutationGL (swap 0 1)) •
        standardChain hξ 0) := by
  have h := hasRelativePosition_single_smul_standard_smul_standardChain_zero (hξ := hξ)
    (g * transvectionUnit zero_ne_one (algebraMap B K c) * permutationGL (swap 0 1))
  rwa [mul_transvectionUnit_mul_permutationGL_smul_standard] at h

/-- The lattices `g ⟨ξ e₀, e₁ + c e₀⟩` and `g ⟨ξ e₀, e₁ + c' e₀⟩` are equal exactly when `ξ` divides
`c' - c`. -/
theorem smul_standardChain_zero_eq_iff {g : GL (Fin 2) K} {c c' : B} :
    (g * transvectionUnit zero_ne_one (algebraMap B K c) * permutationGL (swap 0 1)) •
        standardChain hξ (0 : Fin 2) =
      (g * transvectionUnit zero_ne_one (algebraMap B K c') * permutationGL (swap 0 1)) •
        standardChain hξ (0 : Fin 2) ↔ ξ ∣ c' - c := by
  rw [← smul_standardChain_swap_eq_iff (K := K) (hξ := hξ) (g := g) (zero_lt_one' (Fin 2)),
    funext_iff, Fin.forall_fin_two]
  -- The other member of both chains is `g B²`.
  refine (and_iff_left ?_).symm
  rw [standardChain_of_isMax (i := 1) fun j _ ↦ by omega]
  exact (mul_transvectionUnit_mul_permutationGL_smul_standard g c).trans
    (mul_transvectionUnit_mul_permutationGL_smul_standard g c').symm

/-- If the residue ring `B ⧸ (ξ)` is infinite, the lattice `g B²` has infinitely many neighbours. -/
theorem infinite_setOf_hasRelativePosition_single [Infinite (B ⧸ Ideal.span {ξ})]
    (g : GL (Fin 2) K) :
    {Λ | HasRelativePosition hξ (Pi.single 0 1) (g • standard B K (Fin 2)) Λ}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (α := B ⧸ Ideal.span {ξ})
    (f := fun c ↦ (g * transvectionUnit zero_ne_one (algebraMap B K c.out) *
      permutationGL (swap 0 1)) • standardChain hξ 0) (fun c c' h ↦ ?_)
    fun c ↦ hasRelativePosition_single_smul_standard_transvectionUnit_smul g _
  rw [← Ideal.Quotient.mk_out c, ← Ideal.Quotient.mk_out c', eq_comm, Ideal.Quotient.eq,
    Ideal.mem_span_singleton]
  exact smul_standardChain_zero_eq_iff.1 h

variable {Λ₀ : ProjectiveLattice B K (Fin 2 → K)} {b c : ℤ} {h g : ℕ}

/-- The numbers `b` and `h` in the relative position `(b + h, b)` are unique. -/
theorem HasRelativePosition.fin_two_unique (hξB : ¬ IsUnit ξ)
    (h₁ : HasRelativePosition hξ ![b + h, b] Λ Λ')
    (h₂ : HasRelativePosition hξ ![c + g, c] Λ Λ') : b = c ∧ h = g := by
  -- The multiples of `Λ` in `Λ'`, and of `Λ'` in `Λ`, determine the largest and smallest exponent.
  have e₁ m := (h₁.scalar_smul_le_iff hξB m).symm.trans (h₂.scalar_smul_le_iff hξB m)
  have e₂ m := (h₁.symm.scalar_smul_le_iff hξB m).symm.trans (h₂.symm.scalar_smul_le_iff hξB m)
  simp only [Fin.forall_fin_two, Pi.neg_apply, cons_val_zero, cons_val_one] at e₁ e₂
  have := e₁ (b + h)
  have := e₁ (c + g)
  have := e₂ (-b)
  have := e₂ (-c)
  omega

/-- **The distances of two neighbours.** Let `Λ` and `Λ'` be in relative position `(1, 0)`, and let
the relative positions of `Λ₀` to them be `(b + h, b)` and `(c + g, c)`. Then `Λ'` is one step
further from `Λ₀` than `Λ`, and `c = b`, or it is one step closer, and `c = b + 1`. -/
theorem HasRelativePosition.fin_two_up_or_down (hξB : ¬ IsUnit ξ)
    (h₁ : HasRelativePosition hξ ![b + h, b] Λ₀ Λ)
    (h₂ : HasRelativePosition hξ (Pi.single 0 1) Λ Λ')
    (h₃ : HasRelativePosition hξ ![c + g, c] Λ₀ Λ') :
    c = b ∧ g = h + 1 ∨ c = b + 1 ∧ h = g + 1 := by
  -- The inclusions `ξ Λ ⊆ Λ' ⊆ Λ` give bounds for `c` and `c + g`.
  have hle : Λ' ≤ Λ := h₂.hasRelativePositionLE.ge (Pi.single_nonneg.2 zero_le_one)
  have hle' : GeneralLinearGroup.scalar (Fin 2) (hξ.unit ^ (1 : ℤ)) • Λ ≤ Λ' :=
    h₂.scalar_smul_le fun i ↦ by fin_cases i <;> simp
  have e₁ := (h₁.scalar_smul_le_iff hξB (c + g)).1
    ((h₃.scalar_smul_le fun i ↦ by fin_cases i <;> simp).trans hle) 0
  have e₂ := (h₁.symm.scalar_smul_le_iff hξB (-c + 1)).1 (by
    rw [scalar_zpow_add_smul]
    exact ((ProjectiveLattice.smul_le_smul_iff _).2 hle').trans
      (h₃.symm.scalar_smul_le fun i ↦ by fin_cases i <;> simp)) 1
  have e₃ := (h₃.symm.scalar_smul_le_iff hξB (-b)).1
    (((ProjectiveLattice.smul_le_smul_iff _).2 hle).trans
      (h₁.symm.scalar_smul_le fun i ↦ by fin_cases i <;> simp)) 1
  -- The determinants give `2 c + g = 2 b + h + 1`.
  have e₄ : 2 * c + g - (2 * b + h + 1) = 0 := by
    obtain ⟨x₂, rfl, -⟩ := hasRelativePosition_iff.1 h₂.symm
    obtain ⟨x₁, rfl, -⟩ := hasRelativePosition_iff.1 h₂
    obtain ⟨x₀, rfl, -⟩ := hasRelativePosition_iff.1 h₁
    obtain ⟨u₁, hu₁⟩ := h₁.exists_det_eq
    obtain ⟨u₂, hu₂⟩ := h₂.exists_det_eq
    obtain ⟨u₃, hu₃⟩ := h₃.exists_det_eq
    have key : hξ.unit ^ (2 * c + g - (2 * b + h + 1)) =
        Units.map (algebraMap B K) (u₂ * u₁ * u₃⁻¹) := by
      have hc : ∑ i, ![c + g, c] i = 2 * c + g := by simp; ring
      have hb : ∑ i, (Pi.single 0 1 : Fin 2 → ℤ) i + ∑ i, ![b + h, b] i = 2 * b + h + 1 := by
        simp; ring
      rw [hu₁, hu₃, ← mul_assoc, mul_left_inj, mul_mul_mul_comm, ← _root_.zpow_add, hb, hc,
        ← map_mul] at hu₂
      rw [_root_.zpow_sub, map_mul, map_inv, mul_inv_eq_iff_eq_mul, mul_right_comm,
        eq_mul_inv_iff_mul_eq, mul_comm, hu₂]
    -- So multiplication by this power of `ξ` preserves the standard lattice.
    have hd : diagonal (fun _ : Fin 2 ↦ 2 * c + g - (2 * b + h + 1)) hξ = diagonal 0 hξ := by
      rw [diagonal_const, key, ← GeneralLinearGroup.map_scalar, map_smul_standard, diagonal_zero]
    exact le_antisymm ((diagonal_le_diagonal_iff hξB hξ).1 hd.ge 0)
      ((diagonal_le_diagonal_iff hξB hξ).1 hd.le 0)
  simp at e₁ e₂ e₃
  omega

/-- If `N ⊆ B²` and the relative position of `⟨ξ e₀, e₁⟩` and `N` is `(-1, a)`, then `B²` is the sum
of `⟨ξ e₀, e₁⟩` and `N`. -/
private theorem standard_le_diagonal_sup {a : ℤ} {N : ProjectiveLattice B K (Fin 2 → K)}
    (hN : N ≤ standard B K (Fin 2))
    (h : HasRelativePosition hξ ![-1, a] (diagonal (Pi.single 0 1) hξ) N) :
    (standard B K (Fin 2)).toSubmodule ≤
      (diagonal (Pi.single 0 1) hξ).toSubmodule ⊔ N.toSubmodule := by
  let D : GL (Fin 2) K :=
    GeneralLinearGroup.diagonal fun i ↦ hξ.unit ^ (Pi.single 0 1 : Fin 2 → ℤ) i
  obtain ⟨N, rfl⟩ := MulAction.surjective D N
  rw [← diagGL_smul_standard, hasRelativePosition_smul_iff] at h
  obtain ⟨y, rfl⟩ := hasRelativePosition_standard_iff.1 h
  have hinv := hξ.mul_val_inv
  -- The vector `(y₀₀, c)` with `ξ c = y₁₀` lies in `N`.
  have hn : ![algebraMap B K (y 0 0), (hξ.unit⁻¹ : Kˣ) * algebraMap B K (y 1 0)] ∈
      D • GeneralLinearGroup.map (algebraMap B K) y • diagonal ![-1, a] hξ := by
    have e : ![algebraMap B K (y 0 0), (hξ.unit⁻¹ : Kˣ) * algebraMap B K (y 1 0)] =
        (D * GeneralLinearGroup.map (algebraMap B K) y : Matrix (Fin 2) (Fin 2) K) *ᵥ
          ![(hξ.unit⁻¹ : Kˣ), 0] := by
      ext i
      fin_cases i
      · simp [D, mulVec, dotProduct, Fin.sum_univ_two]
        linear_combination (-algebraMap B K (y 0 0)) * hinv
      · simp [D, mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
    rw [e, ← mul_smul, mem_GL_smul, ← GeneralLinearGroup.coe_mul,
      GeneralLinearGroup.inv_mulVec_mulVec, mem_diagonal, Fin.forall_fin_two]
    exact ⟨⟨1, by simp⟩, 0, by simp⟩
  obtain ⟨c, hc⟩ : ∃ c, algebraMap B K c = (hξ.unit⁻¹ : Kˣ) * algebraMap B K (y 1 0) := by
    simpa using mem_standard.1 (hN hn) 1
  have hc' : y 1 0 = ξ * c := FaithfulSMul.algebraMap_injective B K (by
    rw [map_mul, hc, ← mul_assoc, hinv, one_mul])
  obtain ⟨u, hu⟩ := (isUnits_det_units y).exists_left_inv
  rw [det_fin_two, hc'] at hu
  rw [← hc] at hn
  intro v hv
  choose w hw using mem_standard.1 hv
  refine Submodule.mem_sup.2 ⟨v - (w 0 * u * y 1 1) • ![algebraMap B K (y 0 0), algebraMap B K c],
    ?_, _, Submodule.smul_mem _ _ hn, sub_add_cancel _ _⟩
  rw [mem_toSubmodule, mem_diagonal, Fin.forall_fin_two]
  refine ⟨⟨-(w 0 * u * y 0 1 * c), ?_⟩, w 1 - w 0 * u * y 1 1 * c, ?_⟩
  · have := congrArg (algebraMap B K) (congrArg (w 0 * ·) hu)
    simp [← hw, Algebra.smul_def] at this ⊢
    linear_combination -this
  · simp [← hw, Algebra.smul_def]

/-- **The neighbour closer to `Λ₀`.** Let `Λ` and `Λ'` be in relative position `(1, 0)`, and let
their relative positions to `Λ₀` be `(b + h, b)` and `(b + h + 1, b)`. Then `Λ = Λ' + ξ^(b + h) Λ₀`.
In particular `Λ` is determined by `Λ'`. -/
theorem HasRelativePosition.toSubmodule_eq_sup
    (h₁ : HasRelativePosition hξ ![b + h, b] Λ₀ Λ)
    (h₂ : HasRelativePosition hξ (Pi.single 0 1) Λ Λ')
    (h₃ : HasRelativePosition hξ ![b + (h + 1 : ℕ), b] Λ₀ Λ') :
    Λ.toSubmodule = Λ'.toSubmodule ⊔
      (GeneralLinearGroup.scalar (Fin 2) (hξ.unit ^ (b + h)) • Λ₀).toSubmodule := by
  have hle := h₁.scalar_smul_le (m := b + h) fun i ↦ by fin_cases i <;> simp
  refine le_antisymm ?_ (sup_le
    (toSubmodule_le_toSubmodule.2 (h₂.hasRelativePositionLE.ge (Pi.single_nonneg.2 zero_le_one)))
    (toSubmodule_le_toSubmodule.2 hle))
  have h₄ := (hasRelativePosition_scalar_smul_iff (b + h)).2 h₃.symm
  rw [show (fun i ↦ (-![b + (h + 1 : ℕ), b]) i + (b + h)) = ![-1, (h : ℤ)] from
    funext fun i ↦ by fin_cases i <;> simp] at h₄
  generalize GeneralLinearGroup.scalar (Fin 2) (hξ.unit ^ (b + h)) • Λ₀ = N at hle h₄ ⊢
  obtain ⟨g, rfl, rfl⟩ := hasRelativePosition_iff.1 h₂
  obtain ⟨N, rfl⟩ := MulAction.surjective g N
  simp only [toSubmodule_GL_smul, ← Submodule.map_sup]
  exact Submodule.map_mono (standard_le_diagonal_sup ((ProjectiveLattice.smul_le_smul_iff g).1 hle)
    ((hasRelativePosition_smul_iff g).1 h₄))

/-- Let `Λ` and `Λ'` be in relative position `(1, 0)`, and let their relative positions to `Λ₀` be
`(b + h, b)` and `(b + h + 1, b)`. Then the sums of `Λ` and of `Λ'` with `ξ^(b + g) Λ₀` agree for
`g ≤ h`. -/
theorem HasRelativePosition.toSubmodule_sup_scalar_smul_eq
    (h₁ : HasRelativePosition hξ ![b + h, b] Λ₀ Λ)
    (h₂ : HasRelativePosition hξ (Pi.single 0 1) Λ Λ')
    (h₃ : HasRelativePosition hξ ![b + (h + 1 : ℕ), b] Λ₀ Λ') (hg : g ≤ h) :
    Λ'.toSubmodule ⊔ (GeneralLinearGroup.scalar (Fin 2) (hξ.unit ^ (b + g)) • Λ₀).toSubmodule =
      Λ.toSubmodule ⊔
        (GeneralLinearGroup.scalar (Fin 2) (hξ.unit ^ (b + g)) • Λ₀).toSubmodule := by
  have hle := (h₁.self_scalar_smul (b + g)).scalar_smul_le (m := b + h) fun _ ↦ by simpa using hg
  rw [h₁.toSubmodule_eq_sup h₂ h₃, sup_assoc,
    sup_eq_right.2 (toSubmodule_le_toSubmodule.2 hle)]

/-- **Recovering a lattice from a later one.** Let `M i, …, M l` be a chain of neighbours such that
`Λ₀` and `M k` are in relative position `(b k + h k, b k)`. If the distance `h` does not go below
`h i` between `i` and `l`, then `M i` can be recovered from `M l`, up to homothety, as
`M l + ξ^(b l + h i) Λ₀`. -/
theorem toSubmodule_sup_scalar_smul_eq_of_chain {M : ℕ → ProjectiveLattice B K (Fin 2 → K)}
    {b : ℕ → ℤ} {h : ℕ → ℕ} {i l : ℕ} (hil : i ≤ l)
    (hpos : ∀ k ∈ Set.Icc i l, HasRelativePosition hξ ![b k + h k, b k] Λ₀ (M k))
    (hstep : ∀ k ∈ Set.Ico i l, HasRelativePosition hξ (Pi.single 0 1) (M k) (M (k + 1)))
    (hi : ∀ k ∈ Set.Icc i l, h i ≤ h k) :
    (M l).toSubmodule ⊔
        (GeneralLinearGroup.scalar (Fin 2) (hξ.unit ^ (b l + h i)) • Λ₀).toSubmodule =
      (GeneralLinearGroup.scalar (Fin 2) (hξ.unit ^ (b l - b i)) • M i).toSubmodule := by
  by_cases hξB : IsUnit ξ
  · -- In this case all the lattices are equal.
    have hM := hpos i ⟨le_rfl, hil⟩
    rw [← (hpos l ⟨hil, le_rfl⟩).eq_of_isUnit hξB, ← hM.eq_of_isUnit hξB,
      ← (hM.self_scalar_smul _).eq_of_isUnit hξB, ← (hM.self_scalar_smul _).eq_of_isUnit hξB,
      sup_idem]
  induction l, hil using Nat.le_induction with
  | base =>
    rw [sub_self, zpow_zero, map_one, one_smul, sup_eq_left, toSubmodule_le_toSubmodule]
    exact (hpos i ⟨le_rfl, le_rfl⟩).scalar_smul_le fun j ↦ by fin_cases j <;> simp
  | succ l hil ih =>
    have ih := ih (fun k hk ↦ hpos k ⟨hk.1, hk.2.trans l.le_succ⟩)
      (fun k hk ↦ hstep k ⟨hk.1, hk.2.trans l.lt_succ_self⟩)
      fun k hk ↦ hi k ⟨hk.1, hk.2.trans l.le_succ⟩
    have hp := hpos l ⟨hil, l.le_succ⟩
    have hp' := hpos (l + 1) ⟨hil.trans l.le_succ, le_rfl⟩
    have hs := hstep l ⟨hil, l.lt_succ_self⟩
    obtain ⟨hb, hh⟩ | ⟨hb, hh⟩ := hp.fin_two_up_or_down hξB hs hp'
    · rw [hb, hh] at hp'
      rw [hb, ← ih]
      exact hp.toSubmodule_sup_scalar_smul_eq hs hp' (hi l ⟨hil, l.le_succ⟩)
    · have hp₁ : HasRelativePosition hξ ![b (l + 1) + (h (l + 1) + 1 : ℕ), b (l + 1)] Λ₀
          (GeneralLinearGroup.scalar (Fin 2) (hξ.unit ^ (1 : ℤ)) • M l) := by
        rw [← hh, hb, show ![b l + 1 + (h l : ℤ), b l + 1] = fun j ↦ ![b l + h l, b l] j + 1 from
          funext fun j ↦ by fin_cases j <;> simp [add_right_comm]]
        exact (hasRelativePosition_scalar_smul_iff 1).2 hp
      rw [← hp'.toSubmodule_sup_scalar_smul_eq hs.single_scalar_smul hp₁
          (hi (l + 1) ⟨hil.trans l.le_succ, le_rfl⟩),
        show b (l + 1) + (h i : ℤ) = 1 + (b l + h i) by omega,
        show b (l + 1) - b i = 1 + (b l - b i) by omega]
      -- Both sides are multiples by `ξ` of the sides of the previous step.
      simpa only [Submodule.map_sup, ← toSubmodule_GL_smul, ← scalar_zpow_add_smul] using
        congrArg (Submodule.map ((GeneralLinearGroup.scalar (Fin 2) (hξ.unit ^ (1 : ℤ)) :
          Matrix (Fin 2) (Fin 2) K).mulVecLin.restrictScalars B)) ih

end Ring

section DiscreteValuationRing

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CommRing K]
  [Algebra R K] [IsFractionRing R K] {ϖ : R} {hξ : IsUnit (algebraMap R K ϖ)}
  {Λ₀ Λ Λ' : ProjectiveLattice R K (Fin 2 → K)} {b : ℤ} {h : ℕ}

variable (hξ Λ Λ') in
/-- **Relative positions in rank two.** Every two lattices are in relative position `(b + h, b)` for
some `b ∈ ℤ` and `h ∈ ℕ`. -/
theorem exists_hasRelativePosition_fin_two (hϖ : Irreducible ϖ) :
    ∃ (b : ℤ) (h : ℕ), HasRelativePosition hξ ![b + h, b] Λ Λ' := by
  obtain ⟨a, ha⟩ := exists_hasRelativePosition hξ Λ Λ' hϖ
  obtain h | h := le_total (a 1) (a 0)
  · refine ⟨a 1, (a 0 - a 1).toNat, ?_⟩
    rwa [show ![a 1 + ((a 0 - a 1).toNat : ℤ), a 1] = a from
      funext fun i ↦ by fin_cases i <;> simp [h]]
  · refine ⟨a 0, (a 1 - a 0).toNat, ?_⟩
    rwa [show ![a 0 + ((a 1 - a 0).toNat : ℤ), a 0] = a ∘ swap 0 1 from
      funext fun i ↦ by fin_cases i <;> simp [h], hasRelativePosition_comp_perm_iff]

/-- **The neighbours of `Λ` and the distance to `Λ₀`.** Let `Λ₀` and `Λ` be in relative position
`(b + h, b)`, and `Λ` and `Λ'` in relative position `(1, 0)`. Then `Λ₀` and `Λ'` are in relative
position `(b + h + 1, b)`, or `h` is positive and they are in relative position `(b + h, b + 1)`. -/
theorem HasRelativePosition.up_or_down (hϖ : Irreducible ϖ)
    (h₁ : HasRelativePosition hξ ![b + h, b] Λ₀ Λ)
    (h₂ : HasRelativePosition hξ (Pi.single 0 1) Λ Λ') :
    HasRelativePosition hξ ![b + (h + 1 : ℕ), b] Λ₀ Λ' ∨
      ∃ g : ℕ, h = g + 1 ∧ HasRelativePosition hξ ![b + 1 + g, b + 1] Λ₀ Λ' := by
  obtain ⟨c, g, h₃⟩ := exists_hasRelativePosition_fin_two hξ Λ₀ Λ' hϖ
  obtain ⟨rfl, rfl⟩ | ⟨rfl, hg⟩ := h₁.fin_two_up_or_down hϖ.not_isUnit h₂ h₃
  · exact .inl h₃
  · exact .inr ⟨g, hg, h₃⟩

end DiscreteValuationRing

end TauCeti.ProjectiveLattice
