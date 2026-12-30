/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AffineGrassmannian.Lattice.RelativePosition
import Mathlib.Algebra.Order.Monovary
import TauCeti.Algebra.Module.Lattice.ElementaryDivisors.InfSup
import TauCeti.Algebra.Order.BigOperators.Majorization.Monotone

/-!
# Chains of lattices whose end points attain the summed bound

Let `R` be a discrete valuation ring with fraction field `K` and uniformizer `ϖ`. If the `j`-th step
of a chain of lattices `Λ₀, Λ₁, …, Λ_m` in `Kⁿ` has relative position at most `μ j`, and the bounds
`μ j` are ordered the same way, then `Λ₀` and `Λ_m` are in relative position at most `∑ j, μ j`
(`TauCeti.ProjectiveLattice.hasRelativePositionLE_of_chain`), and every pair within this bound is
joined by such a chain (`TauCeti.ProjectiveLattice.HasRelativePositionLE.exists_chain`). In general
there are many chains with given end points. This file shows that there is only one when the end
points attain the bound, that is, when they are in relative position exactly `∑ j, μ j`
(`TauCeti.ProjectiveLattice.eq_of_hasRelativePosition_sum`). In terms of the convolution of
Schubert cells of the affine Grassmannian of `GL_n`, the fibre of the convolution map over the cell
of the top coweight `∑ j, μ j` is a single point.

The proof has two steps. First, if a chain of two steps has bounds `μ` and `ν` and its end points
are in relative position `μ + ν`, then both steps attain their bounds
(`HasRelativePositionLE.hasRelativePosition_and_hasRelativePosition_of_add`):
the triangle inequality bounds `μ + ν` by the sum of the two positions, and majorizations cancel
(`TauCeti.Majorizes.majorizes_and_majorizes_of_add`). Second, the middle lattice of such a chain
is unique (`TauCeti.ProjectiveLattice.eq_of_hasRelativePositionLE_of_hasRelativePosition_add`). When
the first step is minuscule, with exponents in `{0, 1}`, the middle lattice is given by an explicit
formula (`Submodule.eq_smul_sup_inf_zpow_smul_of_latticeElementaryDivisors_eq`). In general split
off the minuscule step `ω` which lowers the largest entries of `μ` by one, and induct on the spread
of the entries of `μ`.

The bounds must be ordered the same way: for `μ = (1, 0)` and `ν = (0, 1)` in `K²`, the chains from
the standard lattice `L` to `ϖ L` are the lattices between them, which form a projective line over
the residue field, and the end points are in relative position `(1, 1) = μ + ν`.

## Main results

* `HasRelativePositionLE.hasRelativePosition_and_hasRelativePosition_of_add`:
  the steps of a chain of two steps attain their bounds when its end points attain their sum.
* `TauCeti.ProjectiveLattice.eq_of_hasRelativePositionLE_of_hasRelativePosition_add`: such a chain
  of two steps is determined by its end points.
* `TauCeti.ProjectiveLattice.eq_of_hasRelativePosition_sum`: a chain whose end points attain the sum
  of the bounds of its steps is determined by its end points.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, in
  *Geometry of Moduli Spaces and Representation Theory*, IAS/Park City Math. Ser. 24 (2017),
  §2.1 and Lemma 2.2.17, for the convolution of Schubert varieties.
-/

public section

open Module

namespace TauCeti.ProjectiveLattice

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CommRing K]
  [Algebra R K] [IsFractionRing R K] {ϖ : R} {hξ : IsUnit (algebraMap R K ϖ)}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {μ ν : ι → ℤ}
  {Λ Λ' Λ'' : ProjectiveLattice R K (ι → K)}

/-- **The steps attain their bounds.** Over a discrete valuation ring, if `Λ` and `Λ'` are in
relative position at most `μ`, `Λ'` and `Λ''` at most `ν`, with `μ` and `ν` ordered the same way,
and `Λ` and `Λ''` are in relative position exactly `μ + ν`, then the two bounds are attained. -/
theorem HasRelativePositionLE.hasRelativePosition_and_hasRelativePosition_of_add
    (h : HasRelativePositionLE hξ μ Λ Λ') (h' : HasRelativePositionLE hξ ν Λ' Λ'')
    (hϖ : Irreducible ϖ) (hμν : Monovary μ ν) (h'' : HasRelativePosition hξ (μ + ν) Λ Λ'') :
    HasRelativePosition hξ μ Λ Λ' ∧ HasRelativePosition hξ ν Λ' Λ'' := by
  obtain ⟨a, ha, haμ⟩ := hasRelativePositionLE_iff.mp h
  obtain ⟨b, hb, hbν⟩ := hasRelativePositionLE_iff.mp h'
  -- Rearrange both positions increasingly along one numbering of `ι`, so that they are ordered the
  -- same way and the triangle inequality applies to them.
  let e := Fintype.equivFin ι
  let σ : Equiv.Perm ι := e.trans ((Tuple.sort (a ∘ e.symm)).trans e.symm)
  let τ : Equiv.Perm ι := e.trans ((Tuple.sort (b ∘ e.symm)).trans e.symm)
  have hσ : Monotone ((a ∘ σ) ∘ e.symm) := by
    simpa [σ, Function.comp_def] using Tuple.monotone_sort (a ∘ e.symm)
  have hτ : Monotone ((b ∘ τ) ∘ e.symm) := by
    simpa [τ, Function.comp_def] using Tuple.monotone_sort (b ∘ e.symm)
  have hab : Monovary (a ∘ σ) (b ∘ τ) := by
    simpa [Function.comp_def] using (hσ.monovary hτ).comp_right e
  have ha' := (hasRelativePosition_comp_perm_iff σ).mpr ha
  have hb' := (hasRelativePosition_comp_perm_iff τ).mpr hb
  have hle := ha'.hasRelativePositionLE.trans hb'.hasRelativePositionLE hϖ hab
  obtain ⟨hμa, hνb⟩ := ((majorizes_comp_perm_left_iff σ).mpr haμ).majorizes_and_majorizes_of_add
    ((majorizes_comp_perm_left_iff τ).mpr hbν) hμν
    ((h''.hasRelativePositionLE_iff_majorizes hϖ).mp hle)
  obtain ⟨σ', hσ'⟩ := majorizes_both_iff_exists_perm.mp
    ⟨hμa, (majorizes_comp_perm_left_iff σ).mpr haμ⟩
  obtain ⟨τ', hτ'⟩ := majorizes_both_iff_exists_perm.mp
    ⟨hνb, (majorizes_comp_perm_left_iff τ).mpr hbν⟩
  rw [hσ', hτ']
  exact ⟨(hasRelativePosition_comp_perm_iff σ').mpr ha',
    (hasRelativePosition_comp_perm_iff τ').mpr hb'⟩

/-- For a chain of two steps attaining its bounds `ω` and `c`, where `ω` has entries in `{0, 1}` and
is ordered the same way as `c`, the middle lattice is determined by the end points. -/
private theorem eq_of_hasRelativePosition_of_minuscule {ω c : ι → ℤ}
    (hω : ∀ i, ω i = 0 ∨ ω i = 1) (hωc : Monovary ω c) {P P' : ProjectiveLattice R K (ι → K)}
    (hP : HasRelativePosition hξ ω Λ P) (hP' : HasRelativePosition hξ c P Λ'')
    (gP : HasRelativePosition hξ ω Λ P') (gP' : HasRelativePosition hξ c P' Λ'')
    (h : HasRelativePosition hξ (ω + c) Λ Λ'') (hϖ : Irreducible ϖ) : P = P' := by
  let := IsFractionRing.toField R (K := K)
  have := Λ.isFullLattice (nonZeroDivisors R)
  have := Λ''.isFullLattice (nonZeroDivisors R)
  have := P.isFullLattice (nonZeroDivisors R)
  have := P'.isFullLattice (nonZeroDivisors R)
  -- A level `k` separates the values of `c` at the zeros of `ω` from those at its ones.
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ∀ i, ω i = 0 ∧ c i ≤ k ∨ ω i = 1 ∧ k ≤ c i := by
    by_cases h0 : ∃ i, ω i = 0
    · obtain ⟨i₀, hi₀, hmax⟩ := (Finset.univ.filter (ω · = 0)).exists_max_image c
        (by obtain ⟨i, hi⟩ := h0; exact ⟨i, by simpa using hi⟩)
      rw [Finset.mem_filter] at hi₀
      refine ⟨c i₀, fun i ↦ ?_⟩
      rcases hω i with hi | hi
      · exact .inl ⟨hi, hmax i (by simpa using hi)⟩
      · refine .inr ⟨hi, not_lt.mp fun hlt ↦ ?_⟩
        have := hωc hlt
        omega
    · push Not at h0
      obtain ⟨k, hk⟩ := (Set.finite_range c).bddBelow
      exact ⟨k, fun i ↦ .inr ⟨(hω i).resolve_left (h0 i), hk ⟨i, rfl⟩⟩⟩
  have hLM := (hasRelativePosition_iff_latticeElementaryDivisors_eq hϖ).mp h
  rw [← toSubmodule_inj,
    Submodule.eq_smul_sup_inf_zpow_smul_of_latticeElementaryDivisors_eq hϖ hξ.unit_spec (k := k)
      ((hasRelativePosition_iff_latticeElementaryDivisors_eq hϖ).mp hP)
      ((hasRelativePosition_iff_latticeElementaryDivisors_eq hϖ).mp hP') hLM hk,
    Submodule.eq_smul_sup_inf_zpow_smul_of_latticeElementaryDivisors_eq hϖ hξ.unit_spec (k := k)
      ((hasRelativePosition_iff_latticeElementaryDivisors_eq hϖ).mp gP)
      ((hasRelativePosition_iff_latticeElementaryDivisors_eq hϖ).mp gP') hLM hk]

omit [Fintype ι] [DecidableEq ι] in
/-- The minuscule step which lowers the largest entries of `μ` by one: its entries are in
`{0, 1}`, it is ordered the same way as the rest of the chain, and it lowers the spread of the
entries of `μ` by one. -/
private theorem exists_minuscule_sub [Finite ι] [Nonempty ι] (hμν : Monovary μ ν) {n : ℕ}
    (hn : ∀ i j, μ i - μ j ≤ n + 1) :
    ∃ ω : ι → ℤ, (∀ i, ω i = 0 ∨ ω i = 1) ∧ Monovary (μ - ω) ν ∧ Monovary ω (μ - ω + ν) ∧
      ∀ i j, (μ - ω) i - (μ - ω) j ≤ n := by
  obtain ⟨i₁, hμM⟩ := Finite.exists_max μ
  refine ⟨fun i ↦ if μ i = μ i₁ then 1 else 0, fun i ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_,
    fun i j ↦ ?_⟩
  · dsimp only
    split_ifs <;> simp
  · have := hμν hij
    have := hμM i
    have := hμM j
    simp only [Pi.sub_apply]
    split_ifs <;> omega
  · by_contra hlt
    have := hμM j
    simp only [Pi.add_apply, Pi.sub_apply] at hij hlt
    split_ifs at hij hlt <;> try omega
    have := hμν (show ν i < ν j by omega)
    omega
  · have := hn i j
    have := hn i₁ j
    have := hμM i
    simp only [Pi.sub_apply]
    split_ifs <;> omega

/-- **A chain of two steps attaining the summed bound is determined by its end points.** Over a
discrete valuation ring, let `Γ` and `Γ'` both be in relative position at most `μ` to `Λ` and at
most `ν` to `Λ''`, with `μ` and `ν` ordered the same way. If `Λ` and `Λ''` are in relative position
exactly `μ + ν`, then `Γ = Γ'`. -/
theorem eq_of_hasRelativePositionLE_of_hasRelativePosition_add
    {Γ Γ' : ProjectiveLattice R K (ι → K)}
    (hΓ : HasRelativePositionLE hξ μ Λ Γ) (hΓ' : HasRelativePositionLE hξ ν Γ Λ'')
    (gΓ : HasRelativePositionLE hξ μ Λ Γ') (gΓ' : HasRelativePositionLE hξ ν Γ' Λ'')
    (hϖ : Irreducible ϖ) (hμν : Monovary μ ν) (h : HasRelativePosition hξ (μ + ν) Λ Λ'') :
    Γ = Γ' := by
  cases isEmpty_or_nonempty ι
  · exact Subsingleton.elim _ _
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ i j, μ i - μ j ≤ n := by
    obtain ⟨N, hN⟩ := (Set.finite_range fun x : ι × ι ↦ μ x.1 - μ x.2).bddAbove
    exact ⟨N.toNat, fun i j ↦ (hN ⟨(i, j), rfl⟩).trans (Int.self_le_toNat N)⟩
  -- Induction on the spread `n` of the entries of `μ`.
  induction n generalizing Λ Γ Γ' μ with
  | zero =>
    -- The bound `μ` is constant, so `Γ` and `Γ'` are the same rescaling of `Λ`.
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hc : μ = fun _ ↦ μ i₀ := funext fun i ↦ by
      have := hn i i₀
      have := hn i₀ i
      omega
    have hΓμ := (hΓ.hasRelativePosition_and_hasRelativePosition_of_add hΓ' hϖ hμν h).1
    have gΓμ := (gΓ.hasRelativePosition_and_hasRelativePosition_of_add gΓ' hϖ hμν h).1
    rw [hc] at hΓμ gΓμ
    exact hΓμ.eq_scalar_smul.trans gΓμ.eq_scalar_smul.symm
  | succ n ih =>
    -- Split off the minuscule step `ω` which lowers the largest entries of `μ` by one.
    obtain ⟨ω, hω, hμων, hωμν, hn'⟩ := exists_minuscule_sub hμν hn
    have hsum : ω + (μ - ω + ν) = μ + ν := by abel
    -- Every middle lattice `Γ₀` lies above a lattice `P` with steps `ω` and `μ - ω` from `Λ`.
    have peel (Γ₀ : ProjectiveLattice R K (ι → K)) (h₀ : HasRelativePositionLE hξ μ Λ Γ₀)
        (h₀' : HasRelativePositionLE hξ ν Γ₀ Λ'') : ∃ P, HasRelativePosition hξ ω Λ P ∧
          HasRelativePosition hξ (μ - ω + ν) P Λ'' ∧ HasRelativePositionLE hξ (μ - ω) P Γ₀ := by
      obtain ⟨Q, hQ₀, hQ₂, hQ⟩ := HasRelativePositionLE.exists_chain (μ := ![ω, μ - ω])
        (by simpa [Fin.sum_univ_two] using h₀)
      have hQ0 : HasRelativePositionLE hξ ω Λ (Q 1) := by simpa [hQ₀] using hQ 0
      have hQ1 : HasRelativePositionLE hξ (μ - ω) (Q 1) Γ₀ := by
        simpa [← hQ₂] using hQ 1
      have := hQ0.hasRelativePosition_and_hasRelativePosition_of_add
        (hQ1.trans h₀' hϖ hμων) hϖ hωμν (hsum ▸ h)
      exact ⟨Q 1, this.1, this.2, hQ1⟩
    obtain ⟨P, hP, hP', hPΓ⟩ := peel Γ hΓ hΓ'
    obtain ⟨P', gP, gP', gPΓ⟩ := peel Γ' gΓ gΓ'
    obtain rfl : P = P' :=
      eq_of_hasRelativePosition_of_minuscule hω hωμν hP hP' gP gP' (hsum ▸ h) hϖ
    exact ih hPΓ hΓ' gPΓ gΓ' hμων hP' hn'

/-- **A chain attaining the summed bound is determined by its end points.** Over a discrete
valuation ring, let `Γ` and `Γ'` be chains of lattices with the same end points whose `j`-th steps
are in relative position at most `μ j`, where the bounds `μ j` are ordered the same way. If the end
points are in relative position exactly `∑ j, μ j`, then `Γ = Γ'`. -/
theorem eq_of_hasRelativePosition_sum {m : ℕ} {μ : Fin m → ι → ℤ}
    {Γ Γ' : Fin (m + 1) → ProjectiveLattice R K (ι → K)}
    (hΓ : ∀ j, HasRelativePositionLE hξ (μ j) (Γ j.castSucc) (Γ j.succ))
    (hΓ' : ∀ j, HasRelativePositionLE hξ (μ j) (Γ' j.castSucc) (Γ' j.succ))
    (h₀ : Γ 0 = Γ' 0) (hlast : Γ (Fin.last m) = Γ' (Fin.last m)) (hϖ : Irreducible ϖ)
    (hμ : Pairwise fun i j ↦ Monovary (μ i) (μ j))
    (h : HasRelativePosition hξ (∑ j, μ j) (Γ 0) (Γ (Fin.last m))) : Γ = Γ' := by
  induction m with
  | zero =>
    funext j
    rw [Fin.fin_one_eq_zero j, h₀]
  | succ m ih =>
    -- The first step and the remaining chain have the bounds `μ 0` and `∑ j, μ j.succ`.
    have hsum : ∑ j, μ j = μ 0 + ∑ j : Fin m, μ j.succ := Fin.sum_univ_succ μ
    have hmono : Monovary (μ 0) (∑ j : Fin m, μ j.succ) :=
      (Finset.sum_induction _ (Monovary · (μ 0)) (fun _ _ ↦ Monovary.add_left)
        (monovary_const_left _ _) fun j _ ↦ hμ (Fin.succ_ne_zero j)).symm
    have tail (Δ : Fin (m + 2) → ProjectiveLattice R K (ι → K))
        (hΔ : ∀ j, HasRelativePositionLE hξ (μ j) (Δ j.castSucc) (Δ j.succ)) :
        HasRelativePositionLE hξ (∑ j : Fin m, μ j.succ) (Δ 1) (Δ (Fin.last (m + 1))) :=
      hasRelativePositionLE_of_chain (Λ := Δ ∘ Fin.succ) (fun j ↦ by simpa using hΔ j.succ) hϖ
        (hμ.comp_of_injective (Fin.succ_injective m))
    have hfirst (Δ : Fin (m + 2) → ProjectiveLattice R K (ι → K))
        (hΔ : ∀ j, HasRelativePositionLE hξ (μ j) (Δ j.castSucc) (Δ j.succ)) :
        HasRelativePositionLE hξ (μ 0) (Δ 0) (Δ 1) := by
      simpa using hΔ 0
    have h' : HasRelativePosition hξ (μ 0 + ∑ j : Fin m, μ j.succ) (Γ 0) (Γ (Fin.last (m + 1))) :=
      hsum ▸ h
    have h₁ : Γ 1 = Γ' 1 :=
      eq_of_hasRelativePositionLE_of_hasRelativePosition_add (hfirst Γ hΓ) (tail Γ hΓ)
        (h₀ ▸ hfirst Γ' hΓ') (hlast ▸ tail Γ' hΓ') hϖ hmono h'
    have hrest := ((hfirst Γ hΓ).hasRelativePosition_and_hasRelativePosition_of_add (tail Γ hΓ)
      hϖ hmono h').2
    have := ih (μ := fun j ↦ μ j.succ) (Γ := Γ ∘ Fin.succ) (Γ' := Γ' ∘ Fin.succ)
      (fun j ↦ by simpa using hΓ j.succ) (fun j ↦ by simpa using hΓ' j.succ) h₁ hlast
      (hμ.comp_of_injective (Fin.succ_injective m)) hrest
    funext j
    induction j using Fin.cases with
    | zero => exact h₀
    | succ j => exact congrFun this j

end TauCeti.ProjectiveLattice
