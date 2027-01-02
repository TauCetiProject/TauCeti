/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice.Demazure
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.Bounded
public import TauCeti.RingTheory.PowerSeries.Dvd

import TauCeti.Algebra.Order.BigOperators.Sum.Min

/-!
# Demazure chains of Laurent-series lattices

Let `R` be a commutative ring and `Λ₀` a finite projective `R⟦X⟧`-lattice in `R⸨X⸩^ι`. For the ideal
`I = (X)`, a point of `TauCeti.ProjectiveLattice.DemazureSublattice I μ Λ₀` is a chain of lattices

`Λ₀ = L 0 ⊇ L 1 ⊇ ⋯`, with `X L i ⊆ L (i + 1)`,

whose quotients `L i ⧸ L (i + 1)` are finite projective of rank `#{j | i < μ j}` over
`R⟦X⟧ ⧸ (X) = R`. Quotients of lattices in `R⸨X⸩^ι` are always finite projective over `R`
(`TauCeti.ProjectiveLattice.finite_projective_relQuotient`), so only the ranks are a condition, and
they are equivalent to the ranks `∑ j, min i (μ j)` of the quotients `Λ₀ ⧸ L i`. This file proves
both directions of this description.

## Main definitions

* `TauCeti.ProjectiveLattice.DemazureSublattice.ofLattices`: the point defined by a chain of
  lattices with `Λ₀ ⧸ L i` of rank `∑ j, min i (μ j)`.

## Main results

* `TauCeti.ProjectiveLattice.DemazureSublattice.rankAtStalk_relQuotient_stepLattice`: the quotient
  of `Λ₀` by the `i`-th lattice of the chain of a point has rank `∑ j, min i (μ j)`;
  `TauCeti.ProjectiveLattice.DemazureSublattice.rankAtStalk_relQuotient_stepLattice_stepLattice_succ`:
  the quotient of the `i`-th lattice by the next one has rank `#{j | i < μ j}`.
* `TauCeti.ProjectiveLattice.DemazureSublattice.isBounded_stepLattice`: for the standard lattice
  `Λ₀`, the `i`-th lattice of the chain lies between `X ^ N R⟦X⟧^ι` and `X ^ (-N) R⟦X⟧^ι` if
  `min i (μ j) ≤ N` for all `j`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §§7–8, for the resolution in mixed characteristic, whose construction is followed
  here with `A⟦X⟧` in place of the Witt vectors.
* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, §§1–2.
-/

public section

open Finset Module
open scoped LaurentSeries PowerSeries

namespace TauCeti.ProjectiveLattice.DemazureSublattice

variable {R : Type*} [CommRing R] {ι : Type*} [Finite ι] {κ : Type*} [Fintype κ] {μ : κ → ℕ}
  {Λ₀ : ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩)}

/-- **The colength of consecutive members of a chain.** For a point of type `μ` for the ideal `(X)`,
the quotient of the `i`-th member of the chain by the next one has rank `#{j | i < μ j}` over `R`.
The chain may consist of lattices in any module. -/
theorem rankAtStalk_relQuotient_stepLattice_stepLattice_succ {K V : Type*} [CommRing K]
    [Algebra R⟦X⟧ K] [AddCommGroup V] [Module R⟦X⟧ V] [Module K V] [IsScalarTower R⟦X⟧ K V]
    [Module R V] [IsScalarTower R R⟦X⟧ V] {Λ₀ : ProjectiveLattice R⟦X⟧ K V}
    (x : DemazureSublattice (Ideal.span {(PowerSeries.X : R⟦X⟧)}) μ Λ₀) (i : ℕ)
    (𝔭 : PrimeSpectrum R) :
    rankAtStalk (R := R)
      (RelQuotient (x.stepLattice (PowerSeries.X_mem_nonZeroDivisors R) i)
        (x.stepLattice (PowerSeries.X_mem_nonZeroDivisors R) (i + 1))) 𝔭 = #{j | i < μ j} := by
  have hgr := (PowerSeries.finite_projective_rankAtStalk_subquotient_iff fun v hv ↦
    x.smul_step_le i (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) hv)).1
      (x.finite_projective_rankAtStalk_stepQuotient i)
  rw [← toSubmodule_stepLattice (PowerSeries.X_mem_nonZeroDivisors R) x,
    ← toSubmodule_stepLattice (PowerSeries.X_mem_nonZeroDivisors R) x] at hgr
  exact hgr.2.2 𝔭

/-- **The colength of the members of a chain.** For a point of type `μ` for the ideal `(X)`, the
quotient of `Λ₀` by the `i`-th member of the chain, a finite projective `R`-module
(`TauCeti.ProjectiveLattice.finite_projective_relQuotient`), has rank `∑ j, min i (μ j)`. -/
theorem rankAtStalk_relQuotient_stepLattice
    (x : DemazureSublattice (Ideal.span {(PowerSeries.X : R⟦X⟧)}) μ Λ₀) (i : ℕ)
    (𝔭 : PrimeSpectrum R) :
    rankAtStalk (R := R)
      (RelQuotient Λ₀ (x.stepLattice (PowerSeries.X_mem_nonZeroDivisors R) i)) 𝔭 =
        ∑ j, min i (μ j) := by
  have hX := PowerSeries.X_mem_nonZeroDivisors R
  induction i with
  | zero =>
    have : Subsingleton (RelQuotient Λ₀ (x.stepLattice hX 0)) :=
      subsingleton_relQuotient_iff.2 (toSubmodule_le_toSubmodule.1 (by simp))
    simp
  | succ i ih =>
    have hle (i : ℕ) : x.stepLattice hX i ≤ Λ₀ :=
      (x.stepLattice_antitone hX i.zero_le).trans_eq (x.stepLattice_zero hX)
    rw [rankAtStalk_relQuotient_eq_add (hle i) (x.stepLattice_antitone hX i.le_succ), Pi.add_apply,
      ih, sum_min_add_one, add_comm, x.rankAtStalk_relQuotient_stepLattice_stepLattice_succ]

section OfLattices

variable (L : ℕ → ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩)) (h₀ : L 0 = Λ₀)
  (hL : ∀ i, L (i + 1) ≤ L i) (hX : ∀ i, ∀ v ∈ L i, (PowerSeries.X : R⟦X⟧) • v ∈ L (i + 1))
  (hrank : ∀ i 𝔭, rankAtStalk (R := R) (RelQuotient Λ₀ (L i)) 𝔭 = ∑ j, min i (μ j))

include h₀ hL hrank in
/-- The quotients of consecutive lattices have the ranks of the graded pieces of type `μ`. -/
private theorem rankAtStalk_relQuotient_succ (i : ℕ) (𝔭 : PrimeSpectrum R) :
    rankAtStalk (R := R) (RelQuotient (L i) (L (i + 1))) 𝔭 = #{j | i < μ j} := by
  have h := congrFun (rankAtStalk_relQuotient_eq_add
    (h₀ ▸ antitone_nat_of_succ_le hL i.zero_le : L i ≤ Λ₀) (hL i)) 𝔭
  rw [Pi.add_apply, hrank, hrank, sum_min_add_one, add_comm] at h
  exact (Nat.add_right_cancel h).symm

include h₀ hL hrank in
/-- The chain is constant from the largest part of `μ` on. -/
private theorem eq_of_rankAtStalk {i : ℕ} (hi : ∀ j, μ j ≤ i) : L i = L (univ.sup μ) := by
  refine Nat.le_induction rfl (fun k hk ih ↦ ?_) i (Finset.sup_le fun j _ ↦ hi j)
  refine Eq.trans ?_ ih
  refine ((rankAtStalk_relQuotient_eq_zero_iff (hL k)).1 (funext fun 𝔭 ↦ ?_)).symm
  rw [rankAtStalk_relQuotient_succ L h₀ hL hrank, Pi.zero_apply, card_eq_zero,
    filter_eq_empty_iff]
  exact fun j _ ↦ ((le_sup (mem_univ j)).trans hk).not_gt

/-- **The point defined by a chain of lattices.** A chain of lattices `Λ₀ = L 0 ⊇ L 1 ⊇ ⋯` in
`R⸨X⸩^ι` with `X L i ⊆ L (i + 1)`, such that `Λ₀ ⧸ L i` has rank `∑ j, min i (μ j)` over `R`,
defines a point of type `μ`. Unlike in `TauCeti.ProjectiveLattice.DemazureSublattice.ofSteps`, the
quotients `L i ⧸ L (i + 1)` need not be assumed projective, and the chain is automatically constant
from the largest part of `μ` on. -/
noncomputable def ofLattices :
    DemazureSublattice (Ideal.span {(PowerSeries.X : R⟦X⟧)}) μ Λ₀ :=
  have hgr i := (PowerSeries.finite_projective_rankAtStalk_subquotient_iff (hX i)).2
    ⟨(finite_projective_relQuotient R (hL i)).1, (finite_projective_relQuotient R (hL i)).2,
      rankAtStalk_relQuotient_succ L h₀ hL hrank i⟩
  ofSteps (fun i ↦ (L i).toSubmodule) (L (univ.sup μ)) (congrArg toSubmodule h₀)
    (fun i ↦ toSubmodule_le_toSubmodule.2 (hL i))
    (fun i ↦ by
      rw [Submodule.ideal_span_singleton_smul]
      rintro _ ⟨v, hv, rfl⟩
      exact hX i v hv)
    (fun _ hi ↦ congrArg toSubmodule (eq_of_rankAtStalk L h₀ hL hrank hi))
    (fun i ↦ (hgr i).1) (fun i ↦ (hgr i).2.1) (fun i ↦ (hgr i).2.2)

/-- The lattice of the point defined by a chain of lattices is the member of the chain whose index
is the largest part of `μ`. -/
@[simp]
theorem lattice_ofLattices :
    (ofLattices L h₀ hL hX hrank).lattice = L (univ.sup μ) :=
  lattice_ofSteps ..

/-- The chain of the point defined by a chain of lattices is the given one. -/
@[simp]
theorem step_ofLattices (i : ℕ) :
    (ofLattices L h₀ hL hX hrank).step i = (L i).toSubmodule :=
  step_ofSteps ..

/-- The lattices of the point defined by a chain of lattices are the given ones. -/
@[simp]
theorem stepLattice_ofLattices (i : ℕ) :
    (ofLattices L h₀ hL hX hrank).stepLattice (PowerSeries.X_mem_nonZeroDivisors R) i = L i :=
  toSubmodule_injective (by simp)

end OfLattices

/-- Let `min i (μ j) ≤ N` for all `j`, for instance `i ≤ N`, or `μ j ≤ N` for all `j`. Then the
`i`-th member of a chain of type `μ` that starts at the standard lattice contains `X ^ N R⟦X⟧^ι`, so
it is bounded by `N`. -/
theorem isBounded_stepLattice
    (x : DemazureSublattice (Ideal.span {(PowerSeries.X : R⟦X⟧)}) μ (standard R⟦X⟧ R⸨X⸩ ι))
    {N : ℕ} (i : ℕ) (hμ : ∀ j, min i (μ j) ≤ N) :
    (x.stepLattice (PowerSeries.X_mem_nonZeroDivisors R) i).IsBounded N := by
  refine isBounded_iff_isBoundedBy.2 (isBoundedBy_iff.2 ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩)
  · have hN : x.step N ≤ x.step i := by
      rcases le_or_gt i N with hi | hi
      · exact x.step_antitone hi
      · rw [x.step_eq_of_forall_le fun j ↦ (min_le_iff.1 (hμ j)).resolve_left hi.not_ge]
        exact x.lattice_le_step i
    rw [mem_stepLattice]
    exact hN (x.pow_smul_sup_le_step N (Submodule.mem_sup_left (Submodule.smul_mem_smul
      (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) N) hv)))
  · rw [mem_stepLattice] at hv
    exact Submodule.smul_mem _ _ (x.step_le i hv)

/-- If no part of `μ` exceeds `N`, the lattice of a point of type `μ` over the standard lattice is
bounded by `N`. -/
theorem isBounded_lattice
    (x : DemazureSublattice (Ideal.span {(PowerSeries.X : R⟦X⟧)}) μ (standard R⟦X⟧ R⸨X⸩ ι))
    {N : ℕ} (hμ : ∀ j, μ j ≤ N) : x.lattice.IsBounded N := by
  convert x.isBounded_stepLattice N fun j ↦ min_le_left N (μ j)
  exact toSubmodule_injective (by simp [x.step_eq_of_forall_le hμ])

end TauCeti.ProjectiveLattice.DemazureSublattice
