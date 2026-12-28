/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice.Demazure
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.Bounded
public import TauCeti.RingTheory.PowerSeries.Ideal

import TauCeti.Algebra.Order.BigOperators.Sum.Min
import TauCeti.RingTheory.Spectrum.Prime.Rank.BaseChange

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
  of `Λ₀` by the `i`-th lattice of the chain of a point has rank `∑ j, min i (μ j)`.
* `TauCeti.ProjectiveLattice.DemazureSublattice.isBounded_stepLattice`: for the standard lattice
  `Λ₀` and `μ j ≤ N`, the lattices of the chain lie between `X ^ N R⟦X⟧^ι` and `X ^ (-N) R⟦X⟧^ι`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §§7–8, for the resolution in mixed characteristic, whose construction is followed
  here with `A⟦X⟧` in place of the Witt vectors.
* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, §§1–2.
-/

public section

open Finset Module
open scoped LaurentSeries PowerSeries TensorProduct

namespace TauCeti.ProjectiveLattice.DemazureSublattice

variable {R : Type*} [CommRing R] {ι : Type*} [Finite ι] {κ : Type*} [Fintype κ] {μ : κ → ℕ}
  {Λ₀ : ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩)}

omit [Finite ι] in
/-- For submodules `P` and `Q` with `X P ⊆ Q`, the conditions on `P ⧸ (Q ∩ P)` as a graded piece of
a Demazure filtration for `(X)` are conditions over the coefficient ring `R`. -/
private theorem finite_projective_rankAtStalk_iff {P Q : Submodule R⟦X⟧ (ι → R⸨X⸩)}
    (h : ∀ v ∈ P, (PowerSeries.X : R⟦X⟧) • v ∈ Q) {r : ℕ} :
    (Module.Finite (R⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : R⟦X⟧)})
          ((R⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : R⟦X⟧)}) ⊗[R⟦X⟧] (P ⧸ Q.comap P.subtype)) ∧
        Module.Projective (R⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : R⟦X⟧)})
          ((R⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : R⟦X⟧)}) ⊗[R⟦X⟧] (P ⧸ Q.comap P.subtype)) ∧
        ∀ 𝔭, rankAtStalk (R := R⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : R⟦X⟧)})
          ((R⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : R⟦X⟧)}) ⊗[R⟦X⟧] (P ⧸ Q.comap P.subtype)) 𝔭 = r) ↔
      Module.Finite R (P ⧸ Q.comap P.subtype) ∧ Module.Projective R (P ⧸ Q.comap P.subtype) ∧
        ∀ 𝔭, rankAtStalk (R := R) (P ⧸ Q.comap P.subtype) 𝔭 = r := by
  refine TauCeti.Module.finite_projective_rankAtStalk_tensorProduct_quotient_iff ?_ ?_
  · convert (PowerSeries.quotientSpanXAlgEquiv R R).symm.bijective using 1
    exact funext fun r ↦ ((PowerSeries.quotientSpanXAlgEquiv R R).symm.commutes r).symm
  · rw [Submodule.ideal_span_singleton_smul, eq_bot_iff]
    rintro _ ⟨q, -, rfl⟩
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact (Submodule.Quotient.mk_eq_zero _).2 (h v v.property)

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
      toSubmodule_le_toSubmodule.1 ((toSubmodule_stepLattice _ x i).trans_le (x.step_le i))
    have hsucc : x.stepLattice hX (i + 1) ≤ x.stepLattice hX i :=
      toSubmodule_le_toSubmodule.1 (by simpa using x.step_antitone i.le_succ)
    have hgr := (finite_projective_rankAtStalk_iff fun v hv ↦ x.smul_step_le i
      (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) hv)).1
        (x.finite_projective_rankAtStalk_stepQuotient i)
    rw [← toSubmodule_stepLattice hX x,
      ← toSubmodule_stepLattice hX x] at hgr
    rw [rankAtStalk_relQuotient_eq_add (hle i) hsucc, Pi.add_apply, ih, sum_min_add_one, add_comm]
    exact congrArg _ (hgr.2.2 𝔭)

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
  have hgr i := (finite_projective_rankAtStalk_iff (hX i)).2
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

/-- If no part of `μ` exceeds `N`, all the members of a chain of type `μ` that starts at the
standard lattice contain `X ^ N R⟦X⟧^ι`, so they are bounded by `N`. -/
theorem isBounded_stepLattice
    (x : DemazureSublattice (Ideal.span {(PowerSeries.X : R⟦X⟧)}) μ (standard R⟦X⟧ R⸨X⸩ ι))
    {N : ℕ} (hμ : ∀ j, μ j ≤ N) (i : ℕ) :
    (x.stepLattice (PowerSeries.X_mem_nonZeroDivisors R) i).IsBounded N := by
  refine isBounded_iff_isBoundedBy.2 (isBoundedBy_iff.2 ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩)
  · rw [mem_stepLattice]
    refine x.lattice_le_step i ((x.step_eq_of_forall_le hμ).le (x.pow_smul_sup_le_step N ?_))
    exact Submodule.mem_sup_left (Submodule.smul_mem_smul
      (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) N) hv)
  · rw [mem_stepLattice] at hv
    exact Submodule.smul_mem _ _ (x.step_le i hv)

/-- If no part of `μ` exceeds `N`, the lattice of a point of type `μ` over the standard lattice is
bounded by `N`. -/
theorem isBounded_lattice
    (x : DemazureSublattice (Ideal.span {(PowerSeries.X : R⟦X⟧)}) μ (standard R⟦X⟧ R⸨X⸩ ι))
    {N : ℕ} (hμ : ∀ j, μ j ≤ N) : x.lattice.IsBounded N := by
  convert x.isBounded_stepLattice hμ N
  exact toSubmodule_injective (by simp [x.step_eq_of_forall_le hμ])

end TauCeti.ProjectiveLattice.DemazureSublattice
