/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FilteredFrobeniusModule.Generators
public import TauCeti.RingTheory.Valuation.PeriodTruncation.FilteredFrobeniusModule
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Data.Matrix.Mul

/-!
# Reduction of Fontaine's period solutions

Let `b` be a basis over `k` adapted to the filtration of `M`, with weights `w t` in `[0,r]`.
The motivating case is a Fontaine–Laffaille module over `W = W(k)` killed by `p`. The `t`-th
column of `L` lifts the coordinates of `φ_{w t}(b t)` to the valuation ring. The lift must
agree in the period truncation `A`, not just in the residue field.

`Valuation.PeriodTruncation.existsUnique_hom_apply_eq_mk_iff` characterizes the tuples whose
classes give the values of a filtered Frobenius morphism `M ⟶ A` on `b`. They are precisely
the approximate solutions: after dividing `x t ^ p` by `(-p) ^ w t`, the error from the
`t`-th entry of `Lᵀ *ᵥ x` lies in the period ideal. In particular `reduceExactSolution` sends
exact solutions to morphisms. Uniqueness here concerns the morphism with prescribed values,
not the integral lifts of those values. Neither generation by Frobenius nor invertibility of
`L` is needed for reduction.

## References

* J.-M. Fontaine, *Schémas propres et lisses sur Z*, Proceedings of the Indo-French Conference
  on Geometry (1993), §3.4, Lemma 2.
-/

public section

open CategoryTheory TauCeti FilteredFrobeniusModule Matrix

universe u

namespace Valuation

variable {E : Type u} {Γ₀ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ₀]
  {v : Valuation E Γ₀} {p r : ℕ} {ι : Type*} [Fintype ι] {w : ι → ℕ}
  {L : Matrix ι ι v.integer}

variable (v p w L) in
/-- Fontaine's exact integral solutions for weights `w` and lifted Frobenius matrix `L`.
This is a set, generally not closed under coordinatewise addition. -/
def exactPeriodSolutions : Set (ι → v.integer) :=
  {x | ∀ t, x t ^ p = (-(p : v.integer)) ^ w t * (Lᵀ *ᵥ x) t}

/-- The equation for `x t` uses column `t` of `L`. -/
@[simp]
theorem mem_exactPeriodSolutions {x : ι → v.integer} :
    x ∈ v.exactPeriodSolutions p w L ↔
      ∀ t, x t ^ p = (-(p : v.integer)) ^ w t * ∑ s, L s t * x s := by
  simp [exactPeriodSolutions, Matrix.mulVec_apply_eq_sum]

namespace PeriodTruncation

variable [Fact p.Prime] {W : Type*} [CommRing W] [Algebra W v.integer] {σ : W →+* W}
  (hσ : DeltaRing.IsFrobeniusLift p σ) (hp0 : (p : E) ≠ 0) (hp1 : v (p : E) < 1)
  (hr : r + 1 < p)

local notation "A" => filteredFrobeniusModule v p r hσ hp0 hp1 hr
local notation "π" => Ideal.Quotient.mk (v.periodIdeal p r)

variable {M : FilteredFrobeniusModule.{u} σ (p : W)} {k : Type*} [CommSemiring k]
  [Module k M] [Algebra k (v.PeriodTruncation p r)]
  [LinearMap.CompatibleSMul M (v.PeriodTruncation p r) W k]
  (b : Module.Basis ι k M) (hw : ∀ t, w t ≤ r)
  (hfil : ∀ i, M.fil i = Submodule.span W (b '' {t | i ≤ (w t : ℤ)}))

variable (hL : ∀ s t, Ideal.Quotient.mk (v.periodIdeal p r) (L s t) =
  algebraMap k (v.PeriodTruncation p r) (b.repr (M.phi (w t)
    ⟨b t, mem_fil_of_fil_eq_span hfil t⟩) s))

include hw hL in
/-- A tuple of representatives determines a unique period morphism with these basis values
iff each divided power exists integrally and agrees with the corresponding linear combination
modulo the period ideal. The coefficient lifts `hL` are required to agree in the same quotient. -/
theorem existsUnique_hom_apply_eq_mk_iff (x : ι → v.integer) :
    (∃! f : M ⟶ A, ∀ t, f.hom (b t) = π (x t)) ↔
      ∀ t, ∃ z : v.integer, x t ^ p = (-(p : v.integer)) ^ w t * z ∧
        z - (Lᵀ *ᵥ x) t ∈ v.periodIdeal p r := by
  let g : M →ₗ[W] A := (b.constr k (fun t => π (x t))).restrictScalars W
  have gb (t : ι) : g (b t) = π (x t) := b.constr_basis k (fun s => π (x s)) t
  have hext (f : M ⟶ A) (hf : ∀ t, f.hom (b t) = π (x t)) : f.hom = g :=
    LinearMap.ext_on_range (span_range_eq_top_of_fil_eq_span hfil) fun t =>
      (hf t).trans (gb t).symm
  have hmem : (∃! f : M ⟶ A, ∀ t, f.hom (b t) = π (x t)) ↔ g ∈ homAddSubgroup M A := by
    constructor
    · rintro ⟨f, hf, -⟩
      rw [← hext f hf]
      exact f.hom_mem_homAddSubgroup
    · intro hg
      refine ⟨homOfMem hg, ?_, fun f hf => hom_ext ?_⟩
      · intro t; rw [hom_homOfMem, gb]
      · rw [hom_homOfMem, hext f hf]
  rw [hmem, mem_homAddSubgroup_iff_of_fil_eq_span hfil]
  refine forall_congr' fun t => ?_
  have hφ : g (M.phi (w t) ⟨b t, mem_fil_of_fil_eq_span hfil t⟩) = π ((Lᵀ *ᵥ x) t) := by
    -- Work in the quotient ring rather than the bundled module carrier to use its `k`-action.
    change b.constr k (fun s => π (x s)) _ = π _
    simp only [Module.Basis.constr_apply_fintype,
      Module.Basis.equivFun_apply, Algebra.smul_def, Matrix.mulVec_apply_eq_sum,
      Matrix.transpose_apply, map_sum, map_mul, hL]
  rw [hφ, gb, ← periodFrobenius_mk_eq_mk_iff hp0 hp1 hr (hw t)]
  constructor
  · rintro ⟨hx, heq⟩
    rw [filteredFrobeniusModule_fil_natCast] at hx
    exact ⟨hx, (filteredFrobeniusModule_phi_natCast hσ hp0 hp1 hr _ _ hx).symm.trans heq.symm⟩
  · rintro ⟨hx, heq⟩
    exact ⟨by rw [filteredFrobeniusModule_fil_natCast]; exact hx,
      heq.symm.trans (filteredFrobeniusModule_phi_natCast hσ hp0 hp1 hr _ _ hx).symm⟩

/-- Reduction of an exact integral solution to a filtered Frobenius morphism into `A`. -/
noncomputable def reduceExactSolution (x : v.exactPeriodSolutions p w L) : M ⟶ A :=
  ((existsUnique_hom_apply_eq_mk_iff hσ hp0 hp1 hr b hw hfil hL x.val).mpr fun t =>
    ⟨_, x.property t, by simp⟩).choose

/-- The fibre over a morphism consists of the exact solutions lifting its basis values. -/
theorem reduceExactSolution_eq_iff (x : v.exactPeriodSolutions p w L) (f : M ⟶ A) :
    reduceExactSolution hσ hp0 hp1 hr b hw hfil hL x = f ↔ ∀ t, f.hom (b t) = π (x.val t) := by
  unfold reduceExactSolution
  exact ExistsUnique.choose_eq_iff (p := fun g : M ⟶ A => ∀ s, g.hom (b s) = π (x.val s)) _

/-- Reduction sends each basis vector to the corresponding coordinate class. -/
@[simp]
theorem reduceExactSolution_hom_apply (x : v.exactPeriodSolutions p w L) (t : ι) :
    (reduceExactSolution hσ hp0 hp1 hr b hw hfil hL x).hom (b t) = π (x.val t) := by
  exact (reduceExactSolution_eq_iff hσ hp0 hp1 hr b hw hfil hL x _).mp rfl t

end PeriodTruncation

end Valuation
