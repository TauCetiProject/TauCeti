/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FilteredFrobeniusModule.Basis
public import TauCeti.RingTheory.Valuation.PeriodTruncation.FilteredFrobeniusModule
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.Valuation.ValuationRing
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.RingTheory.Etale.FrobeniusFixedBasis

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

For a matrix with nonzero determinant there are finitely many exact solutions
(`Valuation.finite_exactPeriodSolutions`). For generating modules, `isUnit_of_mk_eq_repr_phi`
gives invertibility of every permitted lift over the valuation ring, as needed to solve the
correction equations.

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

/-- Membership in `Valuation.exactPeriodSolutions` in matrix-vector form:
`x t ^ p = (-p) ^ w t * (Lᵀ *ᵥ x) t` for every `t`. -/
theorem mem_exactPeriodSolutions_iff_mulVec {x : ι → v.integer} :
    x ∈ v.exactPeriodSolutions p w L ↔ ∀ t, x t ^ p = (-(p : v.integer)) ^ w t * (Lᵀ *ᵥ x) t :=
  Iff.rfl

/-- Fontaine's exact equations have finitely many solutions when the matrix has nonzero
determinant. It need not be invertible over the valuation ring. -/
theorem finite_exactPeriodSolutions [DecidableEq ι] (hp0 : (p : E) ≠ 0) (hp : 2 ≤ p)
    (hL : L.det ≠ 0) : Finite (v.exactPeriodSolutions p w L) := by
  -- In the field the equations read `x ^ p = B * x` with `B` invertible, that is `B⁻¹ x ^ p = x`.
  let B : Matrix ι ι E :=
    diagonal (fun t => (-(p : E)) ^ w t) * Lᵀ.map (algebraMap v.integer E)
  have hBdet : IsUnit B.det := by
    have hLE : (Lᵀ.map (algebraMap v.integer E)).det = algebraMap v.integer E L.det := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, det_transpose]
    rw [det_mul, det_diagonal, hLE, isUnit_iff_ne_zero]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun t _ => pow_ne_zero _ (neg_ne_zero.2 hp0))
      ((map_ne_zero_iff _ (integer.integers v).hom_inj).2 hL)
  have := Matrix.FrobeniusFixedTupleAlgebra.finite (κ := Unit) (A := B⁻¹)
    (isUnit_nonsing_inv_det B hBdet) hp
  have := (FrobeniusFixedTupleAlgebra.homEquiv B⁻¹ p Unit E).finite_iff.1 inferInstance
  refine Finite.of_injective (β := {Y : Matrix ι Unit E // B⁻¹.frobeniusMul p Y = Y})
    (fun x => ⟨replicateCol Unit fun t => (x.val t : E), ?_⟩) fun x y hxy => ?_
  · have hx : (replicateCol Unit fun t => (x.val t : E)).map (· ^ p) =
        B * replicateCol Unit fun t => (x.val t : E) := by
      rw [← replicateCol_mulVec]
      ext t
      have h := congrArg (algebraMap v.integer E)
        (mem_exactPeriodSolutions_iff_mulVec.1 x.property t)
      rw [map_pow, map_mul, RingHom.map_mulVec] at h
      simpa [B, ← mulVec_mulVec, mulVec_diagonal, Function.comp_def,
        Algebra.algebraMap_ofSubsemiring_apply] using h
    simp [frobeniusMul_def, hx, nonsing_inv_mul_cancel_left B _ hBdet]
  · ext t
    exact congrFun (replicateCol_injective (congrArg Subtype.val hxy)) t

namespace PeriodTruncation

variable [Fact p.Prime] {W : Type*} [CommRing W] {σ : W →+* W}

local notation "π" => Ideal.Quotient.mk (v.periodIdeal p r)

section Lift

variable {ϖ : W} {M : FilteredFrobeniusModule σ ϖ}
  {k : Type*} [CommRing k] [Algebra W k] [Module k M] [IsScalarTower W k M]
  [Algebra k (v.PeriodTruncation p r)] [DecidableEq ι]

/-- Every permitted lift of the divided Frobenius matrix of a generating module is
invertible over the valuation ring. -/
theorem isUnit_of_mk_eq_repr_phi (hp0 : (p : E) ≠ 0)
    (h : M.IsGenerating) (b : Module.Basis ι k M)
    (hfil : ∀ i, M.fil i = Submodule.span W (b '' {t | i ≤ (w t : ℤ)}))
    (hL : ∀ s t, π (L s t) = algebraMap k (v.PeriodTruncation p r)
      (b.repr (M.phi (w t) ⟨b t, mem_fil_of_fil_eq_span hfil t⟩) s)) :
    IsUnit L := by
  have := Ideal.Quotient.nontrivial_iff.mpr (periodIdeal_ne_top (v := v) (r := r) hp0)
  have := IsLocalHom.of_surjective π Ideal.Quotient.mk_surjective
  have heq : L.map π = (b.toMatrix fun t =>
      M.phi (w t) ⟨b t, mem_fil_of_fil_eq_span hfil t⟩).map
        (algebraMap k (v.PeriodTruncation p r)) := by
    ext s t
    exact hL s t
  rw [← Matrix.isUnit_map_iff π, heq]
  exact (h.isUnit_toMatrix_phi b hfil).map (algebraMap k (v.PeriodTruncation p r)).mapMatrix

end Lift

variable [Algebra W v.integer]
  (hσ : DeltaRing.IsFrobeniusLift p σ) (hp0 : (p : E) ≠ 0) (hp1 : v (p : E) < 1)
  (hr : r + 1 < p)

local notation "A" => filteredFrobeniusModule v p r hσ hp0 hp1 hr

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
  rw [existsUnique_hom_apply_eq_iff_of_span_range_eq_top (span_range_eq_top_of_fil_eq_span hfil) gb,
    mem_homAddSubgroup_iff_of_fil_eq_span hfil]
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
