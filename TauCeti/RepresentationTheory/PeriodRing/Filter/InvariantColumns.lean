/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SpanningColumns
public import TauCeti.RepresentationTheory.PeriodRing.Filter.Basic

/-!
# Invariant period columns after changing the scalar ring

A surjective period comparison over `B` supplies a matrix of invariant columns over a field
`L` with a compatible action. If `ρ(g)` is the representation matrix over `L`, the columns
form an invertible matrix `U` with `ρ(g) * g(U) = U` along the filter.

Adapted from `New.Period.IsPotentiallyCrystalline.top_le_span_fixed` in
`src/Lib/PadicHodge/Crystalline/HodgeTateJumps.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

open Filter Matrix Module Submodule TensorProduct

namespace Representation

variable {F R B L G V I : Type*} [CommSemiring F] [CommSemiring R] [CommSemiring B] [Field L]
  [Algebra F R] [Algebra F B] [Algebra F L] [Algebra R L] [Algebra B L]
  [IsScalarTower F R L] [IsScalarTower F B L] [Monoid G] [MulSemiringAction G B]
  [MulSemiringAction G L] [SMulCommClass G F B] [AddCommMonoid V] [Module F V] [Module R V]
  [IsScalarTower F R V] [Fintype I] [DecidableEq I]

/-- Surjective period comparison over `B` supplies an invertible matrix of invariant columns
over a field `L` when `B → L` intertwines the actions along the filter and the images of
coefficients in `L` are fixed along the filter. -/
theorem exists_gl_eventually_toMatrix_mul_map_smul_eq_of_periodComparisonFilter_surjective
    {E : Type*} [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]
    (ρ : Representation R G V) (e : Basis I R V) (l : Filter G)
    (hB : ∀ b : B, ∀ᶠ g in l, algebraMap B L (g • b) = g • algebraMap B L b)
    (hR : ∀ r : R, ∀ᶠ g in l, g • algebraMap R L r = algebraMap R L r)
    (h : Function.Surjective ((ρ.restrictScalars F).periodComparisonFilter B E l)) :
    ∃ U : GL I L, ∀ᶠ g in l,
      ((ρ g).toMatrix e e).map (algebraMap R L) *
        (U : Matrix I I L).map (g • ·) = U := by
  let σ := ρ.restrictScalars F
  let c : V →ₗ[F] (I → L) :=
    ((IsScalarTower.toAlgHom F R L).toLinearMap.compLeft I) ∘ₗ
      e.equivFun.toLinearMap.restrictScalars F
  let C : B ⊗[F] V →ₗ[B] I → L := c.liftBaseChange B
  have hC (x : B ⊗[F] V) : ∀ᶠ g in l,
      ((ρ g).toMatrix e e).map (algebraMap R L) *ᵥ (g • C x) = C (σ.periodAction B g x) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      filter_upwards [hx, hy] with g hg hg'
      simp only [map_add, smul_add, mulVec_add, hg, hg']
    | tmul b x =>
      filter_upwards [eventually_all.2 fun i ↦ hR (e.repr x i), hB b] with g hg hb
      rw [periodAction_tmul, LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul]
      ext i
      have he := ((ρ g).toMatrix_mulVec_repr e e x)
      have hm := (algebraMap R L).map_mulVec ((ρ g).toMatrix e e) (e.repr x) i
      rw [he] at hm
      simpa [c, σ, Matrix.mulVec, dotProduct, Algebra.smul_def, hb, hg,
        Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm] using
        congrArg (fun t ↦ g • algebraMap B L b * t) hm.symm
  let Z : Set (I → L) :=
    {z | ∀ᶠ g in l, ((ρ g).toMatrix e e).map (algebraMap R L) *ᵥ (g • z) = z}
  have hspan : ⊤ ≤ Submodule.span L Z := by
    apply (Basis.span_eq (Pi.basisFun L I)).ge.trans
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    rw [σ.periodComparisonFilter_surjective_iff_span_eq_top] at h
    have hi : C (1 ⊗ₜ[F] e i) = Pi.basisFun L I i := by
      ext j
      by_cases hj : j = i <;> simp [C, c, Pi.basisFun_apply, hj]
    rw [← hi]
    refine (Submodule.restrictScalars_mem B (Submodule.span L Z) _).1 ?_
    have hmap : (1 : B) ⊗ₜ[F] e i ∈ Submodule.span B
        (σ.periodInvariantsFilter B E l : Set (B ⊗[F] V)) := h ▸ Submodule.mem_top
    refine (C.map_span_le _ _).2 ?_ (Submodule.mem_map_of_mem hmap)
    intro x hx
    apply Submodule.subset_span (s := Z)
    filter_upwards [hC x, (σ.mem_periodInvariantsFilter_iff l).1 hx] with g hg hxg
    rwa [hxg] at hg
  obtain ⟨U, hU⟩ := TauCeti.exists_gl_forall_col_mem_of_span hspan
  refine ⟨U, (eventually_all.2 hU).mono fun g hg ↦ ?_⟩
  ext i j
  exact congrFun (hg j) i

end Representation
