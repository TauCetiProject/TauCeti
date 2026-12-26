/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.SpanRank
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs

import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.RingTheory.LocalRing.Module
import TauCeti.Algebra.Module.SpanRank

/-!
# Generators of proper submodules modulo the maximal ideal

Let `N` be a finitely generated module over a local ring `(R, 𝔪)`. The minimal number of
generators of `N` is the dimension of `N ⧸ 𝔪 N` over the residue field, and by Nakayama's lemma a
proper submodule `P` of `N` has a proper image in this vector space. So, although `P` itself may
need many more generators than `N`, or infinitely many, it is generated modulo `𝔪 N` by fewer
elements than `N` is.
-/

public section

open IsLocalRing

namespace Submodule

variable {R M : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]

/-- A proper submodule `P` of a finitely generated module `N` over a local ring `(R, 𝔪)` is
generated modulo `𝔪 N` by strictly fewer elements than are needed to generate `N`. -/
theorem FG.exists_fg_le_sup_maximalIdeal_smul_and_spanFinrank_lt {N P : Submodule R M}
    (hN : N.FG) (hP : P < N) :
    ∃ Q ≤ P, Q.FG ∧ P ≤ Q ⊔ maximalIdeal R • N ∧ Q.spanFinrank < N.spanFinrank := by
  let _ : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field _
  have : Module.Finite R N := Module.Finite.iff_fg.mpr hN
  let f : N →ₗ[R] N ⧸ maximalIdeal R • (⊤ : Submodule R N) := mkQ _
  have hspan (s : Set (N ⧸ maximalIdeal R • (⊤ : Submodule R N))) :
      (span (R ⧸ maximalIdeal R) s).restrictScalars R = span R s :=
    restrictScalars_span _ _ Ideal.Quotient.mk_surjective _
  -- Lift a basis of the image of `P` in the vector space `N ⧸ 𝔪 N`.
  obtain ⟨g, hg, hgspan, -⟩ :=
    exists_fun_fin_finrank_span_eq (R ⧸ maximalIdeal R) (f '' (P.submoduleOf N))
  choose y hyP hy using hg
  have hmap : (span R (Set.range y)).map f = (P.submoduleOf N).map f := by
    have := congrArg (Submodule.restrictScalars R) hgspan
    rw [hspan, hspan] at this
    have hfy : f ∘ y = g := funext hy
    rw [map_span, ← Set.range_comp, hfy, this, ← map_coe, span_eq]
  have hsup : P.submoduleOf N ≤ span R (Set.range y) ⊔ maximalIdeal R • ⊤ := by
    have := map_le_iff_le_comap.mp hmap.ge
    rwa [comap_map_eq, ker_mkQ] at this
  have hfg : ((span R (Set.range y)).map N.subtype).FG := (fg_span (Set.finite_range y)).map _
  refine ⟨_, ?_, hfg, ?_, ?_⟩
  · rw [map_span_le]
    rintro _ ⟨i, rfl⟩
    exact hyP i
  · have := map_mono (f := N.subtype) hsup
    rwa [map_sup, map_smul'', map_subtype_top, map_subtype_submoduleOf,
      inf_eq_left.mpr hP.le] at this
  · have hne : span (R ⧸ maximalIdeal R) (f '' (P.submoduleOf N)) ≠ ⊤ := by
      intro h
      have := congrArg (Submodule.restrictScalars R) h
      rw [hspan, ← map_coe, span_eq, restrictScalars_top, IsLocalRing.map_mkQ_eq_top,
        submoduleOf_eq_top] at this
      exact hP.not_ge this
    calc ((span R (Set.range y)).map N.subtype).spanFinrank
        ≤ Module.finrank (R ⧸ maximalIdeal R) (span (R ⧸ maximalIdeal R) (f '' P.submoduleOf N)) :=
          (hfg.spanFinrank_le_iff_exists_fin_generating_family _).mpr
            ⟨N.subtype ∘ y, by rw [map_span, ← Set.range_comp]⟩
      _ < _ := finrank_lt hne
      _ = N.spanFinrank := (spanFinrank_eq_finrank_quotient N hN).symm

end Submodule
