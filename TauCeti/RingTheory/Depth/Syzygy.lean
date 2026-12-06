/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.Abelian
public import TauCeti.CategoryTheory.Exact.Resolution.ChainComplex
public import TauCeti.RingTheory.Depth.Basic

/-!
# Depth of syzygies

`TauCeti.ExactStructure.FiniteResolution.inf_depth_add_le_depth_syzygy` iterates the depth
lemma for `ModuleCat.depth` of short exact sequences. In particular,
`TauCeti.ExactStructure.FiniteResolution.inf_depth_add_le_depth_syzygy_of_projective` bounds
`Ideal.depth` of each syzygy in a finite segment of a finitely generated projective resolution.
Both bounds also apply beyond the length, where the syzygy stays at its final value and
the term at the length is that final syzygy.
No minimality condition is needed, and the depth convention for the zero module is `⊤`.
-/

public section

open CategoryTheory

universe u v

namespace TauCeti.ExactStructure.FiniteResolution

variable {R : Type u} [CommRing R]
  {P : ObjectProperty (ModuleCat.{v} R)} {M : ModuleCat.{v} R}

/-- If the first `j` resolving terms have depth relative to `N` at least `d`, the `j`-th syzygy
has depth at least `min d (N.depth M + j)`, by the depth lemma (Stacks, Tag 00LX). -/
theorem inf_depth_add_le_depth_syzygy [Small.{v} R]
    (r : (ExactStructure.abelian (ModuleCat.{v} R)).FiniteResolution P M) (N : ModuleCat.{v} R)
    {j : ℕ} {d : ℕ∞}
    (hterm : ∀ i < j, d ≤ N.depth (r.term i)) :
    d ⊓ (N.depth M + j) ≤ N.depth (r.syzygy j) := by
  induction j generalizing M with
  | zero =>
    simpa only [syzygy_zero, Nat.cast_zero, add_zero] using inf_le_right (a := d) (b := N.depth M)
  | succ j ih =>
    cases r with
    | base hM =>
      have hMdepth : d ≤ N.depth M := by
        simpa only [term_base_zero] using hterm 0 (Nat.zero_lt_succ j)
      simpa only [syzygy_base] using inf_le_left.trans hMdepth
    | @step K Q _ hQ f g hfg hc r =>
      have hQdepth : d ≤ N.depth Q := by
        simpa only [term_step_zero] using hterm 0 (Nat.zero_lt_succ j)
      have hrest (i : ℕ) (hi : i < j) : d ≤ N.depth (r.term i) := by
        simpa only [term_step_succ] using hterm (i + 1) (Nat.succ_lt_succ hi)
      let S := ShortComplex.mk f g hfg
      have hS : S.ShortExact := (ExactStructure.abelian_conflation S).mp hc
      have hstep : d ⊓ (N.depth M + 1) ≤ N.depth K :=
        (inf_le_inf hQdepth le_rfl).trans (N.depth_min_snd_trd_add_one_le_fst_right S hS)
      rw [syzygy_step_succ]
      refine (le_inf inf_le_left ?_).trans (ih r hrest)
      calc
        d ⊓ (N.depth M + ↑(j + 1)) ≤ (d ⊓ (N.depth M + 1)) + j := by
          rw [min_add, Nat.cast_succ, ← add_assoc, add_right_comm (N.depth M)]
          exact inf_le_inf le_self_add le_rfl
        _ ≤ N.depth K + j := add_le_add_left hstep _

/-- If the first `j` resolving terms are finitely generated projectives, the `j`-th syzygy
has depth along `I` at least `min (I.depth R) (I.depth M + j)`. For `j ≤ r.length`
the final syzygy need not be projective. -/
theorem inf_depth_add_le_depth_syzygy_of_projective [Small.{v} R]
    (r : (ExactStructure.abelian (ModuleCat.{v} R)).FiniteResolution P M) (I : Ideal R) {j : ℕ}
    (hterm : ∀ i < j, Module.Finite R (r.term i) ∧ Module.Projective R (r.term i)) :
    Ideal.depth.{u, u} I (ModuleCat.of R R) ⊓ (I.depth M + j) ≤ I.depth (r.syzygy j) := by
  have hdepth (i : ℕ) (hi : i < j) :
      Ideal.depth.{u, u} I (ModuleCat.of R R) ≤ I.depth (r.term i) := by
    obtain ⟨hfinite, hprojective⟩ := hterm i hi
    -- Rebundling the underlying module of a resolving term gives the same object.
    exact I.depth_self_le_depth_of_projective (r.term i)
  simp only [Ideal.depth] at hdepth ⊢
  exact r.inf_depth_add_le_depth_syzygy (ModuleCat.of R (Shrink.{v} (R ⧸ I))) hdepth

end TauCeti.ExactStructure.FiniteResolution
