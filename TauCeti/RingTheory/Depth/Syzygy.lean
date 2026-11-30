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
lemma for short exact sequences. In particular,
`TauCeti.ExactStructure.FiniteResolution.depth_syzygy_ge_of_finite_free` bounds the depth of
each syzygy in a finite segment of a free resolution, including a minimal free resolution.
No minimality condition is needed, and the depth convention for the zero module is `⊤`.
-/

public section

open CategoryTheory IsLocalRing

universe u

namespace TauCeti.ExactStructure.FiniteResolution

variable {R : Type u} [CommRing R] [IsLocalRing R]
  {P : ObjectProperty (ModuleCat.{u} R)} {M : ModuleCat.{u} R}

/-- If the first `j` resolving terms have depth at least `d`, the `j`-th syzygy has depth
at least `min d (depth M + j)`, by the depth lemma (Stacks, Tag 00LX). -/
theorem inf_depth_add_le_depth_syzygy
    (r : (ExactStructure.abelian (ModuleCat.{u} R)).FiniteResolution P M)
    {j : ℕ} (hj : j ≤ r.length) {d : ℕ∞}
    (hterm : ∀ i < j, d ≤ depth (r.term i)) :
    d ⊓ (depth M + j) ≤ depth (r.syzygy j) := by
  induction j generalizing M with
  | zero =>
    simpa only [syzygy_zero, Nat.cast_zero, add_zero] using inf_le_right (a := d) (b := depth M)
  | succ j ih =>
    cases r with
    | base hM => exact (Nat.not_succ_le_zero j (by simpa only [length_base] using hj)).elim
    | @step K Q _ hQ f g hfg hc r =>
      have hlen : j ≤ r.length := Nat.le_of_succ_le_succ (by simpa only [length_step] using hj)
      have hQdepth : d ≤ depth Q := by
        simpa only [term_step_zero] using hterm 0 (Nat.zero_lt_succ j)
      have hrest (i : ℕ) (hi : i < j) : d ≤ depth (r.term i) := by
        simpa only [term_step_succ] using hterm (i + 1) (Nat.succ_lt_succ hi)
      let S := ShortComplex.mk f g hfg
      have hS : S.ShortExact := (ExactStructure.abelian_conflation S).mp hc
      have hstep : d ⊓ (depth M + 1) ≤ depth K :=
        (inf_le_inf hQdepth le_rfl).trans <|
          depth_min_snd_trd_add_one_le_fst_of_exact f.hom g.hom
            ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact)
            hS.moduleCat_injective_f hS.moduleCat_surjective_g
      rw [syzygy_step_succ]
      refine (le_inf inf_le_left ?_).trans (ih r hlen hrest)
      calc
        d ⊓ (depth M + ↑(j + 1)) ≤ (d ⊓ (depth M + 1)) + j := by
          rw [min_add, Nat.cast_succ, ← add_assoc, add_right_comm (depth M)]
          exact inf_le_inf le_self_add le_rfl
        _ ≤ depth K + j := add_le_add_left hstep _

/-- If the first `j` resolving terms are finite free, the `j`-th syzygy has depth at least
`min (depth R) (depth M + j)`. The final syzygy need not be free or nonzero. -/
theorem depth_syzygy_ge_of_finite_free
    (r : (ExactStructure.abelian (ModuleCat.{u} R)).FiniteResolution P M)
    {j : ℕ} (hj : j ≤ r.length)
    (hterm : ∀ i < j, Module.Finite R (r.term i) ∧ Module.Free R (r.term i)) :
    depth (ModuleCat.of R R) ⊓ (depth M + j) ≤ depth (r.syzygy j) := by
  refine r.inf_depth_add_le_depth_syzygy hj fun i hi ↦ ?_
  obtain ⟨hfinite, hfree⟩ := hterm i hi
  exact depth_self_le_depth_of_free (r.term i)

end TauCeti.ExactStructure.FiniteResolution
