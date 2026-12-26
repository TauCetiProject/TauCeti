/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Continuity of separately affine maps

A map from a finite product of copies of a semiring with a topology to a topological module
is continuous if it is affine in each coordinate separately. Each section is specified by its
constant and linear coefficients; neither a polynomial representation nor completeness is needed.
-/

public section

namespace TauCeti

/-- A separately affine map from a finite product of a semiring with a topology to a
topological module is continuous. -/
theorem continuous_of_forall_update_eq_add_smul {𝕜 E ι : Type*} [Semiring 𝕜]
    [TopologicalSpace 𝕜] [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [Module 𝕜 E] [ContinuousSMul 𝕜 E] [Finite ι] [DecidableEq ι]
    {f : (ι → 𝕜) → E}
    (hf : ∀ i z, ∃ a b : E, ∀ t, f (Function.update z i t) = a + t • b) : Continuous f := by
  have hfin : ∀ n (g : (Fin n → 𝕜) → E),
      (∀ i z, ∃ a b : E, ∀ t, g (Function.update z i t) = a + t • b) → Continuous g := by
    intro n
    induction n with
    | zero =>
      intro g _
      have hg : g = fun _ ↦ g 0 := funext fun _ ↦ congrArg g (Subsingleton.elim _ _)
      rw [hg]
      exact continuous_const
    | succ n ih =>
      intro g hg
      have hs (w : 𝕜) : Continuous (fun z : Fin n → 𝕜 ↦ g (Fin.cons w z)) := by
        apply ih
        intro i z
        obtain ⟨a, b, hab⟩ := hg i.succ (Fin.cons w z)
        exact ⟨a, b, fun t ↦ by simpa only [Fin.cons_update] using hab t⟩
      have heq (z : Fin (n + 1) → 𝕜) :
          g z = g (Fin.cons 0 (Fin.tail z)) +
            z 0 • (g (Fin.cons 1 (Fin.tail z)) - g (Fin.cons 0 (Fin.tail z))) := by
        obtain ⟨a, b, hab⟩ := hg 0 (Fin.cons 0 (Fin.tail z))
        simp only [Fin.update_cons_zero] at hab
        have h0 := hab 0
        have h1 := hab 1
        simp only [zero_smul, add_zero] at h0
        simp only [one_smul] at h1
        calc
          g z = a + z 0 • b := by simpa only [Fin.cons_self_tail] using hab (z 0)
          _ = _ := by rw [h0, h1]; simp
      have hg_eq : g = fun z ↦ g (Fin.cons 0 (Fin.tail z)) +
          z 0 • (g (Fin.cons 1 (Fin.tail z)) - g (Fin.cons 0 (Fin.tail z))) := funext heq
      rw [hg_eq]
      exact ((hs 0).comp (by fun_prop)).add
        ((continuous_apply 0).smul (((hs 1).sub (hs 0)).comp (by fun_prop)))
  cases nonempty_fintype ι
  let e := (Fintype.equivFin ι).symm
  have hcont : Continuous (fun z : Fin (Fintype.card ι) → 𝕜 ↦ f (z ∘ e.symm)) := by
    apply hfin
    intro i z
    obtain ⟨a, b, hab⟩ := hf (e i) (z ∘ e.symm)
    refine ⟨a, b, fun t ↦ ?_⟩
    simpa only [Function.update_comp_equiv, Equiv.symm_symm] using hab t
  have hc : Continuous (fun z : ι → 𝕜 ↦ (fun w : Fin (Fintype.card ι) → 𝕜 ↦
      f (w ∘ e.symm)) (z ∘ e)) := hcont.comp (by fun_prop)
  simpa only [Function.comp_def, Equiv.apply_symm_apply] using hc

end TauCeti
