/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Subrepresentation
public import TauCeti.RingTheory.KrullSchmidt.Indecomposable
import Mathlib.RingTheory.Nilpotent.Lemmas
import TauCeti.LinearAlgebra.End.Nilpotent.Basic

/-!
# Indecomposability and invariant subspaces

A single group element acting by one Jordan block forces indecomposability as a
representation of the whole group. In dimension two this detects indecomposability
at a nonscalar Frobenius with a repeated eigenvalue. For any
indecomposable representation in dimension two, two invariant subspaces spanning
the space cannot both be proper. This controls surjections from direct sums
in the doubling argument of Calegari and Geraghty, *Modularity lifting beyond the
Taylor–Wiles method*, Lemma 3.17.
-/

public section

open Module
open scoped MonoidAlgebra

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]

/-- If some element acts by a single Jordan block, the representation is
indecomposable. The block condition in dimension `n + 1` says that the nilpotent
part still has nonzero `n`-th power. -/
theorem Representation.isIndecomposableModule_asModule_of_isNilpotent_sub_smul_of_pow_ne_zero
    (ρ : Representation k G V) {g : G} {a : k} {n : ℕ} (hd : finrank k V = n + 1)
    (hnil : IsNilpotent (ρ g - a • 1)) (hne : (ρ g - a • 1) ^ n ≠ 0) :
    TauCeti.IsIndecomposableModule k[G] ρ.asModule := by
  have := Module.finite_of_finrank_eq_succ hd
  have := Module.nontrivial_of_finrank_eq_succ hd
  let f := ρ g - a • 1
  -- The n-th power kills every proper invariant subspace.
  have hker (S : Subrepresentation ρ) (hs : S.toSubmodule ≠ ⊤) :
      S.toSubmodule ≤ LinearMap.ker (f ^ n) := by
    have hstable : ∀ x ∈ S.toSubmodule, f x ∈ S.toSubmodule := by
      intro x hx
      simp only [f, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
      exact S.toSubmodule.sub_mem (S.apply_mem_toSubmodule g hx) (S.toSubmodule.smul_mem a hx)
    have hdim := Submodule.finrank_lt hs
    have hz := Module.End.pow_eq_zero_of_finrank_le (f.restrict hstable)
      (Module.End.isNilpotent.restrict hstable hnil) (n := n) (by omega)
    intro x hx
    rw [Module.End.pow_restrict] at hz
    exact congrArg Subtype.val (LinearMap.congr_fun hz ⟨x, hx⟩)
  rw [TauCeti.isIndecomposableModule_iff_nontrivial_and_forall_isCompl]
  refine ⟨ρ.asModuleEquiv.toEquiv.nontrivial, fun P Q hpq ↦ ?_⟩
  let e := (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)).symm
  by_contra! h
  have hproper {U : Submodule k[G] ρ.asModule} (hu : U ≠ ⊤) : (e U).toSubmodule ≠ ⊤ := by
    rw [Ne, ← Subrepresentation.toSubmodule_top (ρ := ρ), Subrepresentation.toSubmodule_inj,
      ← e.map_top, e.injective.eq_iff]
    exact hu
  have hp := hker (e P) (hproper (hpq.disjoint.symm.ne_top_of_ne_bot h.2))
  have hq := hker (e Q) (hproper (hpq.disjoint.ne_top_of_ne_bot h.1))
  have hc := Subrepresentation.isCompl_toSubmodule.mpr (e.isCompl_iff.mp hpq)
  exact hne (LinearMap.ker_eq_top.mp (top_unique (hc.sup_eq_top ▸ sup_le hp hq)))

namespace Subrepresentation

variable {ρ : Representation k G V}

/-- Two proper subrepresentations cannot span an indecomposable representation of
dimension at most two. -/
theorem eq_top_or_eq_top_of_sup_eq_top_of_isIndecomposableModule_asModule [FiniteDimensional k V]
    (S T : Subrepresentation ρ) (hs : S ⊔ T = ⊤) (hd : finrank k V ≤ 2)
    (hind : TauCeti.IsIndecomposableModule k[G] ρ.asModule) : S = ⊤ ∨ T = ⊤ := by
  by_contra! h
  have hlt (U : Subrepresentation ρ) (hu : U ≠ ⊤) :
      finrank k U.toSubmodule < finrank k V :=
    Submodule.finrank_lt fun he ↦ hu (toSubmodule_inj.mp (he.trans toSubmodule_top.symm))
  have hdis : Disjoint S T := by
    rw [← disjoint_toSubmodule, disjoint_iff, ← Submodule.finrank_eq_zero]
    have hr := Submodule.finrank_sup_add_finrank_inf_eq S.toSubmodule T.toSubmodule
    rw [← toSubmodule_sup, hs, toSubmodule_top, finrank_top] at hr
    have := hlt S h.1
    have := hlt T h.2
    omega
  have hc : IsCompl S T := ⟨hdis, codisjoint_iff.mpr hs⟩
  let e := subrepresentationSubmoduleOrderIso (ρ := ρ)
  have hb := hind.eq_bot_or_eq_bot (e.isCompl_iff.mp hc)
  rw [← e.map_bot, e.injective.eq_iff, e.injective.eq_iff] at hb
  rcases hb with rfl | rfl
  · exact h.2 (eq_top_of_bot_isCompl hc)
  · exact h.1 (eq_top_of_isCompl_bot hc)

end Subrepresentation
