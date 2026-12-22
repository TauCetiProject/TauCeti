/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.TietzeExtension

/-!
# Factoring continuous maps through maps out of a compact space

Let `p : K → X` be a continuous map from a compact space to a normal Hausdorff space, and `Y` a
space with the Tietze extension property, for instance `ℝ` or `ℂ`. A continuous map `f : K → Y`
that is constant on the fibres of `p` is `χ ∘ p` for a continuous `χ : X → Y`: it descends to the
image of `p`, which is compact, hence closed, and extends from there to `X`.

## Main results

* `ContinuousMap.exists_comp_eq_iff_factorsThrough`: `f = χ ∘ p` for some continuous `χ` exactly
  when `f` is constant on the fibres of `p`.

## Attribution

Ported from `New.SiegelWeil.exists_continuousMap_comp_eq` in
`src/Lib/Weil/Periods/DescentVanishing.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean).
-/

public section

open Topology

universe u v

variable {K : Type*} {X : Type u} {Y : Type v} [TopologicalSpace K] [CompactSpace K]
  [TopologicalSpace X] [NormalSpace X] [T2Space X] [TopologicalSpace Y] [TietzeExtension.{u, v} Y]

/-- Let `p : K → X` be a continuous map from a compact space to a normal Hausdorff space. A
continuous map `f` from `K` to a space with the Tietze extension property is `χ ∘ p` for a
continuous `χ` on `X` exactly when it is constant on the fibres of `p`. -/
theorem ContinuousMap.exists_comp_eq_iff_factorsThrough {p : C(K, X)} {f : C(K, Y)} :
    (∃ χ : C(X, Y), χ.comp p = f) ↔ Function.FactorsThrough f p := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨χ, rfl⟩ a b hab
    exact congrArg χ hab
  -- `f` descends to the image of `p`, which is closed, and extends from there.
  let q : C(K, Set.range p) := ⟨Set.rangeFactorization p, by fun_prop⟩
  have hq : IsQuotientMap q := .of_surjective_continuous Set.rangeFactorization_surjective
    q.continuous
  have hfq : Function.FactorsThrough f q := fun a b hab ↦ h (congrArg Subtype.val hab)
  obtain ⟨χ, hχ⟩ := (hq.lift f hfq).exists_restrict_eq (isCompact_range p.continuous).isClosed
  refine ⟨χ, ContinuousMap.ext fun a ↦ ?_⟩
  exact (DFunLike.congr_fun hχ (q a)).trans (DFunLike.congr_fun (hq.lift_comp f hfq) a)
