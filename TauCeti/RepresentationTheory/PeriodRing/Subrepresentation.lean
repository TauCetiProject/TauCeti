/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GFinite
public import TauCeti.RepresentationTheory.PeriodRing.Admissible

import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# Left exactness of period invariants and admissibility of subrepresentations

For a regular period ring `B` with field of invariants `E` (`TauCeti.IsRegularPeriodRing`),
Fontaine's functor `D_B(V) = (B ⊗[F] V)^G` (`Representation.periodInvariants`) is left exact on
`0 → V₁ → V₂ → V₃`. As the comparison map is always injective, this yields closure of
`B`-admissibility under subrepresentations, with no finiteness assumption. Combined with
`dim_E D_B(V) ≤ dim_F V` it yields exactness of `D_B` on short exact sequences of finite-dimensional
admissible representations.

Admissible representations of infinite dimension are unions of finite-dimensional ones: the finitely
many period invariants needed to express `1 ⊗ v` only involve a finite-dimensional subspace, which
then contains the orbit of `v`.

## Main results

* `Representation.periodInvariants.exact`: `D_B` is left exact on `0 → V₁ → V₂ → V₃`.
* `Representation.finrank_range_periodInvariants_map_add`: rank-nullity identity for `D_B`.
* `Representation.finrank_periodInvariants_eq_and_map_surjective`: in a short exact sequence
  `0 → V₁ → V₂ → V₃ → 0` with `dim_E D_B(V₂) = dim_F V₂`, both `V₁` and `V₃` also attain
  `dim_E D_B = dim_F` and `D_B(V₂) → D_B(V₃)` is surjective.
* `Representation.periodInvariants.map_surjective_of_periodComparison_bijective`: `D_B` preserves
  surjectivity from a finite-dimensional `B`-admissible representation.
* `Representation.periodComparison_bijective_of_injective`: subrepresentations of `B`-admissible
  representations are `B`-admissible.
* `Representation.isGFinite_of_periodComparison_surjective`: every vector of a `B`-admissible
  representation lies in a finite-dimensional subrepresentation.

## References

* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), Section 5.
* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois representations*, Chapter 2.
* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/PadicHodge/Crystalline/Regularity.lean` (`New.Period.IsAdmissible.of_jointly_injective`).
-/

public section

open Module TensorProduct
open scoped TensorProduct

namespace Representation

variable {F G : Type*} (B : Type*) (E : Type*) {V₁ V₂ V₃ : Type*} [Field F] [CommRing B]
  [Algebra F B] [AddCommGroup V₁] [Module F V₁] [AddCommGroup V₂] [Module F V₂]
  [AddCommGroup V₃] [Module F V₃]

section Monoid

variable [Monoid G] [MulSemiringAction G B] [SMulCommClass G F B]
  {ρ₁ : Representation F G V₁} {ρ₂ : Representation F G V₂} {ρ₃ : Representation F G V₃}

section CommSemiring

variable [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]

/-- `D_B` is left exact: if `f : V₁ → V₂` is injective and `Function.Exact f g`, then
`Function.Exact (D_B f) (D_B g)`. -/
theorem periodInvariants.exact (f : ρ₁.IntertwiningMap ρ₂) (g : ρ₂.IntertwiningMap ρ₃)
    (hf_inj : Function.Injective f) (hfg : Function.Exact f g) :
    Function.Exact (periodInvariants.map B E f) (periodInvariants.map B E g) := by
  have hbase_inj : Function.Injective (f.toLinearMap.baseChange B) :=
    Module.Flat.lTensor_preserves_injective_linearMap f.toLinearMap hf_inj
  have hbase_exact : Function.Exact (f.toLinearMap.baseChange B) (g.toLinearMap.baseChange B) :=
    Module.Flat.lTensor_exact B hfg
  intro x
  simp only [Set.mem_range, Subtype.ext_iff, periodInvariants.coe_map, ZeroMemClass.coe_zero]
  refine ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ hy ▸ hbase_exact.apply_apply_eq_zero y⟩
  obtain ⟨y, hy⟩ := (hbase_exact x).mp hx
  refine ⟨⟨y, (mem_periodInvariants_iff ρ₁).mpr fun γ ↦ hbase_inj ?_⟩, hy⟩
  rw [← periodAction_baseChange f, hy, (mem_periodInvariants_iff ρ₂).mp x.prop γ]

end CommSemiring

section Field

variable {B E} [Field E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]

/-- Rank-nullity identity for `D_B` along an exact sequence `0 → V₁ → V₂ → V₃` with `V₂`
finite-dimensional over a regular period ring. -/
theorem finrank_range_periodInvariants_map_add [FiniteDimensional F V₂]
    (h : TauCeti.IsRegularPeriodRing F E G B) (f : ρ₁.IntertwiningMap ρ₂)
    (g : ρ₂.IntertwiningMap ρ₃) (hf_inj : Function.Injective f) (hfg : Function.Exact f g) :
    finrank E (LinearMap.range (periodInvariants.map B E g)) +
      finrank E (ρ₁.periodInvariants B E) = finrank E (ρ₂.periodInvariants B E) := by
  have := ρ₂.finiteDimensional_periodInvariants h
  have h1 := LinearMap.finrank_range_add_finrank_ker (K := E) (V := ρ₂.periodInvariants B E)
    (V₂ := ρ₃.periodInvariants B E) (periodInvariants.map B E g)
  rwa [LinearMap.exact_iff.mp (periodInvariants.exact B E f g hf_inj hfg),
    LinearMap.finrank_range_of_inj (periodInvariants.map_injective B E f hf_inj)] at h1

/-- In a short exact sequence `0 → V₁ → V₂ → V₃ → 0` with `V₂` finite-dimensional and
`dim_E D_B(V₂) = dim_F V₂`, both `V₁` and `V₃` also attain `dim_E D_B = dim_F`, and the induced
map `D_B(V₂) → D_B(V₃)` is surjective. -/
theorem finrank_periodInvariants_eq_and_map_surjective [FiniteDimensional F V₂]
    (h : TauCeti.IsRegularPeriodRing F E G B)
    (h₂ : finrank E (ρ₂.periodInvariants B E) = finrank F V₂)
    (f : ρ₁.IntertwiningMap ρ₂) (g : ρ₂.IntertwiningMap ρ₃)
    (hf_inj : Function.Injective f) (hfg : Function.Exact f g)
    (hg_surj : Function.Surjective g) :
    finrank E (ρ₁.periodInvariants B E) = finrank F V₁ ∧
      finrank E (ρ₃.periodInvariants B E) = finrank F V₃ ∧
      Function.Surjective (periodInvariants.map B E g) := by
  have := FiniteDimensional.of_injective f.toLinearMap hf_inj
  have := FiniteDimensional.of_surjective g.toLinearMap hg_surj
  have := ρ₃.finiteDimensional_periodInvariants h
  have := finrank_range_periodInvariants_map_add h f g hf_inj hfg
  have := Submodule.finrank_le (LinearMap.range (periodInvariants.map B E g))
  have := ρ₁.finrank_periodInvariants_le h
  have := ρ₃.finrank_periodInvariants_le h
  have hdim := LinearMap.finrank_range_add_finrank_ker g.toLinearMap
  rw [LinearMap.range_eq_top.mpr hg_surj, finrank_top, LinearMap.exact_iff.mp hfg,
    LinearMap.finrank_range_of_inj hf_inj] at hdim
  refine ⟨by omega, by omega, LinearMap.range_eq_top.mp
    (Submodule.eq_top_of_finrank_eq (K := E) (V := ρ₃.periodInvariants B E) (by omega))⟩

/-- If `g : V₂ → V₃` is a surjective intertwining map from a finite-dimensional `B`-admissible
representation, then the induced map `D_B(V₂) → D_B(V₃)` is surjective. -/
theorem periodInvariants.map_surjective_of_periodComparison_bijective [FiniteDimensional F V₂]
    (h : TauCeti.IsRegularPeriodRing F E G B)
    (h₂ : Function.Bijective (ρ₂.periodComparison B E))
    (g : ρ₂.IntertwiningMap ρ₃) (hg_surj : Function.Surjective g) :
    Function.Surjective (periodInvariants.map B E g) := by
  have := h.isDomain
  let i : g.ker.toRepresentation.IntertwiningMap ρ₂ :=
    { toLinearMap := g.ker.toSubmodule.subtype
      isIntertwining' _ := by ext _; rfl }
  have hig : Function.Exact i g := LinearMap.exact_iff.mpr (Submodule.range_subtype _).symm
  have hdim₂ := ρ₂.finrank_periodInvariants_eq_of_periodComparison_bijective h₂
  exact (finrank_periodInvariants_eq_and_map_surjective h hdim₂ i g
    (Submodule.injective_subtype _) hig hg_surj).right.right

/-- Every representation embedding equivariantly into a `B`-admissible representation is
`B`-admissible. No finiteness is assumed. -/
theorem periodComparison_bijective_of_injective (h : TauCeti.IsRegularPeriodRing F E G B)
    (h₂ : Function.Bijective (ρ₂.periodComparison B E))
    (f : ρ₁.IntertwiningMap ρ₂) (hf_inj : Function.Injective f) :
    Function.Bijective (ρ₁.periodComparison B E) := by
  refine ⟨ρ₁.periodComparison_injective h, fun y ↦ ?_⟩
  let q : ρ₂.IntertwiningMap f.range.quotient :=
    { toLinearMap := f.range.toSubmodule.mkQ
      isIntertwining' g := by ext v; exact (Subrepresentation.quotient_apply_mk f.range g v).symm }
  have hfq : Function.Exact f q :=
    LinearMap.exact_iff.mpr (Submodule.ker_mkQ f.range.toSubmodule)
  have hbase_inj : Function.Injective (f.toLinearMap.baseChange B) :=
    Module.Flat.lTensor_preserves_injective_linearMap f.toLinearMap hf_inj
  have hbase_exact : Function.Exact (f.toLinearMap.baseChange B) (q.toLinearMap.baseChange B) :=
    Module.Flat.lTensor_exact B hfq
  have hinv_exact : Function.Exact ((periodInvariants.map B E f).baseChange B)
      ((periodInvariants.map B E q).baseChange B) :=
    Module.Flat.lTensor_exact B (N := ρ₁.periodInvariants B E) (N' := ρ₂.periodInvariants B E)
      (N'' := f.range.quotient.periodInvariants B E) (periodInvariants.exact B E f q hf_inj hfq)
  -- Lift the image of `y` in `B ⊗ V₂` to `t`, which vanishes in `B ⊗ D_B(V₂ / V₁)`.
  obtain ⟨t, ht⟩ := h₂.surjective (f.toLinearMap.baseChange B y)
  have hqt : (periodInvariants.map B E q).baseChange B t = 0 := by
    refine periodComparison_injective _ h ?_
    rw [← baseChange_periodComparison_apply, ht, map_zero, hbase_exact.apply_apply_eq_zero]
  -- By left exactness of `D_B` it comes from `B ⊗ D_B(V₁)`.
  obtain ⟨s, rfl⟩ := (hinv_exact t).1 hqt
  exact ⟨s, hbase_inj ((baseChange_periodComparison_apply B E f s).trans ht)⟩

end Field

section Finite

variable {B E} [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]

/-- **Admissible representations are locally finite.** If the comparison map of `ρ` is surjective,
then every vector lies in a finite-dimensional subrepresentation. -/
theorem isGFinite_of_periodComparison_surjective [Nontrivial B]
    (hρ : Function.Surjective (ρ₁.periodComparison B E)) (v : V₁) : ρ₁.IsGFinite v := by
  obtain ⟨t, ht⟩ := hρ (1 ⊗ₜ v)
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset t
  -- The invariants occurring in `1 ⊗ v = ∑ b • d` have coefficients in a finite-dimensional `W`.
  obtain ⟨W, hW, hSW⟩ := TensorProduct.exists_finite_submodule_right_of_setFinite
    ((fun p : B × ρ₁.periodInvariants B E ↦ (p.2 : B ⊗[F] V₁)) '' S) (S.finite_toSet.image _)
  refine IsGFinite.of_forall_apply_mem (W := W) fun g ↦ ?_
  have hmem : (1 : B) ⊗ₜ[F] ρ₁ g v ∈ LinearMap.range (W.subtype.baseChange B) := by
    have hg := congrArg (ρ₁.periodAction B g) ht
    rw [periodAction_tmul, smul_one] at hg
    rw [← hg, map_sum, map_sum]
    refine Submodule.sum_mem _ fun p hp ↦ ?_
    rw [periodComparison_tmul, periodAction_smul, (mem_periodInvariants_iff ρ₁).1 p.2.property g]
    exact Submodule.smul_mem _ _ (hSW ⟨p, hp, rfl⟩)
  -- So `1 ⊗ ρ g v` vanishes in `B ⊗ V / W`.
  obtain ⟨w, hw⟩ := hmem
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
  refine (Module.FaithfullyFlat.tensorProduct_mk_injective (A := F) (B := B) (V₁ ⧸ W)) ?_
  rw [map_zero, TensorProduct.mk_apply, ← LinearMap.baseChange_tmul, ← hw, ← LinearMap.comp_apply,
    ← LinearMap.baseChange_comp,
    (LinearMap.exact_subtype_mkQ W).linearMap_comp_eq_zero, LinearMap.baseChange_zero,
    LinearMap.zero_apply]

end Finite

end Monoid

end Representation
