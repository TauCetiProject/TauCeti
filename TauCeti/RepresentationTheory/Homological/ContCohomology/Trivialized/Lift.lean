/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Trivialized.Corestriction

/-!
# Lifting trivialised cocycles from a subgroup of index prime to `ℓ`

Let `P` be an open subgroup of finite index prime to `ℓ` containing a conjugation-stable set `I`,
and let `v : M → W` be a continuous surjective equivariant map onto a module killed by `ℓ`, with
`I` fixing `M`. If every trivialised cocycle of `W` for `P` lifts along `v`, then so does every
trivialised cocycle of `W` for `G`: corestrict a lift of the restriction to `P`, remove a constant
and divide by the index modulo `ℓ`. This is the step from a subgroup of index prime to `ℓ` in the
Greenberg–Wiles count of Selmer groups.

## Main results

* `TauCeti.ContCohomology.TrivializedCocycles.ext_of_fst_eq`: over a nonempty `G`-set, a
  trivialised cocycle is determined by its trivialisation.
* `TauCeti.ContCohomology.TrivializedCocycles.map_surjective_of_map_surjective_subgroup`: lifting
  by corestriction.

## Provenance

Adapted from `New.DiscreteModule.trivializedCocycles.map_range_eq_top_of_restrictTo` in
`src/Lib/ClassField/GreenbergWiles/CocycleCounts.lean`
of https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`
(Apache 2.0), which descends from https://github.com/lsernau/grh-lean (Apache 2.0, Copyright 2026
Anthropic, PBC). There the coefficients are discrete modules and the
restriction to `P` is a change of group of the module.
-/

public section

open MulAction

namespace TauCeti.ContCohomology.TrivializedCocycles

variable {G : Type*} [Group G] [TopologicalSpace G] {X M : Type*} [MulAction G X]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [DistribMulAction G M]
  {I : Set G}

/-- For `X` nonempty, a trivialised cocycle is determined by its trivialisation. -/
theorem ext_of_fst_eq [Nonempty X] {p q : trivializedCocycles X I M}
    (h : p.val.1 = q.val.1) : p = q := by
  obtain ⟨y⟩ := ‹Nonempty X›
  refine ext h (funext fun g ↦ add_left_cancel (a := p.val.1 (g • y)) ?_)
  rw [← smul_fst, h, smul_fst]

variable [SeparatelyContinuousMul G] [ContinuousSMul G M]
  {W : Type*} [AddCommGroup W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  [DistribMulAction G W]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

/-- **Lifting by corestriction.** Let `P` be an open subgroup of finite index prime to `ℓ`
containing the conjugation-stable set `I`, and let `v : M → W` be a continuous surjective
equivariant map onto a module killed by `ℓ`, with `I` fixing `M`; let `vP` be `v` as a map of
`P`-modules. If every trivialised cocycle of `W` for `P` lifts along `vP`, then every trivialised
cocycle of `W` for `G` lifts along `v`. -/
theorem map_surjective_of_map_surjective_subgroup [Nonempty X] (P : Subgroup G) [P.FiniteIndex]
    (hP : IsOpen (P : Set G)) (hIP : I ⊆ P) (hI : ∀ g ∈ I, ∀ s : G, s⁻¹ * g * s ∈ I) {ℓ : ℕ}
    (hcop : ℓ.Coprime P.index) (v : M →+[G] W) (hv : Continuous v)
    (hsurj : Function.Surjective v) (hfix : ∀ g ∈ I, ∀ m : M, g • m = m)
    (hℓ : ∀ w : W, ℓ • w = 0) (vP : M →+[P] W) (hvP : ∀ m, vP m = v m) (hvPc : Continuous vP)
    (hlift : Function.Surjective
      (map (X := X) (I := (Subtype.val ⁻¹' I : Set P)) vP hvPc)) :
    Function.Surjective (map (X := X) (I := I) v hv) := by
  rintro ⟨⟨f, x⟩, hQ⟩
  obtain ⟨hc, hxI, hlaw⟩ := mem_trivializedCocycles_iff.1 hQ
  -- restrict `(f, x)` to `P` and lift it
  have hR : ((f, fun p : P ↦ x p) : (X → W) × (P → W)) ∈
      trivializedCocycles X (Subtype.val ⁻¹' I : Set P) W :=
    mem_trivializedCocycles_iff.2
      ⟨hc.comp continuous_subtypeVal, fun p hp ↦ hxI p hp, fun p y ↦ hlaw p y⟩
  obtain ⟨q, hq⟩ := hlift ⟨_, hR⟩
  have hqf (y : X) : v (q.val.1 y) = f y := by
    have := congrFun (congrArg (fun p ↦ p.val.1) hq) y
    rw [val_map] at this
    rw [← hvP]
    exact this
  -- the constant to remove, and the inverse of the index modulo `ℓ`
  let t : G ⧸ P → G := fun u ↦ u.out
  have ht (u : G ⧸ P) : (QuotientGroup.mk (t u) : G ⧸ P) = u := QuotientGroup.out_eq' u
  obtain ⟨m, hm⟩ := hsurj (∑ u : G ⧸ P, x (t u))
  have hC : ((fun _ ↦ m, fun g ↦ g • m - m) : (X → M) × (G → M)) ∈
      trivializedCocycles X I M :=
    mem_trivializedCocycles_iff.2 ⟨(continuous_id.smul continuous_const).sub continuous_const,
      fun g hg ↦ by simp [hfix g hg], fun g y ↦ by simp⟩
  obtain ⟨a, b, hab⟩ : IsCoprime (ℓ : ℤ) (P.index : ℤ) := Nat.isCoprime_iff_coprime.2 hcop
  refine ⟨b • (cor P hP t ht hIP hI q - ⟨_, hC⟩), ext_of_fst_eq (funext fun y ↦ ?_)⟩
  -- the image of the corestriction is `index • f y + ∑ u, x (t u)`
  have hcor : v (∑ u : G ⧸ P, t u • q.val.1 ((t u)⁻¹ • y)) =
      P.index • f y + ∑ u : G ⧸ P, x (t u) := by
    simp only [map_sum, map_smul, hqf]
    rw [Finset.sum_congr rfl fun u _ ↦ (by rw [hlaw, smul_inv_smul] :
      t u • f ((t u)⁻¹ • y) = f y + x (t u)), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  have hinv : b • (P.index • f y) = f y := by
    have := congrArg (· • f y) hab
    simp only [add_smul, mul_smul, one_smul, natCast_zsmul, hℓ, smul_zero, zero_add] at this
    exact this
  simpa [val_map, val_cor, hcor, hm] using hinv

end TauCeti.ContCohomology.TrivializedCocycles
