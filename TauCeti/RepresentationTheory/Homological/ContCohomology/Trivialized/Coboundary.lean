/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Trivialized

import Mathlib.Topology.LocallyConstant.Basic

/-!
# Trivialised cocycles whose cocycle vanishes on a subgroup of finite index

Let `U` be a normal subgroup of finite index of `G` such that the action of `G` on `M` factors
through `G ⧸ U`, and let `τ` be a Higman trace for `M`: `∑ δ, δ • τ (δ⁻¹ • a) = a`. If the cocycle
`z` of a trivialised cocycle `(f, z)` vanishes on `U`, it is the coboundary of the average
`∑ δ, δ • τ (δ⁻¹ • f (δ.out • x₀))` along the orbit of any `x₀`. Hence taking the cocycle maps the
trivialised cocycles whose cocycle vanishes on `U` onto the coboundaries, with kernel the
equivariant functions on `X`.

## Main results

* `TauCeti.ContCohomology.TrivializedCocycles.snd_eq_d0`: the cocycle is the coboundary of the
  average of the trivialisation.
* `TauCeti.ContCohomology.TrivializedCocycles.exists_surjective_ker_natCard_eq`: the projection
  onto the coboundaries, from the kernel of a map that detects vanishing on `U`.

## References

The argument follows `exists_coboundary_map_ker_surjective` in
`src/Lib/ClassField/GreenbergWiles/CocycleCounts.lean`, folder `grh` of
leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache 2.0, descended from
https://github.com/lsernau/grh-lean).
-/

public section

open TauCeti.ContCohomology

namespace TauCeti.ContCohomology

variable {G : Type*} [Group G] {M : Type*} [AddCommGroup M] [DistribMulAction G M]
  {U : Subgroup G} [U.Normal] [DistribMulAction (G ⧸ U) M]

/-- If the action of `G` on `M` factors through `G ⧸ U`, then `U` acts trivially. -/
theorem smul_eq_self_of_mem_of_mk_smul_eq (hW : ∀ (g : G) (a : M), (g : G ⧸ U) • a = g • a)
    {u : G} (hu : u ∈ U) (a : M) : u • a = a := by
  rw [← hW, (QuotientGroup.eq_one_iff u).2 hu, one_smul]

/-- If the action of `G` on `M` factors through `G ⧸ U`, a vector is killed by `d0` exactly when
it is fixed by `G ⧸ U`. -/
theorem mem_ker_d0_iff_of_mk_smul_eq (hW : ∀ (g : G) (a : M), (g : G ⧸ U) • a = g • a)
    {c : M} : c ∈ (d0 G M).ker ↔ ∀ δ : G ⧸ U, δ • c = c := by
  refine ⟨fun hc δ ↦ ?_, fun hc ↦ funext fun g ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective δ
    rw [hW, ← sub_eq_zero, ← d0_apply, AddMonoidHom.mem_ker.1 hc, Pi.zero_apply]
  · rw [d0_apply, ← hW, hc, sub_self, Pi.zero_apply]

omit [U.Normal] [DistribMulAction (G ⧸ U) M] in
/-- A coboundary is continuous when an open subgroup acts trivially. -/
theorem continuous_d0_of_isOpen [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace M]
    (hU : IsOpen (U : Set G)) (hUM : ∀ u ∈ U, ∀ a : M, u • a = a) (a : M) :
    Continuous (d0 G M a) := by
  refine ((IsLocallyConstant.iff_eventually_eq _).2 fun g ↦ ?_).continuous
  have h : ∀ᶠ h in nhds g, g⁻¹ * h ∈ U :=
    (continuous_const_mul g⁻¹).continuousAt.eventually_mem (hU.mem_nhds (by simp [one_mem]))
  filter_upwards [h] with h hh
  rw [d0_apply, d0_apply, ← mul_inv_cancel_left g h, mul_smul, hUM _ hh]

end TauCeti.ContCohomology

namespace TauCeti.ContCohomology.TrivializedCocycles

variable {G : Type*} [Group G] [TopologicalSpace G] {X : Type*} [MulAction G X] {I : Set G}
  {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] {U : Subgroup G} [U.Normal] [DistribMulAction (G ⧸ U) M]

omit [U.Normal] [DistribMulAction (G ⧸ U) M] in
/-- If the cocycle of a trivialised cocycle `(f, z)` vanishes on `U` and `U` acts trivially on `M`,
then `f (h • u • x) = f (h • x)` for `u ∈ U`. -/
theorem fst_smul_smul_eq (hUM : ∀ u ∈ U, ∀ a : M, u • a = a) (P : trivializedCocycles X I M)
    (hP : ∀ u ∈ U, P.val.2 u = 0) (h : G) {u : G} (hu : u ∈ U) (x : X) :
    P.val.1 (h • u • x) = P.val.1 (h • x) := by
  have hux : P.val.1 (u • x) = P.val.1 x := by
    have := smul_fst P u x
    rwa [hUM u hu, hP u hu, add_zero, eq_comm] at this
  have h1 := smul_fst P h (u • x)
  have h2 := smul_fst P h x
  rw [hux] at h1
  exact add_right_cancel (h1.symm.trans h2)

/-- **A trivialised cocycle vanishing on `U` has a coboundary as cocycle**: if `U` is a normal
subgroup of finite index whose quotient acts on `M` compatibly, `τ` is a Higman trace for that
action (`∑ δ, δ • τ (δ⁻¹ • a) = a`), and the cocycle of `(f, z)` vanishes on `U`, then `z` is
the coboundary of `∑ δ, δ • τ (δ⁻¹ • f (δ.out • x₀))`. -/
theorem snd_eq_d0 [Fintype (G ⧸ U)] (hW : ∀ (g : G) (a : M), (g : G ⧸ U) • a = g • a)
    (τ : M →+ M) (hτ : ∀ a : M, ∑ δ : G ⧸ U, δ • τ (δ⁻¹ • a) = a)
    (P : trivializedCocycles X I M) (hP : ∀ u ∈ U, P.val.2 u = 0) (x₀ : X) :
    P.val.2 = d0 G M (∑ δ : G ⧸ U, δ • τ (δ⁻¹ • P.val.1 (δ.out • x₀))) := by
  have hUM := fun u (hu : u ∈ U) a ↦ smul_eq_self_of_mem_of_mk_smul_eq (U := U) hW hu a
  -- the value of `f` along the orbit only depends on the coset
  have hf (g : G) (δ : G ⧸ U) :
      P.val.1 ((g * δ.out) • x₀) = P.val.1 (((g : G ⧸ U) * δ).out • x₀) := by
    have hmem : ((g : G ⧸ U) * δ).out⁻¹ * (g * δ.out) ∈ U :=
      QuotientGroup.eq.1 (by simp)
    have := fst_smul_smul_eq hUM P hP (((g : G ⧸ U) * δ).out) hmem x₀
    rwa [← mul_smul, mul_inv_cancel_left] at this
  funext g
  rw [d0_apply, eq_sub_iff_add_eq, ← hW, Finset.smul_sum]
  have h_shift (δ : G ⧸ U) : (g : G ⧸ U) • δ • τ (δ⁻¹ • P.val.1 (δ.out • x₀)) =
      ((g : G ⧸ U) * δ) • τ (((g : G ⧸ U) * δ)⁻¹ • P.val.1 (((g : G ⧸ U) * δ).out • x₀)) +
        ((g : G ⧸ U) * δ) • τ (((g : G ⧸ U) * δ)⁻¹ • P.val.2 g) := by
    rw [← smul_add, ← map_add, ← smul_add, ← hf, mul_smul g δ.out x₀, ← smul_fst P g, ← hW g,
      mul_inv_rev, mul_smul δ⁻¹ (g : G ⧸ U)⁻¹, inv_smul_smul, mul_smul (g : G ⧸ U) δ]
  -- translating by `g` permutes the cosets
  have e1 : ∑ δ : G ⧸ U, ((g : G ⧸ U) * δ) • τ (((g : G ⧸ U) * δ)⁻¹ •
      P.val.1 (((g : G ⧸ U) * δ).out • x₀)) = ∑ δ : G ⧸ U, δ • τ (δ⁻¹ • P.val.1 (δ.out • x₀)) :=
    Fintype.sum_equiv (Equiv.mulLeft (g : G ⧸ U)) _ _ fun _ ↦ rfl
  have e2 : ∑ δ : G ⧸ U, ((g : G ⧸ U) * δ) • τ (((g : G ⧸ U) * δ)⁻¹ • P.val.2 g) =
      ∑ δ : G ⧸ U, δ • τ (δ⁻¹ • P.val.2 g) :=
    Fintype.sum_equiv (Equiv.mulLeft (g : G ⧸ U)) _ _ fun _ ↦ rfl
  rw [Finset.sum_congr rfl fun δ _ ↦ h_shift δ, Finset.sum_add_distrib, e1, e2, hτ, add_comm]

/-- **Projection onto the coboundaries**: let `U` be an open normal subgroup of finite index
containing `I`, whose quotient acts on `M` compatibly and has a Higman trace
`τ`. Let `r` be an additive map on the trivialised cocycles whose kernel consists of cocycles
vanishing on `U` and contains those with zero cocycle and the constant trivialisations of
coboundaries. Then taking the cocycle maps `ker r` onto the coboundaries, with kernel the
equivariant functions on `X`. -/
theorem exists_surjective_ker_natCard_eq [IsTopologicalGroup G] [Nonempty X]
    [Fintype (G ⧸ U)] (hU : IsOpen (U : Set G)) (hI : I ⊆ U)
    (hW : ∀ (g : G) (a : M), (g : G ⧸ U) • a = g • a)
    (τ : M →+ M) (hτ : ∀ a : M, ∑ δ : G ⧸ U, δ • τ (δ⁻¹ • a) = a)
    {J : Type*} [AddCommGroup J] (r : trivializedCocycles X I M →+ J)
    (h_vanish : ∀ P ∈ r.ker, ∀ u ∈ U, P.val.2 u = 0)
    (h_zero : ∀ P : trivializedCocycles X I M, P.val.2 = 0 → r P = 0)
    (h_cob : ∀ (P : trivializedCocycles X I M) (a : M), P.val = (fun _ ↦ a, d0 G M a) → r P = 0) :
    ∃ p : r.ker →+ (d0 G M).range, (∀ P, ((p P : G → M)) = P.val.val.2) ∧
      Function.Surjective p ∧
      Nat.card p.ker = Nat.card {f : X → M // ∀ (g : G) x, g • f x = f (g • x)} := by
  have hUM := fun u (hu : u ∈ U) a ↦ smul_eq_self_of_mem_of_mk_smul_eq (U := U) hW hu a
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let p : r.ker →+ (d0 G M).range := AddMonoidHom.mk'
    (fun P ↦ ⟨P.val.val.2, by
      rw [snd_eq_d0 hW τ hτ P.val (h_vanish P.val P.property) x₀]
      exact ⟨_, rfl⟩⟩) fun _ _ ↦ rfl
  refine ⟨p, fun _ ↦ rfl, ?_, ?_⟩
  · rintro ⟨_, a, rfl⟩
    have hP : ((fun _ ↦ a, d0 G M a) : (X → M) × (G → M)) ∈ trivializedCocycles X I M :=
      mem_trivializedCocycles_iff.2 ⟨continuous_d0_of_isOpen hU hUM a,
        fun g hg ↦ by simp only [d0_apply, hUM g (hI hg), sub_self],
        fun g _ ↦ by simp only [d0_apply, add_sub_cancel]⟩
    exact ⟨⟨⟨_, hP⟩, h_cob ⟨_, hP⟩ a rfl⟩, rfl⟩
  · refine Nat.card_congr
      { toFun P := ⟨P.val.val.val.1, fun g x ↦ ?_⟩
        invFun f := ⟨⟨⟨(f.val, 0), mem_trivializedCocycles_iff.2 ⟨continuous_const,
            fun _ _ ↦ rfl, fun g x ↦ by simp [f.property]⟩⟩, h_zero _ rfl⟩, ?_⟩
        left_inv P := ?_
        right_inv f := rfl }
    · have h0 : P.val.val.val.2 = 0 := congrArg Subtype.val P.property
      simpa [h0] using smul_fst P.val.val g x
    · exact Subtype.ext rfl
    · have h0 : P.val.val.val.2 = 0 := congrArg Subtype.val P.property
      exact Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext rfl h0.symm)))

end TauCeti.ContCohomology.TrivializedCocycles
