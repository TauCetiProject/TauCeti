/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Trivialized

import TauCeti.RepresentationTheory.NormSplit.Higman
import TauCeti.GroupTheory.GroupAction.Quotient.Basic

/-!
# Trivialised cocycles whose cocycle vanishes on a subgroup of finite index

Let `U` be a normal subgroup of finite index of `G` such that the action of `G` on `M` factors
through `G ⧸ U`, and let `τ` be a Higman trace for `M`: `∑ δ, δ • τ (δ⁻¹ • a) = a`. If the cocycle
`z` of a trivialised cocycle `(f, z)` vanishes on `U`, it is the coboundary of the average
`∑ δ, δ • τ (δ⁻¹ • f (δ.out • x₀))` along the orbit of any `x₀`. Hence taking the cocycle maps the
trivialised cocycles whose cocycle vanishes on `U` onto the coboundaries, and the
kernel corresponds to the equivariant functions on `X`.

## Main results

* `TauCeti.ContCohomology.TrivializedCocycles.snd_eq_d0`: the cocycle is the coboundary of the
  average of the trivialisation.
* `TauCeti.ContCohomology.TrivializedCocycles.sndEqZeroEquiv`: the trivialised cocycles with zero
  cocycle are the equivariant functions on `X`.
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
  -- average `δ ↦ f (δ.out • x₀)` over the cosets, translation by `g` moving it by `z g`
  have h := smul_sum_smul_trace_eq_add τ hτ (fun δ : G ⧸ U ↦ P.val.1 (δ.out • x₀)) 1 (g : G ⧸ U)
    (P.val.2 g) fun δ ↦ by
      rw [smul_eq_mul, hW, smul_fst P g, ← mul_smul, hf]
  simp only [smul_eq_mul, mul_one] at h
  rw [d0_apply, ← hW, h, add_sub_cancel_left]

variable (X I M) in
/-- **Trivialised cocycles with zero cocycle** are the equivariant functions on `X`: `(f, 0)` is a
trivialised cocycle exactly when `f` is equivariant. -/
def sndEqZeroEquiv :
    {P : trivializedCocycles X I M // P.val.2 = 0} ≃
      {f : X → M // ∀ (g : G) x, g • f x = f (g • x)} where
  toFun P := ⟨P.val.val.1, fun g x ↦ by simpa [P.property] using smul_fst P.val g x⟩
  invFun f := ⟨⟨(f.val, 0), mem_trivializedCocycles_iff.2 ⟨continuous_const,
    fun _ _ ↦ rfl, fun g x ↦ by simp [f.property]⟩⟩, rfl⟩
  left_inv P := Subtype.ext (Subtype.ext (Prod.ext rfl P.property.symm))
  right_inv _ := rfl

/-- The equivariant function of a trivialised cocycle `(f, 0)` is `f`. -/
@[simp]
theorem coe_sndEqZeroEquiv_apply (P : {P : trivializedCocycles X I M // P.val.2 = 0}) :
    (sndEqZeroEquiv X I M P : X → M) = P.val.val.1 :=
  (rfl)

/-- The trivialised cocycle of an equivariant function `f` is `(f, 0)`. -/
@[simp]
theorem coe_sndEqZeroEquiv_symm_apply (f : {f : X → M // ∀ (g : G) x, g • f x = f (g • x)}) :
    ((sndEqZeroEquiv X I M).symm f : trivializedCocycles X I M).val = (f.val, 0) :=
  (rfl)

/-- **Projection onto the coboundaries**, for nonempty `X`: let `U` be an open normal subgroup of
finite index containing `I`, whose quotient acts on `M` compatibly and has a Higman trace `τ`. Let
`r` be an additive map on the trivialised cocycles whose kernel consists of cocycles vanishing on
`U` and contains those with zero cocycle and the constant trivialisations of coboundaries. Then
taking the cocycle maps `ker r` onto the coboundaries, and its kernel has as many elements
(`Nat.card`) as there are equivariant functions on `X`. -/
theorem exists_surjective_ker_natCard_eq [SeparatelyContinuousMul G] [Nonempty X]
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
  -- `p` takes the cocycle; addition in `r.ker` and in the range is that of the cochains
  let p : r.ker →+ (d0 G M).range := AddMonoidHom.mk'
    (fun P ↦ ⟨P.val.val.2, by
      rw [snd_eq_d0 hW τ hτ P.val (h_vanish P.val P.property) x₀]
      exact ⟨_, rfl⟩⟩) fun _ _ ↦ rfl
  -- the value of `p` is its underlying cocycle, by definition of `p`
  have hp_coe (P : r.ker) : (p P : G → M) = P.val.val.2 := rfl
  -- on the kernel of `p` the cocycle is zero
  have h0 (P : p.ker) : P.val.val.val.2 = 0 := by
    rw [← hp_coe, AddMonoidHom.mem_ker.1 P.property, ZeroMemClass.coe_zero]
  refine ⟨p, hp_coe, ?_, ?_⟩
  · rintro ⟨_, a, rfl⟩
    have hP : ((fun _ ↦ a, d0 G M a) : (X → M) × (G → M)) ∈ trivializedCocycles X I M :=
      mem_trivializedCocycles_iff.2 ⟨continuous_d0_of_isOpen hU fun u hu ↦ hUM u hu a,
        fun g hg ↦ by simp only [d0_apply, hUM g (hI hg), sub_self],
        fun g _ ↦ by simp only [d0_apply, add_sub_cancel]⟩
    exact ⟨⟨⟨_, hP⟩, h_cob ⟨_, hP⟩ a rfl⟩, rfl⟩
  · -- the kernel of `p` consists of the trivialised cocycles with zero cocycle
    refine Nat.card_congr (Equiv.trans
      { toFun P := ⟨P.val.val, h0 P⟩
        invFun P := ⟨⟨P.val, h_zero _ P.property⟩, ?_⟩
        left_inv _ := rfl
        right_inv _ := rfl } (sndEqZeroEquiv X I M))
    exact AddMonoidHom.mem_ker.2 (Subtype.ext ((hp_coe _).trans P.property))

end TauCeti.ContCohomology.TrivializedCocycles
