/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality

import TauCeti.RepresentationTheory.Homological.ContCohomology.Unramified
import TauCeti.RepresentationTheory.Irreducible

/-!
# Naturality of evaluation on continuous first cohomology

An equivariant map sends differences `g • m - m` to differences, hence acts on the
quotients by `g - 1`. This action commutes with evaluating cocycles at `g`, even when
evaluation fails to be bijective. In particular, this compares procyclic evaluation
isomorphisms for different classes of coefficients.

The evaluation `H1.evalCoinvariants g x` of a class at `g` in `M ⧸ (g - 1)M` vanishes when `x`
restricts to zero on a subgroup containing `g`
(`Subgroup.evalCoinvariants_eq_zero_of_explicitRes1_eq_zero`). Whether it vanishes does not change
when `g` is multiplied by an element acting trivially at which a representing cocycle vanishes
(`TauCeti.ContCohomology.H1.evalCoinvariants_mk_mul_eq_zero_iff`). On an irreducible module over a
field, a class nonzero on a normal subgroup `N` acting trivially is detected by evaluation at some
element of every coset `N g` for which `g - 1` is not surjective
(`TauCeti.ContCohomology.H1.exists_evalCoinvariants_mul_ne_zero`): otherwise a representing cocycle
would take all its values on `N` in the proper subspace `(g - 1)M`, while those values span a
nonzero invariant subspace.

## References

* CaptainSude (pseudonymous), *Every elliptic curve over a CM number field is modular*,
  GitHub release v1.0.0 (2026), proof of Lemma 3.4, for
  `TauCeti.ContCohomology.H1.exists_evalCoinvariants_mul_ne_zero`.
-/

public section

open TauCeti.ContCohomology

variable {G : Type*} [Monoid G]
  {M N : Type*} [AddCommGroup M] [DistribMulAction G M]
  [AddCommGroup N] [DistribMulAction G N]

namespace DistribMulActionHom

/-- The map on quotients by `g - 1` induced by an equivariant additive map. -/
def mapQuotientSmulSubId (f : M →+[G] N) (g : G) :
    M ⧸ (DistribSMul.toAddMonoidHom M g - AddMonoidHom.id M).range →+
      N ⧸ (DistribSMul.toAddMonoidHom N g - AddMonoidHom.id N).range :=
  QuotientAddGroup.map _ _ f.toAddMonoidHom <| by
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, by simp [map_sub]⟩

@[simp]
theorem mapQuotientSmulSubId_mk (f : M →+[G] N) (g : G) (x : M) :
    f.mapQuotientSmulSubId g (QuotientAddGroup.mk x) = QuotientAddGroup.mk (f x) :=
  QuotientAddGroup.map_mk _ _ _ _ _

variable [TopologicalSpace G]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul G M]
  [TopologicalSpace N] [IsTopologicalAddGroup N] [ContinuousSMul G N]

/-- Evaluation on first cohomology commutes with change of coefficients. The formula
applies to any two evaluation maps, even for different coefficient classes. -/
theorem mapQuotientSmulSubId_h1Eval (f : M →+[G] N) (hf : Continuous f) (g : G)
    (e : H1 G M → M ⧸ (DistribSMul.toAddMonoidHom M g - AddMonoidHom.id M).range)
    (e' : H1 G N → N ⧸ (DistribSMul.toAddMonoidHom N g - AddMonoidHom.id N).range)
    (he : ∀ c : Z1 G M, e (c : H1 G M) = QuotientAddGroup.mk (c.val g))
    (he' : ∀ c : Z1 G N, e' (c : H1 G N) = QuotientAddGroup.mk (c.val g))
    (x : H1 G M) :
    f.mapQuotientSmulSubId g (e x) = e' (explicitCoeff1 G M f hf x) := by
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    rw [he, mapQuotientSmulSubId_mk, explicitCoeff1_mk, he']
    exact congrArg QuotientAddGroup.mk (cocyclesMap1_apply G M G N (ContinuousMonoidHom.id G)
      f.toAddMonoidHom hf (fun a x ↦ f.map_smul a x) c g).symm

end DistribMulActionHom

namespace TauCeti.ContCohomology

section EvalCoinvariants

variable {G M : Type*} [Monoid G] [TopologicalSpace G]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- **Evaluation of a cohomology class in coinvariants.** Sends the class of a continuous
`1`-cocycle `z : Z1 G M` to the image of `z g` in `M ⧸ (g - 1)M`. -/
def H1.evalCoinvariants (g : G) :
    H1 G M →+ M ⧸ (DistribSMul.toAddMonoidHom M g - AddMonoidHom.id M).range :=
  QuotientAddGroup.lift ((B1 G M).addSubgroupOf (Z1 G M))
    ((QuotientAddGroup.mk' _).comp ((Pi.evalAddMonoidHom (fun _ : G ↦ M) g).comp
      (Z1 G M).subtype)) <| by
    rintro ⟨c, hc⟩ hb
    obtain ⟨m, hm⟩ := mem_B1_iff.mp hb
    simp only [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype,
      Pi.evalAddMonoidHom_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
      AddMonoidHom.mem_range]
    exact ⟨m, by simpa using hm g⟩

/-- Evaluating the class of a continuous cocycle `z` in coinvariants at `g` gives `[z g]`. -/
@[simp]
theorem H1.evalCoinvariants_mk (g : G) (z : Z1 G M) :
    H1.evalCoinvariants g (z : H1 G M) = QuotientAddGroup.mk ((z : G → M) g) := by
  simp [H1.evalCoinvariants]

/-- `H1.evalCoinvariants g x = 0` for the class of `z` iff `z g = g • m - m` for some `m`. -/
theorem H1.evalCoinvariants_mk_eq_zero_iff (g : G) (z : Z1 G M) :
    H1.evalCoinvariants g (z : H1 G M) = 0 ↔ ∃ m : M, g • m - m = (z : G → M) g := by
  rw [H1.evalCoinvariants_mk, QuotientAddGroup.eq_zero_iff, AddMonoidHom.mem_range]
  simp

/-- `H1.evalCoinvariants g x = 0` if and only if `x` has a continuous cocycle representative
vanishing at `g`. -/
theorem H1.evalCoinvariants_eq_zero_iff (g : G) (x : H1 G M) :
    H1.evalCoinvariants g x = 0 ↔ ∃ z : Z1 G M, (z : H1 G M) = x ∧ (z : G → M) g = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    rw [H1.evalCoinvariants_mk_eq_zero_iff]
    constructor
    · rintro ⟨m, hm⟩
      let b : Z1 G M := ⟨d0 G M m, B1_le_Z1 G M (d0_mem_B1 m)⟩
      refine ⟨z - b, ?_, ?_⟩
      · have hb : (b : H1 G M) = 0 := H1pi_eq_zero_iff.mpr (d0_mem_B1 m)
        rw [QuotientAddGroup.mk_sub, hb, sub_zero]
      · simp [b, d0_apply, hm]
    · rintro ⟨z', hz', hz'g⟩
      have hdiff : z - z' ∈ (B1 G M).addSubgroupOf (Z1 G M) := by
        rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, hz', sub_self]
      obtain ⟨m, hm⟩ := mem_B1_iff.mp hdiff
      refine ⟨m, ?_⟩
      have hmg := hm g
      simpa [hz'g] using hmg

/-- Evaluating any cohomology class in coinvariants at `1` gives `0`. -/
@[simp]
theorem H1.evalCoinvariants_one (x : H1 G M) : H1.evalCoinvariants (1 : G) x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    rw [H1.evalCoinvariants_mk_eq_zero_iff]
    exact ⟨0, by simp [map_one_of_mem_Z1 z.property]⟩

end EvalCoinvariants

section GroupEvalCoinvariants

variable {G M : Type*} [Group G] [TopologicalSpace G]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- Evaluating a class in coinvariants vanishes at `g⁻¹` if and only if it vanishes at `g`. -/
@[simp]
theorem H1.evalCoinvariants_inv_eq_zero_iff (g : G) (x : H1 G M) :
    H1.evalCoinvariants g⁻¹ x = 0 ↔ H1.evalCoinvariants g x = 0 := by
  have hdir (a : G) (z : Z1 G M) (h : ∃ m : M, a • m - m = (z : G → M) a) :
      ∃ m : M, a⁻¹ • m - m = (z : G → M) a⁻¹ := by
    obtain ⟨m, hm⟩ := h
    refine ⟨m, ?_⟩
    rw [← inv_smul_smul a ((z : G → M) a⁻¹), map_inv_of_mem_Z1 z.property a, ← hm, neg_sub,
      smul_sub, inv_smul_smul]
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    rw [H1.evalCoinvariants_mk_eq_zero_iff, H1.evalCoinvariants_mk_eq_zero_iff]
    exact ⟨fun h ↦ by simpa using hdir g⁻¹ z h, hdir g z⟩

/-- **Vanishing of the evaluation is unchanged by a trivially acting element killed by the
cocycle.** If `u` acts trivially on `M` and the cocycle `z` vanishes at `u`, then the class of `z`
evaluates to zero at `g * u` exactly when it does at `g`. -/
theorem H1.evalCoinvariants_mk_mul_eq_zero_iff (z : Z1 G M) (g : G) {u : G}
    (hu : ∀ m : M, u • m = m) (hzu : (z : G → M) u = 0) :
    H1.evalCoinvariants (g * u) (z : H1 G M) = 0 ↔ H1.evalCoinvariants g (z : H1 G M) = 0 := by
  rw [H1.evalCoinvariants_mk_eq_zero_iff, H1.evalCoinvariants_mk_eq_zero_iff,
    apply_mul_eq_of_mem_Z1 z.property g hzu]
  simp only [mul_smul, hu]

/-- **A class restricting to zero on `U` evaluates to zero at every element of `U`.** If
`explicitRes1 G M U x = 0` and `γ ∈ U`, then `H1.evalCoinvariants γ x = 0`. -/
theorem _root_.Subgroup.evalCoinvariants_eq_zero_of_explicitRes1_eq_zero (U : Subgroup G)
    {γ : G} (hγ : γ ∈ U) {x : H1 G M} (hx : explicitRes1 G M U x = 0) :
    H1.evalCoinvariants γ x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    rw [explicitRes1_mk, H1pi_eq_zero_iff, mem_B1_iff] at hx
    obtain ⟨m, hm⟩ := hx
    have hγm := hm ⟨γ, hγ⟩
    simp only [cocyclesMap1_apply, ContinuousMonoidHom.subgroupSubtype_apply,
      Subgroup.smul_def, AddMonoidHom.id_apply] at hγm
    exact (H1.evalCoinvariants_mk_eq_zero_iff γ z).2 ⟨m, hγm⟩

/-- **Restriction vanishes iff coinvariant evaluation at a detecting element vanishes.** If `γ ∈ U`
and every cocycle representing `x` that vanishes at `γ` vanishes throughout `U`, then
`explicitRes1 G M U x = 0` if and only if `H1.evalCoinvariants γ x = 0`. -/
theorem _root_.Subgroup.explicitRes1_eq_zero_iff_evalCoinvariants_eq_zero (U : Subgroup G) {γ : G}
    (hγ : γ ∈ U) {x : H1 G M}
    (hvan : ∀ z : Z1 G M, (z : H1 G M) = x → (z : G → M) γ = 0 → ∀ g ∈ U, (z : G → M) g = 0) :
    explicitRes1 G M U x = 0 ↔ H1.evalCoinvariants γ x = 0 := by
  refine ⟨U.evalCoinvariants_eq_zero_of_explicitRes1_eq_zero hγ, fun hx ↦ ?_⟩
  obtain ⟨z, rfl, hzγ⟩ := (H1.evalCoinvariants_eq_zero_iff γ x).1 hx
  rw [explicitRes1_mk, H1pi_eq_zero_iff, mem_B1_iff]
  refine ⟨0, fun u ↦ ?_⟩
  simpa [cocyclesMap1_apply] using (hvan z rfl hzγ u u.property).symm

/-- **Coinvariant evaluation detects classes on an irreducible module.** Let `M` be an irreducible
representation of `G` over a field `k`, `N` a normal subgroup acting trivially on `M` and `x` a
class whose restriction to `N` is nonzero. If `g - 1` is not surjective on `M`, then
`H1.evalCoinvariants (n * g) x ≠ 0` for some `n ∈ N`. -/
theorem H1.exists_evalCoinvariants_mul_ne_zero {k : Type*} [Field k] [Module k M]
    [SMulCommClass G k M] [(Representation.ofDistribMulAction k G M).IsIrreducible]
    {N : Subgroup G} [N.Normal] (hN : ∀ (n : N) (m : M), (n : G) • m = m) {x : H1 G M}
    (hx : explicitRes1 G M N x ≠ 0) {g : G}
    (hg : LinearMap.range (Representation.ofDistribMulAction k G M g - 1) ≠ ⊤) :
    ∃ n ∈ N, H1.evalCoinvariants (n * g) x ≠ 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H z =>
  by_contra! h
  set W := LinearMap.range (Representation.ofDistribMulAction k G M g - 1)
  -- On `N g` the cocycle takes values in `W = (g - 1)M`, hence so it does on `N`.
  have hmem (n : G) (hn : n ∈ N) : (z : G → M) (n * g) ∈ W := by
    obtain ⟨m, hm⟩ := (H1.evalCoinvariants_mk_eq_zero_iff _ z).1 (h n hn)
    refine ⟨m, ?_⟩
    rw [← hm, mul_smul, hN ⟨n, hn⟩]
    simp
  have hval (n : G) (hn : n ∈ N) : (z : G → M) n ∈ W := by
    have h1 := hmem 1 N.one_mem
    rw [one_mul] at h1
    simpa [map_mul_of_smul_eq_self_of_mem_Z1 z.property (hN ⟨n, hn⟩) g] using
      W.sub_mem (hmem n hn) h1
  -- The values on `N` form a nonzero `G`-stable set, since `z (a n a⁻¹) = a • z n`.
  obtain ⟨n, hn⟩ : ∃ n : N, (z : G → M) n ≠ 0 := by
    by_contra! h0
    exact hx ((N.explicitRes1_mk_eq_zero_iff_of_smul_eq_self hN z).2 h0)
  refine hg (top_le_iff.1 ?_)
  rw [← Representation.IsIrreducible.span_range_apply_eq_top
    (ρ := Representation.ofDistribMulAction k G M) hn, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  have hc : (z : G → M) (a * n * a⁻¹) = a • (z : G → M) n := by
    have h := groupCohomology.smul_apply_inv_mul_mul_of_isCocycle₁ (mem_Z1_iff.1 z.property).2 a⁻¹ n
    rwa [inv_inv, hN n, sub_self, zero_add, inv_smul_eq_iff] at h
  have := hval _ (‹N.Normal›.conj_mem _ n.property a)
  rwa [hc] at this

end GroupEvalCoinvariants

end TauCeti.ContCohomology
