/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.FactorSetOfSection
public import TauCeti.GroupTheory.GroupExtension.Quotient.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Transgression.Character

/-!
# The transgression of a character is minus the pushforward of the extension class

Let `N` be a normal subgroup of a discrete group `G` and `M` a topological `G`-module on which
`G` acts trivially. A set-theoretic section `σ` of `G → G ⧸ N` has the factor set
`α (a, b) = σ a * σ b * (σ (a * b))⁻¹ ∈ N` (`TauCeti.GroupExtension.factorSetFun` for the quotient
extension `Subgroup.quotientExtension N`), and pushing it forward along a character `χ : N → M`
invariant under conjugation by `G` gives a `2`-cocycle `χ ∘ α` on `G ⧸ N`
(`TauCeti.ContCohomology.factorSetCocycle`). When `N` is abelian this is the image under `χ` of a
cocycle representing the class of the extension `1 → N → G → G ⧸ N → 1`.

The transgression of an invariant character is minus this class
(`TauCeti.ContCohomology.discreteTransgression_eq_neg_factorSetCocycle`): the cochain
`g ↦ χ ((σ (g N))⁻¹ * g)` is a transgression lift of `χ`
(`TauCeti.ContCohomology.sectionLift` with trivial conjugation primitives), and its coboundary at
`(σ a, σ b)` is `-χ ((σ (a * b))⁻¹ * σ a * σ b) = -χ (α (a, b))`.

## Main definitions

* `TauCeti.ContCohomology.factorSetCocycle`: the `2`-cocycle `χ ∘ α` of a section and an invariant
  character.

## Main results

* `TauCeti.ContCohomology.discreteTransgression_eq_neg_factorSetCocycle`: the transgression of an
  invariant character `χ` is minus the class of `χ ∘ α`.

## References

The statement used is the classical description of the transgression on
`H¹(N, M)^{G ⧸ N} = Hom(N, M)^G`, for trivial coefficients, as the image of the extension class
under the character, up to the sign convention; the proof follows the standard cochain argument.

* G. Hochschild and J.-P. Serre, *Cohomology of group extensions*, Trans. Amer. Math. Soc. 74
  (1953), 110–134.
* J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Ch. I, §6.
-/

public section

namespace TauCeti.ContCohomology

open TauCeti.GroupExtension

universe u v

section Discrete

variable {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M] {N : Subgroup G} [N.Normal]
  (htriv : ∀ (g : G) (m : M), g • m = m)

attribute [local instance] TauCeti.continuousSMul_quotient_fixedPoints_of_discreteTopology

variable (σ : N.quotientExtension.Section) (χ : N →* Multiplicative M)
  (hχ : ∀ (g : G) (n : N), χ (MulAut.conjNormal g n) = χ n)

omit [ContinuousSMul G M] in
include htriv hχ in
/-- The pushforward along `χ` of the factor set of `σ` is a `2`-cocycle. -/
theorem factorSetFun_comp_mem_Z2 :
    (fun p : (G ⧸ N) × (G ⧸ N) =>
      (⟨Multiplicative.toAdd (χ (factorSetFun σ p)), fun n => htriv n _⟩ :
        FixedPoints.addSubgroup N M)) ∈ Z2 (G ⧸ N) (FixedPoints.addSubgroup N M) := by
  have : DiscreteTopology (G ⧸ N) := QuotientGroup.discreteTopology (isOpen_discrete _)
  refine mem_Z2_iff.2 ⟨continuous_of_discreteTopology, fun a b c => Subtype.ext ?_⟩
  have h := congrArg (fun n => Multiplicative.toAdd (χ n))
    (GroupExtension.Section.factorSetFun_mul σ a b c)
  simp only [map_mul, toAdd_mul, Subgroup.quotientExtension_conjAct, hχ] at h
  simp only [AddSubgroup.coe_add,
    quotient_smul_fixedPoints_addSubgroup_eq_of_smul_eq htriv]
  rw [add_comm (Multiplicative.toAdd (χ (factorSetFun σ (a * b, c)))), h]

/-- **The pushforward of the factor set along an invariant character.** For a section `σ` of
`G → G ⧸ N` and a character `χ : N → M` invariant under conjugation by `G`, the `2`-cocycle
`(a, b) ↦ χ (σ a * σ b * (σ (a * b))⁻¹)` on `G ⧸ N` with values in `M = M ^ N`. When `N` is
abelian, its class is the pushforward along `χ` of the class of the extension. -/
noncomputable def factorSetCocycle : Z2 (G ⧸ N) (FixedPoints.addSubgroup N M) :=
  ⟨_, factorSetFun_comp_mem_Z2 htriv σ χ hχ⟩

omit [ContinuousSMul G M] in
@[simp]
theorem coe_factorSetCocycle_apply (p : (G ⧸ N) × (G ⧸ N)) :
    ((factorSetCocycle htriv σ χ hχ : (G ⧸ N) × (G ⧸ N) → FixedPoints.addSubgroup N M) p : M) =
      Multiplicative.toAdd (χ (factorSetFun σ p)) :=
  (rfl)

/-- **The transgression of an invariant character is minus the pushforward of the extension
class.** For a discrete group `G`, trivial coefficients `M` and a section `σ` of `G → G ⧸ N`, the
transgression of a conjugation-invariant class of `H¹(N, M)`, that is of an invariant character
`χ : N → M`, is minus the class of the cocycle `(a, b) ↦ χ (σ a * σ b * (σ (a * b))⁻¹)`. -/
theorem discreteTransgression_eq_neg_factorSetCocycle (y : H1ConjInvariants G M N) :
    discreteTransgression G M N y =
      -(factorSetCocycle htriv σ
        (Additive.toMul (H1EquivOfSmulEqSelf (fun (n : N) (m : M) ↦ htriv n m)
          (y : H1 N M))).toMonoidHom
        ((mem_H1ConjInvariants_iff_of_smul_eq_self htriv).1 y.property) :
        H2 (G ⧸ N) (FixedPoints.addSubgroup N M)) := by
  set htrivN : ∀ (n : N) (m : M), n • m = m := fun n m ↦ htriv n m
  set χ : N →* Multiplicative M :=
    (Additive.toMul (H1EquivOfSmulEqSelf htrivN (y : H1 N M))).toMonoidHom
  have hχ : ∀ (g : G) (n : N), χ (MulAut.conjNormal g n) = χ n :=
    (mem_H1ConjInvariants_iff_of_smul_eq_self htriv).1 y.property
  let c : Z1 N M := (Z1EquivOfSmulEqSelf htrivN).symm (H1EquivOfSmulEqSelf htrivN y)
  have hc : (c : H1 N M) = y := (H1EquivOfSmulEqSelf_symm_apply htrivN _).symm.trans
    ((H1EquivOfSmulEqSelf htrivN).symm_apply_apply y)
  have hcχ (n : N) : (c : N → M) n = Multiplicative.toAdd (χ n) :=
    Z1EquivOfSmulEqSelf_symm_apply htrivN _ n
  -- With trivial coefficients, `0` trivialises the conjugates of `c`.
  have hf := isTransgressionLift_sectionLift σ σ.mk_quotientExtension
    continuous_of_discreteTopology c.property continuous_zero fun g n => by
      have hconj : N.inverseConjugationHom g n = MulAut.conjNormal g⁻¹ n :=
        Subtype.ext (by simp [Subgroup.inverseConjugationHom_apply])
      rw [hcχ, hcχ, htriv, hconj, hχ, sub_self, Pi.zero_apply, map_zero, Pi.zero_apply]
  rw [discreteTransgression_eq_mk_cocycle G M N y c hc hf, ← QuotientAddGroup.mk_neg]
  congr 1
  refine Subtype.ext (funext fun ⟨a, b⟩ => Subtype.ext ?_)
  -- The offset of `σ a * σ b` is the conjugate of the factor set by `(σ (a * b))⁻¹`.
  have hoff : χ (QuotientGroup.sectionOffset σ σ.mk_quotientExtension (σ a * σ b)) =
      χ (factorSetFun σ (a, b)) := by
    rw [← hχ (σ (a * b))⁻¹ (factorSetFun σ (a, b))]
    congr 1
    ext
    have h := inl_factorSetFun σ a b
    rw [Subgroup.quotientExtension_inl, Subgroup.subtype_apply] at h
    simp only [QuotientGroup.coe_sectionOffset, MulAut.conjNormal_apply, h, QuotientGroup.mk_mul,
      GroupExtension.Section.mk_quotientExtension]
    group
  have h := hf.coe_cocycle_apply_mk (σ a) (σ b)
  simp only [GroupExtension.Section.mk_quotientExtension] at h
  rw [h, d1_apply]
  simpa [htriv, hcχ, χ] using hoff

end Discrete

end TauCeti.ContCohomology
