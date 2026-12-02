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
# The transgression of a character is the pushforward of the extension class

Let `N` be a normal subgroup of a discrete group `G` and `M` a topological `G`-module on which
`G` acts trivially. A set-theoretic section `σ` of `G → G ⧸ N` has the factor set
`α (a, b) = σ a * σ b * (σ (a * b))⁻¹ ∈ N` (`TauCeti.GroupExtension.factorSetFun` for the quotient
extension `Subgroup.quotientExtension N`), and pushing it forward along a character `χ : N → M`
invariant under conjugation by `G` gives a `2`-cocycle `χ ∘ α` on `G ⧸ N`
(`TauCeti.ContCohomology.factorSetCocycle`). When `N` is abelian this is the image under `χ` of a
cocycle representing the class of the extension `1 → N → G → G ⧸ N → 1`.

The transgression of an invariant character is minus this class
(`TauCeti.ContCohomology.discreteTransgression_eq_neg_factorSetCocycle`): the cochain
`g ↦ χ ((σ (g N))⁻¹ * g)` is a transgression lift of `χ`, and its coboundary at `(σ a, σ b)` is
`-χ ((σ (a * b))⁻¹ * σ a * σ b) = -χ (α (a, b))`.

## Main definitions

* `TauCeti.ContCohomology.factorSetCocycle`: the `2`-cocycle `χ ∘ α` of a section and an invariant
  character.

## Main results

* `TauCeti.ContCohomology.H1EquivOfSmulEqSelf_conjNormal`: for any topological group, the
  character of a conjugation-invariant class is invariant under conjugation.
* `TauCeti.ContCohomology.discreteTransgression_eq_neg_factorSetCocycle`: the transgression of an
  invariant character `χ` is minus the class of `χ ∘ α`.
-/

public section

namespace TauCeti.ContCohomology

open TauCeti.GroupExtension

universe u v

section ConjInvariant

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M] {N : Subgroup G} [N.Normal]
  (htriv : ∀ (g : G) (m : M), g • m = m)

include htriv in
/-- **Invariant classes are invariant characters.** With trivial coefficients, the character
`N → M` of a conjugation-invariant class of `H¹(N, M)` is invariant under conjugation by `G`. -/
theorem H1EquivOfSmulEqSelf_conjNormal (y : H1ConjInvariants G M N) (g : G) (n : N) :
    Additive.toMul (H1EquivOfSmulEqSelf (fun (n : N) (m : M) ↦ htriv n m) (y : H1 N M))
        (MulAut.conjNormal g n) =
      Additive.toMul (H1EquivOfSmulEqSelf (fun (n : N) (m : M) ↦ htriv n m) (y : H1 N M)) n := by
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (y : H1 N M)
  have hcy : (c : H1 N M) ∈ H1ConjInvariants G M N := hc ▸ y.property
  obtain ⟨m, hm⟩ := exists_smul_conj_sub_eq_d0_of_mem_H1ConjInvariants hcy g⁻¹
  have h := hm n
  rw [d0_apply, Subgroup.smul_def, htriv, htriv, sub_self, sub_eq_zero] at h
  have hconj : N.inverseConjugationHom g⁻¹ n = MulAut.conjNormal g n :=
    Subtype.ext (by simp [Subgroup.inverseConjugationHom_apply, MulAut.conjNormal_apply])
  rw [← hc]
  change Additive.toMul (H1EquivOfSmulEqSelf _ (c : H1 N M)) _ =
    Additive.toMul (H1EquivOfSmulEqSelf _ (c : H1 N M)) _
  rw [H1EquivOfSmulEqSelf_mk, Z1EquivOfSmulEqSelf_apply, Z1EquivOfSmulEqSelf_apply, ← hconj, h]

end ConjInvariant

section Discrete

variable {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M] {N : Subgroup G} [N.Normal]
  (htriv : ∀ (g : G) (m : M), g • m = m)

attribute [local instance] TauCeti.continuousSMul_quotient_fixedPoints_of_discreteTopology

variable (σ : N.quotientExtension.Section) (χ : N →* Multiplicative M)
  (hχ : ∀ (g : G) (n : N), χ (MulAut.conjNormal g n) = χ n)

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- The image in `G ⧸ N` of the section at `q` is `q`. -/
theorem quotientExtension_section_mk (q : G ⧸ N) : ((σ q : G) : G ⧸ N) = q := by
  simpa using σ.rightHom_section q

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

/-- **The pushforward of the extension class along an invariant character.** For a section `σ`
of `G → G ⧸ N` and a character `χ : N → M` invariant under conjugation by `G`, the `2`-cocycle
`(a, b) ↦ χ (σ a * σ b * (σ (a * b))⁻¹)` on `G ⧸ N` with values in `M = M ^ N`. -/
noncomputable def factorSetCocycle : Z2 (G ⧸ N) (FixedPoints.addSubgroup N M) :=
  ⟨_, factorSetFun_comp_mem_Z2 htriv σ χ hχ⟩

omit [ContinuousSMul G M] in
@[simp]
theorem coe_factorSetCocycle_apply (p : (G ⧸ N) × (G ⧸ N)) :
    ((factorSetCocycle htriv σ χ hχ : (G ⧸ N) × (G ⧸ N) → FixedPoints.addSubgroup N M) p : M) =
      Multiplicative.toAdd (χ (factorSetFun σ p)) :=
  (rfl)

/-- The offset `(σ (g N))⁻¹ * g ∈ N` of `g` from the section. -/
def quotientSectionOffset (g : G) : N :=
  ⟨(σ (g : G ⧸ N))⁻¹ * g, by
    rw [← QuotientGroup.eq, quotientExtension_section_mk]⟩

omit [TopologicalSpace G] [DiscreteTopology G] in
theorem coe_quotientSectionOffset (g : G) :
    (quotientSectionOffset σ g : G) = (σ (g : G ⧸ N))⁻¹ * g :=
  (rfl)

omit [IsTopologicalAddGroup M] [ContinuousSMul G M] in
include htriv hχ in
/-- The cochain `g ↦ χ ((σ (g N))⁻¹ * g)` is a transgression lift of the invariant character
`χ`. -/
theorem isTransgressionLift_quotientSectionOffset :
    IsTransgressionLift (fun n : N => Multiplicative.toAdd (χ n))
      (fun g => Multiplicative.toAdd (χ (quotientSectionOffset σ g))) where
  continuous := continuous_of_discreteTopology
  apply_mul g n := by
    have h : quotientSectionOffset σ (g * n) = quotientSectionOffset σ g * n := by
      refine Subtype.ext ?_
      simp only [coe_quotientSectionOffset, Subgroup.coe_mul,
        QuotientGroup.mk_mul_of_mem g n.property, mul_assoc]
    rw [h, map_mul, toAdd_mul, htriv]
  smul_conj_sub g n := by
    have hconj : N.inverseConjugationHom g n = MulAut.conjNormal g⁻¹ n :=
      Subtype.ext (by simp [Subgroup.inverseConjugationHom_apply])
    rw [d0_apply, Subgroup.smul_def, htriv, htriv, hconj, hχ, sub_self, sub_self]

omit [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M] in
include hχ in
/-- The offset of `σ a * σ b` is the conjugate of the factor set by `(σ (a * b))⁻¹`, so the
character takes the same value on both. -/
theorem map_quotientSectionOffset_mul (a b : G ⧸ N) :
    χ (quotientSectionOffset σ (σ a * σ b)) = χ (factorSetFun σ (a, b)) := by
  rw [← hχ (σ (a * b))⁻¹ (factorSetFun σ (a, b))]
  congr 1
  refine Subtype.ext ?_
  rw [coe_quotientSectionOffset, MulAut.conjNormal_apply, QuotientGroup.mk_mul,
    quotientExtension_section_mk, quotientExtension_section_mk]
  have h := inl_factorSetFun σ a b
  rw [Subgroup.quotientExtension_inl, Subgroup.subtype_apply] at h
  rw [h]
  group

/-- **The transgression of an invariant character is minus the pushforward of the extension
class.** For a discrete group `G`, trivial coefficients `M` and a section `σ` of `G → G ⧸ N`, the
transgression of a conjugation-invariant class of `H¹(N, M)`, that is of an invariant character
`χ : N → M`, is minus the class of the cocycle `(a, b) ↦ χ (σ a * σ b * (σ (a * b))⁻¹)`. -/
theorem discreteTransgression_eq_neg_factorSetCocycle (y : H1ConjInvariants G M N) :
    discreteTransgression G M N y =
      -(factorSetCocycle htriv σ
        (Additive.toMul (H1EquivOfSmulEqSelf (fun (n : N) (m : M) ↦ htriv n m)
          (y : H1 N M))).toMonoidHom
        (H1EquivOfSmulEqSelf_conjNormal htriv y) : H2 (G ⧸ N) (FixedPoints.addSubgroup N M)) := by
  set χ : N →* Multiplicative M := (Additive.toMul (H1EquivOfSmulEqSelf
    (fun (n : N) (m : M) ↦ htriv n m) (y : H1 N M))).toMonoidHom
  have hχ : ∀ (g : G) (n : N), χ (MulAut.conjNormal g n) = χ n :=
    H1EquivOfSmulEqSelf_conjNormal htriv y
  let c : Z1 N M := ⟨fun n => Multiplicative.toAdd (χ n),
    mem_Z1_of_smul_eq_self_of_continuousMonoidHom (fun (n : N) (m : M) ↦ htriv n m)
      (Additive.toMul (H1EquivOfSmulEqSelf (fun (n : N) (m : M) ↦ htriv n m) (y : H1 N M)))⟩
  have hc : (c : H1 N M) = y := by
    apply (H1EquivOfSmulEqSelf (fun (n : N) (m : M) ↦ htriv n m)).injective
    rw [H1EquivOfSmulEqSelf_mk]
    exact Additive.toMul.injective (ContinuousMonoidHom.ext fun n => by
      rw [Z1EquivOfSmulEqSelf_apply]
      rfl)
  have hf := isTransgressionLift_quotientSectionOffset htriv σ χ hχ
  rw [discreteTransgression_eq_mk_cocycle G M N y c hc hf]
  have : DiscreteTopology (G ⧸ N) := QuotientGroup.discreteTopology (isOpen_discrete _)
  rw [← QuotientAddGroup.mk_neg]
  congr 1
  refine Subtype.ext (funext fun p => Subtype.ext ?_)
  obtain ⟨a, b⟩ := p
  have h := hf.coe_cocycle_apply_mk (σ a) (σ b)
  rw [quotientExtension_section_mk, quotientExtension_section_mk] at h
  have hoff : ∀ q : G ⧸ N, quotientSectionOffset σ (σ q) = 1 := fun q => Subtype.ext (by
    rw [coe_quotientSectionOffset, quotientExtension_section_mk, inv_mul_cancel,
      OneMemClass.coe_one])
  rw [h, d1_apply, htriv, hoff, hoff, map_quotientSectionOffset_mul σ χ hχ]
  simp [χ]

end Discrete

end TauCeti.ContCohomology
