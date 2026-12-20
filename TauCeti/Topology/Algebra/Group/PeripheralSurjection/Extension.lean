/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.End
public import TauCeti.GroupTheory.GroupAction.PeripheralSurjection.Extension
public import TauCeti.Topology.Algebra.Group.PeripheralSurjection.Basic
public import TauCeti.Topology.LocallyConstant.Compact
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Extending the action on continuous peripheral surjections

Suppose a quotient map onto a normal subgroup sends the peripheral set to a set stable
under conjugation by the overgroup. For a centre-free target, the kernel need only act
trivially on the *continuous* surjections. The resulting overgroup action is unique even
among abstract actions commuting with changes of marking and inducing the source action.

For a compact normal subgroup and a discrete target the orbit maps are locally constant.
This gives the continuity needed to use the extended action on a finite set of markings
as the monodromy of a finite étale cover.

## References

* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*,
  Invent. Math. 221 (2020), §7.3, proof of Lemma 7.4.
-/

public section

namespace TauCeti.PeripheralSurjection

open ConjAct

variable {Γ Δ G : Type*} [Group Γ] [Group Δ] [Group G]
  [TopologicalSpace Γ] [TopologicalSpace Δ] [TopologicalSpace G]
  {c : Set Γ} {N : Subgroup Δ} [N.Normal]

section Normal

variable {d : Set N} (hd : ∀ δ : Δ, Set.MapsTo (MulAut.conjNormal δ) d d)
  [SeparatelyContinuousMul Δ]

/-- Inverse conjugation on arguments preserves and reflects continuity. -/
@[simp↓]
theorem continuous_overgroupPerm_iff (δ : Δ) (ψ : PeripheralSurjection d G) :
    Continuous (overgroupPerm hd δ ψ).hom ↔ Continuous ψ.hom := by
  have aux (a : Δ) (φ : PeripheralSurjection d G) (h : Continuous φ.hom) :
      Continuous (overgroupPerm hd a φ).hom := by
    have hi : Continuous (N.inverseConjugationHom a) := (N.inverseConjugationHom a).continuous
    apply (h.comp hi).congr
    intro n
    rw [Function.comp_apply, Subgroup.inverseConjugationHom_apply_eq_conjNormal_inv,
      hom_overgroupPerm_apply]
  exact ⟨fun h ↦ by simpa using aux δ⁻¹ _ h, aux δ ψ⟩

variable [ContinuousConstSMul (ConjAct G) G]

/-- The inverse conjugation action restricted to continuous peripheral surjections. -/
def continuousOvergroupPerm : Δ →* Equiv.Perm (continuousSubMulAction d G) :=
  (overgroupPerm hd).subtypePerm (· ∈ continuousSubMulAction d G) fun δ ψ ↦ by
    rw [mem_continuousSubMulAction, mem_continuousSubMulAction, continuous_overgroupPerm_iff]

@[simp]
theorem coe_continuousOvergroupPerm (δ : Δ) (ψ : continuousSubMulAction d G) :
    (continuousOvergroupPerm hd δ ψ : PeripheralSurjection d G) = overgroupPerm hd δ ψ := by
  unfold continuousOvergroupPerm
  exact MonoidHom.subtypePerm_apply_coe _ _ _ _ _

end Normal

section Extension

variable [SeparatelyContinuousMul Δ] [ContinuousConstSMul (ConjAct G) G]
  (p : Γ →* N) (hp : Topology.IsQuotientMap p) (hG : Subgroup.center G = ⊥)
  (hk : ∀ γ ∈ p.ker, ∀ φ : PeripheralSurjection c G, Continuous φ.hom → toConjAct γ • φ = φ)
  (hc : ∀ δ : Δ, Set.MapsTo (MulAut.conjNormal δ) (p '' c) (p '' c))

/-- The overgroup action on continuous peripheral surjections transported from the quotient.
No condition on discontinuous homomorphisms is required. -/
noncomputable def continuousExtension : Δ →* Equiv.Perm (continuousSubMulAction c G) :=
  (continuousPullbackEquiv p hp hG hk).permCongrHom.toMonoidHom.comp (continuousOvergroupPerm hc)

/-- Under pullback, the extended action is inverse conjugation on the quotient. -/
@[simp]
theorem continuousExtension_continuousPullbackEquiv (δ : Δ)
    (ψ : continuousSubMulAction (p '' c) G) :
    continuousExtension p hp hG hk hc δ (continuousPullbackEquiv p hp hG hk ψ) =
      continuousPullbackEquiv p hp hG hk (continuousOvergroupPerm hc δ ψ) := by
  simp [continuousExtension, Equiv.permCongrHom_coe]

/-- The restriction of the extended action along the source map is change of base path. -/
@[simp]
theorem coe_continuousExtension_apply_map (γ : Γ) (φ : continuousSubMulAction c G) :
    (continuousExtension p hp hG hk hc (p γ) φ : PeripheralSurjection c G) =
      toConjAct γ • (φ : PeripheralSurjection c G) := by
  obtain ⟨ψ, rfl⟩ := (continuousPullbackEquiv p hp hG hk).surjective φ
  simp only [continuousExtension_continuousPullbackEquiv, coe_continuousPullbackEquiv,
    coe_continuousOvergroupPerm, overgroupPerm_coe, pullback_toConjAct_smul]

/-- The extended action commutes with changes of marking. -/
theorem continuousExtension_op_smul (δ : Δ) (g : Gᵐᵒᵖ) (φ : continuousSubMulAction c G) :
    continuousExtension p hp hG hk hc δ (g • φ) = g • continuousExtension p hp hG hk hc δ φ := by
  obtain ⟨ψ, rfl⟩ := (continuousPullbackEquiv p hp hG hk).surjective φ
  rw [← continuousPullbackEquiv_op_smul, continuousExtension_continuousPullbackEquiv,
    continuousExtension_continuousPullbackEquiv]
  apply Subtype.ext
  simp [overgroupPerm_op_smul]

/-- Uniqueness of the action on continuous surjections with the specified restriction
and compatibility with changes of marking. -/
theorem eq_continuousExtension_iff (A : Δ →* Equiv.Perm (continuousSubMulAction c G)) :
    A = continuousExtension p hp hG hk hc ↔
      (∀ γ φ, (A (p γ) φ : PeripheralSurjection c G) =
        toConjAct γ • (φ : PeripheralSurjection c G)) ∧
      ∀ δ (g : Gᵐᵒᵖ) φ, A δ (g • φ) = g • A δ φ := by
  constructor
  · rintro rfl
    exact ⟨coe_continuousExtension_apply_map p hp hG hk hc,
      continuousExtension_op_smul p hp hG hk hc⟩
  · rintro ⟨hr, hm⟩
    exact eq_of_extends p hp.surjective hG _ (continuousSubMulAction c G).subtype_injective hr hm
      (coe_continuousExtension_apply_map p hp hG hk hc) (continuousExtension_op_smul p hp hG hk hc)

end Extension

section Compact

variable [IsTopologicalGroup Δ] [CompactSpace N] [DiscreteTopology G]

/-- For a compact normal subgroup and discrete target, each orbit map of a continuous
surjection is locally constant, even if there are infinitely many such surjections. -/
theorem isLocallyConstant_continuousOvergroupPerm {d : Set N}
    (hd : ∀ δ : Δ, Set.MapsTo (MulAut.conjNormal δ) d d) (ψ : continuousSubMulAction d G) :
    IsLocallyConstant fun δ ↦ continuousOvergroupPerm hd δ ψ := by
  refine IsLocallyConstant.desc _ (fun φ : continuousSubMulAction d G ↦ φ.val.hom)
    (IsLocallyConstant.of_uncurry_coe ((IsLocallyConstant.iff_continuous _).mpr ?_))
    (fun _ _ he ↦ Subtype.ext (PeripheralSurjection.ext he))
  have h : Continuous ψ.val.hom := mem_continuousSubMulAction.mp ψ.property
  have hconj : Continuous fun x : Δ × N ↦ MulAut.conjNormal x.1⁻¹ x.2 := by
    apply continuous_induced_rng.mpr
    simp only [Function.comp_def, MulAut.conjNormal_apply, inv_inv]
    fun_prop
  apply (h.comp hconj).congr
  intro x
  simp only [Function.uncurry, Function.comp_apply, coe_continuousOvergroupPerm,
    hom_overgroupPerm_apply]

/-- In particular the extended action on continuous surjections is continuous for the
discrete topology on the set of markings. -/
theorem isLocallyConstant_continuousExtension (p : Γ →* N) (hp : Topology.IsQuotientMap p)
    (hG : Subgroup.center G = ⊥)
    (hk : ∀ γ ∈ p.ker, ∀ φ : PeripheralSurjection c G, Continuous φ.hom → toConjAct γ • φ = φ)
    (hc : ∀ δ : Δ, Set.MapsTo (MulAut.conjNormal δ) (p '' c) (p '' c))
    (φ : continuousSubMulAction c G) :
    IsLocallyConstant fun δ ↦ continuousExtension p hp hG hk hc δ φ := by
  obtain ⟨ψ, rfl⟩ := (continuousPullbackEquiv p hp hG hk).surjective φ
  simp only [continuousExtension_continuousPullbackEquiv]
  exact (isLocallyConstant_continuousOvergroupPerm hc ψ).comp (continuousPullbackEquiv p hp hG hk)

end Compact

end TauCeti.PeripheralSurjection
