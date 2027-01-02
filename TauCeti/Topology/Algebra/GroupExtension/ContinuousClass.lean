/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.GroupExtension.DiscreteKernel

/-!
# The class of a topological extension with a continuous section

Let `Γ` be a topological group that acts continuously on a commutative topological group `A`. An
extension of `Γ` by `A` which induces this action and has a continuous normalized section has a
class in the explicit continuous cohomology `H²(Γ, A)`. Here the kernel need not be discrete or
compact. For extensions of profinite groups, and for extensions of nonarchimedean groups with
discrete kernel, a continuous section always exists, and this is the class `contCohomologyClass` of
the library. In general a discrete kernel is not enough: `ℤ → ℝ → ℝ/ℤ` has no continuous section.

## Main definitions

* `GroupExtension.HasContClass S c`: the class of the extension `S` is `c`.

## Main results

* `GroupExtension.hasContClass_iff`: the class can be computed from each continuous normalized
  section.
* `GroupExtension.hasContClass_iff_contCohomologyClass_eq`,
  `TauCeti.TopologicalGroupExtension.hasContClass_iff`: the comparison with `contCohomologyClass`.
* `GroupExtension.HasContClass.unique`: an extension with embedded kernel has at most one class.
* `GroupExtension.HasContClass.iff_exists_equiv`: the class determines the extension.
* `GroupExtension.HasContClass.map`: the class is natural in the kernel.
* `GroupExtension.exists_extension_hasContClass`: each class is the class of an extension.

## References

* R. Kottwitz, *B(G) for all local and global fields*.
-/

public section

open Topology TauCeti TauCeti.ContCohomology TauCeti.GroupExtension

namespace GroupExtension

universe u v w

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [ContinuousMul Γ] {A : Type v} [CommGroup A]
  [TopologicalSpace A] [IsTopologicalGroup A] [MulDistribMulAction Γ A] [ContinuousSMul Γ A]
  {E : Type*} [Group E] [TopologicalSpace E] {E' : Type*} [Group E'] [TopologicalSpace E']

/-- **The class of a topological extension.** The extension `S` induces the action of `Γ` on `A`, it
has a continuous normalized section, and the class of the factor set of this section is `c`. The
class does not depend on the section, by `GroupExtension.HasContClass.unique`. -/
@[expose] def HasContClass (S : GroupExtension A E Γ) (c : H2 Γ (Additive A)) : Prop :=
  ∃ (σ : S.Section) (hσ : σ 1 = 1) (hact : S.InducesAction)
    (hc : Continuous ⇑(factorSet σ hσ hact)), Continuous σ ∧
      (factorSet σ hσ hact).contCohomologyClass hc = c

variable {S : GroupExtension A E Γ} {S' : GroupExtension A E' Γ} {c c' : H2 Γ (Additive A)}

/-- An extension with a class induces the action of `Γ` on `A`. -/
theorem HasContClass.inducesAction (h : S.HasContClass c) : S.InducesAction := h.choose_spec.2.1

section TopGroup

variable [IsTopologicalGroup E] [IsTopologicalGroup E']

/-- The class of an extension with embedded kernel, whose middle term is a topological group, does
not depend on the section. -/
theorem HasContClass.unique (hinl : IsEmbedding S.inl) (h : S.HasContClass c)
    (h' : S.HasContClass c') : c = c' := by
  obtain ⟨σ, hσ, hact, hc, hσc, rfl⟩ := h
  obtain ⟨σ', hσ', _, hc', hσ'c, rfl⟩ := h'
  exact contCohomologyClass_factorSet_eq hinl hσ hσ' hact hσc hσ'c

/-- The class of an extension with embedded kernel, whose middle term is a topological group, is
the class of the factor set of any given continuous normalized section. -/
theorem hasContClass_iff (hinl : IsEmbedding S.inl) (hact : S.InducesAction) {σ : S.Section}
    (hσc : Continuous σ) (hσ : σ 1 = 1) : S.HasContClass c ↔
      (factorSet σ hσ hact).contCohomologyClass (continuous_factorSet hinl hσc hσ hact) = c :=
  have h : S.HasContClass _ := ⟨σ, hσ, hact, continuous_factorSet hinl hσc hσ hact, hσc, rfl⟩
  ⟨h.unique hinl, fun hc ↦ hc ▸ h⟩

/-- An extension with embedded kernel and a continuous normalized section, which induces the action
of `Γ` on `A`, has a class. Its middle term is a topological group. -/
theorem exists_hasContClass (hinl : IsEmbedding S.inl) (hact : S.InducesAction)
    (hS : ∃ σ : S.Section, Continuous σ ∧ σ 1 = 1) : ∃ c, S.HasContClass c :=
  let ⟨_, hσc, hσ⟩ := hS
  ⟨_, (hasContClass_iff hinl hact hσc hσ).2 rfl⟩

/-- **The class determines the extension.** Let `S` and `S'` be extensions of topological groups
with embedded kernels and continuous projections, which induce the action of `Γ` on `A`. If `S` has
the class `c`, then `S'` has the class `c` exactly when the two extensions are equivalent by a
homeomorphism. -/
theorem HasContClass.iff_exists_equiv (hinl : IsEmbedding S.inl) (hinl' : IsEmbedding S'.inl)
    (hr : Continuous S.rightHom) (hr' : Continuous S'.rightHom) (hact' : S'.InducesAction)
    (h : S.HasContClass c) : S'.HasContClass c ↔ ∃ e : S.Equiv S', IsHomeomorph e := by
  obtain ⟨σ, hσ, hact, hc, hσc, rfl⟩ := h
  constructor
  · rintro ⟨σ', hσ', _, hc', hσ'c, h⟩
    exact exists_equiv_isHomeomorph_of_contCohomologyClass_factorSet_eq hinl hinl' hσc hσ'c hσ hσ'
      hact hact' hr hr' h.symm
  · rintro ⟨e, he⟩
    have hτ₁ : σ.equivComp e 1 = 1 := by simp [hσ]
    have hτc : Continuous (σ.equivComp e) :=
      (he.continuous.comp hσc).congr fun _ ↦ rfl
    exact (hasContClass_iff hinl' hact' hτc hτ₁).2
      ((exists_equiv_continuous_iff_contCohomologyClass_factorSet_eq hinl hinl' hσc hτc hσ hτ₁
        hact hact' hr).1 ⟨e, he.continuous⟩).symm

end TopGroup

/-- **Comparison for profinite extensions.** For an extension with compact totally disconnected
middle term and compact kernel, `HasContClass` is the relation given by
`GroupExtension.contCohomologyClass`. -/
theorem hasContClass_iff_contCohomologyClass_eq [ContinuousMul E] [CompactSpace E]
    [TotallyDisconnectedSpace E] [CompactSpace A] [T2Space Γ] (hinl : Continuous S.inl)
    (hr : Continuous S.rightHom) (hact : S.InducesAction) :
    S.HasContClass c ↔ S.contCohomologyClass hinl hr hact = c := by
  have : IsTopologicalGroup E := .of_compactSpace E
  obtain ⟨σ, hσc, hσ⟩ := exists_continuous_section hr
  rw [S.contCohomologyClass_eq hinl hr hact hσc hσ]
  exact hasContClass_iff (hinl.isClosedEmbedding S.inl_injective).isEmbedding hact hσc hσ

/-- **The class is natural in the kernel.** Let `T` be an extension of `Γ` by `B` which induces the
action of `Γ` on `B`. A continuous homomorphism of extensions from `S` to `T` over the identity of
`Γ`, which is the continuous equivariant map `f` on the kernels, maps the class along `f`. -/
theorem HasContClass.map {B : Type w} [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
    [MulDistribMulAction Γ B] [ContinuousSMul Γ B] {T : GroupExtension B E' Γ}
    (h : S.HasContClass c) (hact : T.InducesAction) (f : A →*[Γ] B) (hf : Continuous f)
    (φ : E →* E') (hφ : Continuous φ) (hinl : φ.comp S.inl = T.inl.comp f.toMonoidHom)
    (hright : T.rightHom.comp φ = S.rightHom) :
    T.HasContClass (explicitCoeff2 Γ (Additive A) f.toAdditive (f.continuous_toAdditive hf) c) := by
  obtain ⟨σ, hσ, hact', hc, hσc, rfl⟩ := h
  have hfac := factorSet_monoidHomComp σ hσ hact' hact f φ hinl hright
  have hcont := (factorSet σ hσ hact').continuous_map f hf hc
  exact ⟨_, _, hact, hfac ▸ hcont,
    (hφ.comp hσc).congr fun g ↦ (σ.monoidHomComp_apply φ hright g).symm,
    (FactorSet.contCohomologyClass_congr hfac _).trans
      (FactorSet.contCohomologyClass_map (factorSet σ hσ hact') f hf hc)⟩

/-- **Each class is the class of a topological extension**, with embedded kernel and a projection
that is a quotient map: the twisted product of a continuous factor set. -/
theorem exists_extension_hasContClass [ContinuousInv Γ] (c : H2 Γ (Additive A)) :
    ∃ (E : Type (max u v)) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E)
      (S : GroupExtension A E Γ), IsEmbedding S.inl ∧ IsQuotientMap S.rightHom ∧
        S.HasContClass c := by
  obtain ⟨α, hα, rfl⟩ := FactorSet.exists_contCohomologyClass_eq c
  have : IsTopologicalGroup Γ := { }
  exact ⟨α.Extension, inferInstance, inferInstance, FactorSet.Extension.isTopologicalGroup hα,
    α.groupExtension, by rw [FactorSet.groupExtension_inl]; exact FactorSet.isEmbedding_inl α,
    by rw [FactorSet.groupExtension_rightHom]; exact FactorSet.isQuotientMap_rightHom α,
    α.canonicalSection, α.canonicalSection_one, α.inducesAction_groupExtension,
    (factorSet_canonicalSection α).symm ▸ hα, FactorSet.continuous_canonicalSection α,
    FactorSet.contCohomologyClass_factorSet_canonicalSection α hα⟩

end GroupExtension

/-- **Comparison for discrete kernels.** For an extension of a nonarchimedean group by a discrete
module, `HasContClass` is the relation given by
`TauCeti.TopologicalGroupExtension.contCohomologyClass`. -/
theorem TauCeti.TopologicalGroupExtension.hasContClass_iff {Γ : Type*} {A : Type*} [Group Γ]
    [TopologicalSpace Γ] [NonarchimedeanGroup Γ] [CommGroup A] [TopologicalSpace A]
    [DiscreteTopology A] [MulDistribMulAction Γ A] [ContinuousSMul Γ A]
    (X : TopologicalGroupExtension Γ A) {c : H2 Γ (Additive A)} :
    X.toGroupExtension.HasContClass c ↔ X.contCohomologyClass = c := by
  rw [X.contCohomologyClass_eq X.continuous_continuousSection X.continuousSection_one]
  exact GroupExtension.hasContClass_iff X.isEmbedding_inl X.inducesAction
    X.continuous_continuousSection X.continuousSection_one
