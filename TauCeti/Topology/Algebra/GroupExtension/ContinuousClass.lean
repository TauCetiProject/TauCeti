/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.GroupExtension.DiscreteKernel

/-!
# The class of a topological extension with a continuous section

Let `Γ` be a topological group that acts continuously on a commutative topological group `A`, and
let `E` be an extension of `Γ` by `A` which induces this action. A continuous normalized section
of `E` with a continuous factor set gives a class in the explicit continuous cohomology `H²(Γ, A)`.
The results on existence, uniqueness and classification assume that `E` is a topological group and
that `A → E` is an embedding. Then each continuous section gives a class, and all continuous
normalized sections give the same one. The classification assumes also that the projections to `Γ`
are continuous.

Here the kernel need not be discrete or compact. For extensions of profinite groups, and for
extensions of nonarchimedean groups with discrete kernel, a continuous section always exists, and
this is the class `contCohomologyClass` of the library. In general a discrete kernel is not enough:
`ℤ → ℝ → ℝ/ℤ` has no continuous section.

## Main definitions

* `GroupExtension.HasContCohomologyClass S c`: the class of the extension `S` is `c`.

## Main results

* `GroupExtension.exists_hasContCohomologyClass`, `GroupExtension.HasContCohomologyClass.unique`:
  an extension of topological groups with embedded kernel and a continuous section has exactly one
  class.
* `GroupExtension.hasContCohomologyClass_iff`: for an extension of topological groups with embedded
  kernel, the class can be computed from each continuous normalized section.
* `GroupExtension.hasContCohomologyClass_zero_iff`: the class is zero exactly when the extension
  has a continuous homomorphic section.
* `GroupExtension.HasContCohomologyClass.iff_exists_equiv_isHomeomorph`: for extensions of
  topological groups with embedded kernels and continuous projections, the class determines the
  extension.
* `GroupExtension.hasContCohomologyClass_iff_contCohomologyClass_eq`,
  `TauCeti.TopologicalGroupExtension.hasContCohomologyClass_iff_contCohomologyClass_eq`: the
  comparison with `contCohomologyClass`.
* `GroupExtension.HasContCohomologyClass.map`: the class is natural in the kernel.
* `TauCeti.TopologicalGroupExtension.exists_hasContCohomologyClass`: each class is the class of an
  extension of topological groups.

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

/-- **The class of a topological extension.** The extension `S` induces the action of `Γ` on `A`,
and it has a continuous normalized section whose factor set is continuous and has the class `c`. If
`E` is a topological group and the kernel is embedded, then the factor set is always continuous, and
the class does not depend on the section, by `GroupExtension.HasContCohomologyClass.unique`. -/
def HasContCohomologyClass (S : GroupExtension A E Γ) (c : H2 Γ (Additive A)) : Prop :=
  ∃ (σ : S.Section) (hσ : σ 1 = 1) (hact : S.InducesAction)
    (hc : Continuous ⇑(factorSet σ hσ hact)), Continuous σ ∧
      (factorSet σ hσ hact).contCohomologyClass hc = c

variable {S : GroupExtension A E Γ} {S' : GroupExtension A E' Γ} {c c' : H2 Γ (Additive A)}

/-- Unfolds `GroupExtension.HasContCohomologyClass`. -/
theorem hasContCohomologyClass_def : S.HasContCohomologyClass c ↔
    ∃ (σ : S.Section) (hσ : σ 1 = 1) (hact : S.InducesAction)
      (hc : Continuous ⇑(factorSet σ hσ hact)), Continuous σ ∧
        (factorSet σ hσ hact).contCohomologyClass hc = c :=
  Iff.rfl

/-- An extension with a class induces the action of `Γ` on `A`. -/
theorem HasContCohomologyClass.inducesAction (h : S.HasContCohomologyClass c) : S.InducesAction :=
  let ⟨_, _, hact, _⟩ := h
  hact

/-- An extension with a class has a continuous normalized section. -/
theorem HasContCohomologyClass.exists_continuous_section (h : S.HasContCohomologyClass c) :
    ∃ σ : S.Section, Continuous σ ∧ σ 1 = 1 :=
  let ⟨σ, hσ, _, _, hσc, _⟩ := h
  ⟨σ, hσc, hσ⟩

section TopGroup

variable [IsTopologicalGroup E] [IsTopologicalGroup E']

/-- The class of an extension with embedded kernel, whose middle term is a topological group, does
not depend on the section. -/
theorem HasContCohomologyClass.unique (hinl : IsEmbedding S.inl)
    (h : S.HasContCohomologyClass c) (h' : S.HasContCohomologyClass c') : c = c' := by
  obtain ⟨σ, hσ, hact, hc, hσc, rfl⟩ := h
  obtain ⟨σ', hσ', _, hc', hσ'c, rfl⟩ := h'
  exact contCohomologyClass_factorSet_eq hinl hσ hσ' hact hσc hσ'c

/-- The class of an extension with embedded kernel, whose middle term is a topological group, is
the class of the factor set of any given continuous normalized section. -/
theorem hasContCohomologyClass_iff (hinl : IsEmbedding S.inl) (hact : S.InducesAction)
    {σ : S.Section} (hσc : Continuous σ) (hσ : σ 1 = 1) : S.HasContCohomologyClass c ↔
      (factorSet σ hσ hact).contCohomologyClass (continuous_factorSet hinl hσc hσ hact) = c :=
  have h : S.HasContCohomologyClass _ :=
    ⟨σ, hσ, hact, continuous_factorSet hinl hσc hσ hact, hσc, rfl⟩
  ⟨h.unique hinl, fun hc ↦ hc ▸ h⟩

/-- An extension with embedded kernel and a continuous section, which induces the action of `Γ` on
`A`, has a class. Its middle term is a topological group. -/
theorem exists_hasContCohomologyClass (hinl : IsEmbedding S.inl) (hact : S.InducesAction)
    (hS : ∃ σ : S.Section, Continuous σ) : ∃ c, S.HasContCohomologyClass c := by
  obtain ⟨σ, hσ⟩ := hS
  -- The section `τ` is `σ`, corrected by a constant so that it is normalized.
  let τ : S.Section := ⟨fun g ↦ σ g * (σ 1)⁻¹, fun g ↦ by simp⟩
  have hτ : Continuous τ := hσ.mul continuous_const
  exact ⟨_, (hasContCohomologyClass_iff hinl hact hτ (mul_inv_cancel (σ 1))).2 rfl⟩

/-- **The zero class.** An extension with embedded kernel, whose middle term is a topological group
and which induces the action of `Γ` on `A`, has the class zero exactly when it has a continuous
homomorphic section. -/
theorem hasContCohomologyClass_zero_iff (hinl : IsEmbedding S.inl) (hact : S.InducesAction) :
    S.HasContCohomologyClass 0 ↔ ∃ s : S.Splitting, Continuous s := by
  constructor
  · intro h
    obtain ⟨σ, hσc, hσ⟩ := h.exists_continuous_section
    exact (exists_splitting_continuous_iff_contCohomologyClass_factorSet_eq_zero hinl hσ hact
      hσc).2 ((hasContCohomologyClass_iff hinl hact hσc hσ).1 h)
  · rintro ⟨s, hs⟩
    have hs₁ : s.toSection 1 = 1 := map_one s
    have hsc : Continuous s.toSection := hs
    exact (hasContCohomologyClass_iff hinl hact hsc hs₁).2
      ((exists_splitting_continuous_iff_contCohomologyClass_factorSet_eq_zero hinl hs₁ hact
        hsc).1 ⟨s, hs⟩)

/-- **The class determines the extension.** Let `S` and `S'` be extensions of topological groups
with embedded kernels and continuous projections, and let `S` have the class `c`. Then `S'` has the
class `c` exactly when the two extensions are equivalent by a homeomorphism. -/
theorem HasContCohomologyClass.iff_exists_equiv_isHomeomorph (hinl : IsEmbedding S.inl)
    (hinl' : IsEmbedding S'.inl) (hr : Continuous S.rightHom) (hr' : Continuous S'.rightHom)
    (h : S.HasContCohomologyClass c) :
    S'.HasContCohomologyClass c ↔ ∃ e : S.Equiv S', IsHomeomorph e := by
  obtain ⟨σ, hσ, hact, hc, hσc, rfl⟩ := h
  constructor
  · rintro ⟨σ', hσ', hact', hc', hσ'c, h⟩
    exact exists_equiv_isHomeomorph_of_contCohomologyClass_factorSet_eq hinl hinl' hσc hσ'c hσ hσ'
      hact hact' hr hr' h.symm
  · rintro ⟨e, he⟩
    have hact' := hact.of_equiv e
    have hτ₁ : σ.equivComp e 1 = 1 := by simp [hσ]
    have hτc : Continuous (σ.equivComp e) := (he.continuous.comp hσc).congr fun g ↦ by simp
    exact (hasContCohomologyClass_iff hinl' hact' hτc hτ₁).2
      ((exists_equiv_continuous_iff_contCohomologyClass_factorSet_eq hinl hinl' hσc hτc hσ hτ₁
        hact hact' hr).1 ⟨e, he.continuous⟩).symm

end TopGroup

/-- **Comparison for profinite extensions.** For an extension with compact totally disconnected
middle term and compact kernel, `HasContCohomologyClass` is the relation given by
`GroupExtension.contCohomologyClass`. -/
theorem hasContCohomologyClass_iff_contCohomologyClass_eq [ContinuousMul E] [CompactSpace E]
    [TotallyDisconnectedSpace E] [CompactSpace A] [T2Space Γ] (hinl : Continuous S.inl)
    (hr : Continuous S.rightHom) (hact : S.InducesAction) :
    S.HasContCohomologyClass c ↔ S.contCohomologyClass hinl hr hact = c := by
  have : IsTopologicalGroup E := .of_compactSpace E
  obtain ⟨σ, hσc, hσ⟩ := exists_continuous_section hr
  rw [S.contCohomologyClass_eq hinl hr hact hσc hσ]
  exact hasContCohomologyClass_iff (hinl.isClosedEmbedding S.inl_injective).isEmbedding hact hσc hσ

/-- **The class is natural in the kernel.** Let `T` be an extension of `Γ` by `B` which induces the
action of `Γ` on `B`. A continuous homomorphism of extensions from `S` to `T` over the identity of
`Γ`, which is the continuous equivariant map `f` on the kernels, maps the class along `f`. -/
theorem HasContCohomologyClass.map {B : Type w} [CommGroup B] [TopologicalSpace B]
    [IsTopologicalGroup B] [MulDistribMulAction Γ B] [ContinuousSMul Γ B]
    {T : GroupExtension B E' Γ}
    (h : S.HasContCohomologyClass c) (hact : T.InducesAction) (f : A →*[Γ] B) (hf : Continuous f)
    (φ : E →* E') (hφ : Continuous φ) (hinl : φ.comp S.inl = T.inl.comp f.toMonoidHom)
    (hright : T.rightHom.comp φ = S.rightHom) :
    T.HasContCohomologyClass
      (explicitCoeff2 Γ (Additive A) f.toAdditive (f.continuous_toAdditive hf) c) := by
  obtain ⟨σ, hσ, hact', hc, hσc, rfl⟩ := h
  have hfac := factorSet_monoidHomComp σ hσ hact' hact f φ hinl hright
  have hcont := (factorSet σ hσ hact').continuous_map f hf hc
  exact ⟨_, _, hact, hfac ▸ hcont,
    (hφ.comp hσc).congr fun g ↦ (σ.monoidHomComp_apply φ hright g).symm,
    (FactorSet.contCohomologyClass_congr hfac _).trans
      (FactorSet.contCohomologyClass_map (factorSet σ hσ hact') f hf hc)⟩

end GroupExtension

namespace TauCeti.TopologicalGroupExtension

/-- **Each class is the class of an extension of topological groups**: the twisted product of a
continuous factor set. -/
theorem exists_hasContCohomologyClass {Γ : Type*} {A : Type*} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [MulDistribMulAction Γ A] [ContinuousSMul Γ A] (c : H2 Γ (Additive A)) :
    ∃ X : TopologicalGroupExtension Γ A, X.toGroupExtension.HasContCohomologyClass c := by
  obtain ⟨α, hα, rfl⟩ := FactorSet.exists_contCohomologyClass_eq c
  exact ⟨.ofFactorSet α hα, α.canonicalSection, α.canonicalSection_one,
    α.inducesAction_groupExtension, (factorSet_canonicalSection α).symm ▸ hα,
    FactorSet.continuous_canonicalSection α,
    FactorSet.contCohomologyClass_factorSet_canonicalSection α hα⟩

/-- **Comparison for discrete kernels.** For an extension of a nonarchimedean group by a discrete
module, `HasContCohomologyClass` is the relation given by
`TauCeti.TopologicalGroupExtension.contCohomologyClass`. -/
theorem hasContCohomologyClass_iff_contCohomologyClass_eq {Γ : Type*} {A : Type*} [Group Γ]
    [TopologicalSpace Γ] [NonarchimedeanGroup Γ] [CommGroup A] [TopologicalSpace A]
    [DiscreteTopology A] [MulDistribMulAction Γ A] [ContinuousSMul Γ A]
    (X : TopologicalGroupExtension Γ A) {c : H2 Γ (Additive A)} :
    X.toGroupExtension.HasContCohomologyClass c ↔ X.contCohomologyClass = c := by
  rw [X.contCohomologyClass_eq X.continuous_continuousSection X.continuousSection_one]
  exact GroupExtension.hasContCohomologyClass_iff X.isEmbedding_inl X.inducesAction
    X.continuous_continuousSection X.continuousSection_one

end TauCeti.TopologicalGroupExtension
