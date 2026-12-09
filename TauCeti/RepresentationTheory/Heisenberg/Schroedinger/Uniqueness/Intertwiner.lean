/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Uniqueness.LocalField
public import TauCeti.RepresentationTheory.ProjectiveRepresentation.Twist
public import TauCeti.Topology.Algebra.Group.Heisenberg.Bilinear
import TauCeti.RepresentationTheory.Irreducible

/-!
# Intertwiners between twists of the smooth Schrödinger model

Let `H(W)` be the Heisenberg group of a polarization `W = X × Y` and `ρ` an irreducible smooth
representation of it with central character `ψ`, in the setting of the smooth Stone–von Neumann
theorem (`LinearMap.nonempty_equiv_schroedingerCompactlySupported`). This file draws the
consequences of uniqueness for the automorphisms of `H(W)` that fix its centre.

* Any two irreducible smooth representations with central character `ψ` are isomorphic, and the
  intertwining maps between them form a line
  (`LinearMap.HasCharacterReflexiveSubgroups.finrank_intertwiningMap_eq_one`).
* For a continuous automorphism `φ` of `H(W)` fixing the centre, the twist `ρ ∘ φ` is again such a
  representation, so the operators `A` with `A ρ(h) = ρ(φ h) A` form a line, and its nonzero
  elements are invertible, since the twist is irreducible
  (`MulEquiv.isIrreducible_comp_equiv_iff`, `Representation.IsIrreducible.bijective_or_eq_zero`).
* For a monoid `G` acting on `H(W)` by such automorphisms, choosing one nonzero operator `A g`
  for each `g`, with `A 1 = 1`, gives a projective representation of `G`:
  `A g₁ A g₂ = α(g₁, g₂) A(g₁ g₂)` for a normalized factor set `α`
  (`LinearMap.HasCharacterReflexiveSubgroups.exists_isProjectiveRep`).
  Another choice changes the operators by scalars `b g` and `α` by the coboundary
  `b g₁ b g₂ / b (g₁ g₂)`
  (`LinearMap.HasCharacterReflexiveSubgroups.exists_factorSet_eq_of_isProjectiveRep`).

Over a nonarchimedean local field these apply to the symplectic group of `V × V`, acting on the
Heisenberg group through `LinearMap.BilinForm.isometryGroupToMulAut`
(`LinearMap.BilinForm.Nondegenerate.finrank_intertwiningMap_isometryGroupToMulAut_eq_one` and
`LinearMap.BilinForm.Nondegenerate.exists_isProjectiveRep_isometryGroup`). This is Weil's
projective action of the symplectic group on the Schrödinger model; its factor set is the scalar
ambiguity that the metaplectic cover removes.

## References

* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964), I.§10.
* S. Kudla, *Notes on the local theta correspondence* (1996), I.1, pp. 3–5.
-/

public section

noncomputable section

open Multiplicative TauCeti Representation

attribute [local instance] trivialMulDistribMulAction

namespace LinearMap

section Abstract

variable {R X Y k E E' : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [Field k] [CharZero k] [AddCommGroup E] [Module k E]
  [AddCommGroup E'] [Module k E']
  [TopologicalSpace R] [TopologicalSpace X] [TopologicalSpace Y] [IsTopologicalAddGroup X]
  [IsTopologicalAddGroup Y] {B : X →ₗ[R] Y →ₗ[R] R} {ψ : AddChar R k}

/-- **Uniqueness of the smooth Schrödinger model, relative form.** Under the hypotheses of the
smooth Stone–von Neumann theorem (`LinearMap.nonempty_equiv_schroedingerCompactlySupported`), any
two irreducible smooth representations of the Heisenberg group on which each central element
`(t, 0)` acts by `ψ t` are isomorphic. -/
theorem HasCharacterReflexiveSubgroups.nonempty_equiv_of_isIrreducible [T1Space X]
    (hψ : IsLocallyConstant ψ) (hB : ∀ y, Continuous fun u ↦ B u y)
    (hrefl : B.HasCharacterReflexiveSubgroups ψ)
    (ρ : Representation k
      (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension E)
    (ρ' : Representation k
      (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension E')
    [ρ.IsIrreducible] [ρ.IsSmooth] [ρ'.IsIrreducible] [ρ'.IsSmooth]
    (hρ : ∀ (t : R) (ξ : E), ρ (FactorSet.inl _ (ofAdd t)) ξ = ψ t • ξ)
    (hρ' : ∀ (t : R) (ξ : E'), ρ' (FactorSet.inl _ (ofAdd t)) ξ = ψ t • ξ) :
    Nonempty (ρ.Equiv ρ') :=
  let ⟨e⟩ := nonempty_equiv_schroedingerCompactlySupported hψ hB hrefl ρ hρ
  let ⟨e'⟩ := nonempty_equiv_schroedingerCompactlySupported hψ hB hrefl ρ' hρ'
  ⟨e.trans e'.symm⟩

/-- **The intertwining maps between two irreducible smooth representations with central character
`ψ` form a line.** Under the hypotheses of the smooth Stone–von Neumann theorem
(`LinearMap.nonempty_equiv_schroedingerCompactlySupported`), the space of intertwining maps from
`ρ` to `ρ'` is one-dimensional over `k`. -/
theorem HasCharacterReflexiveSubgroups.finrank_intertwiningMap_eq_one [T1Space X]
    (hψ : IsLocallyConstant ψ) (hB : ∀ y, Continuous fun u ↦ B u y)
    (hrefl : B.HasCharacterReflexiveSubgroups ψ)
    (ρ : Representation k
      (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension E)
    (ρ' : Representation k
      (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension E')
    [ρ.IsIrreducible] [ρ.IsSmooth] [ρ'.IsIrreducible] [ρ'.IsSmooth]
    (hρ : ∀ (t : R) (ξ : E), ρ (FactorSet.inl _ (ofAdd t)) ξ = ψ t • ξ)
    (hρ' : ∀ (t : R) (ξ : E'), ρ' (FactorSet.inl _ (ofAdd t)) ξ = ψ t • ξ) :
    Module.finrank k (IntertwiningMap ρ ρ') = 1 := by
  obtain ⟨e⟩ := hrefl.nonempty_equiv_of_isIrreducible hψ hB ρ ρ' hρ hρ'
  have := Representation.IsIrreducible.nontrivial ‹ρ.IsIrreducible›
  refine (finrank_eq_one_iff_of_ne_zero' e.toIntertwiningMap fun he ↦ ?_).2 fun T ↦ ?_
  · obtain ⟨ξ, hξ⟩ := exists_ne (0 : E)
    exact hξ (e.injective (by simpa using congr($he ξ)))
  · -- `e⁻¹ ∘ T` is an intertwining endomorphism of `ρ`, hence a scalar.
    obtain ⟨c, hc⟩ := hrefl.exists_toLinearMap_eq_smul_id_of_isIrreducible ρ hρ
      (e.symm.toIntertwiningMap.comp T)
    refine ⟨c, IntertwiningMap.ext (LinearMap.ext fun ξ ↦ ?_)⟩
    have hξ : e.symm (T ξ) = c • ξ := congr($hc ξ)
    rw [IntertwiningMap.toLinearMap_smul, LinearMap.smul_apply, IntertwiningMap.toLinearMap_apply,
      IntertwiningMap.toLinearMap_apply, ← map_smul, ← hξ]
    exact e.apply_symm_apply (T ξ)

/-- Schur's lemma for the Heisenberg group, in the form of operators commuting with `ρ`. -/
private theorem HasCharacterReflexiveSubgroups.exists_eq_algebraMap_of_commute
    (hrefl : B.HasCharacterReflexiveSubgroups ψ)
    (ρ : Representation k
      (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension E)
    [ρ.IsIrreducible] [ρ.IsSmooth]
    (hρ : ∀ (t : R) (ξ : E), ρ (FactorSet.inl _ (ofAdd t)) ξ = ψ t • ξ)
    (f : Module.End k E) (hf : ∀ h, Commute f (ρ h)) :
    ∃ c : k, f = algebraMap k (Module.End k E) c := by
  obtain ⟨c, hc⟩ := hrefl.exists_toLinearMap_eq_smul_id_of_isIrreducible ρ hρ
    ⟨f, fun h ↦ (hf h).eq⟩
  exact ⟨c, by rw [Module.algebraMap_end_eq_smul_id]; exact hc⟩

/-- The twist of `ρ` by a continuous automorphism of the Heisenberg group fixing its centre is
isomorphic to `ρ`. -/
private theorem HasCharacterReflexiveSubgroups.nonempty_equiv_comp [T1Space X]
    (hψ : IsLocallyConstant ψ) (hB : ∀ y, Continuous fun u ↦ B u y)
    (hrefl : B.HasCharacterReflexiveSubgroups ψ)
    (ρ : Representation k
      (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension E)
    [ρ.IsIrreducible] [ρ.IsSmooth]
    (hρ : ∀ (t : R) (ξ : E), ρ (FactorSet.inl _ (ofAdd t)) ξ = ψ t • ξ)
    (φ : MulAut (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension)
    (hφ : Continuous φ) (hφinl : ∀ t, φ (FactorSet.inl _ t) = FactorSet.inl _ t) :
    Nonempty (ρ.Equiv (ρ.comp φ.toMonoidHom)) := by
  have : Representation.IsIrreducible (ρ.comp φ.toMonoidHom) :=
    (φ.isIrreducible_comp_equiv_iff ρ).2 inferInstance
  have : Representation.IsSmooth (ρ.comp φ.toMonoidHom) := IsSmooth.comp (φ := φ.toMonoidHom) hφ
  exact hrefl.nonempty_equiv_of_isIrreducible hψ hB ρ _ hρ fun t ξ ↦ by simp [hφinl, hρ]

/-- **Weil's projective action on a smooth model with central character `ψ`.** Under the
hypotheses of the smooth Stone–von Neumann theorem, let a monoid `G` act on the Heisenberg group
by continuous automorphisms fixing its centre. Then there are linear automorphisms `A g` of `E`
with `A g ρ(h) = ρ(a g h) A g`, and every such family with `A 1 = 1` is a projective
representation of `G` (`TauCeti.exists_isProjectiveRep_of_apply_apply_mulAut`); here one is
produced together with its factor set. -/
theorem HasCharacterReflexiveSubgroups.exists_isProjectiveRep [T1Space X]
    (hψ : IsLocallyConstant ψ) (hB : ∀ y, Continuous fun u ↦ B u y)
    (hrefl : B.HasCharacterReflexiveSubgroups ψ) {G : Type*} [Monoid G]
    (a : G →* MulAut
      (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension)
    (ha : ∀ g, Continuous (a g)) (hainl : ∀ g t, a g (FactorSet.inl _ t) = FactorSet.inl _ t)
    (ρ : Representation k
      (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension E)
    [ρ.IsIrreducible] [ρ.IsSmooth]
    (hρ : ∀ (t : R) (ξ : E), ρ (FactorSet.inl _ (ofAdd t)) ξ = ψ t • ξ) :
    ∃ (A : G → E ≃ₗ[k] E) (α : G → G → kˣ), IsProjectiveRep A α ∧
      ∀ g h ξ, A g (ρ h ξ) = ρ (a g h) (A g ξ) :=
  have := Representation.IsIrreducible.nontrivial ‹ρ.IsIrreducible›
  exists_isProjectiveRep_of_nonempty_equiv (hrefl.exists_eq_algebraMap_of_commute ρ hρ)
    fun g ↦ hrefl.nonempty_equiv_comp hψ hB ρ hρ (a g) (ha g) (hainl g)

/-- **Uniqueness of Weil's projective action up to scalars.** Under the hypotheses of the smooth
Stone–von Neumann theorem, two projective representations `A` and `A'` of `G` on `E` with
`A g ρ(h) = ρ(a g h) A g` differ by scalars `b : G → kˣ` with `b 1 = 1`, and their factor sets
differ by the coboundary of `b`. So the class of the factor set depends only on `ρ` and `a`. -/
theorem HasCharacterReflexiveSubgroups.exists_factorSet_eq_of_isProjectiveRep
    (hrefl : B.HasCharacterReflexiveSubgroups ψ) {G : Type*} [Monoid G]
    {a : G →* MulAut
      (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension}
    (ρ : Representation k
      (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension E)
    [ρ.IsIrreducible] [ρ.IsSmooth]
    (hρ : ∀ (t : R) (ξ : E), ρ (FactorSet.inl _ (ofAdd t)) ξ = ψ t • ξ)
    {A A' : G → E ≃ₗ[k] E} {α α' : G → G → kˣ} (h : IsProjectiveRep A α)
    (h' : IsProjectiveRep A' α') (hA : ∀ g h ξ, A g (ρ h ξ) = ρ (a g h) (A g ξ))
    (hA' : ∀ g h ξ, A' g (ρ h ξ) = ρ (a g h) (A' g ξ)) :
    ∃ b : G → kˣ, b 1 = 1 ∧ (∀ g, A' g = (A g).trans (LinearEquiv.smulOfUnit (b g))) ∧
      α' = fun g₁ g₂ ↦ b g₁ * b g₂ * (b (g₁ * g₂))⁻¹ * α g₁ g₂ :=
  have := Representation.IsIrreducible.nontrivial ‹ρ.IsIrreducible›
  h.exists_factorSet_eq_of_apply_apply_mulAut (hrefl.exists_eq_algebraMap_of_commute ρ hρ) h' hA
    hA'

end Abstract

section LocalField

open ValuativeRel

variable {K V k E : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Invertible (2 : K)] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [TopologicalSpace V] [IsModuleTopology K V]
  [Field k] [CharZero k]
  [AddCommGroup E] [Module k E] {B : LinearMap.BilinForm K V} {ψ : AddChar K k}

/-- **The intertwiners from the smooth Schrödinger model to its symplectic twist form a line.**
Let `B` be a nondegenerate bilinear form on a finite-dimensional vector space `V` over a
nonarchimedean local field `K` with `2` invertible, `ψ` a nontrivial locally constant character of
`K` with values in a field of characteristic zero, and `ρ` an irreducible smooth representation of
the Heisenberg group of `V × V` with central character `ψ`. For every isometry `g` of the symplectic
form `½ (B x y' - B x' y)`, the operators `A` with `A ρ(h) = ρ(g h) A` form a one-dimensional
`k`-vector space. -/
theorem BilinForm.Nondegenerate.finrank_intertwiningMap_isometryGroupToMulAut_eq_one
    (hB : B.Nondegenerate) (hψ : IsLocallyConstant ψ) (h1 : ψ ≠ 1)
    (ρ : Representation k
      (⅟(2 : K) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension E)
    [ρ.IsIrreducible] [ρ.IsSmooth]
    (hρ : ∀ (t : K) (ξ : E), ρ (FactorSet.inl _ (ofAdd t)) ξ = ψ t • ξ)
    (g : LinearMap.isometryGroup (⅟(2 : K) • (B.polarizedForm - B.polarizedForm.flip))) :
    Module.finrank k
      (IntertwiningMap ρ (ρ.comp (BilinForm.isometryGroupToMulAut _ g).toMonoidHom)) = 1 := by
  have : IsTopologicalAddGroup V := IsModuleTopology.isTopologicalAddGroup K V
  have : T2Space V := TauCeti.ModuleTopology.t2Space (Module.finBasis K V)
  have hrefl :=
    hB.hasCharacterReflexiveSubgroups ((hψ.isOpen_fiber 1).mem_nhds ψ.map_zero_eq_one) h1
  have hB' (y : V) : Continuous fun u ↦ B u y := IsModuleTopology.continuous_of_linearMap (B.flip y)
  have :
      Representation.IsIrreducible (ρ.comp (BilinForm.isometryGroupToMulAut _ g).toMonoidHom) :=
    ((BilinForm.isometryGroupToMulAut _ g).isIrreducible_comp_equiv_iff ρ).2 inferInstance
  have : Representation.IsSmooth (ρ.comp (BilinForm.isometryGroupToMulAut _ g).toMonoidHom) :=
    IsSmooth.comp (φ := (BilinForm.isometryGroupToMulAut _ g).toMonoidHom)
      (BilinForm.continuous_isometryGroupToMulAut _ g)
  exact hrefl.finrank_intertwiningMap_eq_one hψ hB' ρ _ hρ fun t ξ ↦ by
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, BilinForm.isometryGroupToMulAut_inl, hρ]

/-- **Weil's projective action of the symplectic group on a smooth model.** Under the hypotheses of
`LinearMap.BilinForm.Nondegenerate.finrank_intertwiningMap_isometryGroupToMulAut_eq_one`, there
is a projective representation `A` of the isometry group of the symplectic form
`½ (B x y' - B x' y)` on `E` with `A g ρ(h) = ρ(g h) A g` for every isometry `g` and every `h` in
the Heisenberg group. -/
theorem BilinForm.Nondegenerate.exists_isProjectiveRep_isometryGroup
    (hB : B.Nondegenerate) (hψ : IsLocallyConstant ψ) (h1 : ψ ≠ 1)
    (ρ : Representation k
      (⅟(2 : K) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension E)
    [ρ.IsIrreducible] [ρ.IsSmooth]
    (hρ : ∀ (t : K) (ξ : E), ρ (FactorSet.inl _ (ofAdd t)) ξ = ψ t • ξ) :
    ∃ (A : LinearMap.isometryGroup (⅟(2 : K) • (B.polarizedForm - B.polarizedForm.flip)) →
        E ≃ₗ[k] E) (α : _ → _ → kˣ), IsProjectiveRep A α ∧
      ∀ g h ξ, A g (ρ h ξ) = ρ (BilinForm.isometryGroupToMulAut _ g h) (A g ξ) := by
  have : IsTopologicalAddGroup V := IsModuleTopology.isTopologicalAddGroup K V
  have : T2Space V := TauCeti.ModuleTopology.t2Space (Module.finBasis K V)
  exact (hB.hasCharacterReflexiveSubgroups ((hψ.isOpen_fiber 1).mem_nhds ψ.map_zero_eq_one)
    h1).exists_isProjectiveRep hψ (fun y ↦ IsModuleTopology.continuous_of_linearMap (B.flip y))
    (BilinForm.isometryGroupToMulAut _) (BilinForm.continuous_isometryGroupToMulAut _)
    (BilinForm.isometryGroupToMulAut_inl _) ρ hρ

end LocalField

end LinearMap
