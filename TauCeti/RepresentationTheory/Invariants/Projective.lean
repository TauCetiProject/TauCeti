/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.NormInvariants
public import TauCeti.RepresentationTheory.RelativeNorm
import TauCeti.Algebra.MonoidAlgebra.CosetBasis
import TauCeti.LinearAlgebra.Projection.BaseChange
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.NormSplit.Projective

/-!
# Invariants and coinvariants of projective group-algebra modules

Let `G` be a finite group, `k` a commutative ring and `ρ` a representation of `G` on `V` whose
`k[G]`-module is projective. Nothing is assumed about the order of `G` in `k`. Then the norm
`N = ∑ g, ρ g` behaves as if `#G` were invertible:

* the norm map `V_G → V^G` from the coinvariants to the invariants is an isomorphism;
* the invariants `V^G` are a direct summand of `V`, and they commute with every scalar extension
  `k → A`, flat or not: `A ⊗_k V^G ≃ (A ⊗_k V)^G`;
* the relative norm `∑_{q ∈ G ⧸ H} ρ q` maps the invariants of any subgroup `H` onto `V^G`.

All of these follow from Higman's form of projectivity: the identity of `V` is a norm
`∑ g, ρ g ∘ ψ ∘ ρ g⁻¹` for the conjugation action on `k`-linear endomorphisms
(`Representation.id_mem_range_norm_linHom_of_projective`). The endomorphism `N ∘ ψ` is then a
projection of `V` onto `V^G` playing the role of the averaging projection `#G⁻¹ • N`, and the
identity `x = ∑ g, (ρ g (ψ (ρ g⁻¹ x)) - ψ (ρ g⁻¹ x)) + ψ (N x)` shows that a vector of norm zero
lies in the augmentation submodule. The statements are first proved under this identity-norm
hypothesis, which is weaker than projectivity when `V` is not projective over `k`, and then
specialized to projective modules.

A projective `k[G]`-module stays projective over `k[H]` for every subgroup `H`, indeed along every
injective group homomorphism (`Representation.moduleProjective_asModule_comp_of_injective`), since
`k[G]` is free over `k[H]`; here `G` need not be finite. So for a finite subgroup `H` of any
group `G`, the `H`-invariants of a projective `k[G]`-module are the image of the norm
`∑ h ∈ H, ρ h`, and the norm map from the `H`-coinvariants to the `H`-invariants is an
isomorphism.

## Main results

* `Representation.moduleProjective_asModule_comp_of_injective`: restriction along an injective
  group homomorphism preserves projectivity of the group-algebra module.
* `Representation.isProj_norm_comp`: if `∑ g, ρ g ∘ ψ ∘ ρ g⁻¹ = id`, then `N ∘ ψ` is a
  projection onto the invariants.
* `Representation.ker_norm_eq_coinvariantsKer_of_id_mem_range_norm_linHom`,
  `Representation.normCoinvariants_bijective_of_id_mem_range_norm_linHom`,
  `Representation.isComplemented_invariants_of_id_mem_range_norm_linHom`,
  `Representation.invariantsBaseChangeMap_bijective_of_id_mem_range_norm_linHom`: the kernel of
  the norm, the norm map, the invariants as a direct summand and their scalar extension, when the
  identity is a norm.
* `Representation.ker_norm_eq_coinvariantsKer_of_projective`: the vectors of norm zero of a
  projective representation are the augmentation submodule.
* `Representation.normCoinvariantsEquiv`: the norm `V_G ≃ V^G` of a projective representation.
* `Representation.isComplemented_invariants_of_projective`,
  `Representation.invariantsBaseChangeMap_bijective_of_projective`: the invariants of a projective
  representation are a direct summand and commute with every scalar extension.
* `Representation.moduleProjective_invariants_of_projective`,
  `Representation.moduleProjective_coinvariants_of_projective`: the invariants and the
  coinvariants of a projective representation are projective `k`-modules, and
  `Representation.moduleFinite_invariants_of_projective`: the invariants are finitely generated
  when `V` is (the coinvariants, a quotient of `V`, always are).
* `Representation.relNormInvariants_surjective_of_projective`: the relative norm maps the
  invariants of a subgroup onto the invariants of `G`.

## References

* K. S. Brown, *Cohomology of Groups*, Chapter VI, §§5 and 8.
* J.-P. Serre, *Local Fields*, Chapter IX, §§3–5.
* G. Boxer, F. Calegari, T. Gee and V. Pilloni, *Modularity theorems for abelian surfaces*
  (2025), Lemma 7.3.2.
-/

public section

open scoped MonoidAlgebra TensorProduct

namespace Representation

section Restriction

variable {k G H V : Type*} [CommSemiring k] [Group G] [Group H] [AddCommMonoid V] [Module k V]

/-- **Restriction preserves projectivity.** If the `k[G]`-module of `ρ` is projective, then so is
the `k[H]`-module of its restriction `ρ.comp φ` along an injective group homomorphism
`φ : H →* G`: the group algebra `k[G]` is a free `k[H]`-module on a set of coset
representatives. -/
theorem moduleProjective_asModule_comp_of_injective (ρ : Representation k G V)
    [Module.Projective k[G] ρ.asModule] (φ : H →* G) (hφ : Function.Injective φ) :
    Module.Projective k[H] (asModule (ρ.comp φ)) := by
  let f : k[H] →+* k[G] := MonoidAlgebra.mapDomainRingHom k φ
  let _ : Module k[H] k[G] := f.toModule
  let _ : Module k[H] ρ.asModule := Module.compHom _ f
  have : IsScalarTower k[H] k[G] k[G] := ⟨fun r s t ↦ mul_assoc (f r) s t⟩
  have : IsScalarTower k[H] k[G] ρ.asModule := ⟨fun r s x ↦ mul_smul (f r) s x⟩
  have := φ.mapDomainRingHom_moduleProjective_of_injective (R := k) hφ
  have : Module.Projective k[H] ρ.asModule := .trans k[H] k[G] ρ.asModule
  -- Both `k[H]`-module structures on `V` act through `ρ.asAlgebraHom ∘ mapDomain φ`.
  let e : ρ.asModule ≃ₗ[k[H]] asModule (ρ.comp φ) :=
    { ρ.asModuleEquiv.toAddEquiv.trans (asModuleEquiv (ρ.comp φ)).symm.toAddEquiv with
      map_smul' := fun r x ↦ (asModuleEquiv (ρ.comp φ)).injective <| by
        -- `r` acts on `ρ.asModule` through `Module.compHom`, that is, as `f r`.
        change ρ.asModuleEquiv (f r • x) = _
        simp [asModuleEquiv_map_smul, f] }
  exact .of_equiv e

/-- **Restriction to a subgroup preserves projectivity.** If the `k[G]`-module of `ρ` is
projective, then so is the `k[H]`-module of its restriction to a subgroup `H`. -/
instance moduleProjective_asModule_comp_subtype (ρ : Representation k G V)
    [Module.Projective k[G] ρ.asModule] (S : Subgroup G) :
    Module.Projective k[S] (asModule (ρ.comp S.subtype)) :=
  ρ.moduleProjective_asModule_comp_of_injective S.subtype S.subtype_injective

end Restriction

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V)

section IdMemRangeNorm

variable [Fintype G] {ρ}

/-- **A norm decomposition of the identity gives a projection onto the invariants.** If
`∑ g, ρ g ∘ ψ ∘ ρ g⁻¹` is the identity of `V`, then `N ∘ ψ`, with `N = ∑ g, ρ g` the norm, is a
projection of `V` onto the invariants. When `#G` is invertible, `ψ = #G⁻¹ • id` recovers the
averaging projection. -/
theorem isProj_norm_comp {ψ : V →ₗ[k] V} (hψ : (linHom ρ ρ).norm ψ = LinearMap.id) :
    LinearMap.IsProj ρ.invariants (ρ.norm ∘ₗ ψ) where
  map_mem x := fun g ↦ self_norm_apply ρ g (ψ x)
  map_id x hx := by
    have hx' : ∀ g : G, ρ g⁻¹ x = x := fun g ↦ (mem_invariants ρ x).1 hx g⁻¹
    conv_rhs => rw [← LinearMap.id_apply (R := k) x, ← hψ, norm_linHom_apply]
    simp [Representation.norm, hx']

/-- **A norm decomposition of the identity kills the vectors of norm zero modulo the augmentation
submodule.** If the identity of `V` is a norm for the conjugation action, then the kernel of the
norm `∑ g, ρ g` is the augmentation submodule spanned by the `ρ g x - x`; that is, Tate cohomology
vanishes in degree `-1`. -/
theorem ker_norm_eq_coinvariantsKer_of_id_mem_range_norm_linHom
    (h : LinearMap.id ∈ LinearMap.range (linHom ρ ρ).norm) :
    LinearMap.ker ρ.norm = Coinvariants.ker ρ := by
  obtain ⟨ψ, hψ⟩ := h
  refine le_antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
  · -- `x = ∑ g, (ρ g (ψ (ρ g⁻¹ x)) - ψ (ρ g⁻¹ x)) + ψ (N x)` and `N x = 0`.
    have hx' : ∑ g : G, ψ (ρ g⁻¹ x) = 0 := by
      have he := Equiv.sum_comp (Equiv.inv G) fun g ↦ ρ g x
      simp only [Equiv.inv_apply] at he
      rw [← map_sum, he, ← LinearMap.sum_apply, ← Representation.norm, LinearMap.mem_ker.1 hx,
        map_zero]
    have hsum : x = ∑ g : G, (ρ g (ψ (ρ g⁻¹ x)) - ψ (ρ g⁻¹ x)) := by
      conv_lhs => rw [← LinearMap.id_apply (R := k) x, ← hψ, norm_linHom_apply]
      rw [Finset.sum_sub_distrib, hx', sub_zero]
    rw [hsum]
    exact Submodule.sum_mem _ fun g _ ↦ Coinvariants.sub_mem_ker g _
  · refine (Submodule.span_le.2 ?_) hx
    rintro _ ⟨⟨g, y⟩, rfl⟩
    simp

/-- If the identity of `V` is a norm for the conjugation action, then the norm map from the
coinvariants to the invariants is bijective: Tate cohomology vanishes in degrees `-1` and `0`. -/
theorem normCoinvariants_bijective_of_id_mem_range_norm_linHom
    (h : LinearMap.id ∈ LinearMap.range (linHom ρ ρ).norm) :
    Function.Bijective ρ.normCoinvariants := by
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · induction x using Coinvariants.induction_on with | h x => ?_
    induction y using Coinvariants.induction_on with | h y => ?_
    rw [Coinvariants.mk_eq_iff, ← ker_norm_eq_coinvariantsKer_of_id_mem_range_norm_linHom h,
      LinearMap.mem_ker, map_sub, sub_eq_zero]
    simpa using congrArg Subtype.val hxy
  · obtain ⟨ψ, hψ⟩ := h
    refine ⟨Coinvariants.mk ρ (ψ y), Subtype.ext ?_⟩
    simpa using (isProj_norm_comp hψ).map_id y y.property

/-- If the identity of `V` is a norm for the conjugation action, then the invariants are a direct
summand of `V`. -/
theorem isComplemented_invariants_of_id_mem_range_norm_linHom
    (h : LinearMap.id ∈ LinearMap.range (linHom ρ ρ).norm) :
    IsComplemented ρ.invariants := by
  obtain ⟨ψ, hψ⟩ := h
  exact ⟨_, (isProj_norm_comp hψ).isCompl⟩

/-- **Invariants commute with every scalar extension when the identity is a norm.** If the
identity of `V` is a norm for the conjugation action, then the comparison map
`A ⊗_k V^G → (A ⊗_k V)^G` is bijective for every commutative `k`-algebra `A`, flat or not. -/
theorem invariantsBaseChangeMap_bijective_of_id_mem_range_norm_linHom {A : Type*} [CommRing A]
    [Algebra k A] (h : LinearMap.id ∈ LinearMap.range (linHom ρ ρ).norm) :
    Function.Bijective (ρ.invariantsBaseChangeMap (A := A)) := by
  obtain ⟨ψ, hψ⟩ := h
  -- The scalar extension of `ψ` is a norm decomposition of the identity of `A ⊗_k V`, and the
  -- scalar extension of the projection `N ∘ ψ` is the corresponding projection.
  have hnorm : (baseChange A ρ).norm = ρ.norm.baseChange A := by
    simp only [Representation.norm, baseChange_apply]
    exact (map_sum (LinearMap.baseChangeHom k A V V) _ _).symm
  have hψA : (linHom (baseChange A ρ) (baseChange A ρ)).norm (ψ.baseChange A) =
      LinearMap.id := by
    have hg (g : G) : linHom (baseChange A ρ) (baseChange A ρ) g (ψ.baseChange A) =
        (linHom ρ ρ g ψ).baseChange A := by
      simp [linHom_apply, LinearMap.baseChange_comp]
    calc _ = ∑ g : G, (linHom ρ ρ g ψ).baseChange A := by
          rw [Representation.norm, LinearMap.sum_apply]
          exact Finset.sum_congr rfl fun g _ ↦ hg g
      _ = ((linHom ρ ρ).norm ψ).baseChange A := by
          rw [Representation.norm, LinearMap.sum_apply]
          exact (map_sum (LinearMap.baseChangeHom k A V V) _ _).symm
      _ = LinearMap.id := by rw [hψ, LinearMap.baseChange_id]
  have hA : LinearMap.IsProj (baseChange A ρ).invariants ((ρ.norm ∘ₗ ψ).baseChange A) := by
    rw [LinearMap.baseChange_comp, ← hnorm]
    exact isProj_norm_comp hψA
  have hmap : ⇑(ρ.invariantsBaseChangeMap (A := A)) =
      (isProj_norm_comp hψ).baseChangeEquiv hA :=
    funext fun x ↦ Subtype.ext <| by
      rw [coe_invariantsBaseChangeMap, LinearMap.IsProj.coe_baseChangeEquiv_apply,
        LinearMap.baseChange_eq_lTensor]
  rw [hmap]
  exact LinearEquiv.bijective _

end IdMemRangeNorm

section Projective

variable [Module.Projective k[G] ρ.asModule]

section Fintype

variable [Fintype G]

/-- **The vectors of norm zero of a projective representation are the augmentation submodule.**
If the `k[G]`-module of `ρ` is projective, then the kernel of the norm `∑ g, ρ g` is spanned by
the vectors `ρ g x - x`, over an arbitrary commutative ring `k`. -/
theorem ker_norm_eq_coinvariantsKer_of_projective :
    LinearMap.ker ρ.norm = Coinvariants.ker ρ :=
  ker_norm_eq_coinvariantsKer_of_id_mem_range_norm_linHom
    (id_mem_range_norm_linHom_of_projective ρ)

/-- **The norm identifies the coinvariants and the invariants of a projective representation.** If
the `k[G]`-module of `ρ` is projective, then the norm `∑ g, ρ g` induces an isomorphism
`V_G ≃ V^G`, over an arbitrary commutative ring `k`. -/
noncomputable def normCoinvariantsEquiv : ρ.Coinvariants ≃ₗ[k] ρ.invariants :=
  LinearEquiv.ofBijective ρ.normCoinvariants
    (normCoinvariants_bijective_of_id_mem_range_norm_linHom
      (id_mem_range_norm_linHom_of_projective ρ))

@[simp]
theorem toLinearMap_normCoinvariantsEquiv :
    (ρ.normCoinvariantsEquiv : ρ.Coinvariants →ₗ[k] ρ.invariants) = ρ.normCoinvariants :=
  (rfl)

@[simp]
theorem normCoinvariantsEquiv_apply (x : ρ.Coinvariants) :
    ρ.normCoinvariantsEquiv x = ρ.normCoinvariants x :=
  (rfl)

end Fintype

variable [Finite G]

/-- **The invariants of a projective representation are a direct summand.** -/
theorem isComplemented_invariants_of_projective : IsComplemented ρ.invariants :=
  let _ := Fintype.ofFinite G
  isComplemented_invariants_of_id_mem_range_norm_linHom (id_mem_range_norm_linHom_of_projective ρ)

/-- **Invariants of a projective representation commute with every scalar extension.** If the
`k[G]`-module of `ρ` is projective, then the comparison map `A ⊗_k V^G → (A ⊗_k V)^G` is bijective
for every commutative `k`-algebra `A`, flat or not. -/
theorem invariantsBaseChangeMap_bijective_of_projective {A : Type*} [CommRing A] [Algebra k A] :
    Function.Bijective (ρ.invariantsBaseChangeMap (A := A)) :=
  let _ := Fintype.ofFinite G
  invariantsBaseChangeMap_bijective_of_id_mem_range_norm_linHom
    (id_mem_range_norm_linHom_of_projective ρ)

/-- **The invariants of a projective representation are a projective `k`-module**, being a direct
summand of `V`, which is projective over `k` because `k[G]` is free over `k`. -/
instance moduleProjective_invariants_of_projective : Module.Projective k ρ.invariants := by
  have : Module.Projective k ρ.asModule := .trans k k[G] ρ.asModule
  have : Module.Projective k V := .of_equiv ρ.asModuleEquiv
  obtain ⟨q, hq⟩ := isComplemented_invariants_of_projective ρ
  exact .of_split ρ.invariants.subtype (Submodule.projectionOnto _ _ hq)
    (LinearMap.ext (Submodule.projectionOnto_apply_left hq))

/-- **The coinvariants of a projective representation are a projective `k`-module**, being
isomorphic to the invariants through the norm. -/
instance moduleProjective_coinvariants_of_projective : Module.Projective k ρ.Coinvariants :=
  let _ := Fintype.ofFinite G
  .of_equiv ρ.normCoinvariantsEquiv.symm

/-- **The invariants of a finite projective representation are a finitely generated `k`-module**,
being a direct summand of `V`. -/
instance moduleFinite_invariants_of_projective [Module.Finite k V] :
    Module.Finite k ρ.invariants := by
  obtain ⟨q, hq⟩ := isComplemented_invariants_of_projective ρ
  exact .of_surjective _ (Submodule.projectionOnto_surjective hq)

/-- **The relative norm of a projective representation is onto the invariants.** If the
`k[G]`-module of `ρ` is projective and `H ≤ G`, then every invariant vector is the relative norm
`∑_{q ∈ G ⧸ H} ρ q` of an `H`-invariant vector. -/
theorem relNormInvariants_surjective_of_projective (H : Subgroup G) [Fintype (G ⧸ H)] :
    Function.Surjective (relNormInvariants ρ H) := by
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite H
  intro y
  obtain ⟨x, hx⟩ : (y : V) ∈ LinearMap.range ρ.norm := by
    rw [range_norm_eq_invariants_of_projective]
    exact y.property
  refine ⟨⟨Representation.norm (ρ.comp H.subtype) x,
    fun h ↦ self_norm_apply (ρ.comp H.subtype) h x⟩, Subtype.ext ?_⟩
  rw [coe_relNormInvariants, ← hx]
  -- `convert` identifies the given instance of `Fintype (G ⧸ H)` with the one used there.
  convert relNorm_norm_apply (H := H) x using 3

end Projective

end Representation
