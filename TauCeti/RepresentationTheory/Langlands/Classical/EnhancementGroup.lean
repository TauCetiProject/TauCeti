/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.GroupTheory.WildInertialParameter.EnhancementGroup.Restriction
public import TauCeti.RepresentationTheory.Langlands.Classical.Action
import Mathlib.Algebra.Ring.Action.ConjAct
import TauCeti.RepresentationTheory.Subrepresentation.Eigenvector

/-!
# Enhancement groups for classical groups

Let `H` be a complex classical group with an action `α` of a group `W`, for instance the L-group
`H ⋊[α] W` of a quasi-split classical group over a local field, and let `ψ : D →* H ⋊[α] W` be a
homomorphism, for instance a Langlands parameter. The results need only the following properties.
The group `H` is topologically embedded in the units of a complex topological algebra all of whose
elements are algebraic over `ℂ`, for instance a finite-dimensional one, and `α` is a fixed-inverted
action (`MonoidHom.IsFixedInvertedAction`): up to components, `H` is the group of units fixed by
some endomorphisms and inverted by some anti-endomorphisms of the algebra, and each element of `W`
acts through an endomorphism or the inverse of an anti-endomorphism. This file proves that the
enhancement group `S_ψ` has exponent dividing two. So `S_ψ` is commutative and every irreducible
enhancement of `ψ` is one-dimensional. If `W` has trivial centre and `ψ` takes values in the twisted
centralizer of a wild inertial parameter `ρ`, the restriction of the enhancement to the wild
enhancement group `S_ρ` is again irreducible.

The usual proof decomposes the standard representation under `ψ` into isotypic parts and writes the
centralizer of `ψ` through general linear, orthogonal and symplectic groups, whose component groups
are elementary abelian `2`-groups. The proof here avoids the decomposition. An element `h` of `H`
commutes with `(x, w)` exactly when `x * α w h * x⁻¹ = h`, which says that an endomorphism of the
algebra fixes `h`, or that an anti-endomorphism inverts it. So the centralizer of `ψ` in `H` is
again a group of fixed and inverted units up to components, and the square of each of its elements
lies in the identity component by
`Subgroup.IsFixedInvertedUnitsUpToComponent.sq_mem_ambientConnectedComponentOfOne`.

The topology on `H ⋊[α] W` is any group topology for which the inclusion of `H` is continuous. The
product topology, available with `open scoped SemidirectProduct`, is one if `α` is jointly
continuous (`SemidirectProduct.isTopologicalGroup_of_continuous_action`).

## Main results

* `MonoidHom.IsFixedInvertedAction.isFixedInvertedUnitsUpToComponent_map_comap_centralizer`:
  centralizers in `H` of subsets of `H ⋊[α] W` are groups of fixed and inverted units up to
  components.
* `MonoidHom.IsFixedInvertedAction.sq_mem_connectedComponentOfOne`: the square of an element of the
  centralizer in `H` of a subset of `H ⋊[α] W` lies in the identity component of the centralizer.
* `MonoidHom.IsFixedInvertedAction.enhancementGroup_sq_eq_one`: every element of `S_ψ` has square
  one.
* `MonoidHom.IsFixedInvertedAction.finrank_enhancement_eq_one`: irreducible enhancements are lines.
* `MonoidHom.IsFixedInvertedAction.isIrreducible_restrictEnhancement`: their restrictions to wild
  enhancement groups are irreducible.

## References

* R. Kurinczuk, D. Skodlerack, S. Stevens, *Endo-parameters for p-adic classical groups*,
  Invent. Math. 223 (2021), §§1.20–1.21, for the statements.
-/

public section

open SemidirectProduct TauCeti Topology

namespace MonoidHom.IsFixedInvertedAction

variable {A H W D : Type*} [Ring A] [Algebra ℂ A] [TopologicalSpace A] [ContinuousMul A]
  [Group H] [Group W] [Group D] {ι : H →* Aˣ} {α : W →* MulAut H}

/-- Let `α` be a fixed-inverted action on `H`, embedded by `ι` in the units of `A`. For a set
`S` of elements of `H ⋊[α] W`, the image in the units of `A` of the group of elements of `H` that
commute with `S` is a group of fixed and inverted units up to components. -/
theorem isFixedInvertedUnitsUpToComponent_map_comap_centralizer (hα : ι.IsFixedInvertedAction α)
    (hι : Function.Injective ι) (S : Set (H ⋊[α] W)) :
    (((Subgroup.centralizer S).comap SemidirectProduct.inl).map
      ι).IsFixedInvertedUnitsUpToComponent := by
  -- An element `h` commutes with `s = (x, w)` exactly when `x * α w h * x⁻¹ = h`.
  have hcomm (h : H) (s : H ⋊[α] W) :
      s * SemidirectProduct.inl h = SemidirectProduct.inl h * s ↔
        s.left * α s.right h * s.left⁻¹ = h := by
    simp [SemidirectProduct.ext_iff, mul_inv_eq_iff_eq_mul]
  set C := (Subgroup.centralizer S).comap (SemidirectProduct.inl : H →* H ⋊[α] W)
  obtain ⟨Φ, Ψ, hΦ, hΨ⟩ :=
    Subgroup.isFixedInvertedUnitsUpToComponent_iff.mp hα.isFixedInvertedUnitsUpToComponent_range
  have hιΦ (h : H) := mem_fixedInvertedUnits.mp (hΦ ⟨h, rfl⟩ : ι h ∈ fixedInvertedUnits Φ Ψ)
  -- Impose all the equations satisfied by the elements of `C`.
  let Φ' : Set (A →ₐ[ℂ] A) := {φ | ∀ h ∈ C, φ (ι h) = ι h}
  let Ψ' : Set (A →ₐ[ℂ] Aᵐᵒᵖ) := {ψ | ∀ h ∈ C, ψ (ι h) = MulOpposite.op (↑(ι h)⁻¹ : A)}
  -- They include the equations of `H`.
  have hle : fixedInvertedUnits Φ' Ψ' ≤ fixedInvertedUnits Φ Ψ :=
    fixedInvertedUnits_anti (fun φ hφ h _ ↦ (hιΦ h).1 φ hφ) (fun ψ hψ h _ ↦ (hιΦ h).2 ψ hψ)
  refine Subgroup.isFixedInvertedUnitsUpToComponent_iff.mpr ⟨Φ', Ψ', ?_, fun u hu ↦ ?_⟩
  · rintro _ ⟨h, hh, rfl⟩
    exact mem_fixedInvertedUnits.mpr ⟨fun φ hφ ↦ hφ h hh, fun ψ hψ ↦ hψ h hh⟩
  have hu' := mem_fixedInvertedUnits.mp (Subgroup.ambientConnectedComponentOfOne_le _ hu)
  obtain ⟨h, rfl⟩ : u ∈ ι.range := hΨ <| Subgroup.le_ambientConnectedComponentOfOne
    ((Subgroup.ambientConnectedComponentOfOne_le _).trans hle) hu
  refine ⟨h, Subgroup.mem_centralizer_iff.mpr fun s hs ↦ (hcomm h s).mpr (hι (Units.ext ?_)), rfl⟩
  -- Commutation with `s` is one of the equations imposed.
  have hC' {h : H} (hh : h ∈ C) : s.left * α s.right h * s.left⁻¹ = h :=
    (hcomm h s).mp (Subgroup.mem_centralizer_iff.mp hh s hs)
  let c : A ≃ₐ[ℂ] A := MulSemiringAction.toAlgEquiv ℂ A (ConjAct.toConjAct (ι s.left))
  have hc (v : Aˣ) : c v = ↑(ι s.left * v * (ι s.left)⁻¹) := by
    simp [c, ConjAct.units_smul_def]
  rcases hα.exists_algHom_or s.right with ⟨φ, hφ⟩ | ⟨ψ, hψ⟩
  · have hcφ (h : H) : c.toAlgHom.comp φ (ι h) = ι (s.left * α s.right h * s.left⁻¹) := by
      simp [hφ, hc]
    exact (hcφ h).symm.trans <| hu'.1 _ fun h hh ↦ by rw [hcφ, hC' hh]
  · have hcψ (h : H) : c.op.toAlgHom.comp ψ (ι h) =
        MulOpposite.op (↑(ι (s.left * α s.right h * s.left⁻¹))⁻¹ : A) := by
      rw [map_mul, map_mul, map_inv, conj_inv, ← hc]
      simp [hψ]
    exact congrArg Units.val <| inv_injective <| Units.ext <| MulOpposite.op_injective <|
      (hcψ h).symm.trans <| hu'.2 _ fun h hh ↦ by rw [hcψ, hC' hh]

variable [ContinuousAdd A] [ContinuousSMul ℂ A] [Algebra.IsIntegral ℂ A] [TopologicalSpace H]
  [TopologicalSpace (H ⋊[α] W)] [IsTopologicalGroup (H ⋊[α] W)]

/-- **Squares in centralizers for classical groups.** Let `α` be a fixed-inverted action of `W`
on `H`, where `H` is topologically embedded in the units of a complex algebra all of whose elements
are algebraic over `ℂ`, and let `S` be a set of elements of `H ⋊[α] W`, for instance the image of a
homomorphism. The square of every element of the centralizer of `S` in `H` lies in the identity
component of the centralizer. -/
theorem sq_mem_connectedComponentOfOne (hα : ι.IsFixedInvertedAction α) (hι : IsEmbedding ι)
    (hinl : Continuous (SemidirectProduct.inl : H →* H ⋊[α] W)) (S : Set (H ⋊[α] W))
    (c : ↥(Subgroup.centralizer S ⊓ (rightHom : H ⋊[α] W →* W).ker)) :
    c ^ 2 ∈ Subgroup.connectedComponentOfOne
      ↥(Subgroup.centralizer S ⊓ (rightHom : H ⋊[α] W →* W).ker) := by
  obtain ⟨c, hc, hc'⟩ := c
  obtain ⟨h, rfl⟩ := (range_inl_eq_ker_rightHom (φ := α)).ge hc'
  set C := (Subgroup.centralizer S).comap (SemidirectProduct.inl : H →* H ⋊[α] W)
  -- Transport the identity component of `ι '' C` along `ι⁻¹` and the inclusion of `H`.
  have hsq := (hα.isFixedInvertedUnitsUpToComponent_map_comap_centralizer hι.injective
    S).sq_mem_ambientConnectedComponentOfOne ⟨h, hc, rfl⟩
  have hK : ((C.map ι).ambientConnectedComponentOfOne.comap ι).map SemidirectProduct.inl ≤
      Subgroup.centralizer S ⊓ (rightHom : H ⋊[α] W →* W).ker := by
    rintro _ ⟨h', hh', rfl⟩
    obtain ⟨h'', hh'', e⟩ := Subgroup.ambientConnectedComponentOfOne_le _ hh'
    exact ⟨hι.injective e ▸ hh'', by simp⟩
  have hconn : ConnectedSpace
      (((C.map ι).ambientConnectedComponentOfOne.comap ι).map
        (SemidirectProduct.inl : H →* H ⋊[α] W)) := by
    refine isConnected_iff_connectedSpace.mp ⟨⟨1, one_mem _⟩, ?_⟩
    rw [Subgroup.coe_map, Subgroup.coe_comap]
    refine IsPreconnected.image (hι.isInducing.isPreconnected_image.mp ?_) _ hinl.continuousOn
    rw [Set.image_preimage_eq_of_subset]
    · exact Subgroup.isPreconnected_ambientConnectedComponentOfOne _
    · exact (Subgroup.ambientConnectedComponentOfOne_le _).trans (Subgroup.map_le_range ι C)
  obtain ⟨x, hx, hxe⟩ := Subgroup.mem_ambientConnectedComponentOfOne.mp
    (Subgroup.le_ambientConnectedComponentOfOne hK
      ⟨h ^ 2, Subgroup.mem_comap.mpr (map_pow ι h 2 ▸ hsq), rfl⟩)
  convert hx
  ext1
  simpa using hxe.symm

/-- **Enhancement groups for classical groups have exponent two.** Every element of the enhancement
group of a homomorphism `ψ` to `H ⋊[α] W` has square one, if `α` is a fixed-inverted action and `H`
is topologically embedded in the units of a complex algebra all of whose elements are algebraic over
`ℂ`. -/
theorem enhancementGroup_sq_eq_one (hα : ι.IsFixedInvertedAction α) (hι : IsEmbedding ι)
    (hinl : Continuous (SemidirectProduct.inl : H →* H ⋊[α] W)) (ψ : D →* H ⋊[α] W)
    (g : ψ.EnhancementGroup rightHom) : g ^ 2 = 1 := by
  induction g using QuotientGroup.induction_on with
  | H c =>
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact ψ.connectedComponentOfOne_le_enhancementKernel rightHom
      (hα.sq_mem_connectedComponentOfOne hι hinl (Set.range ψ) c)

/-- For a fixed-inverted action on a group topologically embedded in the units of a complex
algebra all of whose elements are algebraic over `ℂ`, enhancement groups are commutative. -/
theorem isMulCommutative_enhancementGroup (hα : ι.IsFixedInvertedAction α) (hι : IsEmbedding ι)
    (hinl : Continuous (SemidirectProduct.inl : H →* H ⋊[α] W)) (ψ : D →* H ⋊[α] W) :
    IsMulCommutative (ψ.EnhancementGroup rightHom) :=
  ⟨⟨fun a b ↦ Commute.of_orderOf_dvd_two (fun g ↦ orderOf_dvd_of_pow_eq_one
    (hα.enhancementGroup_sq_eq_one hι hinl ψ g)) a b⟩⟩

/-- **Enhancements for classical groups are one-dimensional.** For a fixed-inverted action on a
group topologically embedded in the units of a complex algebra all of whose elements are algebraic
over `ℂ`, every irreducible representation of an enhancement group, over any field, is a line. -/
theorem finrank_enhancement_eq_one (hα : ι.IsFixedInvertedAction α) (hι : IsEmbedding ι)
    (hinl : Continuous (SemidirectProduct.inl : H →* H ⋊[α] W)) {ψ : D →* H ⋊[α] W}
    {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {χ : Representation k (ψ.EnhancementGroup rightHom) V}
    (hχ : χ.IsIrreducible) : Module.finrank k V = 1 :=
  hχ.finrank_eq_one_of_sq_eq_one (hα.enhancementGroup_sq_eq_one hι hinl ψ)

/-- **Restricted enhancements for classical groups are irreducible.** Let `W`, with trivial centre,
act by a fixed-inverted action on a group topologically embedded in the units of a complex
algebra all of whose elements are algebraic over `ℂ`. The restriction to the wild enhancement group
`S_ρ` of an irreducible enhancement of a parameter `ψ` with values in the twisted centralizer of `ρ`
is irreducible. By `MonoidHom.IsFixedInvertedAction.finrank_enhancement_eq_one` it is a line. -/
theorem isIrreducible_restrictEnhancement (hα : ι.IsFixedInvertedAction α) (hι : IsEmbedding ι)
    (hinl : Continuous (SemidirectProduct.inl : H →* H ⋊[α] W)) {P : Subgroup W} [P.Normal]
    (ρ : WildInertialParameter (rightHom : H ⋊[α] W →* W) P.subtype)
    (hW : Subgroup.center W = ⊥) {ψ : D →* H ⋊[α] W}
    (hψ : ψ.range ≤ ρ.toMonoidHom.twistedCentralizer rightHom) {k : Type*} [Field k]
    (χ : Rep k (ψ.EnhancementGroup rightHom)) (hχ : χ.ρ.IsIrreducible) :
    ((ρ.restrictEnhancement hW hψ k).obj χ).ρ.IsIrreducible :=
  -- The restricted representation has the same underlying space as `χ`, by definition.
  Representation.isIrreducible_of_finrank_eq_one _ (hα.finrank_enhancement_eq_one hι hinl hχ)

end MonoidHom.IsFixedInvertedAction
