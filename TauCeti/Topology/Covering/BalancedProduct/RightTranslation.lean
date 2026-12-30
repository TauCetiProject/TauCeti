/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ProperAction.Basic
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import TauCeti.Topology.Covering.BalancedProduct.Basic

import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.Order.Filter.Ultrafilter
import TauCeti.Topology.Algebra.ProperAction.Basic

/-!
# The balanced product `G ×_K Z` of a group with a space acted on by a subgroup

Let `K` be a subgroup of a group `G` and let `K` act on a space `Z`. Regard `G` as a `K`-space
under right translation, `h • g = g h⁻¹` (`Subgroup.RightTranslation K`). The balanced product
`G ×_K Z` is then `TauCeti.BalancedProduct K (Subgroup.RightTranslation K) Z`, the quotient of
`G × Z` by the diagonal action

`h • (g, z) = (g h⁻¹, h • z)`,

that is, by the relation `(g, z) ∼ (g h, h⁻¹ • z)`. Write `[g, z]` for the class of `(g, z)`, so
that `[g h, z] = [g, h • z]` (`TauCeti.BalancedProduct.mk_toRightTranslation_mul`). The group `G`
acts on `G ×_K Z` by `k • [g, z] = [k g, z]`, freely when `K` acts freely on `Z`, and three maps
leave it:

* the projection `[g, z] ↦ g K` onto the homogeneous space `G ⧸ K`, the projection
  `TauCeti.BalancedProduct.proj` induced by the invariant map `g ↦ g K`
  (`Subgroup.RightTranslation.quotientMk_smul`); it is `G`-equivariant;
* for a `K`-equivariant map `ι : Z → M` into a `G`-space, the map `[g, z] ↦ g • ι z`
  (`TauCeti.BalancedProduct.liftRightTranslation`), the unique `G`-equivariant map sending
  `[1, z]` to `ι z`;
* for a `K`-invariant map `h` on `Z`, the map `[g, z] ↦ h z`, the projection onto `Z ⧸ K`
  followed by the descent `TauCeti.MulAction.orbitRelQuotientLift` of `h`: it is the unique
  `G`-invariant map sending `[1, z]` to `h z`
  (`TauCeti.BalancedProduct.eq_orbitRelQuotientLift_comp_orbitProj`);
* the projection `[g, z] ↦ [z]` onto the orbit space `Z ⧸ K`, the case of the projection
  `TauCeti.BalancedProduct.orbitProj` of any balanced product onto the orbit space of its second
  factor. It is `G`-invariant and its fibres are exactly the `G`-orbits, so that the orbit space
  of `G` on `G ×_K Z` is `Z ⧸ K`
  (`TauCeti.BalancedProduct.orbitRelQuotientEquivRightTranslation`), homeomorphically for the
  quotient topologies (`TauCeti.BalancedProduct.orbitRelQuotientHomeomorphRightTranslation`).

For a point `z₀` of `Z` fixed by `K`, the zero section `g K ↦ [g, z₀]`
(`TauCeti.BalancedProduct.zeroSectionRightTranslation`) is a `G`-equivariant section of the
projection onto `G ⧸ K`, whose image is the `G`-orbit of `[1, z₀]`.

For a topological group `G`, right translation by `K` is continuous, and it is proper when `K` is
closed: it is the restriction of Mathlib's proper action of `Gᵐᵒᵖ` on `G` along the closed
embedding `h ↦ op h⁻¹`. The action of `G` on `G ×_K Z` is continuous when `K` acts on `Z` by
homeomorphisms, and **proper when `K` acts properly on `Z`**, with no closedness assumption on
`K`. Together with freeness this is what the quotient manifold theorem needs to make
`(G ×_K Z) ⧸ G` a manifold, diffeomorphic to `Z ⧸ K`. The smooth structure of `G ×_K Z` for a
Lie group `G` is in `TauCeti.Geometry.Lie.Subgroup.BalancedProduct`.

## Main definitions

* `Subgroup.RightTranslation K`: the group `G` as a `K`-space under `h • g = g h⁻¹`.
* `TauCeti.BalancedProduct.liftRightTranslation`: the map `[g, z] ↦ g • ι z`.
* `TauCeti.BalancedProduct.zeroSectionRightTranslation`: the zero section `g K ↦ [g, z₀]` at a
  `K`-fixed point `z₀`.
* `TauCeti.BalancedProduct.liftProjRightTranslation`: the map `[g, z] ↦ (g • ι z, g K)` to
  `M × G ⧸ K`.

## Main results

* `TauCeti.BalancedProduct.mk_toRightTranslation_eq_mk_toRightTranslation_iff`: when two classes
  agree.
* `TauCeti.BalancedProduct.eq_orbitRelQuotientLift_comp_orbitProj`,
  `TauCeti.BalancedProduct.comp_quotientMk_of_smul_invariant`: a `G`-invariant map on `G ×_K Z`
  is determined by its values `H [1, z]` on the fibre over `1`.
* `TauCeti.BalancedProduct.stabilizer_mk_toRightTranslation`: the stabilizer of `[g, z]` in `G`
  is `g K_z g⁻¹`, which is `K_z` when `G` is commutative
  (`TauCeti.BalancedProduct.stabilizer_mk_toRightTranslation_of_isMulCommutative`).
* `TauCeti.BalancedProduct.orbitProj_eq_orbitProj_iff`,
  `TauCeti.BalancedProduct.orbitRelQuotientEquivRightTranslation`: the fibres of the projection
  onto `Z ⧸ K` are the `G`-orbits.
* `TauCeti.BalancedProduct.orbitRelQuotientHomeomorphRightTranslation`: for topological `G` and
  `Z`, the orbit space of `G` on `G ×_K Z` is homeomorphic to `Z ⧸ K`.
* `TauCeti.BalancedProduct.proj_zeroSectionRightTranslation`,
  `TauCeti.BalancedProduct.range_zeroSectionRightTranslation`: the zero section is a section of
  the projection onto `G ⧸ K`, with image the `G`-orbit of `[1, z₀]`.
* `TauCeti.BalancedProduct.eq_liftRightTranslation`,
  `TauCeti.BalancedProduct.liftEquivRightTranslation`: `G`-equivariant maps out of `G ×_K Z`
  correspond to `K`-equivariant maps out of `Z`.
* `TauCeti.BalancedProduct.liftProjRightTranslation_injective`,
  `TauCeti.BalancedProduct.mem_range_liftProjRightTranslation_iff`: for injective `ι`, the map
  `[g, z] ↦ (g • ι z, g K)` is a bijection onto the pairs `(m, g K)` with `g⁻¹ • m` in the image of
  `ι`.
* `TauCeti.BalancedProduct.stabilizer_eq_map_subtype_stabilizer`: if `[g, z] ↦ g • ι z` is
  injective on the classes `[g, z]` with `z ∈ W`, the stabilizer of `ι z` in `G` is that of `z` in
  `K` for `z ∈ W`.
* `TauCeti.BalancedProduct.isOpenQuotientMap_mk_toRightTranslation`: `(g, z) ↦ [g, z]` is an open
  quotient map, so `G ×_K V` is open for every open `V ⊆ Z`
  (`TauCeti.BalancedProduct.isOpen_setOf_exists_mk_toRightTranslation`).
* `TauCeti.BalancedProduct.isOpen_setOf_exists_mk_toRightTranslation_mem`,
  `TauCeti.BalancedProduct.exists_mk_toRightTranslation_smul_mem_iff`: the points `z` with some
  class `[g, z]` in a set of classes form a `K`-invariant subset of `Z`, open when the set is.
* `TauCeti.BalancedProduct.slice_of_openPartialHomeomorph`: a `G`-equivariant local homeomorphism
  from a neighbourhood of `p` to `G ×_K Z` sending `p` to `[1, 0]` gives the slice
  `z ↦ Ψ⁻¹ [1, z]` through `p`.
* `TauCeti.BalancedProduct.instContinuousSMulRightTranslation`,
  `TauCeti.BalancedProduct.instProperSMulRightTranslation`: `G` acts continuously on `G ×_K Z`,
  and properly when `K` acts properly on `Z`.
* `TauCeti.BalancedProduct.instT2SpaceRightTranslation`,
  `TauCeti.BalancedProduct.instSecondCountableTopologyRightTranslation`: `G ×_K Z` is Hausdorff
  for closed `K` and Hausdorff `Z`, and second countable when `G` and `Z` are.

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972,
  Section II.2 (twisted products `G ×_K A`).
-/

public section

/-! ### `G` as a `K`-space under right translation -/

namespace Subgroup

/-- The group `G` regarded as a space acted on by a subgroup `K` through right translation,
`h • g = g h⁻¹`. The balanced product of this `K`-space with a `K`-space `Z` is `G ×_K Z`. -/
@[expose] def RightTranslation {G : Type*} [Group G] (_K : Subgroup G) : Type _ := G

variable {G : Type*} [Group G] (K : Subgroup G)

/-- The identification of `G` with the `K`-space `Subgroup.RightTranslation K`. -/
@[expose] def toRightTranslation : G ≃ K.RightTranslation :=
  Equiv.refl _

namespace RightTranslation

variable {K}

instance : SMul K K.RightTranslation where
  smul h x := K.toRightTranslation ((K.toRightTranslation.symm x) * (h : G)⁻¹)

/-- An element `h` of `K` acts on `G` by right translation by `h⁻¹`. -/
@[simp]
theorem smul_toRightTranslation (h : K) (g : G) :
    h • K.toRightTranslation g = K.toRightTranslation (g * (h : G)⁻¹) :=
  (rfl)

@[simp]
theorem toRightTranslation_symm_smul (h : K) (x : K.RightTranslation) :
    K.toRightTranslation.symm (h • x) = K.toRightTranslation.symm x * (h : G)⁻¹ :=
  (rfl)

instance : Inhabited K.RightTranslation :=
  ⟨K.toRightTranslation 1⟩

/-- `K` acts on `G` by `h • g = g h⁻¹`. -/
instance : MulAction K K.RightTranslation where
  one_smul x := K.toRightTranslation.symm.injective (by simp)
  mul_smul h h' x := K.toRightTranslation.symm.injective (by simp [mul_assoc])

/-- Right translation is free. -/
instance : IsCancelSMul K K.RightTranslation where
  left_cancel' h _ _ hxy := smul_left_cancel h hxy
  right_cancel' h h' x hx := by
    have h1 := congrArg K.toRightTranslation.symm hx
    simp only [toRightTranslation_symm_smul, mul_right_inj, inv_inj] at h1
    exact Subtype.ext h1

variable (K) in
/-- The coset map `g ↦ g K`, read on the `K`-space `Subgroup.RightTranslation K`. -/
def quotientMk (x : K.RightTranslation) : G ⧸ K :=
  (K.toRightTranslation.symm x : G)

@[simp]
theorem quotientMk_toRightTranslation (g : G) :
    quotientMk K (K.toRightTranslation g) = (g : G ⧸ K) :=
  (rfl)

/-- The coset map `g ↦ g K` is invariant under right translation by `K`, so it induces the
projection `TauCeti.BalancedProduct.proj` of a balanced product onto `G ⧸ K`. -/
theorem quotientMk_smul (h : K) (x : K.RightTranslation) : quotientMk K (h • x) = quotientMk K x :=
  QuotientGroup.mk_mul_of_mem _ (inv_mem h.property)

section Topology

variable [TopologicalSpace G]

instance : TopologicalSpace K.RightTranslation := inferInstanceAs (TopologicalSpace G)

instance [T2Space G] : T2Space K.RightTranslation := inferInstanceAs (T2Space G)

instance [SecondCountableTopology G] : SecondCountableTopology K.RightTranslation :=
  inferInstanceAs (SecondCountableTopology G)

theorem continuous_toRightTranslation : Continuous K.toRightTranslation :=
  continuous_id

theorem continuous_toRightTranslation_symm : Continuous K.toRightTranslation.symm :=
  continuous_id

variable [IsTopologicalGroup G]

/-- Right translation is continuous. -/
instance : ContinuousSMul K K.RightTranslation where
  continuous_smul :=
    continuous_toRightTranslation.comp ((continuous_toRightTranslation_symm.comp
      continuous_snd).mul (continuous_subtypeVal.comp continuous_fst).inv)

/-- **Right translation by a closed subgroup is proper.** It is the restriction of Mathlib's
proper action of `Gᵐᵒᵖ` on `G` by right translation along the closed embedding `h ↦ op h⁻¹`. -/
instance [IsClosed (K : Set G)] : ProperSMul K K.RightTranslation :=
  letI : MulAction Gᵐᵒᵖ K.RightTranslation := inferInstanceAs (MulAction Gᵐᵒᵖ G)
  haveI : ProperSMul Gᵐᵒᵖ K.RightTranslation := inferInstanceAs (ProperSMul Gᵐᵒᵖ G)
  properSMul_of_isClosedEmbedding ((MulEquiv.inv' G).toMonoidHom.comp K.subtype)
    ((MulOpposite.opHomeomorph.isClosedEmbedding.comp (Homeomorph.inv G).isClosedEmbedding).comp
      ‹IsClosed (K : Set G)›.isClosedEmbedding_subtypeVal) fun _ _ ↦ rfl

end Topology

end RightTranslation

end Subgroup

namespace TauCeti.BalancedProduct

variable {G : Type*} [Group G] {K : Subgroup G} {Z : Type*} [MulAction K Z]

/-! ### Classes `[g, z]` -/

/-- Two classes `[g, z]` and `[g', z']` of `G ×_K Z` agree exactly when `g = g' h⁻¹` and
`z = h • z'` for some `h ∈ K`. -/
theorem mk_toRightTranslation_eq_mk_toRightTranslation_iff {g g' : G} {z z' : Z} :
    mk K (K.toRightTranslation g) z = mk K (K.toRightTranslation g') z' ↔
      ∃ h : K, g' * (h : G)⁻¹ = g ∧ h • z' = z := by
  simp [mk_eq_mk_iff]

/-- **The balancing relation** `[g h, z] = [g, h • z]` of `G ×_K Z`. -/
theorem mk_toRightTranslation_mul (g : G) (h : K) (z : Z) :
    mk K (K.toRightTranslation (g * h)) z = mk K (K.toRightTranslation g) (h • z) := by
  have h₁ := mk_smul_left (E := K.RightTranslation) h (K.toRightTranslation (g * h)) (h • z)
  rw [Subgroup.RightTranslation.smul_toRightTranslation, mul_inv_cancel_right, inv_smul_smul] at h₁
  exact h₁.symm

/-- The points `z` with some class `[g, z]` in a set `O` of classes form a `K`-invariant subset of
`Z`, since `[g, h • z] = [g h, z]`. -/
theorem exists_mk_toRightTranslation_smul_mem_iff {O : Set (BalancedProduct K K.RightTranslation Z)}
    (h : K) {z : Z} :
    (∃ g, mk K (K.toRightTranslation g) (h • z) ∈ O) ↔
      ∃ g, mk K (K.toRightTranslation g) z ∈ O := by
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨g * h, by rwa [mk_toRightTranslation_mul]⟩, fun ⟨g, hg⟩ ↦
    ⟨g * (h : G)⁻¹, ?_⟩⟩
  rwa [← mk_toRightTranslation_mul, inv_mul_cancel_right]

/-- The quotient class of `x : K.RightTranslation × Z` is the class `[g, z]` with `g` the
underlying element of `x.1` in `G`. -/
theorem quotientMk_eq_mk_toRightTranslation (x : K.RightTranslation × Z) :
    Quotient.mk (MulAction.orbitRel K (K.RightTranslation × Z)) x =
      mk K (K.toRightTranslation (K.toRightTranslation.symm x.1)) x.2 := by
  rw [Equiv.apply_symm_apply]

/-- Every point of `G ×_K Z` is a class `[g, z]`. -/
@[elab_as_elim]
theorem induction_on_toRightTranslation {p : BalancedProduct K K.RightTranslation Z → Prop}
    (y : BalancedProduct K K.RightTranslation Z)
    (h : ∀ g z, p (mk K (K.toRightTranslation g) z)) : p y := by
  induction y using Quotient.inductionOn with
  | h x => simpa using h (K.toRightTranslation.symm x.1) x.2

/-! ### The action of `G` -/

instance : SMul G (BalancedProduct K K.RightTranslation Z) where
  smul k := Quotient.map
    (fun x ↦ (K.toRightTranslation (k * K.toRightTranslation.symm x.1), x.2)) fun _ _ ⟨h, hh⟩ ↦
      ⟨h, by simp [← hh, mul_assoc]⟩

/-- An element `k` of `G` acts on `G ×_K Z` by `[g, z] ↦ [k g, z]`. -/
@[simp]
theorem smul_mk_toRightTranslation (k g : G) (z : Z) :
    k • mk K (K.toRightTranslation g) z = mk K (K.toRightTranslation (k * g)) z :=
  (rfl)

/-- `G` acts on `G ×_K Z` by left multiplication on the first factor. -/
instance : MulAction G (BalancedProduct K K.RightTranslation Z) where
  one_smul y := y.induction_on_toRightTranslation fun g z ↦ by simp
  mul_smul k k' y := y.induction_on_toRightTranslation fun g z ↦ by simp [mul_assoc]

/-- The inclusion `z ↦ [1, z]` of `Z` into `G ×_K Z` is `K`-equivariant. -/
theorem mk_toRightTranslation_one_smul (h : K) (z : Z) :
    mk K (K.toRightTranslation 1) (h • z) = (h : G) • mk K (K.toRightTranslation 1) z := by
  rw [smul_mk_toRightTranslation, mul_one, ← one_mul (h : G), mk_toRightTranslation_mul]

/-- For `Z = A × V`, the inclusion `v ↦ [1, 0, v]` of `V` into `G ×_K (A × V)` is
`K`-equivariant. -/
theorem mk_toRightTranslation_one_zero_smul {A V : Type*} [AddMonoid A] [DistribMulAction K A]
    [MulAction K V] (h : K) (v : V) :
    mk K (K.toRightTranslation 1) ((0 : A), h • v) =
      (h : G) • mk K (K.toRightTranslation 1) ((0 : A), v) := by
  rw [← mk_toRightTranslation_one_smul, Prod.smul_mk, smul_zero]

/-- **The action of `K` on `G ×_K Z` lifts to conjugation.** For `k ∈ K`, translating `[g, z]` by
`k` gives `[k g k⁻¹, k • z]`. -/
theorem val_smul_mk_toRightTranslation (k : K) (g : G) (z : Z) :
    (k : G) • mk K (K.toRightTranslation g) z =
      mk K (K.toRightTranslation ((k : G) * g * (k : G)⁻¹)) (k • z) := by
  rw [smul_mk_toRightTranslation, mk_smul_right, Subgroup.RightTranslation.smul_toRightTranslation]
  simp [mul_assoc]

/-- **`G` acts freely on `G ×_K Z` when `K` acts freely on `Z`.** If `k • [g, z] = [g, z]`, then
`k g = g h⁻¹` and `h • z = z` for some `h ∈ K`, so `h = 1` and `k = 1`. -/
instance [IsCancelSMul K Z] : IsCancelSMul G (BalancedProduct K K.RightTranslation Z) where
  left_cancel' k _ _ hxy := smul_left_cancel k hxy
  right_cancel' k k' y hy := by
    induction y using induction_on_toRightTranslation with
    | h g z =>
      rw [smul_mk_toRightTranslation, smul_mk_toRightTranslation,
        mk_toRightTranslation_eq_mk_toRightTranslation_iff] at hy
      obtain ⟨h, hg, hz⟩ := hy
      obtain rfl : h = 1 := IsCancelSMul.right_cancel' h 1 z (by simp [hz])
      -- Now `k g = k' g`, so `k = k'`.
      simpa using hg.symm

open _root_.MulAction in
/-- **Stabilizers in `G ×_K Z`.** The stabilizer of `[g, z]` in `G` is the conjugate by `g` of the
stabilizer of `z` in `K`: `G_[g, z] = g K_z g⁻¹`. -/
theorem stabilizer_mk_toRightTranslation (g : G) (z : Z) :
    stabilizer G (mk K (K.toRightTranslation g) z) =
      ((stabilizer K z).map K.subtype).map (MulAut.conj g).toMonoidHom := by
  have h1 : stabilizer G (mk K (K.toRightTranslation 1) z) = (stabilizer K z).map K.subtype := by
    ext h
    rw [mem_stabilizer_iff, smul_mk_toRightTranslation, mul_one,
      mk_toRightTranslation_eq_mk_toRightTranslation_iff]
    refine ⟨fun ⟨k, hk, hkz⟩ ↦ ⟨k⁻¹, ?_, ?_⟩, fun ⟨k, hk, hkh⟩ ↦ ⟨k⁻¹, ?_, ?_⟩⟩
    · rw [SetLike.mem_coe, mem_stabilizer_iff, inv_smul_eq_iff, hkz]
    · rw [← hk, one_mul, Subgroup.coe_subtype, Subgroup.coe_inv]
    · rw [← hkh, one_mul, Subgroup.coe_subtype, Subgroup.coe_inv, inv_inv]
    · rw [inv_smul_eq_iff, mem_stabilizer_iff.mp hk]
  rw [← h1, ← stabilizer_smul_eq_stabilizer_map_conj, smul_mk_toRightTranslation, mul_one]

open _root_.MulAction in
/-- **Stabilizers in `G ×_K Z` for a commutative group.** If `G` is commutative, conjugation is
trivial, so the stabilizer of `[g, z]` in `G` is the stabilizer `K_z` of `z` in `K`. -/
theorem stabilizer_mk_toRightTranslation_of_isMulCommutative [IsMulCommutative G] (g : G)
    (z : Z) :
    stabilizer G (mk K (K.toRightTranslation g) z) = (stabilizer K z).map K.subtype := by
  have hconj : (MulAut.conj g).toMonoidHom = MonoidHom.id G := by
    ext h
    simp [mul_comm' g h]
  rw [stabilizer_mk_toRightTranslation, hconj, Subgroup.map_id]

/-- A `K`-equivariant map of fibres induces a `G`-equivariant map `[g, z] ↦ [g, f z]` of
`G ×_K Z`. -/
@[simp]
theorem mapRight_smul_rightTranslation {Z' : Type*} [MulAction K Z'] (f : Z → Z')
    (hf : ∀ (h : K) z, f (h • z) = h • f z) (k : G) (y : BalancedProduct K K.RightTranslation Z) :
    mapRight f hf (k • y) = k • mapRight f hf y :=
  y.induction_on_toRightTranslation fun g z ↦ by simp

/-! ### The projection onto `G ⧸ K` -/

/-- The projection `[g, z] ↦ g K` of `G ×_K Z` onto `G ⧸ K` is `G`-equivariant. -/
@[simp]
theorem proj_smul_rightTranslation (k : G) (y : BalancedProduct K K.RightTranslation Z) :
    proj Z Subgroup.RightTranslation.quotientMk_smul (k • y) =
      k • proj Z Subgroup.RightTranslation.quotientMk_smul y :=
  y.induction_on_toRightTranslation fun g z ↦ by simp [proj_mk]

/-! ### The zero section -/

section ZeroSection

variable {z₀ : Z} (hz₀ : z₀ ∈ MulAction.fixedPoints K Z)

/-- The zero section `g K ↦ [g, z₀]` of the projection of `G ×_K Z` onto `G ⧸ K`, for a point
`z₀` of `Z` fixed by `K`. It is the orbit map `g ↦ g • [1, z₀]`, which descends to `G ⧸ K` because
`K` stabilizes `[1, z₀]`: `h • [1, z₀] = [1, h • z₀] = [1, z₀]` for `h ∈ K`. -/
def zeroSectionRightTranslation : G ⧸ K → BalancedProduct K K.RightTranslation Z :=
  MulAction.ofQuotientStabilizer G (mk K (K.toRightTranslation 1) z₀) ∘
    Subgroup.quotientMapOfLE fun h hh ↦ by
      simpa [hz₀ ⟨h, hh⟩] using (mk_toRightTranslation_one_smul ⟨h, hh⟩ z₀).symm

/-- The zero section sends `g K` to `[g, z₀]`. -/
@[simp]
theorem zeroSectionRightTranslation_mk (g : G) :
    zeroSectionRightTranslation hz₀ (g : G ⧸ K) = mk K (K.toRightTranslation g) z₀ := by
  simp [zeroSectionRightTranslation]

/-- The zero section is a section of the projection onto `G ⧸ K`. -/
@[simp]
theorem proj_zeroSectionRightTranslation (x : G ⧸ K) :
    proj Z Subgroup.RightTranslation.quotientMk_smul (zeroSectionRightTranslation hz₀ x) = x := by
  induction x using QuotientGroup.induction_on with
  | H g => simp [proj_mk]

/-- The zero section is `G`-equivariant. -/
@[simp]
theorem zeroSectionRightTranslation_smul (k : G) (x : G ⧸ K) :
    zeroSectionRightTranslation hz₀ (k • x) = k • zeroSectionRightTranslation hz₀ x := by
  induction x using QuotientGroup.induction_on with
  | H g => simp

/-- **The image of the zero section is the `G`-orbit of `[1, z₀]`.** -/
theorem range_zeroSectionRightTranslation :
    Set.range (zeroSectionRightTranslation hz₀) =
      MulAction.orbit G (mk K (K.toRightTranslation 1) z₀) := by
  rw [← QuotientGroup.mk_surjective.range_comp]
  exact congrArg Set.range (funext fun g ↦ by simp)

end ZeroSection

/-! ### The action map to a `G`-space -/

section Lift

variable {M : Type*} [MulAction G M] (ι : Z →ₑ[((↑) : K → G)] M)

/-- The map `[g, z] ↦ g • ι z` from `G ×_K Z` to a `G`-space `M`, for a `K`-equivariant map
`ι : Z → M`. It is the unique `G`-equivariant map sending `[1, z]` to `ι z`
(`TauCeti.BalancedProduct.eq_liftRightTranslation`). -/
def liftRightTranslation : BalancedProduct K K.RightTranslation Z → M :=
  Quotient.lift (fun x ↦ K.toRightTranslation.symm x.1 • ι x.2) fun _ _ ⟨h, hh⟩ ↦ by
    simp [← hh, map_smulₛₗ, mul_smul]

@[simp]
theorem liftRightTranslation_mk (g : G) (z : Z) :
    liftRightTranslation ι (mk K (K.toRightTranslation g) z) = g • ι z :=
  (rfl)

theorem liftRightTranslation_mk_one (z : Z) :
    liftRightTranslation ι (mk K (K.toRightTranslation 1) z) = ι z := by
  simp

/-- On representatives `(g, z)` of `G ×_K Z`, the action map is `(g, z) ↦ g • ι z`. -/
theorem liftRightTranslation_comp_quotientMk :
    liftRightTranslation ι ∘ Quotient.mk (MulAction.orbitRel K (K.RightTranslation × Z)) =
      fun x ↦ K.toRightTranslation.symm x.1 • ι x.2 :=
  funext fun x ↦ by
    rw [Function.comp_apply, quotientMk_eq_mk_toRightTranslation, liftRightTranslation_mk]

/-- The action map is `G`-equivariant. -/
@[simp]
theorem liftRightTranslation_smul (k : G) (y : BalancedProduct K K.RightTranslation Z) :
    liftRightTranslation ι (k • y) = k • liftRightTranslation ι y :=
  y.induction_on_toRightTranslation fun g z ↦ by simp [mul_smul]

/-- **The universal property of the balanced product.** A `G`-equivariant map from `G ×_K Z`
which sends `[1, z]` to `ι z` for every `z` is the action map `liftRightTranslation ι`. -/
theorem eq_liftRightTranslation {f : BalancedProduct K K.RightTranslation Z → M}
    (hf : ∀ (k : G) y, f (k • y) = k • f y) (hι : ∀ z, f (mk K (K.toRightTranslation 1) z) = ι z) :
    f = liftRightTranslation ι := by
  funext y
  induction y using induction_on_toRightTranslation with
  | h g z => rw [liftRightTranslation_mk, ← hι, ← hf, smul_mk_toRightTranslation, mul_one]

variable (K Z M) in
/-- **The universal property of the balanced product** as a bijection: `G`-equivariant maps
`G ×_K Z → M` correspond to `K`-equivariant maps `Z → M`, through
`TauCeti.BalancedProduct.liftRightTranslation` in one direction and restriction to `z ↦ [1, z]` in
the other. -/
def liftEquivRightTranslation :
    (Z →ₑ[((↑) : K → G)] M) ≃ (BalancedProduct K K.RightTranslation Z →[G] M) where
  toFun ι := ⟨liftRightTranslation ι, liftRightTranslation_smul ι⟩
  invFun f := ⟨fun z ↦ f (mk K (K.toRightTranslation 1) z), fun h z ↦ by
    rw [mk_toRightTranslation_one_smul, map_smul]⟩
  left_inv ι := by
    ext z
    exact liftRightTranslation_mk_one ι z
  right_inv f := by
    ext y
    exact congrFun (eq_liftRightTranslation _ (fun k y ↦ map_smul f k y) fun _ ↦ rfl).symm y

@[simp]
theorem liftEquivRightTranslation_apply_apply (y : BalancedProduct K K.RightTranslation Z) :
    liftEquivRightTranslation K Z M ι y = liftRightTranslation ι y :=
  (rfl)

@[simp]
theorem liftEquivRightTranslation_symm_apply_apply
    (f : BalancedProduct K K.RightTranslation Z →[G] M) (z : Z) :
    (liftEquivRightTranslation K Z M).symm f z = f (mk K (K.toRightTranslation 1) z) :=
  (rfl)

/-- The map `[g, z] ↦ (g • ι z, g K)` from `G ×_K Z` to `M × G ⧸ K`, which pairs the action map
`TauCeti.BalancedProduct.liftRightTranslation ι` with the projection onto `G ⧸ K`. It is
`G`-equivariant, injective when `ι` is
(`TauCeti.BalancedProduct.liftProjRightTranslation_injective`), and its image consists of the
pairs `(m, g K)` with `g⁻¹ • m` in the image of `ι`
(`TauCeti.BalancedProduct.mem_range_liftProjRightTranslation_iff`). -/
def liftProjRightTranslation (y : BalancedProduct K K.RightTranslation Z) : M × G ⧸ K :=
  (liftRightTranslation ι y, proj Z Subgroup.RightTranslation.quotientMk_smul y)

@[simp]
theorem fst_liftProjRightTranslation (y : BalancedProduct K K.RightTranslation Z) :
    (liftProjRightTranslation ι y).1 = liftRightTranslation ι y :=
  (rfl)

@[simp]
theorem snd_liftProjRightTranslation (y : BalancedProduct K K.RightTranslation Z) :
    (liftProjRightTranslation ι y).2 = proj Z Subgroup.RightTranslation.quotientMk_smul y :=
  (rfl)

@[simp]
theorem liftProjRightTranslation_mk (g : G) (z : Z) :
    liftProjRightTranslation ι (mk K (K.toRightTranslation g) z) = (g • ι z, (g : G ⧸ K)) := by
  rw [liftProjRightTranslation, liftRightTranslation_mk, proj_mk,
    Subgroup.RightTranslation.quotientMk_toRightTranslation]

/-- The map `[g, z] ↦ (g • ι z, g K)` is `G`-equivariant for the diagonal action on
`M × G ⧸ K`. -/
@[simp]
theorem liftProjRightTranslation_smul (k : G) (y : BalancedProduct K K.RightTranslation Z) :
    liftProjRightTranslation ι (k • y) = k • liftProjRightTranslation ι y :=
  Prod.ext (liftRightTranslation_smul ι k y) (proj_smul_rightTranslation k y)

/-- **The image of `[g, z] ↦ (g • ι z, g K)`.** A pair `(m, o)` of `M × G ⧸ K` lies in the image
exactly when `g⁻¹ • m` lies in the image of `ι`, for any representative `g` of `o`. -/
theorem mem_range_liftProjRightTranslation_iff {p : M × G ⧸ K} {g : G} (hg : (g : G ⧸ K) = p.2) :
    p ∈ Set.range (liftProjRightTranslation ι) ↔ g⁻¹ • p.1 ∈ Set.range ι := by
  constructor
  · rintro ⟨y, rfl⟩
    induction y using induction_on_toRightTranslation with
    | h g' z =>
      rw [liftProjRightTranslation_mk] at hg
      -- `g = g' h⁻¹` for the element `h = g⁻¹ g'` of `K`, so `g⁻¹ • g' • ι z = ι (h • z)`.
      have hK : g⁻¹ * g' ∈ K := QuotientGroup.eq.1 hg
      refine ⟨(⟨g⁻¹ * g', hK⟩ : K) • z, ?_⟩
      rw [map_smulₛₗ, liftProjRightTranslation_mk, smul_smul]
  · rintro ⟨z, hz⟩
    refine ⟨mk K (K.toRightTranslation g) z, ?_⟩
    rw [liftProjRightTranslation_mk, hz, smul_inv_smul, hg]

/-- **`[g, z] ↦ (g • ι z, g K)` is injective when `ι` is.** If `g K = g' K`, then `g' = g h` for
some `h ∈ K`, and `g • ι z = g h • ι z'` forces `z = h • z'`, so `[g', z'] = [g, h • z'] = [g, z]`.
-/
theorem liftProjRightTranslation_injective (hι : Function.Injective ι) :
    Function.Injective (liftProjRightTranslation ι) := by
  intro y y' hyy'
  induction y using induction_on_toRightTranslation with
  | h g z =>
  induction y' using induction_on_toRightTranslation with
  | h g' z' =>
    rw [liftProjRightTranslation_mk, liftProjRightTranslation_mk, Prod.mk.injEq] at hyy'
    obtain ⟨hm, ho⟩ := hyy'
    let h : K := ⟨g⁻¹ * g', QuotientGroup.eq.1 ho⟩
    have hg' : g' = g * h := by simp [h]
    have hz : z = h • z' := hι <| by
      rw [map_smulₛₗ, ← smul_left_cancel_iff g, hm, hg', mul_smul]
    rw [hg', mk_toRightTranslation_mul, hz]

open _root_.MulAction in
/-- **Stabilizers of points of a tube.** Let `ι : Z → M` be `K`-equivariant for a subgroup `K` of
`G`, and let the action map `[g, z] ↦ g • ι z` be injective on the classes `[g, z]` with `z ∈ W`,
as on the tube of the slice theorem. Then for `z ∈ W` the stabilizer of `ι z` in `G` is the
stabilizer of `z` in `K`. -/
theorem stabilizer_eq_map_subtype_stabilizer {W : Set Z}
    (hinj : Set.InjOn (liftRightTranslation ι)
      {y | ∃ g, ∃ z ∈ W, y = mk K (K.toRightTranslation g) z})
    {z : Z} (hz : z ∈ W) :
    stabilizer G (ι z) = (stabilizer K z).map K.subtype := by
  -- `ι z` is the image of `[1, z]`, and the action map is equivariant and injective on the
  -- `G`-orbit of `[1, z]`, so `ι z` has the stabilizer `1 K_z 1⁻¹` of `[1, z]`.
  rw [← liftRightTranslation_mk_one ι z, TauCeti.MulAction.stabilizer_eq_of_injOn _ hinj
    (fun g ↦ ⟨g, z, hz, by rw [smul_mk_toRightTranslation, mul_one]⟩)
    (fun g ↦ liftRightTranslation_smul ι g _), stabilizer_mk_toRightTranslation]
  ext h
  simp

end Lift

/-! ### Invariant maps -/

/-- **A `G`-invariant map on `G ×_K Z` is determined by the fibre over `1`.** On representatives
`(g, z)`, a `G`-invariant map `H` on `G ×_K Z` is `(g, z) ↦ H [1, z]`. -/
theorem comp_quotientMk_of_smul_invariant {β : Type*}
    {H : BalancedProduct K K.RightTranslation Z → β} (hH : ∀ (g : G) y, H (g • y) = H y) :
    H ∘ Quotient.mk (MulAction.orbitRel K (K.RightTranslation × Z)) =
      (fun z ↦ H (mk K (K.toRightTranslation 1) z)) ∘ Prod.snd := by
  funext x
  rw [Function.comp_apply, quotientMk_eq_mk_toRightTranslation, Function.comp_apply,
    ← hH (K.toRightTranslation.symm x.1) (mk K (K.toRightTranslation 1) x.2),
    smul_mk_toRightTranslation, mul_one]

/-- **The universal property of the balanced product for invariant maps.** Let `h` be a
`K`-invariant map on `Z`. A `G`-invariant map on `G ×_K Z` which sends `[1, z]` to `h z` for every
`z` is `[g, z] ↦ h z`: the projection `TauCeti.BalancedProduct.orbitProj` onto `Z ⧸ K` followed by
the descent `TauCeti.MulAction.orbitRelQuotientLift` of `h`. -/
theorem eq_orbitRelQuotientLift_comp_orbitProj {β : Type*} {h : Z → β}
    (hh : ∀ (k : K) (z : Z), h (k • z) = h z) {f : BalancedProduct K K.RightTranslation Z → β}
    (hf : ∀ (k : G) y, f (k • y) = f y) (hfh : ∀ z, f (mk K (K.toRightTranslation 1) z) = h z) :
    f = MulAction.orbitRelQuotientLift h hh ∘ orbitProj := by
  funext y
  induction y using induction_on_toRightTranslation with
  | h g z =>
    rw [Function.comp_apply, orbitProj_mk, MulAction.orbitRelQuotientLift_mk, ← hfh,
      ← hf g (mk K (K.toRightTranslation 1) z), smul_mk_toRightTranslation, mul_one]

/-! ### The projection onto `Z ⧸ K` -/

/-- The projection onto `Z ⧸ K` is constant on the orbits of `G`. -/
@[simp]
theorem orbitProj_smul (k : G) (y : BalancedProduct K K.RightTranslation Z) :
    orbitProj (k • y) = orbitProj y :=
  y.induction_on_toRightTranslation fun g z ↦ by simp

/-- **The fibres of the projection onto `Z ⧸ K` are the orbits of `G`.** Two points of `G ×_K Z`
have the same image in `Z ⧸ K` exactly when they lie in the same `G`-orbit. -/
theorem orbitProj_eq_orbitProj_iff {y y' : BalancedProduct K K.RightTranslation Z} :
    orbitProj y = orbitProj y' ↔ ∃ k : G, k • y = y' := by
  induction y using induction_on_toRightTranslation with
  | h g z =>
  induction y' using induction_on_toRightTranslation with
  | h g' z' =>
    rw [orbitProj_mk, orbitProj_mk]
    constructor
    · intro hq
      obtain ⟨h, hz⟩ := Quotient.exact hq
      exact ⟨g' * (h : G)⁻¹ * g⁻¹, by simp [← hz, ← mk_toRightTranslation_mul]⟩
    · rintro ⟨k, hk⟩
      rw [smul_mk_toRightTranslation] at hk
      obtain ⟨h, -, hz⟩ := mk_toRightTranslation_eq_mk_toRightTranslation_iff.1 hk.symm
      exact Quotient.sound ⟨h⁻¹, by rw [← hz]; exact inv_smul_smul h z⟩

variable (K Z) in
/-- **The orbit space of `G` on `G ×_K Z` is `Z ⧸ K`**: the projection `[g, z] ↦ [z]` induces a
bijection from the `G`-orbits, with inverse `[z] ↦ G • [1, z]`. -/
def orbitRelQuotientEquivRightTranslation :
    MulAction.orbitRel.Quotient G (BalancedProduct K K.RightTranslation Z) ≃
      MulAction.orbitRel.Quotient K Z where
  toFun := Quotient.lift orbitProj fun _ _ hyy' ↦ (orbitProj_eq_orbitProj_iff.2 hyy').symm
  invFun := Quotient.map (mk K (K.toRightTranslation 1)) fun _ _ ⟨h, hh⟩ ↦
    ⟨h, by rw [← hh, mk_toRightTranslation_one_smul]⟩
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h y =>
      induction y using induction_on_toRightTranslation with
      | h g z =>
        rw [Quotient.lift_mk, orbitProj_mk]
        exact Quotient.sound ⟨g⁻¹, by simp⟩
  right_inv q := by
    induction q using Quotient.inductionOn with
    | h z => exact orbitProj_mk (K.toRightTranslation 1) z

@[simp]
theorem orbitRelQuotientEquivRightTranslation_mk (y : BalancedProduct K K.RightTranslation Z) :
    orbitRelQuotientEquivRightTranslation K Z (Quotient.mk _ y) = orbitProj y :=
  (rfl)

@[simp]
theorem orbitRelQuotientEquivRightTranslation_symm_mk (z : Z) :
    (orbitRelQuotientEquivRightTranslation K Z).symm (Quotient.mk _ z) =
      Quotient.mk _ (mk K (K.toRightTranslation 1) z) :=
  (rfl)

section OrbitSpace

variable [TopologicalSpace G] [TopologicalSpace Z]

variable (K Z) in
/-- **The orbit space of `G` on `G ×_K Z` is homeomorphic to `Z ⧸ K`**, by `G • [g, z] ↦ [z]`, with
inverse `[z] ↦ G • [1, z]`. This is `TauCeti.BalancedProduct.orbitRelQuotientEquivRightTranslation`
as a homeomorphism of the quotient topologies. -/
def orbitRelQuotientHomeomorphRightTranslation :
    MulAction.orbitRel.Quotient G (BalancedProduct K K.RightTranslation Z) ≃ₜ
      MulAction.orbitRel.Quotient K Z where
  toEquiv := orbitRelQuotientEquivRightTranslation K Z
  continuous_toFun := continuous_orbitProj.quotient_lift _
  -- On representatives the inverse is `z ↦ G • [1, z]`.
  continuous_invFun := isQuotientMap_quotient_mk'.continuous_iff.2 <|
    (continuous_quotient_mk'.comp <| continuous_mk.comp <| continuous_const.prodMk continuous_id)
      |>.congr fun z ↦ (orbitRelQuotientEquivRightTranslation_symm_mk z).symm

@[simp]
theorem orbitRelQuotientHomeomorphRightTranslation_toEquiv :
    (orbitRelQuotientHomeomorphRightTranslation K Z).toEquiv =
      orbitRelQuotientEquivRightTranslation K Z :=
  (rfl)

@[simp]
theorem orbitRelQuotientHomeomorphRightTranslation_mk
    (y : BalancedProduct K K.RightTranslation Z) :
    orbitRelQuotientHomeomorphRightTranslation K Z (Quotient.mk _ y) = orbitProj y :=
  (rfl)

@[simp]
theorem orbitRelQuotientHomeomorphRightTranslation_symm_mk (z : Z) :
    (orbitRelQuotientHomeomorphRightTranslation K Z).symm (Quotient.mk _ z) =
      Quotient.mk _ (mk K (K.toRightTranslation 1) z) :=
  (rfl)

end OrbitSpace

/-! ### Continuity and properness of the action of `G` -/

section Topology

open Filter Topology

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace Z]

/-- The map `(g, z) ↦ [g, z]` from `G × Z` onto `G ×_K Z` is an open quotient map when `K` acts
on `Z` by homeomorphisms. -/
theorem isOpenQuotientMap_mk_toRightTranslation [ContinuousConstSMul K Z] :
    IsOpenQuotientMap fun p : G × Z ↦ mk K (K.toRightTranslation p.1) p.2 :=
  MulAction.isOpenQuotientMap_quotientMk.comp
    (({ toEquiv := K.toRightTranslation
        continuous_toFun := Subgroup.RightTranslation.continuous_toRightTranslation
        continuous_invFun := Subgroup.RightTranslation.continuous_toRightTranslation_symm } :
      G ≃ₜ K.RightTranslation).prodCongr (Homeomorph.refl Z)).isOpenQuotientMap

/-- The classes `[g, z]` with `z` in an open set `V` form an open subset `G ×_K V` of `G ×_K Z`,
when `K` acts on `Z` by homeomorphisms. -/
theorem isOpen_setOf_exists_mk_toRightTranslation [ContinuousConstSMul K Z] {V : Set Z}
    (hV : IsOpen V) :
    IsOpen {y : BalancedProduct K K.RightTranslation Z |
      ∃ g, ∃ z ∈ V, y = mk K (K.toRightTranslation g) z} := by
  have h := (isOpenQuotientMap_mk_toRightTranslation (K := K) (Z := Z)).isOpenMap _
    (isOpen_univ.prod hV)
  convert h using 1
  ext y
  simp [eq_comm]

omit [IsTopologicalGroup G] in
/-- The points `z` with some class `[g, z]` in an open set `O` of `G ×_K Z` form an open subset of
`Z`. -/
theorem isOpen_setOf_exists_mk_toRightTranslation_mem
    {O : Set (BalancedProduct K K.RightTranslation Z)} (hO : IsOpen O) :
    IsOpen {z : Z | ∃ g, mk K (K.toRightTranslation g) z ∈ O} := by
  simp only [Set.ofPred_exists]
  exact isOpen_iUnion fun g ↦ hO.preimage (continuous_mk.comp (continuous_const.prodMk
    continuous_id))

/-- **An equivariant chart onto `G ×_K Z` gives a slice.** An equivariant local homeomorphism `Ψ`
from a neighbourhood of `p` in a `G`-space `X` to `G ×_K Z`, with `Ψ p = [1, 0]`, gives the slice
`s z = Ψ⁻¹ [1, z]` through `p`: every point near `p` is moved by `G` to `s z` with `z` near `0`. -/
theorem slice_of_openPartialHomeomorph [ContinuousConstSMul K Z] [Zero Z] {X : Type*}
    [TopologicalSpace X] [MulAction G X]
    (Ψ : OpenPartialHomeomorph X (BalancedProduct K K.RightTranslation Z)) {p : X}
    (hp : p ∈ Ψ.source) (hΨp : Ψ p = mk K (K.toRightTranslation 1) 0)
    (hΨ : ∀ g : G, ∀ x ∈ Ψ.source, g • x ∈ Ψ.source ∧ Ψ (g • x) = g • Ψ x) :
    ContinuousAt (fun z ↦ Ψ.symm (mk K (K.toRightTranslation 1) z)) 0 ∧
      Ψ.symm (mk K (K.toRightTranslation 1) 0) = p ∧
      (∀ᶠ z in 𝓝 0, mk K (K.toRightTranslation 1) z ∈ Ψ.target) ∧
      ∀ W ∈ 𝓝 (0 : Z), ∀ᶠ y in 𝓝 p, ∃ g : G, ∃ z ∈ W,
        g • y = Ψ.symm (mk K (K.toRightTranslation 1) z) := by
  have hc : Continuous (mk K (K.toRightTranslation 1) : Z → _) :=
    continuous_mk.comp (continuous_const.prodMk continuous_id)
  have h0 : mk K (K.toRightTranslation 1) (0 : Z) ∈ Ψ.target :=
    hΨp ▸ Ψ.map_source hp
  refine ⟨(Ψ.continuousAt_symm h0).comp hc.continuousAt, hΨp ▸ Ψ.left_inv hp,
    hc.continuousAt.eventually_mem (Ψ.open_target.mem_nhds h0), fun W hW ↦ ?_⟩
  have h1 := (isOpenQuotientMap_mk_toRightTranslation (K := K)
    (Z := Z)).isOpenMap.image_mem_nhds (x := (1, 0)) (continuous_snd.continuousAt hW)
  rw [← hΨp] at h1
  filter_upwards [(Ψ.continuousAt hp).eventually_mem h1, Ψ.open_source.mem_nhds hp]
    with y ⟨⟨g, z⟩, hzW, hy⟩ hyΨ
  have hgy : Ψ (g⁻¹ • y) = mk K (K.toRightTranslation 1) z := by
    rw [(hΨ g⁻¹ y hyΨ).2, ← hy, smul_mk_toRightTranslation, inv_mul_cancel]
  exact ⟨g⁻¹, z, hzW, hgy ▸ (Ψ.left_inv (hΨ g⁻¹ y hyΨ).1).symm⟩

/-- **`G` acts continuously on `G ×_K Z`** when `K` acts on `Z` by homeomorphisms. -/
instance instContinuousSMulRightTranslation [ContinuousConstSMul K Z] :
    ContinuousSMul G (BalancedProduct K K.RightTranslation Z) where
  continuous_smul := by
    have hρ := isOpenQuotientMap_mk_toRightTranslation (K := K) (Z := Z)
    rw [← (IsOpenQuotientMap.id.prodMap hρ).continuous_comp_iff]
    -- On representatives the action is left multiplication on the first factor.
    have hcomp : (fun p : G × BalancedProduct K K.RightTranslation Z ↦ p.1 • p.2) ∘
        Prod.map id (fun p : G × Z ↦ mk K (K.toRightTranslation p.1) p.2) =
        (fun p : G × Z ↦ mk K (K.toRightTranslation p.1) p.2) ∘
          fun p : G × (G × Z) ↦ (p.1 * p.2.1, p.2.2) :=
      funext fun _ ↦ smul_mk_toRightTranslation _ _ _
    rw [hcomp]
    exact hρ.continuous.comp (by fun_prop)

/-- **`G` acts properly on `G ×_K Z` when `K` acts properly on `Z`.** No closedness of `K` in
`G` is needed. -/
instance instProperSMulRightTranslation [ProperSMul K Z] :
    ProperSMul G (BalancedProduct K K.RightTranslation Z) := by
  -- Suppose that along an ultrafilter `(k • [g, z], [g, z])` converges to `([g₁, z₁], [g₂, z₂])`.
  -- Lifting the ultrafilter along the open quotient map `(g, z) ↦ [g, z]`, we may assume that
  -- `(g, z) → (g₂, z₂)` and that `(k g h⁻¹, h • z) → (g₁, z₁)` for labels `h ∈ K`. Properness of
  -- `K` on `Z` makes `h` converge to some `h₀` with `h₀ • z₂ = z₁`, and then
  -- `k = (k g h⁻¹) h g⁻¹` converges to `g₁ h₀ g₂⁻¹`.
  have hρ := isOpenQuotientMap_mk_toRightTranslation (K := K) (Z := Z)
  refine properSMul_iff_continuousSMul_ultrafilter_tendsto.2 ⟨inferInstance, fun 𝒰 y₁ y₂ h𝒰 ↦ ?_⟩
  obtain ⟨⟨g₁, z₁⟩, rfl⟩ := hρ.surjective y₁
  obtain ⟨⟨g₂, z₂⟩, rfl⟩ := hρ.surjective y₂
  -- A point `(k, (g, z), h)` records `k • [g, z] = [k g h⁻¹, h • z]`.
  let Φ : G × (G × Z) × K → (G × Z) × (G × Z) :=
    fun v ↦ ((v.1 * v.2.1.1 * (v.2.2 : G)⁻¹, v.2.2 • v.2.1.2), v.2.1)
  obtain ⟨𝒱, h𝒱, rfl⟩ := 𝒰.exists_le_map_eq
    (f := fun v : G × (G × Z) × K ↦ (v.1, mk K (K.toRightTranslation v.2.1.1) v.2.1.2))
    (l := comap Φ (𝓝 ((g₁, z₁), (g₂, z₂)))) (by
      intro s hs
      obtain ⟨t, ht, hts⟩ := mem_comap.1 hs
      obtain ⟨U₁, hU₁, U₂, hU₂, hU⟩ := mem_nhds_prod_iff.1 ht
      refine 𝒰.mem_of_superset (h𝒰 (prod_mem_nhds (hρ.isOpenMap.image_mem_nhds hU₁)
        (hρ.isOpenMap.image_mem_nhds hU₂))) ?_
      rintro ⟨k, -⟩ ⟨⟨q, hq, hqy⟩, ⟨p, hp, rfl⟩⟩
      obtain ⟨h, hg, hz⟩ := mk_toRightTranslation_eq_mk_toRightTranslation_iff.1
        (hqy.trans (smul_mk_toRightTranslation _ _ _))
      refine ⟨(k, p, h), hts (hU ⟨?_, hp⟩), rfl⟩
      simpa [Φ, hg, hz] using hq)
  have hΦ : Tendsto Φ 𝒱 (𝓝 ((g₁, z₁), (g₂, z₂))) := tendsto_iff_comap.2 h𝒱
  -- Properness of `K` on `Z` makes the labels `h` converge.
  have hK : Tendsto (fun p : K × Z ↦ (p.1 • p.2, p.2)) (𝒱.map fun v ↦ (v.2.2, v.2.1.2))
      (𝓝 (z₁, z₂)) := by
    rw [Ultrafilter.coe_map, tendsto_map'_iff]
    exact ((continuous_snd.prodMap continuous_snd).tendsto _).comp hΦ
  obtain ⟨h₀, hh₀, hh⟩ := (properSMul_iff_continuousSMul_ultrafilter_tendsto.1 ‹_›).2 _ _ _ hK
  rw [Ultrafilter.coe_map, tendsto_map'_iff] at hh
  refine ⟨g₁ * h₀ * g₂⁻¹, ?_, ?_⟩
  · simp [← hh₀, ← mk_toRightTranslation_mul]
  · rw [Ultrafilter.coe_map, tendsto_map'_iff]
    have h₁ : Tendsto (fun v : G × (G × Z) × K ↦ v.1 * v.2.1.1 * (v.2.2 : G)⁻¹) 𝒱 (𝓝 g₁) :=
      ((continuous_fst.comp continuous_fst).tendsto _).comp hΦ
    have h₂ : Tendsto (fun v : G × (G × Z) × K ↦ v.2.1.1) 𝒱 (𝓝 g₂) :=
      ((continuous_fst.comp continuous_snd).tendsto _).comp hΦ
    have h₃ : Tendsto (fun v : G × (G × Z) × K ↦ (v.2.2 : G)) 𝒱 (𝓝 (h₀ : G)) :=
      (continuous_subtypeVal.tendsto _).comp hh
    convert (h₁.mul h₃).mul h₂.inv using 1
    funext v
    simp [mul_assoc]

/-- **`G ×_K Z` is Hausdorff** when `K` is closed and acts continuously on a Hausdorff space `Z`:
it is the orbit space of the proper diagonal action of `K` on `G × Z`. -/
instance instT2SpaceRightTranslation [IsClosed (K : Set G)] [ContinuousSMul K Z] [T2Space Z] :
    T2Space (BalancedProduct K K.RightTranslation Z) :=
  t2Space_quotient_mulAction_of_properSMul

/-- **`G ×_K Z` is second countable** when `G` and `Z` are and `K` acts on `Z` by
homeomorphisms: it is the image of `G × Z` under an open quotient map. -/
instance instSecondCountableTopologyRightTranslation [SecondCountableTopology G]
    [SecondCountableTopology Z] [ContinuousConstSMul K Z] :
    SecondCountableTopology (BalancedProduct K K.RightTranslation Z) :=
  ContinuousConstSMul.secondCountableTopology

end Topology

end TauCeti.BalancedProduct
