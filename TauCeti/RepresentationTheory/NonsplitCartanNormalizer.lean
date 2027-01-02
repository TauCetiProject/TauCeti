/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.LinearAlgebra.GeneralLinearGroup.NonsplitCartan
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonSplitTorus.Normalizer
public import TauCeti.RepresentationTheory.AsGroupHom
import TauCeti.Algebra.Algebra.Subalgebra.Normalizer
import TauCeti.LinearAlgebra.GeneralLinearGroup.Basic
import TauCeti.RingTheory.Adjoin.Unit

/-!
# Representations with image in the normalizer of a nonsplit Cartan subgroup

Let `ρ` be a representation of a group `G` on a vector space `V` of dimension two over a field
`k`. Its image **lies in the normalizer of a nonsplit Cartan subgroup**
(`Representation.ImageInNonsplitCartanNormalizer`) when some nonsplit Cartan subalgebra `C` of
`End_k V`, a subalgebra which is a field of dimension two over `k`, is normalized by every
operator `ρ g`. The definition chooses no basis of `V`. For the mod `p` representation of an
elliptic curve over `ℚ` this is the image condition of the nonsplit Cartan case of Serre's
uniformity problem.

Over a finite field `k` with `q` elements the condition has the following equivalent forms.

* The image normalizes the units of a nonsplit Cartan subalgebra, the nonsplit Cartan subgroup
  (`Representation.imageInNonsplitCartanNormalizer_iff_range_le_normalizer_units`).
* The image normalizes a cyclic subgroup of `GL_k(V)` of order `q² - 1`
  (`Representation.imageInNonsplitCartanNormalizer_iff_exists_orderOf`): an automorphism of that
  order generates a nonsplit Cartan subalgebra, and conversely the nonsplit Cartan subgroup is
  cyclic of that order.
* For any quadratic extension `E` of `k`, there is an identification `V ≃ E` under which every
  `ρ g` becomes a map `v ↦ c τ(v)` with `c ∈ Eˣ` and `τ ∈ Gal(E/k)`
  (`Representation.imageInNonsplitCartanNormalizer_iff_exists_linearEquiv`), and equivalently a
  basis of `V` in which every `ρ g` has its matrix in the normalizer of the non-split torus
  `TauCeti.GL2NonSplitTorus k E`
  (`Representation.imageInNonsplitCartanNormalizer_iff_exists_basis`).
  So the condition is the usual one "in a basis", and does not depend on the basis.

The action of the normalizer of the multiplications by `E` on `E` itself satisfies the condition
(`Representation.imageInNonsplitCartanNormalizer_normalizer_lmulUnitsRange`).

## Main definitions

* `Representation.ImageInNonsplitCartanNormalizer`: the image of `ρ` normalizes a nonsplit Cartan
  subalgebra of `End_k V`.

## References

* J.-P. Serre, *Propriétés galoisiennes des points d'ordre fini des courbes elliptiques*, Invent.
  Math. **15** (1972), §2.
* P. Lemos, *Serre's uniformity conjecture for elliptic curves with rational cyclic isogenies*,
  Trans. Amer. Math. Soc. **371** (2019), §2.
-/

public section

open Module

namespace Representation

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

variable (ρ : Representation k G V) in
/-- **The image of a representation lies in the normalizer of a nonsplit Cartan subgroup**: some
nonsplit Cartan subalgebra `C` of `End_k V`, a subalgebra which is a field of dimension two over
`k`, is normalized by every operator `ρ g`. The units of `C` form the nonsplit Cartan subgroup.
This is the standard condition when `finrank k V = 2`, as assumed by the characterizations below;
the definition itself imposes no condition on `V`. -/
def ImageInNonsplitCartanNormalizer : Prop :=
  ∃ C : Subalgebra k (Module.End k V), C.IsNonsplitCartan ∧
    ∀ g : G, ∀ c ∈ C, ρ g * c * ρ g⁻¹ ∈ C

variable {ρ : Representation k G V}

/-- The image of `ρ` lies in the normalizer of a nonsplit Cartan subgroup exactly when some
nonsplit Cartan subalgebra `C` of `End_k V` is normalized by every operator `ρ g`. This states the
definition. -/
theorem imageInNonsplitCartanNormalizer_iff :
    ρ.ImageInNonsplitCartanNormalizer ↔ ∃ C : Subalgebra k (Module.End k V), C.IsNonsplitCartan ∧
      ∀ g : G, ∀ c ∈ C, ρ g * c * ρ g⁻¹ ∈ C :=
  Iff.rfl

/-- A nonsplit Cartan subalgebra normalized by every operator `ρ g` witnesses that the image of `ρ`
lies in the normalizer of a nonsplit Cartan subgroup. -/
theorem ImageInNonsplitCartanNormalizer.of_isNonsplitCartan {C : Subalgebra k (Module.End k V)}
    (hC : C.IsNonsplitCartan) (h : ∀ g : G, ∀ c ∈ C, ρ g * c * ρ g⁻¹ ∈ C) :
    ρ.ImageInNonsplitCartanNormalizer :=
  imageInNonsplitCartanNormalizer_iff.mpr ⟨C, hC, h⟩

/-- The image of `ρ` lies in the normalizer of a nonsplit Cartan subgroup exactly when it
normalizes the units of a nonsplit Cartan subalgebra. -/
theorem imageInNonsplitCartanNormalizer_iff_range_le_normalizer_units :
    ρ.ImageInNonsplitCartanNormalizer ↔ ∃ C : Subalgebra k (Module.End k V), C.IsNonsplitCartan ∧
      ρ.asGroupHom.range ≤ Subgroup.normalizer (C.toSubmonoid.units : Set (Module.End k V)ˣ) := by
  refine exists_congr fun C ↦ and_congr_right fun hC ↦ ?_
  have := hC.finiteDimensional
  have h (g : G) : ((ρ.asGroupHom g)⁻¹ : (Module.End k V)ˣ) = ρ g⁻¹ := by
    rw [← map_inv, asGroupHom_apply]
  constructor
  · rintro hρ _ ⟨g, rfl⟩
    rw [Subalgebra.mem_normalizer_units_iff hC.isField, h, asGroupHom_apply]
    exact hρ g
  · intro hρ g
    have := (Subalgebra.mem_normalizer_units_iff hC.isField).mp (hρ ⟨g, rfl⟩)
    rwa [h, asGroupHom_apply] at this

/-- **Normalizing a nonsplit Cartan subgroup is normalizing a cyclic subgroup of order `q² - 1`.**
Over a field with `q` elements and in dimension two, the image of `ρ` lies in the normalizer of a
nonsplit Cartan subgroup exactly when it normalizes the cyclic subgroup generated by an
automorphism of `V` of order `q² - 1`. -/
theorem imageInNonsplitCartanNormalizer_iff_exists_orderOf [Finite k] (hV : finrank k V = 2) :
    ρ.ImageInNonsplitCartanNormalizer ↔ ∃ u : (Module.End k V)ˣ,
      orderOf u = Nat.card k ^ 2 - 1 ∧
        ρ.asGroupHom.range ≤ Subgroup.normalizer (Subgroup.zpowers u : Set (Module.End k V)ˣ) := by
  rw [imageInNonsplitCartanNormalizer_iff_range_le_normalizer_units]
  constructor
  · rintro ⟨C, hC, h⟩
    obtain ⟨u, hu, hz⟩ := hC.exists_orderOf_eq_and_zpowers_eq
    exact ⟨u, hu, hz ▸ h⟩
  · rintro ⟨u, hu, h⟩
    have : FiniteDimensional k V := Module.finite_of_finrank_eq_succ hV
    have hC := Subalgebra.isNonsplitCartan_adjoin_singleton_of_orderOf_eq hV hu
    refine ⟨_, hC, ?_⟩
    have hu' : u ∈ (Algebra.adjoin k {(u : Module.End k V)}).toSubmonoid.units :=
      (Submonoid.mem_units_iff _ _).mpr
        ⟨Algebra.self_mem_adjoin_singleton k _, Units.inv_mem_adjoin u (IsIntegral.of_finite k _)⟩
    rwa [← hC.zpowers_eq_units hu' hu]

/-- **A nonsplit Cartan normalizer is a group of maps `v ↦ c τ(v)`.** Over a finite field `k`
and in dimension two, let `E` be a quadratic extension of `k`. The image of `ρ` lies in the
normalizer of a nonsplit Cartan subgroup exactly when, for some identification `e : V ≃ E`, every
operator `ρ g` becomes an element of the normalizer of the multiplications by `Eˣ`, that is a map
`v ↦ c τ(v)` with `c ∈ Eˣ` and `τ ∈ Gal(E/k)` (`TauCeti.mem_normalizer_lmulUnitsRange_iff`). -/
theorem imageInNonsplitCartanNormalizer_iff_exists_linearEquiv [Finite k] (hV : finrank k V = 2)
    (E : Type*) [Field E] [Algebra k E] [Algebra.IsQuadraticExtension k E] :
    ρ.ImageInNonsplitCartanNormalizer ↔ ∃ e : V ≃ₗ[k] E,
      ρ.asGroupHom.range.map (LinearMap.GeneralLinearGroup.congrLinearEquiv e).toMonoidHom ≤
        Subgroup.normalizer
          (TauCeti.lmulUnitsRange k E : Set (LinearMap.GeneralLinearGroup k E)) := by
  rw [imageInNonsplitCartanNormalizer_iff_range_le_normalizer_units]
  constructor
  · rintro ⟨C, hC, h⟩
    obtain ⟨e, he⟩ := hC.exists_linearEquiv E hV
    refine ⟨e, ?_⟩
    rw [← TauCeti.units_range_lmul k E, ← he, ← Subalgebra.map_units_congrLinearEquiv,
      ← Subgroup.map_equiv_normalizer_eq]
    exact Subgroup.map_mono h
  · rintro ⟨e, h⟩
    let C := (Algebra.lmul k E).range.map
      (e.symm.conjAlgEquiv k : Module.End k E →ₐ[k] Module.End k V)
    have hC : C.IsNonsplitCartan := (Subalgebra.isNonsplitCartan_range_lmul k E).map e.symm
    have hCe : C.map (e.conjAlgEquiv k : Module.End k V →ₐ[k] Module.End k E) =
        (Algebra.lmul k E).range := by
      rw [Subalgebra.map_map, ← LinearEquiv.symm_conjAlgEquiv, AlgEquiv.comp_symm,
        Subalgebra.map_id]
    refine ⟨C, hC, ?_⟩
    rw [← Subgroup.map_le_map_iff_of_injective
      (f := (LinearMap.GeneralLinearGroup.congrLinearEquiv e).toMonoidHom)
      (LinearMap.GeneralLinearGroup.congrLinearEquiv e).injective,
      Subgroup.map_equiv_normalizer_eq, Subalgebra.map_units_congrLinearEquiv, hCe,
      TauCeti.units_range_lmul]
    exact h

/-- **A nonsplit Cartan normalizer in a basis.** Over a finite field `k` and in dimension two, let
`E` be a quadratic extension of `k`. The image of `ρ` lies in the normalizer of a nonsplit Cartan
subgroup exactly when, in some basis of `V`, the matrix of every operator `ρ g` lies in the
normalizer of the non-split torus `TauCeti.GL2NonSplitTorus k E` of `GL₂(k)`. -/
theorem imageInNonsplitCartanNormalizer_iff_exists_basis [Finite k] (hV : finrank k V = 2)
    (E : Type*) [Field E] [Algebra k E] [Algebra.IsQuadraticExtension k E] :
    ρ.ImageInNonsplitCartanNormalizer ↔ ∃ b : Module.Basis (Fin 2) k V, ∀ g : G,
      ρ.matrixHom b g ∈
        Subgroup.normalizer (TauCeti.GL2NonSplitTorus k E : Set (GL (Fin 2) k)) := by
  have hρ (b : Module.Basis (Fin 2) k V) (g : G) :
      ρ.matrixHom b g = (Matrix.GeneralLinearGroup.toLin' b).symm (ρ.asGroupHom g) := by
    refine (MulEquiv.eq_symm_apply _).mpr (Units.ext (LinearMap.ext fun v ↦ ?_))
    rw [← LinearMap.GeneralLinearGroup.coe_toLinearEquiv, Matrix.GeneralLinearGroup.toLin'_apply,
      coe_matrixHom, LinearMap.toMatrix_mulVec_repr, Fintype.linearCombination_apply, b.sum_repr,
      asGroupHom_apply]
  simp only [hρ]
  rw [imageInNonsplitCartanNormalizer_iff_exists_linearEquiv hV E]
  constructor
  · rintro ⟨e, h⟩
    exact ⟨_, fun g ↦ (TauCeti.GL2NonSplitTorus.toLin'_symm_map_mem_normalizer_iff e _).mpr
      (h ⟨_, ⟨g, rfl⟩, rfl⟩)⟩
  · rintro ⟨b, h⟩
    -- the identification of `V` with `E` sending `b` to the basis of the non-split torus
    let e := b.equiv (TauCeti.nonSplitTorusBasis k E) (_root_.Equiv.refl _)
    have hb : (TauCeti.nonSplitTorusBasis k E).map e.symm = b := by
      rw [Module.Basis.equiv_symm, Module.Basis.map_equiv, Equiv.symm_symm,
        Module.Basis.reindex_refl]
    refine ⟨e, ?_⟩
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    exact (TauCeti.GL2NonSplitTorus.toLin'_symm_map_mem_normalizer_iff e _).mp (hb ▸ h g)

variable (k) in
/-- **The normalizer of `Eˣ` satisfies the nonsplit Cartan condition.** For a quadratic extension
`E` of `k`, the normalizer in `GL_k(E)` of the multiplications by `Eˣ`, the group of maps
`v ↦ c τ(v)` with `c ∈ Eˣ` and `τ ∈ Gal(E/k)`, acting on `E`, has image in the normalizer of a
nonsplit Cartan subgroup: the algebra of multiplications by `E`. -/
theorem imageInNonsplitCartanNormalizer_normalizer_lmulUnitsRange (E : Type*) [Field E]
    [Algebra k E] [Algebra.IsQuadraticExtension k E] :
    ImageInNonsplitCartanNormalizer (k := k) (V := E)
      ((Units.coeHom (Module.End k E)).comp
        (Subgroup.normalizer (TauCeti.lmulUnitsRange k E :
          Set (LinearMap.GeneralLinearGroup k E))).subtype) := by
  refine imageInNonsplitCartanNormalizer_iff_range_le_normalizer_units.mpr
    ⟨_, Subalgebra.isNonsplitCartan_range_lmul k E, ?_⟩
  rw [TauCeti.units_range_lmul]
  rintro _ ⟨g, rfl⟩
  convert g.property using 1
  exact Units.ext (asGroupHom_apply _ g)

end Representation
