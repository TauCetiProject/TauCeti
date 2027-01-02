/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Norm.Units
public import Mathlib.FieldTheory.Normal.Basic
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Norm groups under algebra isomorphisms

An algebra isomorphism preserves the norm group of units (`AlgEquiv.normGroup_eq`).
More generally, compatible ring isomorphisms of the base rings and the algebras identify
their norm groups (`RingEquiv.normGroup_eq_comap_of_equiv_equiv`). If an `R`-algebra `S` is
isomorphic to `R` itself, that isomorphism is the norm, on elements (`AlgEquiv.norm_eq_apply`)
and on units (`AlgEquiv.normUnits_eq_map`).

For a tower `L/F/K` with `F/K` normal, the norm `N_{L/F}` is equivariant for `Aut(L/K)`: the
norm of `σ x` is the restriction of `σ` to `F` applied to the norm of `x`, on elements and on
units. Dually, for a tower `M/L/K` with `M/K` normal, the norm `N_{M/L}` carries the lift to `M`
of an automorphism of `L/K` to that automorphism, again on elements and on units. The proofs use
Mathlib's `Algebra.norm_eq_of_equiv_equiv`.

Compatible isomorphisms also intertwine the norms on units (`RingEquiv.normUnits_unitsMap`,
`AlgEquiv.normUnits_unitsMap`). So the composite of the norm with a homomorphism `o` on the units of
the base ring is invariant under an automorphism of the algebra that extends one of the base ring
preserving `o` (`RingEquiv.comp_normUnits_comp_unitsMap`), in particular under every automorphism
over the base ring (`AlgEquiv.comp_normUnits_comp_unitsMap`). The norm to the trivial intermediate
field `⊥` is surjective exactly when the norm to the base field is
(`TauCeti.norm_bot_surjective_iff`). If the norm from `L` to a field `F` is surjective, so is the
norm to `F` from every field between `F` and `L` (`TauCeti.norm_surjective_of_isScalarTower`,
`TauCeti.norm_surjective_of_lift`).
-/

public section

namespace TauCeti

/-- **The norm on units under compatible ring isomorphisms.** If ring isomorphisms `e₁ : K₁ ≃+* K₂`
and `e₂ : L₁ ≃+* L₂` intertwine the algebra maps, they intertwine the norms on units. -/
theorem _root_.RingEquiv.normUnits_unitsMap {K₁ L₁ K₂ L₂ : Type*} [CommRing K₁] [Ring L₁]
    [CommRing K₂] [Ring L₂] [Algebra K₁ L₁] [Algebra K₂ L₂] (e₁ : K₁ ≃+* K₂) (e₂ : L₁ ≃+* L₂)
    (he : (algebraMap K₂ L₂).comp (e₁ : K₁ →+* K₂) = (e₂ : L₁ →+* L₂).comp (algebraMap K₁ L₁))
    (x : L₁ˣ) :
    Algebra.normUnits K₂ (Units.map (e₂ : L₁ →* L₂) x) =
      Units.map (e₁ : K₁ →* K₂) (Algebra.normUnits K₁ x) :=
  Units.ext (by simp [Algebra.norm_eq_of_equiv_equiv e₁ e₂ he])

/-- An isomorphism of algebras preserves the norm on units. -/
@[simp]
theorem _root_.AlgEquiv.normUnits_unitsMap {K L M : Type*} [CommRing K] [Ring L] [Ring M]
    [Algebra K L] [Algebra K M] (e : L ≃ₐ[K] M) (x : Lˣ) :
    Algebra.normUnits K (Units.map (e : L →* M) x) = Algebra.normUnits K x :=
  Units.ext (by simp [Algebra.norm_eq_of_algEquiv])

/-- **Homomorphisms composed with the norm under compatible ring isomorphisms.** Let the ring
isomorphisms `e₁ : K₁ ≃+* K₂` and `e₂ : L₁ ≃+* L₂` intertwine the algebra maps, and let `o₁` and
`o₂` be homomorphisms on `K₁ˣ` and `K₂ˣ` with `o₂ ∘ e₁ = o₁`. Then `(o₂ ∘ N) ∘ e₂ = o₁ ∘ N`, where
`N` is the norm. For `K₁ = K₂`, `L₁ = L₂` and `o₁ = o₂ = o` this says that `o ∘ N` is invariant
under `e₂` if `o` is invariant under `e₁`. -/
theorem _root_.RingEquiv.comp_normUnits_comp_unitsMap {K₁ L₁ K₂ L₂ P : Type*} [CommRing K₁]
    [Ring L₁] [CommRing K₂] [Ring L₂] [Algebra K₁ L₁] [Algebra K₂ L₂] [MulOneClass P]
    (e₁ : K₁ ≃+* K₂) (e₂ : L₁ ≃+* L₂)
    (he : (algebraMap K₂ L₂).comp (e₁ : K₁ →+* K₂) = (e₂ : L₁ →+* L₂).comp (algebraMap K₁ L₁))
    {o₁ : K₁ˣ →* P} {o₂ : K₂ˣ →* P} (ho : o₂.comp (Units.map (e₁ : K₁ →* K₂)) = o₁) :
    (o₂.comp (Algebra.normUnits K₂)).comp (Units.map (e₂ : L₁ →* L₂)) =
      o₁.comp (Algebra.normUnits K₁) :=
  MonoidHom.ext fun x ↦ by
    simp only [← ho, MonoidHom.comp_apply, RingEquiv.normUnits_unitsMap e₁ e₂ he]

/-- The composite of the norm with a homomorphism on the units of the base ring does not change
under an isomorphism of algebras. In particular it is invariant under the automorphisms of an
algebra. -/
theorem _root_.AlgEquiv.comp_normUnits_comp_unitsMap {K L M P : Type*} [CommRing K] [Ring L]
    [Ring M] [Algebra K L] [Algebra K M] [MulOneClass P] (e : L ≃ₐ[K] M) (o : Kˣ →* P) :
    (o.comp (Algebra.normUnits K)).comp (Units.map (e : L →* M)) = o.comp (Algebra.normUnits K) :=
  MonoidHom.ext fun x ↦ by
    simp only [MonoidHom.comp_apply, AlgEquiv.normUnits_unitsMap]

/-- The norm from `L` to the trivial intermediate field `K` of `L / K` is surjective exactly when
the norm from `L` to `K` is. -/
theorem norm_bot_surjective_iff {K L : Type*} [Field K] [Field L]
    [Algebra K L] :
    Function.Surjective (Algebra.norm (⊥ : IntermediateField K L) :
      L → (⊥ : IntermediateField K L)) ↔ Function.Surjective (Algebra.norm K : L → K) := by
  have h : (Algebra.norm K : L → K) =
      IntermediateField.botEquiv K L ∘ Algebra.norm (⊥ : IntermediateField K L) :=
    -- The algebra map from `⊥` to `K` is by definition `botEquiv`.
    funext fun x ↦ (Algebra.norm_eq_of_ringEquiv (IntermediateField.botEquiv K L).toRingEquiv
      (IsScalarTower.algebraMap_eq (⊥ : IntermediateField K L) K L).symm x).symm
  rw [h, EquivLike.comp_surjective]

/-- **Surjectivity of the norm in a tower.** Let `F ⊆ E ⊆ L` be a tower of fields. If the norm from
`L` to `F` is surjective, then so is the norm from `E` to `F`. -/
theorem norm_surjective_of_isScalarTower {F E L : Type*} [Field F] [Field E] [Field L] [Algebra F E]
    [Algebra E L] [Algebra F L] [IsScalarTower F E L]
    (h : Function.Surjective (Algebra.norm F : L → F)) :
    Function.Surjective (Algebra.norm F : E → F) := by
  -- The norm of an infinite extension is constant, so `L / F` is finite.
  have : Module.Finite F L := by
    by_contra hfin
    obtain ⟨y, hy⟩ := h 0
    exact one_ne_zero ((Algebra.norm_eq_one_of_not_module_finite hfin y).symm.trans hy)
  have : Module.Finite F E := .of_injective (IsScalarTower.toAlgHom F E L).toLinearMap
    (algebraMap E L).injective
  have : Module.Finite E L := .of_restrictScalars_finite F E L
  exact fun x ↦ (h x).imp' (Algebra.norm E) fun _ hy ↦ Algebra.norm_norm.trans hy

/-- **Surjectivity of the norm from an intermediate field.** Let `E` be an intermediate field of
`L / K` and `F` one of `E / K`. If the norm from `L` to `F`, as the subfield
`IntermediateField.lift F` of `L`, is surjective, then so is the norm from `E` to `F`. -/
theorem norm_surjective_of_lift {K L : Type*} [Field K] [Field L] [Algebra K L]
    {E : IntermediateField K L} {F : IntermediateField K E}
    (hN : Function.Surjective
      (Algebra.norm (IntermediateField.lift F) : L → IntermediateField.lift F)) :
    Function.Surjective (Algebra.norm F : E → F) := by
  let e := IntermediateField.liftAlgEquiv F
  refine norm_surjective_of_isScalarTower (L := L) fun x ↦ ?_
  obtain ⟨y, hy⟩ := hN (e x)
  refine ⟨y, ?_⟩
  rw [Algebra.norm_eq_of_equiv_equiv e.toRingEquiv (.refl L)
    (RingHom.ext (IntermediateField.liftAlgEquiv_apply F)) y]
  exact e.symm_apply_eq.2 hy

/-- **Norm groups under compatible ring isomorphisms.** If ring isomorphisms `e₁ : K₁ ≃+* K₂` and
`e₂ : L₁ ≃+* L₂` intertwine the algebra maps, then `a ∈ K₁ˣ` is a norm from `L₁` exactly when
`e₁ a` is a norm from `L₂`. This transports a norm-group computation in a model extension, such
as `ℂ/ℝ`, to an extension of a field that is only isomorphic to the model's ground field. -/
theorem _root_.RingEquiv.normGroup_eq_comap_of_equiv_equiv {K₁ L₁ K₂ L₂ : Type*}
    [CommRing K₁] [Ring L₁]
    [CommRing K₂] [Ring L₂] [Algebra K₁ L₁] [Algebra K₂ L₂]
    (e₁ : K₁ ≃+* K₂) (e₂ : L₁ ≃+* L₂)
    (he : (algebraMap K₂ L₂).comp (e₁ : K₁ →+* K₂) = (e₂ : L₁ →+* L₂).comp (algebraMap K₁ L₁)) :
    normGroup K₁ L₁ = (normGroup K₂ L₂).comap (Units.map (e₁ : K₁ →* K₂)) := by
  ext a
  rw [Subgroup.mem_comap, mem_normGroup_iff, mem_normGroup_iff]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨Units.map (e₂ : L₁ →* L₂) x, ?_⟩
    simpa [Algebra.norm_eq_of_equiv_equiv e₁ e₂ he] using congr(e₁ $hx)
  · rintro ⟨y, hy⟩
    refine ⟨Units.map (e₂.symm : L₂ →* L₁) y, ?_⟩
    simp [Algebra.norm_eq_of_equiv_equiv e₁ e₂ he, hy]

/-- Isomorphic algebras have the same norm group. -/
theorem _root_.AlgEquiv.normGroup_eq {K L M : Type*} [CommRing K] [Ring L] [Ring M]
    [Algebra K L] [Algebra K M]
    (e : L ≃ₐ[K] M) : normGroup K L = normGroup K M := by
  rw [RingEquiv.normGroup_eq_comap_of_equiv_equiv (.refl K) e.toRingEquiv
    (RingHom.ext fun x ↦ (e.commutes x).symm)]
  ext a
  simp

/-- The norm of an `R`-algebra isomorphic to `R` is that isomorphism. -/
theorem _root_.AlgEquiv.norm_eq_apply {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    (e : S ≃ₐ[R] R) (x : S) : Algebra.norm R x = e x := by
  rw [← Algebra.norm_eq_of_algEquiv e, Algebra.norm_self, MonoidHom.id_apply]

/-- The norm on units of an `R`-algebra isomorphic to `R` is the map on units induced by that
isomorphism. -/
theorem _root_.AlgEquiv.normUnits_eq_map {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    (e : S ≃ₐ[R] R) (u : Sˣ) : Algebra.normUnits R u = Units.map (e : S →* R) u :=
  Units.ext (by rw [Algebra.coe_normUnits, e.norm_eq_apply, Units.coe_map, MonoidHom.coe_ofClass])

/-- **The norm is Galois-equivariant.** For a tower `L/F/K` with `F/K` normal and an automorphism
`σ` of `L/K`, the restriction of `σ` to `F` carries the norm `N_{L/F}(x)` to `N_{L/F}(σ x)`. -/
@[simp]
theorem _root_.AlgEquiv.restrictNormal_norm {K F L : Type*} [Field K] [Field F] [Field L]
    [Algebra K F] [Algebra K L] [Algebra F L] [IsScalarTower K F L] [Normal K F]
    (σ : L ≃ₐ[K] L) (x : L) :
    σ.restrictNormal F (Algebra.norm F x) = Algebra.norm F (σ x) := by
  rw [Algebra.norm_eq_of_equiv_equiv (σ.restrictNormal F).toRingEquiv σ.toRingEquiv
    (RingHom.ext (σ.restrictNormal_commutes F)) x]
  exact (σ.restrictNormal F).toRingEquiv.apply_symm_apply _

/-- **The norm on units is Galois-equivariant.** For a tower `L/F/K` with `F/K` normal and an
automorphism `σ` of `L/K`, the restriction of `σ` to `F` carries `N_{L/F}(z)` to `N_{L/F}(σ z)`
for every unit `z` of `L`. -/
theorem _root_.AlgEquiv.restrictNormal_smul_normUnits {K F L : Type*} [Field K] [Field F]
    [Field L] [Algebra K F] [Algebra K L] [Algebra F L] [IsScalarTower K F L] [Normal K F]
    (σ : L ≃ₐ[K] L) (z : Lˣ) :
    σ.restrictNormal F • Algebra.normUnits F z = Algebra.normUnits F (σ • z) :=
  Units.ext (by
    simpa only [AlgEquiv.smul_units_def, Units.coe_map, MonoidHom.coe_ofClass,
      Algebra.coe_normUnits] using σ.restrictNormal_norm (F := F) (z : L))

/-- **The norm intertwines an automorphism with its lift.** For a tower `M/L/K` with `M/K` normal
and an automorphism `σ` of `L/K` with lift `τ = σ.liftNormal M` to `M`, the norm `N_{M/L}` carries
`τ` to `σ`: `N_{M/L}(τ x) = σ(N_{M/L} x)`. Unlike `AlgEquiv.restrictNormal_norm`, this needs `M`,
not `L`, to be normal over `K`. -/
@[simp]
theorem _root_.AlgEquiv.norm_liftNormal_apply {K L M : Type*} [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [Normal K M]
    (σ : L ≃ₐ[K] L) (x : M) :
    Algebra.norm L (σ.liftNormal M x) = σ (Algebra.norm L x) := by
  rw [Algebra.norm_eq_of_equiv_equiv σ.toRingEquiv (σ.liftNormal M).toRingEquiv
    (RingHom.ext fun y ↦ (σ.liftNormal_commutes M y).symm) x]
  exact (σ.toRingEquiv.apply_symm_apply _).symm

/-- **The norm on units intertwines an automorphism with its lift.** For a tower `M/L/K` with
`M/K` normal and an automorphism `σ` of `L/K` with lift `τ = σ.liftNormal M` to `M`, the norm
`N_{M/L}` carries `τ z` to `σ(N_{M/L} z)` for every unit `z` of `M`. This is the counterpart on
units of `AlgEquiv.norm_liftNormal_apply`. -/
theorem _root_.AlgEquiv.normUnits_liftNormal_smul {K L M : Type*} [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [Normal K M]
    (σ : L ≃ₐ[K] L) (z : Mˣ) :
    Algebra.normUnits L (σ.liftNormal M • z) = σ • Algebra.normUnits L z :=
  Units.ext (by
    simp only [AlgEquiv.smul_units_def, Units.coe_map, MonoidHom.coe_ofClass,
      Algebra.coe_normUnits, AlgEquiv.norm_liftNormal_apply])

end TauCeti
