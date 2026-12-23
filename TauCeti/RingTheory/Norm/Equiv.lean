/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Norm.Units
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Normal.Defs
public import TauCeti.FieldTheory.IsAlgClosed.Units
import Mathlib.RingTheory.Norm.Basic

/-!
# Norm groups under algebra isomorphisms

An isomorphism of extensions preserves the norm subgroup of the ground field's units, and more
generally an isomorphism of algebras preserves the range of the norm on units
(`AlgEquiv.range_normUnits_eq`). This permits norm-index calculations in a model extension to be
used for any isomorphic extension. The proof uses Mathlib's `Algebra.norm_eq_of_algEquiv`. More
generally, ring isomorphisms of the ground fields and of the extensions that intertwine the
algebra maps identify the two norm groups (`RingEquiv.normGroup_eq_comap_of_equiv_equiv`), by
`Algebra.norm_eq_of_equiv_equiv`.
The base ring and every free algebra of rank one have the full norm group.
Over a field with divisible unit group, including an algebraically closed field, the same holds
for every nonzero finite-dimensional algebra.

For a tower `L/F/K` with `F/K` normal, the norm `N_{L/F}` is equivariant for `Aut(L/K)`: the
norm of `σ x` is the restriction of `σ` to `F` applied to the norm of `x`, on elements and on
units. The proof uses Mathlib's `Algebra.norm_eq_of_equiv_equiv`.
-/

public section

namespace TauCeti

/-- The identity extension has the whole unit group as its norm group. -/
@[simp]
theorem normGroup_self (K : Type*) [CommRing K] : normGroup K K = ⊤ := by
  ext a
  simp only [mem_normGroup_iff, Subgroup.mem_top, iff_true]
  exact ⟨a, by rw [Algebra.norm_self]; rfl⟩

/-- **Isomorphic algebras have the same norms**: a `R`-algebra isomorphism `S ≃ₐ[R] S'` identifies
the ranges of the norms on units, `N_{S/R}(Sˣ) = N_{S'/R}(S'ˣ)`. -/
theorem _root_.AlgEquiv.range_normUnits_eq {R S S' : Type*} [CommRing R] [Ring S] [Ring S']
    [Algebra R S] [Algebra R S'] (e : S ≃ₐ[R] S') :
    (Algebra.normUnits R : Sˣ →* Rˣ).range = (Algebra.normUnits R : S'ˣ →* Rˣ).range := by
  ext a
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨Units.map e.toMonoidHom y, ?_⟩,
    fun ⟨y, hy⟩ ↦ ⟨Units.map e.symm.toMonoidHom y, ?_⟩⟩ <;>
  · rw [← hy]
    ext
    simp [Algebra.norm_eq_of_algEquiv]

/-- Isomorphic algebras have the same norm group. -/
theorem _root_.AlgEquiv.normGroup_eq {K L M : Type*} [CommRing K] [Ring L] [Ring M]
    [Algebra K L] [Algebra K M]
    (e : L ≃ₐ[K] M) : normGroup K L = normGroup K M := by
  rw [normGroup_def, normGroup_def, e.range_normUnits_eq]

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

/-- The norm on units of a nonzero finite-dimensional algebra over an algebraically
closed field is surjective. -/
@[simp]
theorem normGroup_eq_top_of_isAlgClosed (K L : Type*) [Field K] [Ring L] [Algebra K L]
    [IsAlgClosed K] [Nontrivial L] [Module.Finite K L] : normGroup K L = ⊤ :=
  normGroup_eq_top_of_isRootableBy K L

/-- Every unit is a norm in a free algebra of rank one. -/
theorem normGroup_eq_top_of_finrank_eq_one {K L : Type*} [CommRing K] [Ring L]
    [Algebra K L] [Module.Free K L]
    (h : Module.finrank K L = 1) : normGroup K L = ⊤ :=
  normGroup_eq_top_of_surjective_pow_finrank K L (by simp [h, Function.Surjective])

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

end TauCeti
