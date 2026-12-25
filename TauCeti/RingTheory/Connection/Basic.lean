/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.RingTheory.Derivation.Basic

/-!
# Connections on modules

Given a derivation `d : A → Ω`, a connection sends a section of an `A`-module `M` to an
`M`-valued one-form and satisfies the Leibniz rule with symbol `d`. Taking the universal
Kähler derivation gives ordinary algebraic connections. Taking its composite with a quotient
of the differentials allows the same construction to be used for divided power differentials.

A linear map between modules with connection is *horizontal* when it commutes with the
connections. More generally, for a ring homomorphism `g : A → B`, a `g`-semilinear map of
one-forms `φ : Ω → Ω'` and connections relative to derivations `d : A → Ω` and `d' : B → Ω'`, a
`g`-semilinear map `f : M → N` is horizontal along `φ` when `∇' (f m) = (f ⊗ φ) (∇ m)`
(`TauCeti.ModuleConnection.IsSemilinearHorizontal`). This covers maps over a change of base ring,
such as a comparison map from algebraic to overconvergent coefficients, and Frobenius structures,
which are semilinear over a Frobenius lift `σ : A → A`.

A linear map of one-forms compatible with the derivations carries connections relative to one
derivation to connections relative to the other (`TauCeti.ModuleConnection.mapForms`).

## References

* The Stacks Project, [Remark 60.6.8](https://stacks.math.columbia.edu/tag/07I0).
-/

public section

open scoped TensorProduct

namespace TauCeti

variable {R A Ω : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid Ω] [Module A Ω] [Module R Ω]

/-- A connection relative to `d` takes values in module-valued one-forms. -/
structure ModuleConnection (d : Derivation R A Ω) (M : Type*) [AddCommMonoid M] [Module A M]
    extends M →+ M ⊗[A] Ω where
  /-- The product rule for multiplication of a section by a scalar. -/
  leibniz' (a : A) (m : M) : toAddMonoidHom (a • m) = a • toAddMonoidHom m + m ⊗ₜ[A] d a

namespace ModuleConnection

variable {d : Derivation R A Ω} {M N P : Type*}
  [AddCommMonoid M] [Module A M] [AddCommMonoid N] [Module A N] [AddCommMonoid P] [Module A P]

instance : FunLike (ModuleConnection d M) M (M ⊗[A] Ω) where
  coe c := c.toAddMonoidHom
  coe_injective c c' h := by
    cases c
    cases c'
    congr 1
    exact DFunLike.coe_injective h

instance : AddMonoidHomClass (ModuleConnection d M) M (M ⊗[A] Ω) where
  map_zero c := c.toAddMonoidHom.map_zero
  map_add c := c.toAddMonoidHom.map_add

@[simp]
theorem toAddMonoidHom_apply (c : ModuleConnection d M) (m : M) : c.toAddMonoidHom m = c m :=
  (rfl)

@[simp]
theorem mk_apply (f : M →+ M ⊗[A] Ω) (h) (m : M) :
    (ModuleConnection.mk (d := d) f h) m = f m := (rfl)

/-- Connections are determined by their values on sections. -/
@[ext]
theorem ext {c c' : ModuleConnection d M} (h : ∀ m, c m = c' m) : c = c' :=
  DFunLike.ext _ _ h

/-- The Leibniz rule for a module connection. -/
@[simp]
theorem leibniz (c : ModuleConnection d M) (a : A) (m : M) :
    c (a • m) = a • c m + m ⊗ₜ[A] d a :=
  c.leibniz' a m

/-- A connection as a linear map over the base semiring. -/
def toLinearMap [Module R M] [IsScalarTower R A M] (c : ModuleConnection d M) :
    M →ₗ[R] M ⊗[A] Ω where
  toFun := c
  map_add' := map_add c
  map_smul' r m := by
    rw [RingHom.id_apply, ← algebraMap_smul A r m, c.leibniz]
    simp

@[simp]
theorem toLinearMap_apply [Module R M] [IsScalarTower R A M] (c : ModuleConnection d M) (m : M) :
    c.toLinearMap m = c m := (rfl)

/-- A connection is linear over the base semiring. -/
@[simp]
theorem map_smul_of_tower [Module R M] [IsScalarTower R A M] (c : ModuleConnection d M) (r : R)
    (m : M) : c (r • m) = r • c m :=
  c.toLinearMap.map_smul r m

/-- The connection on the scalar module induced by the derivation itself. -/
def _root_.Derivation.moduleConnection (d : Derivation R A Ω) : ModuleConnection d A where
  toAddMonoidHom := (TensorProduct.lid A Ω).symm.toLinearMap.toAddMonoidHom.comp
    d.toLinearMap.toAddMonoidHom
  leibniz' a b := by
    simp [TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_mul]

@[simp]
theorem _root_.Derivation.moduleConnection_apply (d : Derivation R A Ω) (a : A) :
    d.moduleConnection a = (1 : A) ⊗ₜ[A] d a := (rfl)

/-- A linear map is horizontal if applying it to the coefficients commutes with the connections. -/
def IsHorizontal (c : ModuleConnection d M) (c' : ModuleConnection d N) (f : M →ₗ[A] N) : Prop :=
  ∀ m, c' (f m) = f.rTensor Ω (c m)

/-- A pointwise test for horizontality. -/
theorem isHorizontal_iff (c : ModuleConnection d M) (c' : ModuleConnection d N) (f : M →ₗ[A] N) :
    c.IsHorizontal c' f ↔ ∀ m, c' (f m) = f.rTensor Ω (c m) := Iff.rfl

@[simp]
theorem isHorizontal_id (c : ModuleConnection d M) : c.IsHorizontal c LinearMap.id := by
  intro m
  simp

/-- Horizontal maps compose. -/
theorem IsHorizontal.comp {c : ModuleConnection d M} {c' : ModuleConnection d N}
    {c'' : ModuleConnection d P} {f : M →ₗ[A] N} {g : N →ₗ[A] P}
    (hg : c'.IsHorizontal c'' g) (hf : c.IsHorizontal c' f) :
    c.IsHorizontal c'' (g.comp f) := by
  intro m
  rw [LinearMap.comp_apply, hg, hf, LinearMap.rTensor_comp, LinearMap.comp_apply]

/-- The inverse of a horizontal linear equivalence is horizontal. -/
theorem IsHorizontal.symm {c : ModuleConnection d M} {c' : ModuleConnection d N} {e : M ≃ₗ[A] N}
    (he : c.IsHorizontal c' e.toLinearMap) : c'.IsHorizontal c e.symm.toLinearMap := by
  intro n
  apply (e.rTensor Ω).eq_symm_apply.mpr
  simpa only [← LinearEquiv.coe_rTensor, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    using (he (e.symm n)).symm

section Semilinear

variable {S B Ω' Q : Type*} [CommSemiring S] [CommSemiring B] [Algebra S B]
  [AddCommMonoid Ω'] [Module B Ω'] [Module S Ω'] [AddCommMonoid Q] [Module B Q]
  {d' : Derivation S B Ω'} {g : A →+* B}

/-- A `g`-semilinear map `f : M → Q` between modules with connections `∇` and `∇'`, relative to
derivations `d : A → Ω` and `d' : B → Ω'`, is *horizontal along* the `g`-semilinear map of
one-forms `φ : Ω → Ω'` when `∇' (f m) = (f ⊗ φ) (∇ m)` for every section `m`. For the identity of
`A` and `φ = id` this is `TauCeti.ModuleConnection.IsHorizontal`. -/
def IsSemilinearHorizontal (c : ModuleConnection d M) (c' : ModuleConnection d' Q)
    (φ : Ω →ₛₗ[g] Ω') (f : M →ₛₗ[g] Q) : Prop :=
  ∀ m, c' (f m) = TensorProduct.map f φ (c m)

/-- A pointwise test for semilinear horizontality. -/
theorem isSemilinearHorizontal_iff (c : ModuleConnection d M) (c' : ModuleConnection d' Q)
    (φ : Ω →ₛₗ[g] Ω') (f : M →ₛₗ[g] Q) :
    c.IsSemilinearHorizontal c' φ f ↔ ∀ m, c' (f m) = TensorProduct.map f φ (c m) :=
  Iff.rfl

/-- A linear map is horizontal along the identity of one-forms exactly when it is horizontal. -/
@[simp]
theorem isSemilinearHorizontal_id_iff (c : ModuleConnection d M) (c' : ModuleConnection d N)
    (f : M →ₗ[A] N) : c.IsSemilinearHorizontal c' LinearMap.id f ↔ c.IsHorizontal c' f := by
  rw [isSemilinearHorizontal_iff, isHorizontal_iff, LinearMap.rTensor_def]

/-- Semilinear horizontal maps compose, along the composite of the maps of one-forms. -/
theorem IsSemilinearHorizontal.comp {T C Ω'' P' : Type*} [CommSemiring T] [CommSemiring C]
    [Algebra T C] [AddCommMonoid Ω''] [Module C Ω''] [Module T Ω''] [AddCommMonoid P']
    [Module C P'] {d'' : Derivation T C Ω''} {g' : B →+* C} {g'' : A →+* C}
    [RingHomCompTriple g g' g''] {c : ModuleConnection d M} {c' : ModuleConnection d' Q}
    {c'' : ModuleConnection d'' P'} {φ : Ω →ₛₗ[g] Ω'} {φ' : Ω' →ₛₗ[g'] Ω''} {f : M →ₛₗ[g] Q}
    {f' : Q →ₛₗ[g'] P'} (hf' : c'.IsSemilinearHorizontal c'' φ' f')
    (hf : c.IsSemilinearHorizontal c' φ f) :
    c.IsSemilinearHorizontal c'' (φ' ∘ₛₗ φ) (f' ∘ₛₗ f) := by
  intro m
  rw [LinearMap.comp_apply, (isSemilinearHorizontal_iff c' c'' φ' f').mp hf',
    (isSemilinearHorizontal_iff c c' φ f).mp hf, TensorProduct.map_map]

/-- The ring homomorphism `g` is horizontal along `φ` for the connections `d` and `d'` on the
rings themselves exactly when `φ (d a) = d' (g a)` for every `a`. -/
theorem isSemilinearHorizontal_moduleConnection_iff (φ : Ω →ₛₗ[g] Ω') :
    d.moduleConnection.IsSemilinearHorizontal d'.moduleConnection φ g.toSemilinearMap ↔
      ∀ a, φ (d a) = d' (g a) := by
  refine forall_congr' fun a ↦ ?_
  rw [Derivation.moduleConnection_apply, Derivation.moduleConnection_apply,
    TensorProduct.map_tmul, RingHom.coe_toSemilinearMap, map_one, eq_comm,
    ← TensorProduct.lid_symm_apply, ← TensorProduct.lid_symm_apply]
  exact (TensorProduct.lid B Ω').symm.injective.eq_iff

end Semilinear

section MapForms

variable {S Ω' Ω'' : Type*} [CommSemiring S] [Algebra S A] [AddCommMonoid Ω'] [Module A Ω']
  [Module S Ω'] {d' : Derivation S A Ω'}

/-- Change of forms: an `A`-linear map `φ : Ω → Ω'` with `φ (d a) = d' a` turns a connection
relative to `d` into the connection `m ↦ (id ⊗ φ) (∇ m)` relative to `d'`. The two derivations may
have different base semirings, for instance in a passage to relative differentials. -/
def mapForms (c : ModuleConnection d M) (φ : Ω →ₗ[A] Ω') (hφ : ∀ a, φ (d a) = d' a) :
    ModuleConnection d' M where
  toAddMonoidHom := (φ.lTensor M).toAddMonoidHom.comp c.toAddMonoidHom
  leibniz' a m := by simp [hφ]

@[simp]
theorem mapForms_apply (c : ModuleConnection d M) (φ : Ω →ₗ[A] Ω') (hφ : ∀ a, φ (d a) = d' a)
    (m : M) : c.mapForms φ hφ m = φ.lTensor M (c m) := (rfl)

@[simp]
theorem mapForms_id (c : ModuleConnection d M) :
    c.mapForms LinearMap.id (fun _ ↦ rfl) = c := by
  ext m
  simp

theorem mapForms_mapForms {T : Type*} [CommSemiring T] [Algebra T A] [AddCommMonoid Ω'']
    [Module A Ω''] [Module T Ω''] {d'' : Derivation T A Ω''} (c : ModuleConnection d M)
    (φ : Ω →ₗ[A] Ω') (hφ : ∀ a, φ (d a) = d' a) (ψ : Ω' →ₗ[A] Ω'') (hψ : ∀ a, ψ (d' a) = d'' a) :
    (c.mapForms φ hφ).mapForms ψ hψ = c.mapForms (ψ ∘ₗ φ) (fun a ↦ by simp [hφ, hψ]) := by
  ext m
  simp [LinearMap.lTensor_comp]

/-- A horizontal map remains horizontal after a change of forms. -/
theorem IsHorizontal.mapForms {c : ModuleConnection d M} {c' : ModuleConnection d N}
    {f : M →ₗ[A] N} (hf : c.IsHorizontal c' f) (φ : Ω →ₗ[A] Ω') (hφ : ∀ a, φ (d a) = d' a) :
    (c.mapForms φ hφ).IsHorizontal (c'.mapForms φ hφ) f := by
  intro m
  rw [mapForms_apply, mapForms_apply, hf, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]

end MapForms

end ModuleConnection

end TauCeti
