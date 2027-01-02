/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.RingTheory.Derivation.Basic
import TauCeti.LinearAlgebra.Span.AddMonoidHom

/-!
# Connections on modules

Given a derivation `d : A → Ω`, a connection sends a section of an `A`-module `M` to an
`M`-valued one-form and satisfies the Leibniz rule with symbol `d`. Taking the universal
Kähler derivation gives ordinary algebraic connections. Taking its composite with a quotient
of the differentials allows the same construction to be used for divided power differentials.

A linear map between modules with connection is *horizontal* when it commutes with the
connections. It suffices to check this on a spanning set
(`TauCeti.ModuleConnection.isHorizontal_iff_of_span_eq_top`).
More generally, for a ring homomorphism `g : A → B`, a `g`-semilinear map of
one-forms `φ : Ω → Ω'` and connections relative to derivations `d : A → Ω` and `d' : B → Ω'`, a
`g`-semilinear map `f : M → N` is horizontal along `φ` when `∇' (f m) = (f ⊗ φ) (∇ m)`
(`TauCeti.ModuleConnection.IsSemilinearHorizontal`). This covers maps over a change of base ring,
such as a comparison map from algebraic to overconvergent coefficients, and Frobenius structures,
which are semilinear over a Frobenius lift `σ : A → A`.

Every projective module has a connection, relative to any derivation
(`TauCeti.ModuleConnection.instNonemptyOfProjective`).

`LinearMap.connectionOfSurjective` descends a connection from representatives, as in the
Katz–Oda construction using lifts of cocycles.

## References

* N. M. Katz and T. Oda, *On the differentiation of de Rham cohomology classes with respect to
  parameters* (1968), §§2–3, for the connection and its local calculation.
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

/-- Twist a connection `c` by an `A`-linear map `θ : M →ₗ[A] M ⊗[A] Ω`. -/
def addLinearMap (c : ModuleConnection d M) (θ : M →ₗ[A] M ⊗[A] Ω) :
    ModuleConnection d M where
  toAddMonoidHom := c.toAddMonoidHom + θ.toAddMonoidHom
  leibniz' a m := by
    simp only [_root_.add_apply, toAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe,
      leibniz, LinearMap.map_smul, smul_add]
    abel

@[simp]
theorem addLinearMap_apply (c : ModuleConnection d M) (θ : M →ₗ[A] M ⊗[A] Ω) (m : M) :
    c.addLinearMap θ m = c m + θ m := (rfl)

@[simp]
theorem addLinearMap_zero (c : ModuleConnection d M) : c.addLinearMap 0 = c := by
  ext m
  simp

@[simp]
theorem addLinearMap_addLinearMap (c : ModuleConnection d M) (θ₁ θ₂ : M →ₗ[A] M ⊗[A] Ω) :
    (c.addLinearMap θ₁).addLinearMap θ₂ = c.addLinearMap (θ₁ + θ₂) := by
  ext m
  simp [add_assoc]
/-- The **rank-one connection** on `A` determined by a one-form `ω : Ω` for a derivation `d`:
`a ↦ 1 ⊗ da + a ⊗ ω`, obtained by twisting `d.moduleConnection` by `a ↦ a ⊗ ω`. -/
def _root_.Derivation.rankOneConnection (d : Derivation R A Ω) (ω : Ω) : ModuleConnection d A :=
  d.moduleConnection.addLinearMap ((TensorProduct.mk A A Ω).flip ω)

/-- `d.rankOneConnection ω` is the twist of `d.moduleConnection` by `a ↦ a ⊗ ω`. -/
theorem _root_.Derivation.rankOneConnection_eq_addLinearMap (d : Derivation R A Ω) (ω : Ω) :
    d.rankOneConnection ω =
      d.moduleConnection.addLinearMap ((TensorProduct.mk A A Ω).flip ω) := (rfl)

@[simp]
theorem _root_.Derivation.rankOneConnection_apply (d : Derivation R A Ω) (ω : Ω) (a : A) :
    d.rankOneConnection ω a = (1 : A) ⊗ₜ[A] d a + a ⊗ₜ[A] ω := by
  simp [Derivation.rankOneConnection_eq_addLinearMap]

/-- The rank-one connection attached to the zero one-form is `d.moduleConnection`. -/
@[simp]
theorem _root_.Derivation.rankOneConnection_zero (d : Derivation R A Ω) :
    d.rankOneConnection (0 : Ω) = d.moduleConnection := by
  simp [Derivation.rankOneConnection_eq_addLinearMap]

section Difference

variable {M' : Type*} [AddCommGroup M'] [Module A M']

/-- The difference of two connections on `M'` is an `A`-linear map `M' →ₗ[A] M' ⊗[A] Ω`. -/
def difference (c₁ c₂ : ModuleConnection d M') : M' →ₗ[A] M' ⊗[A] Ω where
  toFun m := c₁ m - c₂ m
  map_add' m n := by simp only [map_add]; abel
  map_smul' a m := by
    simp only [leibniz, RingHom.id_apply, smul_sub]
    abel

@[simp]
theorem difference_apply (c₁ c₂ : ModuleConnection d M') (m : M') :
    c₁.difference c₂ m = c₁ m - c₂ m := (rfl)

@[simp]
theorem difference_self (c : ModuleConnection d M') : c.difference c = 0 := by
  ext m
  simp

theorem neg_difference (c₁ c₂ : ModuleConnection d M') :
    -c₁.difference c₂ = c₂.difference c₁ := by
  ext m
  simp

@[simp]
theorem addLinearMap_difference (c₁ c₂ : ModuleConnection d M') :
    c₂.addLinearMap (c₁.difference c₂) = c₁ := by
  ext m
  simp

@[simp]
theorem difference_addLinearMap (c : ModuleConnection d M') (θ : M' →ₗ[A] M' ⊗[A] Ω) :
    (c.addLinearMap θ).difference c = θ := by
  ext m
  simp

/-- The difference of two rank-one connections is twisting by the difference of their forms. -/
@[simp]
theorem difference_rankOneConnection {A' Ω' : Type*} [CommRing A'] [Algebra R A'] [AddCommGroup Ω']
    [Module A' Ω'] [Module R Ω'] (d : Derivation R A' Ω') (ω₁ ω₂ : Ω') :
    (d.rankOneConnection ω₁).difference (d.rankOneConnection ω₂) =
      (TensorProduct.mk A' A' Ω').flip (ω₁ - ω₂) := by
  ext
  simp

end Difference

/-- A linear map is horizontal if applying it to the coefficients commutes with the connections. -/
def IsHorizontal (c : ModuleConnection d M) (c' : ModuleConnection d N) (f : M →ₗ[A] N) : Prop :=
  ∀ m, c' (f m) = f.rTensor Ω (c m)

/-- A pointwise test for horizontality. -/
theorem isHorizontal_iff (c : ModuleConnection d M) (c' : ModuleConnection d N) (f : M →ₗ[A] N) :
    c.IsHorizontal c' f ↔ ∀ m, c' (f m) = f.rTensor Ω (c m) := Iff.rfl

/-- A linear map commutes with the connections if it does so on a spanning set.
The generators need not themselves be horizontal. -/
theorem isHorizontal_iff_of_span_eq_top (c : ModuleConnection d M) (c' : ModuleConnection d N)
    (f : M →ₗ[A] N) {s : Set M} (hs : Submodule.span A s = ⊤) :
    c.IsHorizontal c' f ↔ ∀ m ∈ s, c' (f m) = f.rTensor Ω (c m) := by
  rw [isHorizontal_iff]
  refine ⟨fun h m _ ↦ h m, fun h m ↦ ?_⟩
  refine DFunLike.congr_fun (AddMonoidHom.ext_of_span_eq_top hs
    (f := c'.toAddMonoidHom.comp f.toAddMonoidHom)
    (g := (f.rTensor Ω).toAddMonoidHom.comp c.toAddMonoidHom) ?_) m
  intro a x hx
  simp only [AddMonoidHom.comp_apply, toAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe,
    map_smul, leibniz, h x hx, map_add, LinearMap.rTensor_tmul]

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

/-- **Projective modules have connections**, relative to any derivation `d`: if `s : P → (P →₀ A)`
is an `A`-linear section of the canonical map from the free module on `P`, then
`p ↦ ∑ q, q ⊗ d (s p q)` is one. Some hypothesis on `P` is needed: over `ℚ[X]` the module
`ℚ[X] ⧸ (X)` has no connection relative to the universal derivation, since `X • m = 0` would force
`m ⊗ dX = 0`. -/
instance instNonemptyOfProjective [Module.Projective A P] : Nonempty (ModuleConnection d P) := by
  obtain ⟨s, hs⟩ := Module.projective_def.1 ‹Module.Projective A P›
  let D : (P →₀ A) →+ P ⊗[A] Ω := Finsupp.liftAddHom fun q ↦
    (TensorProduct.mk A P Ω q).toAddMonoidHom.comp d.toLinearMap.toAddMonoidHom
  have hD (a : A) (f : P →₀ A) :
      D (a • f) = a • D f + Finsupp.linearCombination A id f ⊗ₜ[A] d a := by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [smul_add, map_add, hf, hg, TensorProduct.add_tmul]; abel
    | single q b => simp [D, TensorProduct.tmul_add, TensorProduct.smul_tmul']
  exact ⟨{ toAddMonoidHom := D.comp s.toAddMonoidHom, leibniz' a p := by simp [hD, hs p] }⟩

end ModuleConnection

end TauCeti

open TauCeti

namespace LinearMap

variable {R A Ω Z M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid Ω] [Module A Ω] [Module R Ω]
  [AddCommMonoid Z] [Module A Z] [AddCommMonoid M] [Module A M]
  (q : Z →ₗ[A] M)

private noncomputable def descendedAssignment (hq : Function.Surjective q) (δ : Z →+ M ⊗[A] Ω)
    (hf : Function.FactorsThrough δ q) :
    {f : M →+ M ⊗[A] Ω // ∀ z, f (q z) = δ z} := by
  let e := AddCon.quotientKerEquivOfSurjective q.toAddMonoidHom hq
  let u := (AddCon.ker q.toAddMonoidHom).lift δ (fun x y h ↦
    (AddCon.ker_rel δ).mpr (hf ((AddCon.ker_rel q.toAddMonoidHom).mp h)))
  refine ⟨u.comp e.symm.toAddMonoidHom, fun z ↦ ?_⟩
  exact congrArg u (e.symm_apply_apply ((AddCon.ker q.toAddMonoidHom).mk' z))

/-- Descend an additive assignment on representatives along a surjective linear map
when it is constant on fibers and satisfies the Leibniz rule. -/
noncomputable def connectionOfSurjective (hq : Function.Surjective q) (d : Derivation R A Ω)
    (δ : Z →+ M ⊗[A] Ω) (hf : Function.FactorsThrough δ q)
    (hl : ∀ a z, δ (a • z) = a • δ z + q z ⊗ₜ[A] d a) : ModuleConnection d M :=
  let f := q.descendedAssignment hq δ hf
  ⟨f.val, fun a m ↦ by
    obtain ⟨z, rfl⟩ := hq m
    rw [← map_smul, f.property, f.property, hl]⟩

variable (hq : Function.Surjective q)
  (d : Derivation R A Ω) (δ : Z →+ M ⊗[A] Ω)
  (hf : Function.FactorsThrough δ q)
  (hl : ∀ a z, δ (a • z) = a • δ z + q z ⊗ₜ[A] d a)

/-- The descended connection recovers the assignment on every representative. -/
@[simp]
theorem connectionOfSurjective_apply (z : Z) :
    q.connectionOfSurjective hq d δ hf hl (q z) = δ z := by
  rw [connectionOfSurjective, ModuleConnection.mk_apply]
  exact (q.descendedAssignment hq δ hf).property z

/-- Evaluate the descended connection using any section of the class map.
The section need not preserve addition. -/
theorem coe_connectionOfSurjective_eq_comp_of_rightInverse {s : M → Z}
    (hs : Function.RightInverse s q) :
    ⇑(q.connectionOfSurjective hq d δ hf hl) = δ ∘ s := by
  funext m
  simpa only [hs m, Function.comp_apply] using q.connectionOfSurjective_apply hq d δ hf hl (s m)

include hq in
/-- For a surjective linear map `q`, there is a unique connection satisfying
`c (q z) = δ z` for every representative `z` exactly when `δ` is constant on fibers
and satisfies the Leibniz rule. -/
theorem existsUnique_connection_iff_factorsThrough_and_leibniz :
    (∃! c : ModuleConnection d M, ∀ z, c (q z) = δ z) ↔
      Function.FactorsThrough δ q ∧ ∀ a z, δ (a • z) = a • δ z + q z ⊗ₜ[A] d a := by
  constructor
  · rintro ⟨c, hc, -⟩
    exact ⟨fun x y h ↦ by rw [← hc, ← hc, h],
      fun a z ↦ by rw [← hc, map_smul, c.leibniz, hc]⟩
  · rintro ⟨h, l⟩
    refine ⟨q.connectionOfSurjective hq d δ h l, q.connectionOfSurjective_apply hq d δ h l,
      fun c hc ↦ ModuleConnection.ext ?_⟩
    exact hq.forall.mpr fun z ↦ by rw [hc, connectionOfSurjective_apply]

end LinearMap
