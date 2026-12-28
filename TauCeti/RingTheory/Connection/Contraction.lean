/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.LinearAlgebra.TensorProduct.Basis
public import TauCeti.RingTheory.Connection.Basic

/-!
# Contraction of module connections

A linear functional on the differential module of a connection contracts its one-form factor.
The resulting base-linear operator satisfies the Leibniz rule with symbol given by the
composite of the functional and the defining derivation.

For pullbacks over a ring map, use
`TauCeti.ModuleConnection.isSemilinearHorizontal_iff_contract_on`. Over a fixed base,
`TauCeti.ModuleConnection.isHorizontal_iff_contract_on`
tests horizontality on generators in both arguments.
-/

public section

open scoped TensorProduct

namespace TauCeti.ModuleConnection

variable {R A Ω M N : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid Ω] [Module A Ω] [Module R Ω] {d : Derivation R A Ω}
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]

/-- Contract a connection with a linear functional on its differential module. -/
noncomputable def contract (c : ModuleConnection d M) : (Ω →ₗ[A] A) →ₗ[A] Module.End R M :=
  c.toLinearMap.lcomp A M ∘ₗ LinearMap.restrictScalarsₗ R A _ _ A ∘ₗ LinearMap.tensorComponent

/-- The value of a contracted connection is the right tensor component of the connection value. -/
theorem contract_apply (c : ModuleConnection d M) (φ : Ω →ₗ[A] A) (m : M) :
    c.contract φ m = LinearMap.tensorComponent φ (c m) := by
  simp only [contract, LinearMap.comp_apply, LinearMap.lcomp_apply,
    LinearMap.restrictScalarsₗ_apply, LinearMap.restrictScalars_apply, toLinearMap_apply]

/-- The Leibniz rule for contraction uses the derivation followed by the functional. -/
@[simp]
theorem contract_leibniz (c : ModuleConnection d M) (φ : Ω →ₗ[A] A) (a : A) (m : M) :
    c.contract φ (a • m) = a • c.contract φ m + φ (d a) • m := by
  simp [contract_apply]

/-- Every contraction vanishes on a section whose connection is zero. -/
theorem contract_apply_eq_zero_of_apply_eq_zero (c : ModuleConnection d M) (φ : Ω →ₗ[A] A)
    {m : M} (hm : c m = 0) : c.contract φ m = 0 := by
  simp [contract_apply, hm]

/-- Contracting the canonical scalar connection gives the pushforward of the derivation. -/
@[simp]
theorem contract_moduleConnection [IsScalarTower R A Ω] (φ : Ω →ₗ[A] A) :
    d.moduleConnection.contract φ = (φ.compDer d).toLinearMap := by
  ext a
  simp [contract_apply]

section Semilinear

variable {S B Ω' Q : Type*} [CommSemiring S] [CommSemiring B] [Algebra S B] [AddCommMonoid Ω']
  [Module B Ω'] [Module S Ω'] {d' : Derivation S B Ω'} {g : A →+* B} [AddCommMonoid Q] [Module B Q]
  [Module S Q] [IsScalarTower S B Q] {c : ModuleConnection d M} {c' : ModuleConnection d' Q}
  {φ : Ω →ₛₗ[g] Ω'} {f : M →ₛₗ[g] Q} {ψ : Ω →ₗ[A] A} {u : B}

/-- Let `f : M → Q` be horizontal along `φ : Ω → Ω'`, and let the linear forms `ψ` on `Ω` and `ψ'`
on `Ω'` satisfy `ψ' (φ ω) = u * g (ψ ω)`. Then the contracted connections satisfy
`∇'_ψ' (f m) = u • f (∇_ψ m)`. For `ψ` and `ψ'` dual to `dt` this is the chain rule, with `u` the
derivative of `g t`. -/
theorem IsSemilinearHorizontal.contract (hf : c.IsSemilinearHorizontal c' φ f) {ψ' : Ω' →ₗ[B] B}
    (hψ : ∀ ω, ψ' (φ ω) = u * g (ψ ω)) (m : M) :
    c'.contract ψ' (f m) = u • f (c.contract ψ m) := by
  rw [contract_apply, contract_apply, (isSemilinearHorizontal_iff c c' φ f).mp hf m,
    LinearMap.tensorComponent_map_of_eq_mul hψ]

/-- **Horizontality in rank one.** Let `ψ' : Ω' ≃ B` be an isomorphism, and let `ψ` be a linear form
on `Ω` with `ψ' (φ ω) = u * g (ψ ω)`. Then `f : M → Q` is horizontal along `φ` if and only if the
contracted connections satisfy `∇'_ψ' (f m) = u • f (∇_ψ m)`. -/
theorem isSemilinearHorizontal_iff_contract (ψ' : Ω' ≃ₗ[B] B)
    (hψ : ∀ ω, ψ' (φ ω) = u * g (ψ ω)) :
    c.IsSemilinearHorizontal c' φ f ↔
      ∀ m, c'.contract ψ'.toLinearMap (f m) = u • f (c.contract ψ m) := by
  refine ⟨fun hf ↦ hf.contract hψ, fun h ↦ (isSemilinearHorizontal_iff c c' φ f).mpr fun m ↦ ?_⟩
  have hinj : Function.Injective (LinearMap.tensorComponent (M := Q) ψ'.toLinearMap) := by
    rw [LinearMap.tensorComponent_def, LinearMap.coe_comp]
    exact (TensorProduct.rid B Q).injective.comp (ψ'.lTensor Q).injective
  apply hinj
  rw [← contract_apply, h, contract_apply,
    LinearMap.tensorComponent_map_of_eq_mul (psi := ψ'.toLinearMap) hψ]

omit [Module R M] [IsScalarTower R A M] in
/-- For a comparison over a change of base, test horizontality on source generators
against generators of the target dual. Compatibility of the derivations makes the
Leibniz terms agree. The projective target factor lets
`TensorProduct.tensor_eq_of_forall_tensorComponent_eq` detect equality by contraction. -/
theorem isSemilinearHorizontal_iff_contract_on [Module.Projective B Ω']
    (c : ModuleConnection d M) (c' : ModuleConnection d' Q)
    (φ : Ω →ₛₗ[g] Ω') (f : M →ₛₗ[g] Q) (hd : ∀ a, φ (d a) = d' (g a))
    {s : Set (Module.Dual B Ω')} (hs : Submodule.span B s = ⊤)
    {t : Set M} (ht : Submodule.span A t = ⊤) :
    c.IsSemilinearHorizontal c' φ f ↔ ∀ ψ ∈ s, ∀ m ∈ t,
      c'.contract ψ (f m) = LinearMap.tensorComponent ψ (TensorProduct.map f φ (c m)) := by
  rw [isSemilinearHorizontal_iff]
  refine ⟨fun h ψ _ m _ ↦ by rw [contract_apply, h], fun h m ↦ ?_⟩
  have hm : m ∈ Submodule.span A t := by rw [ht]; exact Submodule.mem_top
  induction hm using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul a x _ hx => simp only [map_smulₛₗ, leibniz, map_add, TensorProduct.map_tmul, hd, hx]
  | mem x hx =>
    have he : LinearMap.tensorComponent.flip (c' (f x)) =
        LinearMap.tensorComponent.flip (TensorProduct.map f φ (c x)) := by
      apply LinearMap.ext_on hs
      exact fun ψ hψ ↦ by simpa only [LinearMap.flip_apply, contract_apply] using h ψ hψ x hx
    exact TensorProduct.tensor_eq_of_forall_tensorComponent_eq fun ψ ↦ LinearMap.congr_fun he ψ

end Semilinear

/-- Twisting a connection by `θ` shifts its contraction with `φ` by the contraction of `θ` with
`φ`. -/
@[simp]
theorem contract_addLinearMap (c : ModuleConnection d M) (θ : M →ₗ[A] M ⊗[A] Ω) (φ : Ω →ₗ[A] A) :
    (c.addLinearMap θ).contract φ =
      c.contract φ + (LinearMap.tensorComponent φ ∘ₗ θ).restrictScalars R := by
  ext m
  simp [contract_apply]

/-- Contracting the rank-one connection `d.rankOneConnection ω` with `φ` gives
`φ ∘ d + mulLeft (φ ω)`. -/
@[simp]
theorem contract_rankOneConnection [IsScalarTower R A Ω] (ω : Ω) (φ : Ω →ₗ[A] A) :
    (d.rankOneConnection ω).contract φ =
      (φ.compDer d).toLinearMap + LinearMap.mulLeft R (φ ω) := by
  rw [Derivation.rankOneConnection_eq_addLinearMap, contract_addLinearMap,
    contract_moduleConnection]
  ext a
  simp [LinearMap.tensorComponent_def, mul_comm]

variable [AddCommMonoid N] [Module A N] [Module R N] [IsScalarTower R A N]

/-- A horizontal linear map intertwines contraction by every functional. -/
theorem IsHorizontal.contract {c : ModuleConnection d M} {c' : ModuleConnection d N}
    {f : M →ₗ[A] N} (hf : c.IsHorizontal c' f) (φ : Ω →ₗ[A] A) (m : M) :
    c'.contract φ (f m) = f (c.contract φ m) := by
  simpa using ((isSemilinearHorizontal_id_iff c c' f).mpr hf).contract (ψ := φ) (ψ' := φ) (u := 1)
    (by simp) m

/-- For projective `Ω`, an `A`-linear map between connections for the same derivation is
horizontal exactly when it intertwines contractions by generators of the dual on source
generators. This includes `A`-linear pullback comparisons over a fixed base. -/
theorem isHorizontal_iff_contract_on [Module.Projective A Ω]
    (c : ModuleConnection d M) (c' : ModuleConnection d N) (f : M →ₗ[A] N)
    {s : Set (Module.Dual A Ω)} (hs : Submodule.span A s = ⊤)
    {t : Set M} (ht : Submodule.span A t = ⊤) :
    c.IsHorizontal c' f ↔ ∀ φ ∈ s, ∀ m ∈ t, c'.contract φ (f m) = f (c.contract φ m) := by
  rw [← isSemilinearHorizontal_id_iff,
    isSemilinearHorizontal_iff_contract_on c c' LinearMap.id f (fun _ ↦ rfl) hs ht]
  simp only [contract_apply, ← LinearMap.rTensor_def, LinearMap.tensorComponent_rTensor]

end TauCeti.ModuleConnection
