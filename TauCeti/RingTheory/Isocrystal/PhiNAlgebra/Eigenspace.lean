/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.RingTheory.Isocrystal.PhiNAlgebra.Basic
import TauCeti.Algebra.Module.LinearMap.Semilinear.Tower
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension

/-!
# Horizontal Frobenius eigenspaces of an extension of scalars

Let `S` be a `(φ, N)`-algebra over `(L, σ, c)` and let `M` be an `L`-module with a
`σ`-semilinear Frobenius `φ_M` and a linear monodromy `N_M`. The extension of scalars `S ⊗[L] M`
carries the diagonal operators `φ = φ_S ⊗ φ_M` and `N = N_S ⊗ 1 + 1 ⊗ N_M`. If
`N_M φ_M = c φ_M N_M`, then again `N φ = c φ N`.

For `a ∈ L`, the *horizontal eigenspace* `(S ⊗[L] M)^{N = 0, φ = a}` is a module over the ring
`S^{N = 0, φ = 1}`, and it is functorial in `(M, φ_M, N_M)`. For `S = B_st` and `a = 1` this is
the `B_e`-module `(B_st ⊗ M)^{N = 0, φ = 1}`, the sections over the punctured Fargues–Fontaine
curve of the bundle attached to `M`. For `S = B_st⁺` and `a = p ^ r` it is Colmez and Nizioł's
`X_st^r(M)`.

## Main definitions

* `TauCeti.PhiNAlgebra.tensorFrobenius`, `TauCeti.PhiNAlgebra.tensorMonodromy`: the diagonal
  operators on `S ⊗[L] M`.
* `TauCeti.PhiNAlgebra.horizontalEigenspace E P Φ N a`: the module `(S ⊗[L] M)^{N = 0, φ = a}`.
* `TauCeti.PhiNAlgebra.horizontalEigenspaceMap`: the map induced by an `L`-linear map commuting
  with the operators.

## Main results

* `TauCeti.PhiNAlgebra.tensorMonodromy_tensorFrobenius`: the relation `N φ = c φ N` on
  `S ⊗[L] M`.
* `TauCeti.PhiNAlgebra.horizontalEigenspaceMap_id`,
  `TauCeti.PhiNAlgebra.horizontalEigenspaceMap_comp`: functoriality.

## References

* P. Colmez and W. Nizioł, *On the cohomology of p-adic analytic spaces, II: The
  `C_st`-conjecture*, Duke Math. J. 174 (2025), §§5.3–5.4.
-/

public section

open TensorProduct

namespace TauCeti

namespace PhiNAlgebra

variable {E L : Type*} [CommRing E] [CommRing L] [Algebra E L] {σ : L ≃ₐ[E] L} {c : L}
  {S : Type*} [CommRing S] [Algebra L S] (P : PhiNAlgebra σ c S)
  {M M' M'' : Type*} [AddCommGroup M] [Module L M] [AddCommGroup M'] [Module L M']
  [AddCommGroup M''] [Module L M'']
  (Φ : M →ₛₗ[(σ : L →+* L)] M) (N : Module.End L M)
  (Φ' : M' →ₛₗ[(σ : L →+* L)] M') (N' : Module.End L M')
  (Φ'' : M'' →ₛₗ[(σ : L →+* L)] M'') (N'' : Module.End L M'')

/-! ### The diagonal operators -/

/-- `PhiNAlgebra.frobenius_algebraMap` for the ring homomorphism underlying `σ`. -/
private theorem frobenius_algebraMap_coe (a : L) :
    P.frobenius (algebraMap L S a) = algebraMap L S ((σ : L →+* L) a) :=
  P.frobenius_algebraMap a

/-- The diagonal Frobenius `φ_S ⊗ φ_M` on `S ⊗[L] M`: the scalar extension of `φ_M` along the
Frobenius of `S`. -/
noncomputable def tensorFrobenius : S ⊗[L] M →ₛₗ[(σ : L →+* L)] S ⊗[L] M :=
  (Φ.baseChangeₛₗ P.frobenius_algebraMap_coe).restrictScalarsₛₗ P.frobenius_algebraMap_coe

private theorem coe_tensorFrobenius :
    ⇑(P.tensorFrobenius Φ) = Φ.baseChangeₛₗ P.frobenius_algebraMap_coe :=
  LinearMap.coe_restrictScalarsₛₗ P.frobenius_algebraMap_coe _

/-- The diagonal Frobenius is the tensor product of the Frobenii of `S` and `M`. -/
theorem tensorFrobenius_eq_map :
    P.tensorFrobenius Φ = TensorProduct.map P.semilinearFrobenius Φ :=
  DFunLike.coe_injective <| (P.coe_tensorFrobenius Φ).trans <|
    LinearMap.coe_baseChangeₛₗ _ (fun _ ↦ by simp) Φ P.frobenius_algebraMap_coe

@[simp]
theorem tensorFrobenius_tmul (s : S) (m : M) :
    P.tensorFrobenius Φ (s ⊗ₜ m) = P.frobenius s ⊗ₜ Φ m := by
  rw [coe_tensorFrobenius, LinearMap.baseChangeₛₗ_tmul]

/-- The diagonal monodromy `N_S ⊗ 1 + 1 ⊗ N_M` on `S ⊗[L] M`. -/
noncomputable def tensorMonodromy : Module.End L (S ⊗[L] M) :=
  P.monodromy.toLinearMap.rTensor M + N.lTensor S

theorem tensorMonodromy_def :
    P.tensorMonodromy N = P.monodromy.toLinearMap.rTensor M + N.lTensor S := (rfl)

@[simp]
theorem tensorMonodromy_tmul (s : S) (m : M) :
    P.tensorMonodromy N (s ⊗ₜ m) = P.monodromy s ⊗ₜ m + s ⊗ₜ N m := by
  simp [tensorMonodromy_def]

/-- The diagonal Frobenius is semilinear over the Frobenius of `S`. -/
theorem tensorFrobenius_smul (s : S) (x : S ⊗[L] M) :
    P.tensorFrobenius Φ (s • x) = P.frobenius s • P.tensorFrobenius Φ x := by
  rw [coe_tensorFrobenius, map_smulₛₗ]

/-- The Leibniz rule for the diagonal monodromy. -/
theorem tensorMonodromy_smul (s : S) (x : S ⊗[L] M) :
    P.tensorMonodromy N (s • x) = P.monodromy s • x + s • P.tensorMonodromy N x := by
  induction x with
  | tmul t m =>
    simp only [smul_tmul', tensorMonodromy_tmul, smul_eq_mul, Derivation.leibniz, add_tmul,
      smul_add, mul_comm t]
    abel
  | add x y hx hy =>
    simp only [smul_add, map_add, hx, hy]
    abel

/-- If the monodromies of `S` and of `M` are both zero, so is the diagonal one. -/
@[simp]
theorem tensorMonodromy_ofFrobenius_zero {φ₀ : S →+* S}
    (hφ₀ : ∀ a : L, φ₀ (algebraMap L S a) = algebraMap L S (σ a)) :
    (ofFrobenius c φ₀ hφ₀).tensorMonodromy (0 : Module.End L M) = 0 := by
  simp [tensorMonodromy_def]

variable {Φ N Φ' N' Φ'' N''}

/-- **The Frobenius–monodromy relation** on `S ⊗[L] M`. -/
theorem tensorMonodromy_tensorFrobenius (hN : ∀ m, N (Φ m) = c • Φ (N m)) (x : S ⊗[L] M) :
    P.tensorMonodromy N (P.tensorFrobenius Φ x) =
      c • P.tensorFrobenius Φ (P.tensorMonodromy N x) := by
  induction x with
  | tmul s m => simp [hN, smul_tmul']
  | add x y hx hy => simp [hx, hy]

/-- The scalar extension of a map commuting with the Frobenii commutes with the diagonal ones. -/
theorem baseChange_tensorFrobenius {f : M →ₗ[L] M'} (hf : ∀ m, f (Φ m) = Φ' (f m))
    (x : S ⊗[L] M) :
    f.baseChange S (P.tensorFrobenius Φ x) = P.tensorFrobenius Φ' (f.baseChange S x) := by
  rw [coe_tensorFrobenius, coe_tensorFrobenius]
  exact LinearMap.congr_fun
    (LinearMap.baseChange_comp_baseChangeₛₗ_of_comm (LinearMap.ext hf) P.frobenius_algebraMap_coe) x

/-- The scalar extension of a map commuting with the monodromies commutes with the diagonal
ones. -/
theorem baseChange_tensorMonodromy {f : M →ₗ[L] M'} (hf : ∀ m, f (N m) = N' (f m))
    (x : S ⊗[L] M) :
    f.baseChange S (P.tensorMonodromy N x) = P.tensorMonodromy N' (f.baseChange S x) := by
  induction x with
  | tmul s m => simp [hf]
  | add x y hx hy => simp [hx, hy]

/-! ### Horizontal eigenspaces -/

variable [Algebra E S] [IsScalarTower E L S]

variable (E Φ N) in
/-- The **horizontal eigenspace** `(S ⊗[L] M)^{N = 0, φ = a}` of the diagonal operators, a module
over `S^{N = 0, φ = 1}`. For `S = B_st`, `a = 1` it is the `B_e`-module
`(B_st ⊗ M)^{N = 0, φ = 1}`. -/
def horizontalEigenspace (a : L) : Submodule (P.horizontalFixedSubalgebra E) (S ⊗[L] M) where
  carrier := {x | P.tensorMonodromy N x = 0 ∧ P.tensorFrobenius Φ x = a • x}
  add_mem' hx hy := ⟨by rw [map_add, hx.1, hy.1, add_zero], by rw [map_add, hx.2, hy.2, smul_add]⟩
  zero_mem' := by simp
  smul_mem' s x hx := by
    obtain ⟨hs, hs'⟩ := P.mem_horizontalFixedSubalgebra_iff.1 s.property
    exact ⟨by rw [Subalgebra.smul_def, tensorMonodromy_smul, hs, hx.1, zero_smul, smul_zero,
        add_zero],
      by rw [Subalgebra.smul_def, tensorFrobenius_smul, hs', hx.2, smul_comm]⟩

@[simp]
theorem mem_horizontalEigenspace_iff {a : L} {x : S ⊗[L] M} :
    x ∈ P.horizontalEigenspace E Φ N a ↔
      P.tensorMonodromy N x = 0 ∧ P.tensorFrobenius Φ x = a • x := Iff.rfl

/-- For the zero monodromies on `S` and `M`, the horizontal eigenspace is the Frobenius eigenspace
`(S ⊗[L] M)^{φ = a}`. -/
theorem mem_horizontalEigenspace_ofFrobenius_zero_iff {φ₀ : S →+* S}
    (hφ₀ : ∀ a : L, φ₀ (algebraMap L S a) = algebraMap L S (σ a)) {a : L} {x : S ⊗[L] M} :
    x ∈ (ofFrobenius c φ₀ hφ₀).horizontalEigenspace E Φ 0 a ↔
      (ofFrobenius c φ₀ hφ₀).tensorFrobenius Φ x = a • x := by
  simp

/-- The scalar extension of a map commuting with the operators preserves horizontal
eigenspaces. -/
theorem baseChange_mem_horizontalEigenspace {f : M →ₗ[L] M'} (hΦ : ∀ m, f (Φ m) = Φ' (f m))
    (hN : ∀ m, f (N m) = N' (f m)) {a : L} {x : S ⊗[L] M}
    (hx : x ∈ P.horizontalEigenspace E Φ N a) :
    f.baseChange S x ∈ P.horizontalEigenspace E Φ' N' a :=
  ⟨by rw [← P.baseChange_tensorMonodromy hN, hx.1, map_zero],
    by rw [← P.baseChange_tensorFrobenius hΦ, hx.2, LinearMap.map_smul_of_tower]⟩

variable (E) in
/-- The map of horizontal eigenspaces induced by a linear map commuting with the operators. -/
noncomputable def horizontalEigenspaceMap (f : M →ₗ[L] M') (hΦ : ∀ m, f (Φ m) = Φ' (f m))
    (hN : ∀ m, f (N m) = N' (f m)) (a : L) :
    P.horizontalEigenspace E Φ N a →ₗ[P.horizontalFixedSubalgebra E]
      P.horizontalEigenspace E Φ' N' a :=
  ((f.baseChange S).restrictScalars (P.horizontalFixedSubalgebra E)).restrict fun _ ↦
    P.baseChange_mem_horizontalEigenspace hΦ hN

@[simp]
theorem coe_horizontalEigenspaceMap_apply {f : M →ₗ[L] M'} (hΦ : ∀ m, f (Φ m) = Φ' (f m))
    (hN : ∀ m, f (N m) = N' (f m)) {a : L} (x : P.horizontalEigenspace E Φ N a) :
    (P.horizontalEigenspaceMap E f hΦ hN a x : S ⊗[L] M') = f.baseChange S x := (rfl)

@[simp]
theorem horizontalEigenspaceMap_id (a : L) :
    P.horizontalEigenspaceMap E (Φ := Φ) (N := N) LinearMap.id (fun _ ↦ rfl) (fun _ ↦ rfl) a =
      LinearMap.id := by
  ext x
  simp

theorem horizontalEigenspaceMap_comp {f : M →ₗ[L] M'} {g : M' →ₗ[L] M''}
    (hfΦ : ∀ m, f (Φ m) = Φ' (f m)) (hfN : ∀ m, f (N m) = N' (f m))
    (hgΦ : ∀ m, g (Φ' m) = Φ'' (g m)) (hgN : ∀ m, g (N' m) = N'' (g m)) (a : L) :
    P.horizontalEigenspaceMap E (g ∘ₗ f) (fun m ↦ by simp [hfΦ, hgΦ])
        (fun m ↦ by simp [hfN, hgN]) a =
      P.horizontalEigenspaceMap E g hgΦ hgN a ∘ₗ P.horizontalEigenspaceMap E f hfΦ hfN a := by
  ext x
  simp [LinearMap.baseChange_comp]

end PhiNAlgebra

end TauCeti
