/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.TensorProduct.Matrix
public import Mathlib.RepresentationTheory.Character
public import TauCeti.GroupTheory.GroupAction.Involution
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.PairingDual
public import TauCeti.RepresentationTheory.ExteriorPower
import TauCeti.LinearAlgebra.Trace.Basic
import TauCeti.LinearAlgebra.Trace.TensorProduct
import TauCeti.RingTheory.TensorProduct.Finite

/-!
# Extending `V ⊗ V*` along an involution of the group

Let `ρ` be a representation of `G` on `V`, let `θ` be an automorphism of `G` with `θ² = 1`, and let
`B : V ≃ V*` be a linear equivalence that carries `ρ` to the dual of `ρ ∘ θ`. Then the swap
`v ⊗ φ ↦ B⁻¹ φ ⊗ B v` carries `ρ ⊗ ρ*` to its twist by `θ`, and its square is the identity. No
symmetry of the bilinear form `B` is needed, and the swap does not change if `B` is multiplied by a
unit. So `ρ ⊗ ρ*` has a canonical extension to `G ⋊ {1, -1}`, and more generally to `G ⋊ W` for a
group `W` that acts on `G` through a character `ε : W → {1, -1}`.

The character of the extension at `(g, w)` is `tr ρ(g) tr ρ(g⁻¹)` if `ε w = 1`, and the twisted
trace `tr ρ(g θ(g))` if `ε w = -1`.

The hypothesis on `B` passes to exterior powers, so the construction applies to all `⋀ᵈ V`.

## Main definitions

* `Representation.dualSwap`: the swap of `V ⊗ V*` defined by `B`.
* `Representation.tprodDualExtension`: the extension of `ρ ⊗ ρ*` to `G ⋊ W`.
* `LinearEquiv.exteriorPowerDual`: the equivalence `⋀ᵈ V ≃ (⋀ᵈ V)*` induced by `B`.

## Main results

* `Representation.dualSwap_dualSwap`: the swap is an involution.
* `Representation.character_tprodDualExtension_of_eq_one` and
  `Representation.character_tprodDualExtension_of_eq_neg_one`: the character of the extension.
* `Representation.tprodDualExtension_eq_one`: the extension is trivial if `V` has rank one.
* `Representation.toMatrix_tprod_dual`: the matrix entries of `ρ ⊗ ρ*`.
* `Representation.exteriorPowerDual_exteriorPower_apply`: the hypothesis on `B` passes to exterior
  powers.

## References

* Y. Liu, Y. Tian, L. Xiao, W. Zhang, X. Zhu, *On the Beilinson-Bloch-Kato conjecture for
  Rankin-Selberg motives*, Invent. Math. 228 (2022), Appendix B.1, for the exterior powers of the
  standard representation of `GL_N`.
-/

public section

open scoped Kronecker TensorProduct

namespace Representation

variable {k G V W : Type*} [Group G] [Group W]

section DualSwap

variable [CommSemiring k] [AddCommMonoid V] [Module k V]

/-- The swap of `V ⊗ V*` defined by a linear equivalence `B : V ≃ V*`: it sends `v ⊗ φ` to
`B⁻¹ φ ⊗ B v`. -/
noncomputable def dualSwap (B : V ≃ₗ[k] Module.Dual k V) :
    V ⊗[k] Module.Dual k V ≃ₗ[k] V ⊗[k] Module.Dual k V :=
  (_root_.TensorProduct.comm k V (Module.Dual k V)).trans (TensorProduct.congr B.symm B)

/-- The swap on pure tensors. -/
@[simp]
theorem dualSwap_tmul (B : V ≃ₗ[k] Module.Dual k V) (v : V) (φ : Module.Dual k V) :
    dualSwap B (v ⊗ₜ φ) = B.symm φ ⊗ₜ B v := by
  simp [dualSwap]

/-- The swap is the exchange of the factors followed by `B⁻¹ ⊗ B`. -/
theorem toLinearMap_dualSwap (B : V ≃ₗ[k] Module.Dual k V) :
    (dualSwap B).toLinearMap = TensorProduct.map B.symm.toLinearMap B.toLinearMap ∘ₗ
      (_root_.TensorProduct.comm k V (Module.Dual k V)).toLinearMap := by
  ext
  simp

/-- The swap is an involution. No symmetry of the bilinear form `B` is needed. -/
@[simp]
theorem dualSwap_dualSwap (B : V ≃ₗ[k] Module.Dual k V) (x : V ⊗[k] Module.Dual k V) :
    dualSwap B (dualSwap B x) = x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp [hx, hy]
  | tmul v φ => simp

/-- The square of the swap is the identity, in the ring of endomorphisms. -/
theorem dualSwap_mul_self (B : V ≃ₗ[k] Module.Dual k V) :
    ((dualSwap B).toLinearMap * (dualSwap B).toLinearMap : Module.End k _) = 1 :=
  LinearMap.ext (dualSwap_dualSwap B)

/-- The swap does not change if `B` is multiplied by a unit. -/
theorem dualSwap_smul (c : kˣ) (B : V ≃ₗ[k] Module.Dual k V) : dualSwap (c • B) = dualSwap B := by
  apply LinearEquiv.toLinearMap_injective
  ext v φ : 3
  have h : (c • B).symm φ = (↑c⁻¹ : k) • B.symm φ := by
    rw [LinearEquiv.symm_apply_eq]
    simp [smul_smul]
  simp only [TensorProduct.AlgebraTensorModule.curry_apply, LinearMap.restrictScalars_self,
    TensorProduct.curry_apply, LinearEquiv.coe_toLinearMap, dualSwap_tmul, h,
    LinearEquiv.smul_apply]
  rw [TensorProduct.smul_tmul_smul, Units.inv_mul, one_smul]

/-- On a free module of rank one, the swap is the identity. -/
theorem dualSwap_eq_refl (e : V ≃ₗ[k] k) (B : V ≃ₗ[k] Module.Dual k V) :
    dualSwap B = LinearEquiv.refl k _ := by
  have he (a : k) : e.symm a = a • e.symm 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  apply LinearEquiv.toLinearMap_injective
  ext v φ : 3
  obtain ⟨u, rfl⟩ := B.surjective φ
  obtain ⟨a, rfl⟩ := e.symm.surjective u
  obtain ⟨b, rfl⟩ := e.symm.surjective v
  simp only [TensorProduct.AlgebraTensorModule.curry_apply, LinearMap.restrictScalars_self,
    TensorProduct.curry_apply, LinearEquiv.coe_toLinearMap, dualSwap_tmul,
    LinearEquiv.symm_apply_apply, LinearEquiv.refl_apply]
  rw [he a, he b, map_smul, map_smul, TensorProduct.smul_tmul_smul, TensorProduct.smul_tmul_smul,
    mul_comm]

/-- An element of the group that acts on `V` by a scalar acts trivially on `V ⊗ V*`. -/
theorem tprod_dual_apply_of_eq_smul {ρ : Representation k G V} {g : G} {c : k}
    (h : ρ g = c • 1) : ρ.tprod ρ.dual g = 1 := by
  have h' : c • ρ g⁻¹ = 1 := by
    rw [← mul_one (ρ g⁻¹), ← mul_smul_comm, ← h, ← map_mul, inv_mul_cancel, map_one]
  ext v φ : 3
  have hφ : c • (φ ∘ₗ ρ g⁻¹) = φ := by
    rw [← LinearMap.comp_smul, h', Module.End.one_eq_id, LinearMap.comp_id]
  simp only [TensorProduct.AlgebraTensorModule.curry_apply, LinearMap.restrictScalars_self,
    TensorProduct.curry_apply, tprod_apply, TensorProduct.map_tmul, dual_apply, h,
    LinearMap.smul_apply, one_apply_eq_self, Module.Dual.transpose_apply]
  rw [TensorProduct.smul_tmul, hφ]

/-- The matrix of `ρ ⊗ ρ*` at `g`, in the basis of `V ⊗ V*` given by a basis of `V` and its dual
basis, is the Kronecker product of the matrix of `ρ g` and the transposed matrix of `ρ g⁻¹`. -/
theorem toMatrix_tprod_dual {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k V)
    (ρ : Representation k G V) (g : G) :
    LinearMap.toMatrix (b.tensorProduct b.dualBasis) (b.tensorProduct b.dualBasis)
        (ρ.tprod ρ.dual g) =
      LinearMap.toMatrix b b (ρ g) ⊗ₖ (LinearMap.toMatrix b b (ρ g⁻¹)).transpose := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp [LinearMap.toMatrix_apply, Module.Dual.transpose_apply, mul_comm]

/-- If `B` carries `ρ` to the dual of `ρ ∘ θ`, for an involution `θ` of the group, then the swap
carries `ρ ⊗ ρ*` to its twist by `θ`. -/
theorem dualSwap_tprod_dual_apply {ρ : Representation k G V} {θ : MulAut G} (hθ : θ * θ = 1)
    {B : V ≃ₗ[k] Module.Dual k V} (h : ∀ g v, B (ρ g v) = ρ.dual (θ g) (B v)) (g : G)
    (x : V ⊗[k] Module.Dual k V) :
    dualSwap B (ρ.tprod ρ.dual g x) = ρ.tprod ρ.dual (θ g) (dualSwap B x) := by
  have h' (φ : Module.Dual k V) : B.symm (ρ.dual g φ) = ρ (θ g) (B.symm φ) := by
    rw [LinearEquiv.symm_apply_eq, h, LinearEquiv.apply_symm_apply, ← MulAut.mul_apply, hθ,
      MulAut.one_apply]
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul v φ =>
    rw [tprod_apply, TensorProduct.map_tmul, dualSwap_tmul, dualSwap_tmul, tprod_apply,
      TensorProduct.map_tmul, h, h']

end DualSwap

section Extension

variable [CommSemiring k] [AddCommMonoid V] [Module k V]

variable (ρ : Representation k G V) (τ : ℤˣ →* MulAut G) (B : V ≃ₗ[k] Module.Dual k V)
  (h : ∀ g v, B (ρ g v) = ρ.dual (τ (-1) g) (B v)) (ε : W →* ℤˣ)

include h in
/-- The hypothesis of the semidirect product for the action of `ℤˣ` by the swap. -/
private theorem dualSwapHom_comp (u : ℤˣ) (g : G) :
    TauCeti.intUnitsHomOfMulSelfEqOne (dualSwap B).toLinearMap (dualSwap_mul_self B) u *
        ρ.tprod ρ.dual g =
      ρ.tprod ρ.dual (τ u g) *
        TauCeti.intUnitsHomOfMulSelfEqOne (dualSwap B).toLinearMap (dualSwap_mul_self B) u := by
  obtain rfl | rfl := Int.units_eq_one_or u
  · simp
  · rw [TauCeti.intUnitsHomOfMulSelfEqOne_neg_one]
    exact LinearMap.ext (dualSwap_tprod_dual_apply (by rw [← map_mul]; simp) h g)

/-- **The extension of `ρ ⊗ ρ*` to `G ⋊ W`**, where `W` acts on `G` through `ε : W → {1, -1}` and an
involution `θ = τ (-1)`, for an equivalence `B : V ≃ V*` that carries `ρ` to the dual of `ρ ∘ θ`.
The element `(g, w)` acts by `ρ g ⊗ ρ* g`, preceded by the swap `v ⊗ φ ↦ B⁻¹ φ ⊗ B v` if
`ε w = -1`. -/
noncomputable def tprodDualExtension :
    Representation k (G ⋊[τ.comp ε] W) (V ⊗[k] Module.Dual k V) where
  toFun x := ρ.tprod ρ.dual x.left *
    TauCeti.intUnitsHomOfMulSelfEqOne (dualSwap B).toLinearMap (dualSwap_mul_self B) (ε x.right)
  map_one' := by simp only [SemidirectProduct.one_left, SemidirectProduct.one_right, map_one,
    mul_one]
  map_mul' x y := by
    rw [SemidirectProduct.mul_left, SemidirectProduct.mul_right, map_mul, map_mul ε, map_mul,
      MonoidHom.comp_apply, mul_assoc, ← mul_assoc (ρ.tprod ρ.dual (τ _ _)),
      ← dualSwapHom_comp ρ τ B h]
    simp only [mul_assoc]

variable {ρ τ B ε}

/-- The action of `(g, w)` if `ε w = 1`. -/
theorem tprodDualExtension_apply_of_eq_one {x : G ⋊[τ.comp ε] W} (hx : ε x.right = 1) :
    tprodDualExtension ρ τ B h ε x = ρ.tprod ρ.dual x.left := by
  simp [tprodDualExtension, hx]

/-- The action of `(g, w)` if `ε w = -1`. -/
theorem tprodDualExtension_apply_of_eq_neg_one {x : G ⋊[τ.comp ε] W} (hx : ε x.right = -1) :
    tprodDualExtension ρ τ B h ε x = ρ.tprod ρ.dual x.left ∘ₗ (dualSwap B).toLinearMap := by
  rw [tprodDualExtension, MonoidHom.coe_mk, OneHom.coe_mk, hx,
    TauCeti.intUnitsHomOfMulSelfEqOne_neg_one, Module.End.mul_eq_comp]

/-- On `G`, the extension is `ρ ⊗ ρ*`. -/
@[simp]
theorem tprodDualExtension_inl (g : G) :
    tprodDualExtension ρ τ B h ε (.inl g) = ρ.tprod ρ.dual g :=
  tprodDualExtension_apply_of_eq_one h (by simp)

/-- On a free module of rank one, the extension is the trivial representation. -/
theorem tprodDualExtension_eq_one (e : V ≃ₗ[k] k) : tprodDualExtension ρ τ B h ε = 1 := by
  have hc (g : G) : ρ g = e (ρ g (e.symm 1)) • 1 := by
    ext v
    apply e.injective
    rw [show v = e v • e.symm 1 from e.injective (by simp)]
    simp [mul_comm]
  ext1 x
  obtain hx | hx := Int.units_eq_one_or (ε x.right)
  · rw [tprodDualExtension_apply_of_eq_one h hx, tprod_dual_apply_of_eq_smul (hc _),
      one_apply]
  · rw [tprodDualExtension_apply_of_eq_neg_one h hx, tprod_dual_apply_of_eq_smul (hc _),
      dualSwap_eq_refl e, one_apply]
    rfl

end Extension

section Character

variable [CommRing k] [AddCommGroup V] [Module k V] [Module.Free k V] {ρ : Representation k G V}
  {τ : ℤˣ →* MulAut G} {B : V ≃ₗ[k] Module.Dual k V}
  (h : ∀ g v, B (ρ g v) = ρ.dual (τ (-1) g) (B v)) {ε : W →* ℤˣ}

/-- If `ε w = 1`, the character at `(g, w)` is the product of the characters of `ρ` at `g` and
`g⁻¹`. -/
theorem character_tprodDualExtension_of_eq_one {x : G ⋊[τ.comp ε] W} (hx : ε x.right = 1) :
    (tprodDualExtension ρ τ B h ε).character x =
      ρ.character x.left * ρ.character x.left⁻¹ := by
  have : Module.Free k (Module.Dual k V) := .of_equiv B
  rw [character, tprodDualExtension_apply_of_eq_one h hx, tprod_apply,
    LinearMap.trace_tensorProduct_map, dual_apply, character, character]
  by_cases hV : Module.Finite k V
  · rw [LinearMap.trace_transpose']
  · rw [TauCeti.LinearMap.trace_eq_zero_of_not_finite hV]
    simp

/-- **The character on the nontrivial component is a twisted trace**: if `ε w = -1`, the character
at `(g, w)` is the character of `ρ` at `g θ(g)`, for the involution `θ = τ (-1)`. -/
theorem character_tprodDualExtension_of_eq_neg_one {x : G ⋊[τ.comp ε] W} (hx : ε x.right = -1) :
    (tprodDualExtension ρ τ B h ε).character x = ρ.character (x.left * τ (-1) x.left) := by
  have hB : B.symm.toLinearMap ∘ₗ ρ.dual x.left ∘ₗ B.toLinearMap = ρ (τ (-1) x.left) := by
    ext v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [LinearEquiv.symm_apply_eq, h, ← MulAut.mul_apply, ← map_mul]
    simp
  by_cases hV : Module.Finite k V
  swap
  · have hVV : ¬Module.Finite k (V ⊗[k] Module.Dual k V) := fun hfin ↦ by
      have : Module.Free k (Module.Dual k V) := .of_equiv B
      have : Nontrivial V := not_subsingleton_iff_nontrivial.1 fun _ ↦ hV inferInstance
      have : Nontrivial (Module.Dual k V) := B.symm.toEquiv.nontrivial
      exact hV (.of_tensorProduct_left hfin)
    rw [character, character, TauCeti.LinearMap.trace_eq_zero_of_not_finite hV,
      TauCeti.LinearMap.trace_eq_zero_of_not_finite hVV]
    simp
  have : Module.Free k (Module.Dual k V) := .of_equiv B
  have : Module.Finite k (Module.Dual k V) := .equiv B
  rw [character, tprodDualExtension_apply_of_eq_neg_one h hx, toLinearMap_dualSwap, tprod_apply,
    ← LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.trace_tensorProduct_map_comp_comm,
    LinearMap.comp_assoc, hB, character, map_mul, Module.End.mul_eq_comp]

end Character

section ExteriorPower

variable [CommRing k] [AddCommGroup V] [Module k V] [Module.Finite k V] [Module.Projective k V]

/-- The equivalence `⋀ᵈ V ≃ (⋀ᵈ V)*` induced by `B : V ≃ V*`. -/
noncomputable def _root_.LinearEquiv.exteriorPowerDual (B : V ≃ₗ[k] Module.Dual k V) (d : ℕ) :
    (⋀[k]^d V) ≃ₗ[k] Module.Dual k (⋀[k]^d V) :=
  (B.exteriorPower d).trans (_root_.exteriorPower.pairingDualEquiv k V d)

/-- The induced equivalence applies `B` to each factor and pairs the result with `⋀ᵈ V`. -/
theorem _root_.LinearEquiv.exteriorPowerDual_apply (B : V ≃ₗ[k] Module.Dual k V) (d : ℕ)
    (x : ⋀[k]^d V) : B.exteriorPowerDual d x =
      _root_.exteriorPower.pairingDual k V d (_root_.exteriorPower.map d B.toLinearMap x) := by
  rw [LinearEquiv.exteriorPowerDual, LinearEquiv.trans_apply,
    _root_.exteriorPower.coe_pairingDualEquiv, ← LinearEquiv.exteriorPower_toLinearMap]
  rfl

/-- On pure wedges, the induced form is a determinant. -/
@[simp]
theorem _root_.LinearEquiv.exteriorPowerDual_ιMulti_ιMulti (B : V ≃ₗ[k] Module.Dual k V) (d : ℕ)
    (v w : Fin d → V) :
    B.exteriorPowerDual d (_root_.exteriorPower.ιMulti k d v) (_root_.exteriorPower.ιMulti k d w) =
      (Matrix.of fun i j ↦ B (v j) (w i)).det := by
  simp [LinearEquiv.exteriorPowerDual_apply]

/-- If `B` intertwines two elements of the group through the dual, then so does the induced
equivalence on exterior powers. -/
theorem exteriorPowerDual_exteriorPower_apply {ρ : Representation k G V}
    {B : V ≃ₗ[k] Module.Dual k V} {g g' : G} (h : ∀ v, B (ρ g v) = ρ.dual g' (B v)) (d : ℕ)
    (x : ⋀[k]^d V) : B.exteriorPowerDual d (ρ.exteriorPower d g x) =
      (ρ.exteriorPower d).dual g' (B.exteriorPowerDual d x) := by
  have h' : B.toLinearMap ∘ₗ ρ g = (ρ g'⁻¹).dualMap ∘ₗ B.toLinearMap := LinearMap.ext h
  have h'' := LinearMap.congr_fun (_root_.exteriorPower.pairingDual_comp_map_dualMap d (ρ g'⁻¹))
    (_root_.exteriorPower.map d B.toLinearMap x)
  rw [LinearEquiv.exteriorPowerDual_apply, LinearEquiv.exteriorPowerDual_apply,
    exteriorPower_apply, ← LinearMap.comp_apply (_root_.exteriorPower.map d _),
    ← _root_.exteriorPower.map_comp, h', _root_.exteriorPower.map_comp]
  rw [LinearMap.comp_apply, dual_apply, exteriorPower_apply]
  exact h''

end ExteriorPower

end Representation
