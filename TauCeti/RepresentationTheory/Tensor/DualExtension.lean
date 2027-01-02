/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.TensorProduct.Matrix
public import Mathlib.RepresentationTheory.Character
public import TauCeti.GroupTheory.GroupAction.Involution
public import TauCeti.LinearAlgebra.TensorProduct.Swap
import TauCeti.LinearAlgebra.Trace.TensorProduct
import TauCeti.RepresentationTheory.Character.Basic

/-!
# Extending `V ⊗ V*` along an involution of the group

Let `ρ` be a representation of `G` on a module `V` over a commutative semiring, let `θ` be an
automorphism of `G` with `θ² = 1`, and let `B : V ≃ V*` be a linear equivalence that carries `ρ` to
the dual of `ρ ∘ θ`. Then the swap `v ⊗ φ ↦ B⁻¹ φ ⊗ B v` carries `ρ ⊗ ρ*` to its twist by `θ`, and
its square is the identity. No symmetry of the bilinear form `B` is needed, and the swap does not
change if `B` is multiplied by a unit. So `ρ ⊗ ρ*` has a canonical extension to `G ⋊ {1, -1}`, and
more generally to `G ⋊ W` for a group `W` that acts on `G` through a character `ε : W → {1, -1}`.

If `V` is a free module over a commutative ring, the character of the extension at `(g, w)` is
`tr ρ(g) tr ρ(g⁻¹)` if `ε w = 1`, and the twisted trace `tr ρ(g θ(g))` if `ε w = -1`.

If `V` is finite projective over a commutative ring, the hypothesis on `B` passes to the exterior
powers of `V` by `Representation.exteriorPowerDual_exteriorPower_apply`, so the construction applies
to all `⋀ᵈ V`.

## Main definitions

* `Representation.tprodDualExtension`: the extension of `ρ ⊗ ρ*` to `G ⋊ W`.

## Main results

* `Representation.tensorSwap_tprod_dual_apply`: the swap carries `ρ ⊗ ρ*` to its twist by `θ`.
* `Representation.character_tprodDualExtension_of_eq_one` and
  `Representation.character_tprodDualExtension_of_eq_neg_one`: the character of the extension, for
  a free module over a commutative ring.
* `Representation.tprodDualExtension_eq_one`: the extension is trivial if `V` is invertible, for
  instance free of rank one.
* `Representation.toMatrix_tprod_dual`: the matrix entries of `ρ ⊗ ρ*`.

## References

* Y. Liu, Y. Tian, L. Xiao, W. Zhang, X. Zhu, *On the Beilinson-Bloch-Kato conjecture for
  Rankin-Selberg motives*, Invent. Math. 228 (2022), Appendix B.1, for the exterior powers of the
  standard representation of `GL_N`.
-/

public section

open scoped Kronecker TensorProduct

namespace Representation

variable {k G V W : Type*} [Group G] [Group W]

section Swap

variable [CommSemiring k] [AddCommMonoid V] [Module k V]

/-- An element of the group that acts on `V` by a scalar acts trivially on `V ⊗ V*`. -/
theorem tprod_dual_apply_of_eq_smul {ρ : Representation k G V} {g : G} {c : k}
    (h : ρ g = c • 1) : ρ.tprod ρ.dual g = 1 := by
  have h' : c • ρ g⁻¹ = 1 := by
    rw [← mul_one (ρ g⁻¹), ← mul_smul_comm, ← h, ← map_mul, inv_mul_cancel, map_one]
  refine TensorProduct.ext' fun v φ ↦ ?_
  have hφ : c • (φ ∘ₗ ρ g⁻¹) = φ := by
    rw [← LinearMap.comp_smul, h', Module.End.one_eq_id, LinearMap.comp_id]
  rw [tprod_apply, TensorProduct.map_tmul, dual_apply, Module.Dual.transpose_apply, h,
    LinearMap.smul_apply, one_apply_eq_self, one_apply_eq_self, TensorProduct.smul_tmul, hφ]

/-- The matrix of `ρ ⊗ ρ*` at `g`, in the basis of `V ⊗ V*` given by a basis of `V` and its dual
basis, is the Kronecker product of the matrix of `ρ g` and the transposed matrix of `ρ g⁻¹`. -/
theorem toMatrix_tprod_dual {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k V)
    (ρ : Representation k G V) (g : G) :
    LinearMap.toMatrix (b.tensorProduct b.dualBasis) (b.tensorProduct b.dualBasis)
        (ρ.tprod ρ.dual g) =
      LinearMap.toMatrix b b (ρ g) ⊗ₖ (LinearMap.toMatrix b b (ρ g⁻¹)).transpose := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp [LinearMap.toMatrix_apply, Module.Dual.transpose_apply, mul_comm]

/-- If `B` carries `ρ` to the dual of `ρ ∘ θ`, for an involution `θ` of the group, then `B⁻¹`
carries the dual of `ρ` to `ρ ∘ θ`. -/
private theorem symm_dual_apply {ρ : Representation k G V} {θ : MulAut G} (hθ : θ * θ = 1)
    {B : V ≃ₗ[k] Module.Dual k V} (h : ∀ g v, B (ρ g v) = ρ.dual (θ g) (B v)) (g : G)
    (φ : Module.Dual k V) : B.symm (ρ.dual g φ) = ρ (θ g) (B.symm φ) := by
  rw [LinearEquiv.symm_apply_eq, h, LinearEquiv.apply_symm_apply, ← MulAut.mul_apply, hθ,
    MulAut.one_apply]

/-- If `B` carries `ρ` to the dual of `ρ ∘ θ`, for an involution `θ` of the group, then the swap
carries `ρ ⊗ ρ*` to its twist by `θ`. -/
theorem tensorSwap_tprod_dual_apply {ρ : Representation k G V} {θ : MulAut G} (hθ : θ * θ = 1)
    {B : V ≃ₗ[k] Module.Dual k V} (h : ∀ g v, B (ρ g v) = ρ.dual (θ g) (B v)) (g : G)
    (x : V ⊗[k] Module.Dual k V) :
    B.tensorSwap (ρ.tprod ρ.dual g x) = ρ.tprod ρ.dual (θ g) (B.tensorSwap x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul v φ =>
    rw [tprod_apply, TensorProduct.map_tmul, LinearEquiv.tensorSwap_tmul,
      LinearEquiv.tensorSwap_tmul, tprod_apply, TensorProduct.map_tmul, h, symm_dual_apply hθ h]

end Swap

section Extension

variable [CommSemiring k] [AddCommMonoid V] [Module k V]

variable (ρ : Representation k G V) (τ : ℤˣ →* MulAut G) (B : V ≃ₗ[k] Module.Dual k V)
  (h : ∀ g v, B (ρ g v) = ρ.dual (τ (-1) g) (B v)) (ε : W →* ℤˣ)

private theorem map_neg_one_mul_self : τ (-1) * τ (-1) = 1 := by
  rw [← map_mul, neg_one_mul, neg_neg, map_one]

include h in
/-- The hypothesis of the semidirect product for the action of `ℤˣ` by the swap. -/
private theorem tensorSwapHom_comp (u : ℤˣ) (g : G) :
    TauCeti.intUnitsHomOfMulSelfEqOne B.tensorSwap.toLinearMap B.tensorSwap_mul_self u *
        ρ.tprod ρ.dual g =
      ρ.tprod ρ.dual (τ u g) *
        TauCeti.intUnitsHomOfMulSelfEqOne B.tensorSwap.toLinearMap B.tensorSwap_mul_self u := by
  obtain rfl | rfl := Int.units_eq_one_or u
  · simp
  · rw [TauCeti.intUnitsHomOfMulSelfEqOne_neg_one]
    exact LinearMap.ext (tensorSwap_tprod_dual_apply (map_neg_one_mul_self τ) h g)

/-- **The extension of `ρ ⊗ ρ*` to `G ⋊ W`**, where `W` acts on `G` through `ε : W → {1, -1}` and an
involution `θ = τ (-1)`, for an equivalence `B : V ≃ V*` that carries `ρ` to the dual of `ρ ∘ θ`.
The element `(g, w)` acts by `ρ g ⊗ ρ* g`, preceded by the swap `v ⊗ φ ↦ B⁻¹ φ ⊗ B v` if
`ε w = -1`. -/
noncomputable def tprodDualExtension :
    Representation k (G ⋊[τ.comp ε] W) (V ⊗[k] Module.Dual k V) :=
  (Units.coeHom _).comp <| SemidirectProduct.lift (ρ.tprod ρ.dual).toHomUnits
    ((TauCeti.intUnitsHomOfMulSelfEqOne B.tensorSwap.toLinearMap
      B.tensorSwap_mul_self).toHomUnits.comp ε) fun w ↦ by
    ext1 g
    exact eq_mul_inv_iff_mul_eq.2 (Units.ext (tensorSwapHom_comp ρ τ B h (ε w) g).symm)

/-- The element `(g, w)` acts by `ρ g ⊗ ρ* g` after the action of the sign `ε w`. -/
private theorem tprodDualExtension_apply (x : G ⋊[τ.comp ε] W) :
    tprodDualExtension ρ τ B h ε x = ρ.tprod ρ.dual x.left *
      TauCeti.intUnitsHomOfMulSelfEqOne B.tensorSwap.toLinearMap B.tensorSwap_mul_self
        (ε x.right) := by
  simp [tprodDualExtension, SemidirectProduct.lift]

variable {ρ τ B ε}

/-- The action of `(g, w)` if `ε w = 1`. -/
theorem tprodDualExtension_apply_of_eq_one {x : G ⋊[τ.comp ε] W} (hx : ε x.right = 1) :
    tprodDualExtension ρ τ B h ε x = ρ.tprod ρ.dual x.left := by
  rw [tprodDualExtension_apply, hx, map_one, mul_one]

/-- The action of `(g, w)` if `ε w = -1`. -/
theorem tprodDualExtension_apply_of_eq_neg_one {x : G ⋊[τ.comp ε] W} (hx : ε x.right = -1) :
    tprodDualExtension ρ τ B h ε x = ρ.tprod ρ.dual x.left ∘ₗ B.tensorSwap.toLinearMap := by
  rw [tprodDualExtension_apply, hx, TauCeti.intUnitsHomOfMulSelfEqOne_neg_one,
    Module.End.mul_eq_comp]

/-- On `G`, the extension is `ρ ⊗ ρ*`. -/
@[simp]
theorem tprodDualExtension_inl (g : G) :
    tprodDualExtension ρ τ B h ε (.inl g) = ρ.tprod ρ.dual g :=
  tprodDualExtension_apply_of_eq_one h (by simp)

/-- On an invertible module, for instance a free module of rank one, the extension is the trivial
representation. -/
theorem tprodDualExtension_eq_one [Module.Invertible k V] : tprodDualExtension ρ τ B h ε = 1 := by
  have hρ (g : G) : ρ.tprod ρ.dual g = 1 := by
    obtain ⟨c, hc⟩ := (Module.Invertible.toModuleEnd_bijective k V).surjective (ρ g)
    exact tprod_dual_apply_of_eq_smul (c := c) (hc.symm.trans (LinearMap.ext fun v ↦ by simp))
  ext1 x
  obtain hx | hx := Int.units_eq_one_or (ε x.right)
  · rw [tprodDualExtension_apply_of_eq_one h hx, hρ, one_apply]
  · rw [tprodDualExtension_apply_of_eq_neg_one h hx, hρ, B.tensorSwap_eq_refl, one_apply,
      LinearEquiv.refl_toLinearMap, LinearMap.comp_id]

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
  rw [← character_dual, character, tprodDualExtension_apply_of_eq_one h hx, tprod_apply,
    LinearMap.trace_tensorProduct_map, character, character]

/-- **The character on the nontrivial component is a twisted trace**: if `ε w = -1`, the character
at `(g, w)` is the character of `ρ` at `g θ(g)`, for the involution `θ = τ (-1)`. -/
theorem character_tprodDualExtension_of_eq_neg_one {x : G ⋊[τ.comp ε] W} (hx : ε x.right = -1) :
    (tprodDualExtension ρ τ B h ε).character x = ρ.character (x.left * τ (-1) x.left) := by
  have : Module.Free k (Module.Dual k V) := .of_equiv B
  have hmap : ρ.tprod ρ.dual x.left ∘ₗ B.tensorSwap.toLinearMap =
      TensorProduct.map (ρ x.left ∘ₗ B.symm.toLinearMap) (ρ.dual x.left ∘ₗ B.toLinearMap) ∘ₗ
        (_root_.TensorProduct.comm k V (Module.Dual k V)).toLinearMap := by
    rw [LinearEquiv.toLinearMap_tensorSwap, tprod_apply, TensorProduct.map_comp,
      LinearMap.comp_assoc]
  have hB : B.symm.toLinearMap ∘ₗ ρ.dual x.left ∘ₗ B.toLinearMap = ρ (τ (-1) x.left) :=
    LinearMap.ext fun v ↦ by simp [symm_dual_apply (map_neg_one_mul_self τ) h, -dual_apply]
  rw [character, tprodDualExtension_apply_of_eq_neg_one h hx, hmap,
    LinearMap.trace_tensorProduct_map_comp_comm fun _ ↦ .equiv B, LinearMap.comp_assoc, hB,
    character, map_mul, Module.End.mul_eq_comp]

end Character

end Representation
