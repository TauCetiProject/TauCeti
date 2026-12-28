/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Associated.Circle.Character
public import TauCeti.Topology.VectorBundle.SpinStructure.CliffordModule
public import TauCeti.Topology.VectorBundle.SpinStructure.Twist.Sign
public import TauCeti.Topology.VectorBundle.TensorProduct.Basic

/-!
# The spinor bundle of a twisted Spin structure

Let `s` be a Spin structure of rank `n ≥ 1` on a real vector bundle `E` with fibre inner products,
with principal `Spin(n)`-bundle `P`, and let `L` be a principal `ℤ/2`-bundle (a double cover) over
the same base. Its **flat complex line** is the line bundle `L_ℂ = L ×_{ℤ/2} ℂ` associated to the
sign character `ℤ/2 → {±1} ⊆ U(1)` (`ZMod.toCircleContinuousMonoidHom 2`): the complexification of
the flat real line bundle `L ×_{ℤ/2} ℝ`, a Hermitian line whose transition functions are the
`±1`-valued transition functions of `L`. Over the circle, the connected double cover gives the
complex Möbius line.

The twist `s.twist L` (`TauCeti.SpinStructure.twist`) has principal bundle `(P ×_X L) ×_μ Spin(n)`,
where `μ (g, ε) = g ε` multiplies by the central signs. This file shows that **twisting a Spin
structure by `L` tensors its spinor bundle with `L_ℂ`**:

`S(s.twist L)_x ≃ S(s)_x ⊗ (L_ℂ)_x`,  `[[(p, l), h], ψ] ↦ [p, h ψ] ⊗ [l, 1]`

(`TauCeti.SpinStructure.spinorBundleTwistEquiv`, `TauCeti.SpinStructure.spinorBundleTwistEquiv_mk`),
for the spinor bundles `S = P ×_{Spin(n)} W` of any Hermitian Clifford module `W`
(`TauCeti.SpinStructure.spinorBundle`). It is well defined because the central sign `ε` acts on
the spinors by the scalar `±1` it gives under the sign character
(`TauCeti.SpinorModel.realCliffordSpinDoubleCoverZero_inl_smul`): for `(p, l) = (p₀ g, l₀ ε)` the
point `[[(p, l), h], ψ]` is `[[(p₀, l₀), 1], g ε h ψ]`, and `ε` contributes the same sign as the one
relating `[l₀ ε, 1] = ±[l₀, 1]`.

The comparison intertwines Clifford multiplication by the vectors of `E` with Clifford
multiplication on the first factor (`TauCeti.SpinStructure.spinorBundleTwistEquiv_cliffordMul`),
because the twist does not change the frames of `E`
(`TauCeti.OrthonormalFrameLift.frameAt_twist_inl`). It is isometric on pure tensors,
`‖φ ⊗ e‖ = ‖φ‖ ‖e‖` (`TauCeti.SpinStructure.norm_spinorBundleTwistEquiv_symm_tmul`), and its
forward map is continuous on total spaces
(`TauCeti.SpinStructure.continuous_spinorBundleTwistEquiv`), for the `ℂ`-module topology on the
tensor product fibres (`TauCeti.ModuleTopology`), for which they form the tensor product vector
bundle of `TauCeti.Topology.VectorBundle.TensorProduct.Basic`.

For instance, over the circle with `E` the trivial line, where the antiperiodic Spin structure is
the twist of the periodic one by the connected double cover, the antiperiodic spinor bundle is the
periodic one tensored with the complex Möbius line.

The construction follows the twist of the half-spinor bundles of a `Spinᶜ` structure by a principal
`U(1)`-bundle (`TauCeti.SpinCStructure.halfSpinorBundleTwistEquiv`), with the central circle
replaced by the central signs and the line of the circle bundle by the line of the sign character.

## Main definitions

* `TauCeti.SpinStructure.spinorBundleTwistEquiv`: `S(s.twist L)_x ≃ S(s)_x ⊗ (L_ℂ)_x`.

## Main results

* `TauCeti.SpinStructure.spinorBundleTwistEquiv_mk`,
  `TauCeti.SpinStructure.spinorBundleTwistEquiv_mk_inl`: the comparison in frames, and
  `TauCeti.SpinStructure.spinorBundleTwistEquiv_symm_tmul` for its inverse.
* `TauCeti.SpinStructure.spinorBundleTwistEquiv_cliffordMul`: the comparison intertwines Clifford
  multiplication.
* `TauCeti.SpinStructure.norm_spinorBundleTwistEquiv_symm_tmul`: the comparison is isometric on
  pure tensors.
* `TauCeti.SpinStructure.continuous_spinorBundleTwistEquiv`: the forward comparison is continuous
  on total spaces, and `TauCeti.SpinStructure.continuous_spinorBundleTwistEquiv_symm_tmul`: pure
  tensors of continuous sections of `S(s)` and `L_ℂ` are continuous spinor fields of the twist.

## References

* H. B. Lawson, M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989, Chapter II,
  §1 and §3.
* L. I. Nicolaescu, *Lectures on the Geometry of Manifolds*, 3rd ed., World Scientific, 2020,
  Remark 12.2.28.
-/

public section

noncomputable section

open Bundle MulOpposite CliffordAlgebra TauCeti.PrincipalBundle
open scoped TensorProduct TauCeti.ModuleTopology

namespace TauCeti

/-- The cyclic group of order two, the kernel `{1, -1}` of `Spin(n) → SO(n)`. -/
local notation "C₂" => Multiplicative (ZMod 2)

/-- The sign character `ℤ/2 → {±1} ⊆ U(1)`. -/
local notation "σ" => ZMod.toCircleContinuousMonoidHom 2

namespace SpinStructure

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F E]
  [VectorBundle ℝ F E]
  (L : X → Type) [TopologicalSpace (TotalSpace C₂ L)] [∀ x, TopologicalSpace (L x)]
  [FiberBundle C₂ L] [∀ x, MulAction C₂ᵐᵒᵖ (L x)] [PrincipalBundle C₂ L]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ} [NeZero n]
  {Q : QuadraticForm ℝ V} (hQ : ∀ v, Q v = -‖v‖ ^ 2) (b : OrthonormalBasis (Fin n) ℝ V)
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))

/-- Multiplication by the central signs, along which the twist extends the fibre product. -/
local notation "μ" => realCliffordSpinMulSign n
local notation "hμ" => continuous_realCliffordSpinMulSign n

/-- The flat complex line `L_ℂ = L ×_{ℤ/2} ℂ` of the double cover `L`. -/
local notation "Lℂ" => AssociatedBundle C₂ L (CharacterLine σ)

variable {hQ b ρ hρ}

/-- The comparison of spinor bundles read in the frames `[(p₀, l₀), 1]`, `p₀` and `l₀`:
`[[(p₀, l₀), 1], ψ] ↦ [p₀, ψ] ⊗ [l₀, 1]`. -/
private def spinorBundleTwistLinearEquiv (s : SpinStructure F E n) {x : X} (p₀ : s.P x)
    (l₀ : L x) :
    (s.twist L).spinorBundle hQ b ρ hρ x ≃ₗ[ℂ] s.spinorBundle hQ b ρ hρ x ⊗[ℂ] Lℂ x :=
  (AssociatedBundle.mkContinuousLinearEquiv ℂ (realCliffordSpinGroupZero n)
      (F := SpinorModel hQ b ρ hρ) (P := Extend (FiberProd s.P L) μ hμ)
      (Extend.inl μ hμ (FiberProd.mk p₀ l₀))).symm.toLinearEquiv ≪≫ₗ
    (TensorProduct.rid ℂ (SpinorModel hQ b ρ hρ)).symm ≪≫ₗ
    TensorProduct.congr
      (AssociatedBundle.mkContinuousLinearEquiv ℂ (realCliffordSpinGroupZero n) p₀).toLinearEquiv
      ((CharacterLine.toComplex σ).symm.toLinearEquiv ≪≫ₗ
        (AssociatedBundle.mkContinuousLinearEquiv ℂ C₂ l₀).toLinearEquiv)

/-- The comparison of spinor bundles in its reference frames, as a composite. -/
private theorem spinorBundleTwistLinearEquiv_apply (s : SpinStructure F E n) {x : X} (p₀ : s.P x)
    (l₀ : L x)
    (z : AssociatedBundle (realCliffordSpinGroupZero n) (Extend (FiberProd s.P L) μ hμ)
      (SpinorModel hQ b ρ hρ) x) :
    spinorBundleTwistLinearEquiv L s p₀ l₀ z =
      TensorProduct.congr
        (AssociatedBundle.mkContinuousLinearEquiv ℂ (realCliffordSpinGroupZero n) p₀).toLinearEquiv
        ((CharacterLine.toComplex σ).symm.toLinearEquiv ≪≫ₗ
          (AssociatedBundle.mkContinuousLinearEquiv ℂ C₂ l₀).toLinearEquiv)
        ((TensorProduct.rid ℂ (SpinorModel hQ b ρ hρ)).symm
          ((AssociatedBundle.mkContinuousLinearEquiv ℂ (realCliffordSpinGroupZero n)
            (Extend.inl μ hμ (FiberProd.mk p₀ l₀))).symm z)) :=
  (rfl)

/-- The comparison of spinor bundles in every frame, whatever its reference frames:
`[[(p, l), h], ψ] ↦ [p, h ψ] ⊗ [l, 1]`. -/
private theorem spinorBundleTwistLinearEquiv_mk (s : SpinStructure F E n) {x : X}
    (p₀ p : s.P x) (l₀ l : L x) (h : realCliffordSpinGroupZero n) (ψ : SpinorModel hQ b ρ hρ) :
    spinorBundleTwistLinearEquiv L s p₀ l₀
        (AssociatedBundle.mk (P := Extend (FiberProd s.P L) μ hμ) (realCliffordSpinGroupZero n)
          (Extend.mk μ hμ (FiberProd.mk p l) h) ψ) =
      AssociatedBundle.mk (realCliffordSpinGroupZero n) p (h • ψ) ⊗ₜ[ℂ]
        AssociatedBundle.mk C₂ l ((CharacterLine.toComplex σ).symm 1) := by
  -- Write `(p, l) = (p₀, l₀) • (g, ε)`; then `[[(p, l), h], ψ] = [[(p₀, l₀), 1], g ε h ψ]`.
  obtain ⟨g, rfl⟩ : ∃ g, op g • p₀ = p :=
    ⟨_, smul_division (G := realCliffordSpinGroupZero n) p₀ p⟩
  obtain ⟨ε, rfl⟩ : ∃ ε, op ε • l₀ = l := ⟨_, smul_division (G := C₂) l₀ l⟩
  rw [← FiberProd.op_smul_mk, Extend.mk_smul, ← Extend.smul_inl, AssociatedBundle.mk_smul,
    spinorBundleTwistLinearEquiv_apply, AssociatedBundle.mkContinuousLinearEquiv_symm_apply_mk,
    division_self, one_smul]
  -- `ε` acts on the spinors and on the line of the sign character by the same sign.
  simp only [ContinuousLinearEquiv.toLinearEquiv_symm, realCliffordSpinMulSign_apply,
    TensorProduct.rid_symm_apply, TensorProduct.congr_tmul, ContinuousLinearEquiv.coe_toLinearEquiv,
    AssociatedBundle.mkContinuousLinearEquiv_apply, LinearEquiv.trans_apply,
    ContinuousLinearEquiv.coe_symm_toLinearEquiv, mul_smul,
    SpinorModel.realCliffordSpinDoubleCoverZero_inl_smul, AssociatedBundle.mk_smul,
    CharacterLine.smul_def, smul_comm g]
  rw [AssociatedBundle.mk_smul_scalar, AssociatedBundle.mk_smul_scalar, TensorProduct.smul_tmul]

variable (hQ b ρ hρ) in
/-- **The spinor bundle of a twisted Spin structure**: twisting a Spin structure `s` by a principal
`ℤ/2`-bundle `L` tensors its spinor bundle with the flat complex line `L_ℂ = L ×_{ℤ/2} ℂ` of the
sign character,

`S(s.twist L)_x ≃ S(s)_x ⊗ (L_ℂ)_x`,  `[[(p, l), h], ψ] ↦ [p, h ψ] ⊗ [l, 1]`

(`TauCeti.SpinStructure.spinorBundleTwistEquiv_mk`). It intertwines Clifford multiplication
(`TauCeti.SpinStructure.spinorBundleTwistEquiv_cliffordMul`), and its forward map is continuous on
total spaces (`TauCeti.SpinStructure.continuous_spinorBundleTwistEquiv`). -/
def spinorBundleTwistEquiv (s : SpinStructure F E n) (x : X) :
    (s.twist L).spinorBundle hQ b ρ hρ x ≃L[ℂ] s.spinorBundle hQ b ρ hρ x ⊗[ℂ] Lℂ x :=
  (spinorBundleTwistLinearEquiv L s
    ((FiberBundle.homeomorphAt (realCliffordSpinGroupZero n) s.P x).symm 1)
    ((FiberBundle.homeomorphAt C₂ L x).symm 1)).toContinuousLinearEquivOfIsModuleTopology

/-- **The comparison of spinor bundles in a frame**: `[[(p, l), h], ψ] ↦ [p, h ψ] ⊗ [l, 1]`. -/
@[simp]
theorem spinorBundleTwistEquiv_mk (s : SpinStructure F E n) {x : X} (p : s.P x) (l : L x)
    (h : realCliffordSpinGroupZero n) (ψ : SpinorModel hQ b ρ hρ) :
    s.spinorBundleTwistEquiv L hQ b ρ hρ x
        (AssociatedBundle.mk (P := Extend (FiberProd s.P L) μ hμ) (realCliffordSpinGroupZero n)
          (Extend.mk μ hμ (FiberProd.mk p l) h) ψ) =
      AssociatedBundle.mk (realCliffordSpinGroupZero n) p (h • ψ) ⊗ₜ[ℂ]
        AssociatedBundle.mk C₂ l ((CharacterLine.toComplex σ).symm 1) :=
  (congrFun (LinearEquiv.coe_toContinuousLinearEquivOfIsModuleTopology _) _).trans
    (spinorBundleTwistLinearEquiv_mk L s _ p _ l h ψ)

/-- **The comparison of spinor bundles at `[(p, l), 1]`**: `[[(p, l), 1], ψ] ↦ [p, ψ] ⊗ [l, 1]`. -/
@[simp]
theorem spinorBundleTwistEquiv_mk_inl (s : SpinStructure F E n) {x : X} (p : s.P x) (l : L x)
    (ψ : SpinorModel hQ b ρ hρ) :
    s.spinorBundleTwistEquiv L hQ b ρ hρ x
        (AssociatedBundle.mk (realCliffordSpinGroupZero n)
          (Extend.inl μ hμ (P := FiberProd s.P L) (FiberProd.mk p l)) ψ) =
      AssociatedBundle.mk (realCliffordSpinGroupZero n) p ψ ⊗ₜ[ℂ]
        AssociatedBundle.mk C₂ l ((CharacterLine.toComplex σ).symm 1) := by
  rw [Extend.inl_def]
  exact (spinorBundleTwistEquiv_mk L s p l 1 ψ).trans (by rw [one_smul])

/-- **The inverse comparison of spinor bundles on pure tensors**:
`[p, ψ] ⊗ [l, w] ↦ [[(p, l), 1], w ψ]`, for `w` in the line of the sign character, read in `ℂ`. -/
@[simp]
theorem spinorBundleTwistEquiv_symm_tmul (s : SpinStructure F E n) {x : X} (p : s.P x) (l : L x)
    (ψ : SpinorModel hQ b ρ hρ) (w : CharacterLine σ) :
    (s.spinorBundleTwistEquiv L hQ b ρ hρ x).symm
        (AssociatedBundle.mk (realCliffordSpinGroupZero n) p ψ ⊗ₜ[ℂ] AssociatedBundle.mk C₂ l w) =
      AssociatedBundle.mk (realCliffordSpinGroupZero n)
        (Extend.inl μ hμ (P := FiberProd s.P L) (FiberProd.mk p l))
        (CharacterLine.toComplex σ w • ψ) := by
  refine (ContinuousLinearEquiv.symm_apply_eq _).2
    ((?_ : _ = _).trans (spinorBundleTwistEquiv_mk_inl L s p l _).symm)
  -- `[l, w] = w [l, 1]`.
  rw [AssociatedBundle.mk_smul_scalar, TensorProduct.smul_tmul, ← AssociatedBundle.mk_smul_scalar,
    ← map_smul, smul_eq_mul, mul_one, ContinuousLinearEquiv.symm_apply_apply]

/-- **The comparison of spinor bundles intertwines Clifford multiplication**: under
`S(s.twist L)_x ≃ S(s)_x ⊗ (L_ℂ)_x`, Clifford multiplication by `v ∈ E x` on the twist is Clifford
multiplication by `v` on the first factor. -/
theorem spinorBundleTwistEquiv_cliffordMul (s : SpinStructure F E n) {x : X} (v : E x)
    (ψ : (s.twist L).spinorBundle hQ b ρ hρ x) :
    s.spinorBundleTwistEquiv L hQ b ρ hρ x ((s.twist L).cliffordMul hQ b ρ hρ x v ψ) =
      TensorProduct.map (s.cliffordMul hQ b ρ hρ x v) LinearMap.id
        (s.spinorBundleTwistEquiv L hQ b ρ hρ x ψ) := by
  obtain ⟨p⟩ := s.nonempty_P x
  obtain ⟨l⟩ : Nonempty (L x) := ⟨(FiberBundle.homeomorphAt C₂ L x).symm 1⟩
  obtain ⟨ψ, rfl⟩ := (AssociatedBundle.mk_bijective (G := realCliffordSpinGroupZero n)
    (F := SpinorModel hQ b ρ hρ) (P := (s.twist L).P)
    (Extend.inl μ hμ (P := FiberProd s.P L) (FiberProd.mk p l))).2 ψ
  -- The fibre `(s.twist L).P x` is that of the extension `Extend (P ×_X L)`, by definition of the
  -- twist, so the frame formulas for both apply to `[(p, l), 1]`.
  refine (congrArg (s.spinorBundleTwistEquiv L hQ b ρ hρ x)
    (cliffordMul_mk (s.twist L) _ v ψ)).trans ((spinorBundleTwistEquiv_mk_inl L s p l _).trans ?_)
  refine Eq.trans ?_ (congrArg _ (spinorBundleTwistEquiv_mk_inl L s p l ψ)).symm
  -- The twist does not change the frames of `E`, nor their vector frames.
  have hκ : (s.twist L).vectorFrame b
      (Extend.inl μ hμ (P := FiberProd s.P L) (FiberProd.mk p l)) = s.vectorFrame b p :=
    OrthonormalFrameLift.vectorFrame_eq_of_frameAt_eq
      (OrthonormalFrameLift.frameAt_twist_inl s _ _ _ _ _ p l)
  rw [TensorProduct.map_tmul, cliffordMul_mk, LinearMap.id_apply, hκ]

/-- **The comparison of spinor bundles is isometric on pure tensors**: under
`S(s.twist L)_x ≃ S(s)_x ⊗ (L_ℂ)_x`, `‖φ ⊗ e‖ = ‖φ‖ ‖e‖`. -/
@[simp]
theorem norm_spinorBundleTwistEquiv_symm_tmul (s : SpinStructure F E n) {x : X}
    (φ : s.spinorBundle hQ b ρ hρ x) (e : Lℂ x) :
    ‖(s.spinorBundleTwistEquiv L hQ b ρ hρ x).symm (φ ⊗ₜ[ℂ] e)‖ = ‖φ‖ * ‖e‖ := by
  obtain ⟨p, φ, rfl⟩ := AssociatedBundle.exists_mk φ
  obtain ⟨l, w, rfl⟩ := AssociatedBundle.exists_mk e
  rw [spinorBundleTwistEquiv_symm_tmul]
  -- The spinor bundles and the line of the sign character are associated bundles, whose frames
  -- are isometries.
  refine (AssociatedBundle.norm_mk (G := realCliffordSpinGroupZero n) _ _).trans ?_
  rw [norm_smul, mul_comm, AssociatedBundle.norm_mk, AssociatedBundle.norm_mk,
    CharacterLine.norm_toComplex]

variable (hQ b ρ hρ) in
/-- **The comparison of spinor bundles is continuous** on total spaces. -/
theorem continuous_spinorBundleTwistEquiv (s : SpinStructure F E n) :
    Continuous fun v : TotalSpace (SpinorModel hQ b ρ hρ) ((s.twist L).spinorBundle hQ b ρ hρ) ↦
      TotalSpace.mk' (ProjectiveTensor ℂ (SpinorModel hQ b ρ hρ) (CharacterLine σ))
        (E := fun x ↦ s.spinorBundle hQ b ρ hρ x ⊗[ℂ] Lℂ x)
        v.proj (s.spinorBundleTwistEquiv L hQ b ρ hρ v.proj v.snd) := by
  -- The total space of the spinor bundle of the twist is an open quotient of
  -- `((P ×_X L) × Spin(n)) × W`, on which the comparison is `(((p, l), h), ψ) ↦ [p, h ψ] ⊗ [l, 1]`.
  refine ((AssociatedBundle.isOpenQuotientMap_totalSpaceMk_mk (realCliffordSpinGroupZero n)
    (Extend (FiberProd s.P L) μ hμ) (SpinorModel hQ b ρ hρ)).comp
      ((Extend.isOpenQuotientMap_totalSpaceMk_mk (FiberProd s.P L) μ hμ).prodMap
        IsOpenQuotientMap.id)).continuous_comp_iff.1 ?_
  have hp : Continuous fun y : (TotalSpace (realCliffordSpinGroupZero n × C₂)
      (FiberProd s.P L) × realCliffordSpinGroupZero n) × SpinorModel hQ b ρ hρ ↦
      TotalSpace.mk' (SpinorModel hQ b ρ hρ) (E := s.spinorBundle hQ b ρ hρ) y.1.1.proj
        (AssociatedBundle.mk (realCliffordSpinGroupZero n) y.1.1.snd.fst (y.1.2 • y.2)) :=
    (FiberProd.continuous_totalSpaceMk_fst.comp (continuous_fst.comp continuous_fst))
      |>.totalSpaceMk_associatedBundleMk ((continuous_snd.comp continuous_fst).smul continuous_snd)
  have hl : Continuous fun y : (TotalSpace (realCliffordSpinGroupZero n × C₂)
      (FiberProd s.P L) × realCliffordSpinGroupZero n) × SpinorModel hQ b ρ hρ ↦
      TotalSpace.mk' (CharacterLine σ) (E := Lℂ) y.1.1.proj
        (AssociatedBundle.mk C₂ y.1.1.snd.snd ((CharacterLine.toComplex σ).symm 1)) :=
    (FiberProd.continuous_totalSpaceMk_snd.comp (continuous_fst.comp continuous_fst))
      |>.totalSpaceMk_associatedBundleMk continuous_const
  exact (hp.tmul_section hl).congr fun _ ↦
    congrArg (TotalSpace.mk _) (spinorBundleTwistEquiv_mk ..).symm

/-- **Pure tensors of continuous sections are continuous spinor fields of the twist**: for a
continuous section `φ` of `S(s)` and a continuous section `τ` of `L_ℂ`, the section of
`S(s.twist L)` corresponding to `x ↦ φ x ⊗ τ x` under `S(s.twist L)_x ≃ S(s)_x ⊗ (L_ℂ)_x` is
continuous. -/
theorem continuous_spinorBundleTwistEquiv_symm_tmul (s : SpinStructure F E n)
    {φ : ∀ x, s.spinorBundle hQ b ρ hρ x} {τ : ∀ x, Lℂ x}
    (hφ : Continuous fun x ↦ TotalSpace.mk' (SpinorModel hQ b ρ hρ) x (φ x))
    (hτ : Continuous fun x ↦ TotalSpace.mk' (CharacterLine σ) (E := Lℂ) x (τ x)) :
    Continuous fun x ↦ TotalSpace.mk' (SpinorModel hQ b ρ hρ) x
      ((s.spinorBundleTwistEquiv L hQ b ρ hρ x).symm (φ x ⊗ₜ[ℂ] τ x)) :=
  continuous_totalSpaceMk_bundle_symm _ (s.continuous_spinorBundleTwistEquiv L hQ b ρ hρ)
    (hφ.tmul_section hτ)

end SpinStructure

end TauCeti
