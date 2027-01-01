/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.ContinuousMap.Star
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.UniformSpace.ProdApproximation
public import TauCeti.Algebra.Star.TensorProductLift
import TauCeti.Topology.ContinuousMap.StoneWeierstrass.Products

/-!
# The star homomorphism `C(X) ⊗ C(Y) → C(X × Y)`

For topological spaces `X` and `Y` and a topological commutative star ring `R`,
`TauCeti.continuousMapTensorHom R X Y : C(X, R) ⊗[R] C(Y, R) →⋆ₙₐ[R] C(X × Y, R)` sends
`f ⊗ g` to `(x, y) ↦ f x * g y`. It is the star homomorphism version of Mathlib's linear map
`ContinuousMap.tensorHom` (`TauCeti.coe_continuousMapTensorHom`).

For Tychonoff `X` and `Y` and `RCLike 𝕜`, the Stone–Weierstrass theorem shows that it
has dense range (`TauCeti.denseRange_continuousMapTensorHom`), and therefore so does Mathlib's
`ContinuousMap.tensorHom` (`ContinuousMap.denseRange_tensorHom_of_rclike`). Mathlib proves
`ContinuousMap.denseRange_tensorHom` for compact Hausdorff totally disconnected `X` and compact `Y`.
-/

public section

noncomputable section

open TensorProduct

namespace TauCeti

variable (R : Type*) [CommRing R] [StarRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [ContinuousStar R]
variable (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]

/-- The star homomorphism `C(X, R) ⊗[R] C(Y, R) → C(X × Y, R)`,
`f ⊗ g ↦ ((x, y) ↦ f x * g y)`. -/
def continuousMapTensorHom : C(X, R) ⊗[R] C(Y, R) →⋆ₙₐ[R] C(X × Y, R) :=
  Algebra.TensorProduct.liftNonUnitalStarAlgHom
    (ContinuousMap.compStarAlgHom' R R (ContinuousMap.fst : C(X × Y, X))).toNonUnitalStarAlgHom
    (ContinuousMap.compStarAlgHom' R R (ContinuousMap.snd : C(X × Y, Y))).toNonUnitalStarAlgHom
    fun _ _ ↦ Commute.all _ _

variable {R X Y}

/-- `TauCeti.continuousMapTensorHom` is Mathlib's linear map `ContinuousMap.tensorHom`. -/
theorem coe_continuousMapTensorHom :
    ⇑(continuousMapTensorHom R X Y) =
      ⇑(ContinuousMap.tensorHom : C(X, R) ⊗[R] C(Y, R) →ₗ[R] C(X × Y, R)) := by
  funext z
  induction z using TensorProduct.inductionOn with
  | tmul f g => ext; simp [continuousMapTensorHom]
  | add z z' hz hz' => rw [map_add, map_add, hz, hz']

@[simp]
theorem continuousMapTensorHom_tmul_apply (f : C(X, R)) (g : C(Y, R)) (p : X × Y) :
    continuousMapTensorHom R X Y (f ⊗ₜ g) p = f p.1 * g p.2 := by
  rw [coe_continuousMapTensorHom, ContinuousMap.tensorHom_tmul, ContinuousMap.prodMul_apply]

variable {𝕜 : Type*} [RCLike 𝕜]
variable [T35Space X] [T35Space Y]

/-- **Stone–Weierstrass**: the functions `(x, y) ↦ Σ fᵢ x * gᵢ y` are dense in `C(X × Y, 𝕜)`. -/
theorem denseRange_continuousMapTensorHom : DenseRange (continuousMapTensorHom 𝕜 X Y) := by
  rw [coe_continuousMapTensorHom]
  have hd := (ContinuousMap.dense_span_mul_comp_iff (𝕜 := 𝕜)
    (ContinuousMap.fst : C(X × Y, X)) ContinuousMap.snd).2 fun _ _ h ↦ by
      simpa only [ContinuousMap.prod_eval, ContinuousMap.fst_apply, ContinuousMap.snd_apply,
        Prod.mk.eta] using h
  apply hd.mono
  rw [← LinearMap.coe_range, SetLike.coe_subset_coe, Submodule.span_le]
  rintro _ ⟨f, g, rfl⟩
  exact ⟨f ⊗ₜ g, by ext; simp⟩

/-- Mathlib's linear map `ContinuousMap.tensorHom : C(X, 𝕜) ⊗[𝕜] C(Y, 𝕜) → C(X × Y, 𝕜)` has
dense range for Tychonoff `X` and `Y`. -/
theorem _root_.ContinuousMap.denseRange_tensorHom_of_rclike :
    DenseRange (ContinuousMap.tensorHom : C(X, 𝕜) ⊗[𝕜] C(Y, 𝕜) → C(X × Y, 𝕜)) :=
  coe_continuousMapTensorHom (R := 𝕜) (X := X) (Y := Y) ▸ denseRange_continuousMapTensorHom

end TauCeti
