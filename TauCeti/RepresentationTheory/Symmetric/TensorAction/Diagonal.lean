/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.TensorAction.Invariants
public import TauCeti.RepresentationTheory.SymmetricPower
public import TauCeti.RepresentationTheory.Tensor.External
public import TauCeti.RepresentationTheory.Tensor.Pi.Basic
public import TauCeti.LinearAlgebra.PiTensorProduct.TensorProduct
public import Mathlib.LinearAlgebra.TensorPower.Basic

/-!
# Symmetric powers of external tensor products

When `d!` is a unit in `R`, symmetrization identifies the `d`th symmetric power of `V ⊗ W`
with the tensors in `V^{⊗d} ⊗ W^{⊗d}` fixed by simultaneous permutation of the two sets of factors.
The identification is equivariant for the independent actions on `V` and `W`. This is the
fixed-space model used to apply Schur–Weyl duality to the two tensor powers separately.

The construction uses `SymmetricPower.toTensorPower` and `PiTensorProduct.tensorDistribEquiv`.
For the polynomial duality using this model, see R. Howe, *Perspectives on invariant theory*,
Israel Math. Conf. Proc. 8 (1995), §2.1.
-/

public section

open scoped TensorProduct Nat

namespace PiTensorProduct

variable {R V W ι : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
  [AddCommMonoid W] [Module R W] [Finite ι]

/-- Separating the two components of each factor intertwines permutation of the original
factors with simultaneous permutation in the two tensor powers. -/
noncomputable def reindexTensorDistribEquiv :
    (reindexRepresentation R (V ⊗[R] W) ι).Equiv
      ((reindexRepresentation R V ι).tprod (reindexRepresentation R W ι)) :=
  .mk (tensorDistribEquiv R (fun _ : ι ↦ V) (fun _ ↦ W)) fun s ↦ by
    apply LinearMap.ext
    intro z
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, reindexRepresentation_apply,
      Representation.tprod_apply] using
      (tensorDistribEquiv_reindex (M := fun _ : ι ↦ V) (N := fun _ : ι ↦ W) s z)

/-- The underlying map of the equivariant distributivity equivalence separates the factors. -/
@[simp]
theorem reindexTensorDistribEquiv_apply (z : ⨂[R] _ : ι, V ⊗[R] W) :
    reindexTensorDistribEquiv z = tensorDistribEquiv R (fun _ : ι ↦ V) (fun _ ↦ W) z :=
  (rfl)

/-- The inverse of the equivariant distributivity equivalence recombines the factors. -/
@[simp]
theorem reindexTensorDistribEquiv_symm_apply
    (z : (⨂[R] _ : ι, V) ⊗[R] (⨂[R] _ : ι, W)) :
    (reindexTensorDistribEquiv (R := R) (V := V) (W := W) (ι := ι)).symm z =
      (tensorDistribEquiv R (fun _ : ι ↦ V) (fun _ ↦ W)).symm z :=
  (rfl)

end PiTensorProduct

namespace Representation

open PiTensorProduct

section Diagonal

variable {R G H V W : Type*} [CommRing R] [Monoid G] [Monoid H]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- The separate tensor-power actions of `G` and `H` preserve the tensors fixed by diagonal
permutation of the `d` factors. -/
noncomputable def diagonalTensorInvariants (ρ : Representation R G V) (σ : Representation R H W)
    (d : ℕ) : Representation R (G × H)
      (((reindexRepresentation R V (Fin d)).tprod
        (reindexRepresentation R W (Fin d))).invariants) :=
  ((piTensorProduct fun _ : Fin d ↦ ρ).externalTensor
    (piTensorProduct fun _ : Fin d ↦ σ)).subrepresentation _ fun g z hz s ↦ by
      have hfix := hz s
      simp only [tprod_apply] at hfix
      simp only [externalTensor_apply, piTensorProduct_apply, tprod_apply]
      have hV := (commute_reindexRepresentation_map R V (Fin d) s (ρ g.1)).eq
      have hW := (commute_reindexRepresentation_map R W (Fin d) s (σ g.2)).eq
      simp only [Module.End.mul_eq_comp] at hV hW
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, hV, hW,
        TensorProduct.map_comp, LinearMap.comp_apply, hfix]

/-- On the underlying tensor, the action on the diagonal invariants applies `ρ` and `σ`
in their respective tensor powers. -/
@[simp]
theorem coe_diagonalTensorInvariants_apply (ρ : Representation R G V) (σ : Representation R H W)
    (d : ℕ) (g : G × H) (z : ((reindexRepresentation R V (Fin d)).tprod
      (reindexRepresentation R W (Fin d))).invariants) :
    (ρ.diagonalTensorInvariants σ d g z : (⨂[R]^d V) ⊗[R] (⨂[R]^d W)) =
      TensorProduct.map (PiTensorProduct.map fun _ : Fin d ↦ ρ g.1)
        (PiTensorProduct.map fun _ : Fin d ↦ σ g.2) z.val := calc
  _ = ((piTensorProduct fun _ : Fin d ↦ ρ).externalTensor
    (piTensorProduct fun _ : Fin d ↦ σ)) g z.val := rfl
  _ = _ := by rw [externalTensor_apply, piTensorProduct_apply, piTensorProduct_apply]

end Diagonal

section SymmetricPower

variable {R G H V W : Type*} [CommRing R] [Monoid G] [Monoid H]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- When `d!` is a unit in `R`, symmetrizing and then separating the factors identifies the
`d`th symmetric power of an external tensor product with the representation on its diagonal
permutation invariants. -/
noncomputable def symmetricPowerExternalTensorEquiv (ρ : Representation R G V)
    (σ : Representation R H W) {d : ℕ} (h : IsUnit (d ! : R)) :
    ((ρ.externalTensor σ).symmetricPower d).Equiv (ρ.diagonalTensorInvariants σ d) :=
  .mk ((SymmetricPower.toInvariantsEquiv (ι := Fin d) (by rwa [Fintype.card_fin])).trans
      reindexTensorDistribEquiv.invariantsLinearEquiv)
    fun g ↦ LinearMap.ext fun z ↦ Subtype.ext (by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
        Equiv.coe_invariantsLinearEquiv_apply, reindexTensorDistribEquiv_apply,
        SymmetricPower.coe_toInvariantsEquiv_apply, coe_diagonalTensorInvariants_apply,
        symmetricPower_apply, externalTensor_apply]
      rw [← LinearMap.comp_apply (f := SymmetricPower.toTensorPower R (Fin d) _),
        SymmetricPower.toTensorPower_comp_map, LinearMap.comp_apply, tensorDistribEquiv_map])

/-- The tensor underlying the comparison is the full symmetrization with the two components of
each factor separated. Use this formula explicitly for general inputs: `simp` expands the
permutation sum only when each factor is given as a pure tensor `v i ⊗ₜ[R] w i`. -/
theorem coe_symmetricPowerExternalTensorEquiv_apply (ρ : Representation R G V)
    (σ : Representation R H W) {d : ℕ} (h : IsUnit (d ! : R))
    (z : SymmetricPower R (Fin d) (V ⊗[R] W)) :
    (ρ.symmetricPowerExternalTensorEquiv σ h z : (⨂[R]^d V) ⊗[R] (⨂[R]^d W)) =
      tensorDistribEquiv R (fun _ : Fin d ↦ V) (fun _ ↦ W)
        (SymmetricPower.toTensorPower R (Fin d) (V ⊗[R] W) z) := by
  simp only [symmetricPowerExternalTensorEquiv, Representation.Equiv.mk_apply,
    LinearEquiv.trans_apply, Equiv.coe_invariantsLinearEquiv_apply,
    reindexTensorDistribEquiv_apply, SymmetricPower.coe_toInvariantsEquiv_apply]

/-- The comparison on a pure symmetric tensor of pairs is the sum of their simultaneous
permutations. -/
@[simp]
theorem coe_symmetricPowerExternalTensorEquiv_tprod (ρ : Representation R G V)
    (σ : Representation R H W) {d : ℕ} (h : IsUnit (d ! : R)) (v : Fin d → V) (w : Fin d → W) :
    (ρ.symmetricPowerExternalTensorEquiv σ h (⨂ₛ[R] i, v i ⊗ₜ[R] w i) :
        (⨂[R]^d V) ⊗[R] (⨂[R]^d W)) =
      ∑ s : Equiv.Perm (Fin d), (⨂ₜ[R] i, v (s i)) ⊗ₜ[R] (⨂ₜ[R] i, w (s i)) := by
  classical
  simp [coe_symmetricPowerExternalTensorEquiv_apply, map_sum,
    SymmetricPower.toTensorPower_tprod]

/-- The inverse comparison recombines the two tensor powers and applies the quotient map
divided by `d!`. -/
theorem symmetricPowerExternalTensorEquiv_symm_apply (ρ : Representation R G V)
    (σ : Representation R H W) {d : ℕ} (h : IsUnit (d ! : R))
    (z : ((reindexRepresentation R V (Fin d)).tprod
      (reindexRepresentation R W (Fin d))).invariants) :
    (ρ.symmetricPowerExternalTensorEquiv σ h).symm z =
      (↑h.unit⁻¹ : R) • SymmetricPower.mk R (Fin d) (V ⊗[R] W)
        ((tensorDistribEquiv R (fun _ : Fin d ↦ V) (fun _ ↦ W)).symm
          (z : (⨂[R]^d V) ⊗[R] (⨂[R]^d W))) := by
  obtain ⟨x, rfl⟩ := (reindexTensorDistribEquiv (R := R) (V := V) (W := W)
    (ι := Fin d)).invariantsLinearEquiv.surjective z
  simp only [symmetricPowerExternalTensorEquiv, Representation.Equiv.mk_symm,
    Representation.Equiv.mk_apply, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, SymmetricPower.toInvariantsEquiv_symm_apply,
    Equiv.coe_invariantsLinearEquiv_apply, reindexTensorDistribEquiv_apply,
    ← Ring.inverse_unit, IsUnit.unit_spec, Fintype.card_fin]

end SymmetricPower

end Representation
