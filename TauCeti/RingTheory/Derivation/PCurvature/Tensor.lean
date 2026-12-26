/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Transpose
public import TauCeti.RingTheory.Derivation.PCurvature.Semilinear

/-!
# The `p`-curvature tensor

Let `A` be an `R`-algebra of characteristic `p` whose module of differentials is finite projective,
for instance a smooth algebra. The `p`-curvature `ψ(D)` of a flat connection on `M` is `A`-linear on
`M` and semilinear in the derivation `D` along the Frobenius `F` of `A`. Transposing in `D` gives an
`A`-linear map `M → M ⊗ F^*Ω[A⁄R]`, the `p`-curvature tensor. No choice of coordinates enters: it is
the only linear map whose contraction with each derivation `D` is `ψ(D)`.

## Main declarations

* `TauCeti.ModuleConnection.IsFlat.pCurvatureTensor`: the `p`-curvature tensor.
* `TauCeti.ModuleConnection.IsFlat.tensorComponent_extendForm_pCurvatureTensor` and
  `TauCeti.ModuleConnection.IsFlat.eq_pCurvatureTensor`: its characterization by contractions.
* `TauCeti.ModuleConnection.IsFlat.pCurvatureTensor_eq_zero_iff`: it vanishes if and only if the
  `p`-curvature does.
* `TauCeti.ModuleConnection.IsFlat.pCurvatureTensor_apply_eq_sum`: the formula in a basis.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, Section 5.
  <https://www.numdam.org/item/PMIHES_1970__39__175_0/>
-/

public section

universe u

open CategoryTheory TensorProduct

namespace TauCeti.ModuleConnection

open ModuleCat KaehlerDifferential

variable {R : Type*} {A : Type u} {M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
  {c : ModuleConnection (KaehlerDifferential.D R A) M}
  [Module.Finite A Ω[A⁄R]] [Module.Projective A Ω[A⁄R]]

/-- The `p`-curvature tensor `M → M ⊗ F^*Ω[A⁄R]` of a flat connection: the `A`-linear map whose
contraction with a derivation `D` is the `p`-curvature `ψ(D)`. -/
noncomputable def IsFlat.pCurvatureTensor (hc : c.IsFlat) (p : ℕ) [ExpChar A p] :
    M →ₗ[A] M ⊗[A] (extendScalars (frobenius A p)).obj (.of A Ω[A⁄R]) :=
  (ExtendScalars.existsUnique_tensorComponent_extendForm_eq (frobenius A p) (P := .of A Ω[A⁄R])
    ((hc.pCurvatureSemilinear p).comp (linearMapEquivDerivation R A).toLinearMap)).choose

variable (hc : c.IsFlat) (p : ℕ) [ExpChar A p]

/-- Contracting the `p`-curvature tensor with a derivation `D` gives `ψ(D)`. -/
@[simp]
theorem IsFlat.tensorComponent_extendForm_pCurvatureTensor (D : Derivation R A A) (m : M) :
    LinearMap.tensorComponent (ExtendScalars.extendForm (frobenius A p) (P := .of A Ω[A⁄R])
      D.liftKaehlerDifferential) (hc.pCurvatureTensor p m) = c.pCurvature p D m := by
  have h := (ExtendScalars.existsUnique_tensorComponent_extendForm_eq (frobenius A p)
    (P := .of A Ω[A⁄R]) ((hc.pCurvatureSemilinear p).comp
      (linearMapEquivDerivation R A).toLinearMap)).choose_spec.1 D.liftKaehlerDifferential m
  have hD : linearMapEquivDerivation R A D.liftKaehlerDifferential = D := by
    rw [← linearMapEquivDerivation_symm_apply, LinearEquiv.apply_symm_apply]
  rwa [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hD, pCurvatureSemilinear_apply] at h

/-- The `p`-curvature tensor is the only linear map with these contractions. -/
theorem IsFlat.eq_pCurvatureTensor
    {t : M →ₗ[A] M ⊗[A] (extendScalars (frobenius A p)).obj (.of A Ω[A⁄R])}
    (ht : ∀ (D : Derivation R A A) m, LinearMap.tensorComponent (ExtendScalars.extendForm
      (frobenius A p) (P := .of A Ω[A⁄R]) D.liftKaehlerDifferential) (t m) =
        c.pCurvature p D m) : t = hc.pCurvatureTensor p :=
  (ExtendScalars.existsUnique_tensorComponent_extendForm_eq (frobenius A p) (P := .of A Ω[A⁄R])
    ((hc.pCurvatureSemilinear p).comp
      (linearMapEquivDerivation R A).toLinearMap)).choose_spec.2 t fun f m ↦ by
        have hf : (linearMapEquivDerivation R A f).liftKaehlerDifferential = f := by
          rw [← linearMapEquivDerivation_symm_apply, LinearEquiv.symm_apply_apply]
        rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, pCurvatureSemilinear_apply, ← ht, hf]

/-- The `p`-curvature tensor vanishes if and only if `ψ(D) = 0` for every derivation `D`. -/
theorem IsFlat.pCurvatureTensor_eq_zero_iff :
    hc.pCurvatureTensor p = 0 ↔ ∀ D, c.pCurvature p D = 0 := by
  refine ⟨fun h D ↦ LinearMap.ext fun m ↦ ?_,
    fun h ↦ (hc.eq_pCurvatureTensor p fun D m ↦ by simp [h]).symm⟩
  rw [← hc.tensorComponent_extendForm_pCurvatureTensor p D m, h]
  simp

/-- **The `p`-curvature tensor in a basis.** If `b` is a finite basis of `Ω[A⁄R]` with dual
derivations `∂_i`, the `p`-curvature tensor sends `m` to `∑ i, ψ(∂_i) m ⊗ (1 ⊗ b i)`. -/
theorem IsFlat.pCurvatureTensor_apply_eq_sum {ι : Type*} [Fintype ι]
    (b : Module.Basis ι A Ω[A⁄R]) (m : M) :
    hc.pCurvatureTensor p m = ∑ i, c.pCurvature p (b.dualDerivation i) m ⊗ₜ[A]
      ExtendScalars.oneTmul (frobenius A p) (.of A Ω[A⁄R]) (b i) := by
  let t : M →ₗ[A] M ⊗[A] (extendScalars (frobenius A p)).obj (.of A Ω[A⁄R]) :=
    ∑ i, ((TensorProduct.mk A M _).flip (ExtendScalars.oneTmul (frobenius A p) (.of A Ω[A⁄R])
      (b i))).comp (c.pCurvature p (b.dualDerivation i))
  have ht : t = hc.pCurvatureTensor p := hc.eq_pCurvatureTensor p fun D m ↦ by
    have hcoord (i : ι) : linearMapEquivDerivation R A (b.coord i) = b.dualDerivation i := by
      rw [← b.liftKaehlerDifferential_dualDerivation i,
        ← linearMapEquivDerivation_symm_apply, LinearEquiv.apply_symm_apply]
    have h := ExtendScalars.tensorComponent_extendForm_sum_tmul_oneTmul (frobenius A p)
      (P := .of A Ω[A⁄R]) b b.coord b.sum_repr
      ((hc.pCurvatureSemilinear p).comp (linearMapEquivDerivation R A).toLinearMap)
      D.liftKaehlerDifferential m
    have hD : linearMapEquivDerivation R A D.liftKaehlerDifferential = D := by
      rw [← linearMapEquivDerivation_symm_apply, LinearEquiv.apply_symm_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hcoord,
      pCurvatureSemilinear_apply, hD] at h
    simpa only [t, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.flip_apply,
      TensorProduct.mk_apply] using h
  simp only [← ht, t, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.flip_apply,
    TensorProduct.mk_apply]

end TauCeti.ModuleConnection
