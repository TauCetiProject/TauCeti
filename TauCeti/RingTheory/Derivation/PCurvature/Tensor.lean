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
* `TauCeti.ModuleConnection.IsFlat.rid_lTensor_extendForm_pCurvatureTensor` and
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
  (ExtendScalars.existsUnique_lTensor_extendForm_eq (frobenius A p) (P := .of A Ω[A⁄R])
    ((hc.pCurvatureSemilinear p).comp (linearMapEquivDerivation R A).toLinearMap)).choose

variable (hc : c.IsFlat) (p : ℕ) [ExpChar A p]

/-- Contracting the `p`-curvature tensor with a derivation `D` gives `ψ(D)`. -/
@[simp]
theorem IsFlat.rid_lTensor_extendForm_pCurvatureTensor (D : Derivation R A A) (m : M) :
    TensorProduct.rid A M ((ExtendScalars.extendForm (frobenius A p) (P := .of A Ω[A⁄R])
      D.liftKaehlerDifferential).lTensor M (hc.pCurvatureTensor p m)) = c.pCurvature p D m := by
  have h := (ExtendScalars.existsUnique_lTensor_extendForm_eq (frobenius A p) (P := .of A Ω[A⁄R])
    ((hc.pCurvatureSemilinear p).comp
      (linearMapEquivDerivation R A).toLinearMap)).choose_spec.1 D.liftKaehlerDifferential m
  have hD : linearMapEquivDerivation R A D.liftKaehlerDifferential = D :=
    (linearMapEquivDerivation R A).apply_symm_apply D
  rwa [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hD, pCurvatureSemilinear_apply] at h

/-- The `p`-curvature tensor is the only linear map with these contractions. -/
theorem IsFlat.eq_pCurvatureTensor
    {t : M →ₗ[A] M ⊗[A] (extendScalars (frobenius A p)).obj (.of A Ω[A⁄R])}
    (ht : ∀ (D : Derivation R A A) m, TensorProduct.rid A M ((ExtendScalars.extendForm
      (frobenius A p) (P := .of A Ω[A⁄R]) D.liftKaehlerDifferential).lTensor M (t m)) =
        c.pCurvature p D m) : t = hc.pCurvatureTensor p :=
  (ExtendScalars.existsUnique_lTensor_extendForm_eq (frobenius A p) (P := .of A Ω[A⁄R])
    ((hc.pCurvatureSemilinear p).comp
      (linearMapEquivDerivation R A).toLinearMap)).choose_spec.2 t fun f m ↦ by
        have hf : (linearMapEquivDerivation R A f).liftKaehlerDifferential = f :=
          (linearMapEquivDerivation R A).symm_apply_apply f
        rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, pCurvatureSemilinear_apply, ← ht, hf]

/-- The `p`-curvature tensor vanishes if and only if `ψ(D) = 0` for every derivation `D`. -/
theorem IsFlat.pCurvatureTensor_eq_zero_iff :
    hc.pCurvatureTensor p = 0 ↔ ∀ D, c.pCurvature p D = 0 := by
  refine ⟨fun h D ↦ LinearMap.ext fun m ↦ ?_,
    fun h ↦ (hc.eq_pCurvatureTensor p fun D m ↦ by simp [h]).symm⟩
  rw [← hc.rid_lTensor_extendForm_pCurvatureTensor p D m, h]
  simp

/-- **The `p`-curvature tensor in a basis.** If `b` is a finite basis of `Ω[A⁄R]` with dual
derivations `∂_i`, the `p`-curvature tensor sends `m` to `∑ i, ψ(∂_i) m ⊗ (1 ⊗ b i)`. -/
theorem IsFlat.pCurvatureTensor_apply_eq_sum {ι : Type*} [Fintype ι]
    (b : Module.Basis ι A Ω[A⁄R]) (m : M) :
    hc.pCurvatureTensor p m = ∑ i, c.pCurvature p (b.dualDerivation i) m ⊗ₜ[A]
      ExtendScalars.oneTmul (frobenius A p) (.of A Ω[A⁄R]) (b i) := by
  classical
  let t : M →ₗ[A] M ⊗[A] (extendScalars (frobenius A p)).obj (.of A Ω[A⁄R]) :=
    ∑ i, ((TensorProduct.mk A M _).flip (ExtendScalars.oneTmul (frobenius A p) (.of A Ω[A⁄R])
      (b i))).comp (c.pCurvature p (b.dualDerivation i))
  have ht : t = hc.pCurvatureTensor p := hc.eq_pCurvatureTensor p fun D m ↦ by
    have hD : ∑ i, D.liftKaehlerDifferential (b i) • b.dualDerivation i = D := by
      have h (i : ι) : (linearMapEquivDerivation R A).symm (b.dualDerivation i) = b.coord i :=
        b.liftKaehlerDifferential_dualDerivation i
      refine (linearMapEquivDerivation R A).symm.injective (b.ext fun j ↦ ?_)
      simp only [map_sum, map_smul, h, LinearMap.sum_apply, LinearMap.smul_apply,
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rfl
    have hb (i : ι) := ExtendScalars.extendForm_oneTmul (frobenius A p) (P := .of A Ω[A⁄R])
      D.liftKaehlerDifferential (b i)
    conv_rhs => rw [← hD, ← hc.pCurvatureSemilinear_apply]
    simp only [t, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.flip_apply,
      TensorProduct.mk_apply, map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, hb,
      LinearMap.map_smulₛₗ, LinearMap.smul_apply, IsFlat.pCurvatureSemilinear_apply]
  simp only [← ht, t, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.flip_apply,
    TensorProduct.mk_apply]

end TauCeti.ModuleConnection
