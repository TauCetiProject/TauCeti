/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdjoinRoot.Basic
public import TauCeti.RingTheory.JetAlgebra.Basic
public import TauCeti.RingTheory.WeilRestriction.Basic
import TauCeti.Algebra.Polynomial.Div

/-!
# The jet algebra is a Weil restriction

For a commutative ring `R`, an `R`-algebra `A` and `m : ℕ`, write `R[u]/(u^{m+1})` for the
truncated polynomial ring `AdjoinRoot (X ^ (m + 1) : R[X])`, which is finite free over `R`. Both
the jet algebra `TauCeti.JetAlgebra R A m` and the Weil restriction of the scalar extension
`R[u]/(u^{m+1}) ⊗[R] A` along `R[u]/(u^{m+1})` represent the functor of `T[u]/(u^{m+1})`-points
of `Spec A` on `R`-algebras `T`: the first by `TauCeti.JetAlgebra.homEquiv`, the second by
`TauCeti.Algebra.WeilRestriction.tensorHomEquiv` composed with the base change
`T ⊗[R] R[u]/(u^{m+1}) ≃ T[u]/(u^{m+1})` (`AdjoinRoot.tensorXPowAlgEquiv`). This file builds the
resulting isomorphism, so that the jet scheme `J_m(Spec A)` is the Weil restriction
`Res_{R[u]/(u^{m+1})/R} (Spec A × Spec R[u]/(u^{m+1}))`. No finiteness hypothesis on `A` is
needed. Through it, the jet algebra of an algebra of finite type, resp. of finite presentation,
is of finite type, resp. of finite presentation (Vojta, Corollary 5.3).

## Main definitions

* `TauCeti.JetAlgebra.weilRestrictionAlgEquiv R A m`: the `R`-algebra isomorphism from the jet
  algebra of order `m` to the Weil restriction of `R[u]/(u^{m+1}) ⊗[R] A` along `R[u]/(u^{m+1})`.

## Main results

* `TauCeti.JetAlgebra.weilRestrictionAlgEquiv_jetCoord`: the jet coordinate `a⁽ᵏ⁾` goes to the
  coefficient of `uᵏ` of the universal point at `1 ⊗ a`.
* `TauCeti.JetAlgebra.homEquiv_comp_weilRestrictionAlgEquiv`: the isomorphism is compatible with
  the universal properties of both sides.
* `TauCeti.JetAlgebra.weilRestrictionAlgEquiv_comp_map`: the isomorphism is natural in `A`; it
  identifies `TauCeti.HasseSchmidtAlgebra.map` with `TauCeti.Algebra.WeilRestriction.map`.
* `TauCeti.JetAlgebra.instFiniteType`, `TauCeti.JetAlgebra.instFinitePresentation`: the jet
  algebra of an algebra of finite type (resp. finite presentation) is of finite type (resp. finite
  presentation).

## References

* P. Vojta, *Jets via Hasse–Schmidt derivations*, in *Diophantine geometry*, CRM Series 4,
  Ed. Norm., Pisa (2007), 335–361, Corollary 1.8 and Corollary 5.3.
* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, §7.6.
-/

public section

noncomputable section

open Polynomial TensorProduct

namespace TauCeti.JetAlgebra

open HasseSchmidtAlgebra TauCeti.Algebra.WeilRestriction
open TauCeti.Algebra (WeilRestriction)

variable (R : Type*) [CommRing R] (A : Type*) [CommRing A] [Algebra R A] (m : ℕ)

/-- The base change `T ⊗[R] R[u]/(u^{m+1}) ≃ T[u]/(u^{m+1})`, with the truncated polynomial ring
on the right of the tensor product as in `TauCeti.Algebra.WeilRestriction.tensorHomEquiv`. -/
private def tensorEquiv (T : Type*) [CommRing T] [Algebra R T] :
    T ⊗[R] AdjoinRoot (X ^ (m + 1) : R[X]) ≃ₐ[R] AdjoinRoot (X ^ (m + 1) : T[X]) :=
  (Algebra.TensorProduct.comm R T _).trans (AdjoinRoot.tensorXPowAlgEquiv R T (m + 1))

variable {R A m}

private theorem tensorEquiv_comm {T : Type*} [CommRing T] [Algebra R T]
    (y : AdjoinRoot (X ^ (m + 1) : R[X]) ⊗[R] T) :
    tensorEquiv R m T (Algebra.TensorProduct.comm R _ T y) =
      AdjoinRoot.tensorXPowAlgEquiv R T (m + 1) y := by
  rw [tensorEquiv, AlgEquiv.trans_apply, ← Algebra.TensorProduct.comm_symm,
    AlgEquiv.symm_apply_apply]

private theorem tensorEquiv_map {T T' : Type*} [CommRing T] [Algebra R T] [CommRing T']
    [Algebra R T'] (h : T →ₐ[R] T') (x : T ⊗[R] AdjoinRoot (X ^ (m + 1) : R[X])) :
    tensorEquiv R m T' (Algebra.TensorProduct.map h (AlgHom.id R _) x) =
      AdjoinRoot.mapAlgHom h (X ^ (m + 1)) (X ^ (m + 1)) (by simp) (tensorEquiv R m T x) := by
  simp only [tensorEquiv, AlgEquiv.trans_apply, Algebra.TensorProduct.comm_comp_map_apply]
  exact congr($(AdjoinRoot.tensorXPowAlgEquiv_comp_map (k := R) (N := m + 1) h) _)

private theorem tensorEquiv_tmul_mk {T : Type*} [CommRing T] [Algebra R T] (t : T) (p : R[X]) :
    tensorEquiv R m T (t ⊗ₜ AdjoinRoot.mk _ p) =
      AdjoinRoot.mk (X ^ (m + 1) : T[X]) (C t * p.map (algebraMap R T)) := by
  have hp : (AdjoinRoot.mk (X ^ (m + 1) : R[X]) p ⊗ₜ[R] (1 : T)) =
      aeval (AdjoinRoot.root (X ^ (m + 1) : R[X]) ⊗ₜ[R] (1 : T)) p := by
    rw [← AdjoinRoot.aeval_eq, ← Algebra.TensorProduct.includeLeft_apply (S := R),
      ← Polynomial.aeval_algHom_apply, Algebra.TensorProduct.includeLeft_apply]
  rw [tensorEquiv, AlgEquiv.trans_apply, Algebra.TensorProduct.comm_tmul,
    ← mul_one (AdjoinRoot.mk _ p), ← one_mul t, ← Algebra.TensorProduct.tmul_mul_tmul, map_mul,
    one_mul, hp, ← Polynomial.aeval_algHom_apply]
  simp [AdjoinRoot.aeval_eq_of_algebra, map_mul, mul_comm]

/-- The coefficient of `uᵏ` of the image of `x : T ⊗[R] R[u]/(u^{m+1})` in `T[u]/(u^{m+1})` is the
contraction of `x` against the coefficient functional of `uᵏ` on `R[u]/(u^{m+1})`. -/
private theorem coeff_modByMonicHom_tensorEquiv {T : Type*} [CommRing T] [Algebra R T]
    (x : T ⊗[R] AdjoinRoot (X ^ (m + 1) : R[X])) (k : ℕ) :
    (AdjoinRoot.modByMonicHom (monic_X_pow (m + 1)) (tensorEquiv R m T x)).coeff k =
      LinearMap.tensorComponent
        ((lcoeff R k).comp (AdjoinRoot.modByMonicHom (monic_X_pow (m + 1)))) x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, coeff_add, hx, hy]
  | tmul t b =>
    induction b using AdjoinRoot.induction_on with
    | ih p =>
      rw [tensorEquiv_tmul_mk, LinearMap.tensorComponent_tmul, LinearMap.comp_apply,
        AdjoinRoot.modByMonicHom_mk, AdjoinRoot.modByMonicHom_mk, lcoeff_apply]
      rcases lt_or_ge k (m + 1) with hk | hk
      · rw [coeff_modByMonic_X_pow _ hk, coeff_modByMonic_X_pow _ hk, coeff_C_mul, coeff_map,
          Algebra.smul_def, mul_comm]
      · rw [coeff_modByMonic_X_pow_of_le _ hk, coeff_modByMonic_X_pow_of_le _ hk, zero_smul]

variable (R A m)

/-- The jet algebra and the Weil restriction of `R[u]/(u^{m+1}) ⊗[R] A` represent the same
functor: both classify the `T[u]/(u^{m+1})`-points of `Spec A`. -/
private def homEquivWeil (T : Type*) [CommRing T] [Algebra R T] :
    (JetAlgebra R A m →ₐ[R] T) ≃ (WeilRestriction R (AdjoinRoot (X ^ (m + 1) : R[X]))
      (AdjoinRoot (X ^ (m + 1) : R[X]) ⊗[R] A) →ₐ[R] T) :=
  (homEquiv R A m T).trans ((AlgEquiv.arrowCongr AlgEquiv.refl (tensorEquiv R m T)).symm.trans
    (tensorHomEquiv R _ A T).symm)

variable {R A m}

private theorem tensorHomEquiv_homEquivWeil {T : Type*} [CommRing T] [Algebra R T]
    (g : JetAlgebra R A m →ₐ[R] T) (a : A) :
    tensorHomEquiv R _ A T (homEquivWeil R A m T g) a =
      (tensorEquiv R m T).symm (homEquiv R A m T g a) := by
  simp only [homEquivWeil, Equiv.trans_apply, Equiv.apply_symm_apply, AlgEquiv.arrowCongr_symm,
    AlgEquiv.arrowCongr_apply, AlgHom.comp_apply, AlgEquiv.symm_symm, AlgEquiv.toAlgHom_apply,
    AlgEquiv.coe_refl, id_eq]

private theorem homEquivWeil_comp {T T' : Type*} [CommRing T] [Algebra R T] [CommRing T']
    [Algebra R T'] (g : JetAlgebra R A m →ₐ[R] T) (h : T →ₐ[R] T') :
    homEquivWeil R A m T' (h.comp g) = h.comp (homEquivWeil R A m T g) := by
  apply (tensorHomEquiv R _ A T').injective
  ext a
  rw [tensorHomEquiv_comp, AlgHom.comp_apply, tensorHomEquiv_homEquivWeil,
    tensorHomEquiv_homEquivWeil, AlgEquiv.symm_apply_eq, tensorEquiv_map,
    AlgEquiv.apply_symm_apply, homEquiv_comp_apply, AdjoinRoot.coe_mapAlgHom]

variable (R A m)

/-- **The jet algebra is a Weil restriction**: the jet algebra of order `m` of `A` is isomorphic
to the Weil restriction of `R[u]/(u^{m+1}) ⊗[R] A` along `R[u]/(u^{m+1}) = R[X]/(X ^ (m + 1))`,
both representing the functor `T ↦ (A →ₐ[R] T[u]/(u^{m+1}))`. The jet coordinate `a⁽ᵏ⁾` goes to
the coefficient of `uᵏ` of the universal point at `1 ⊗ a`, see
`TauCeti.JetAlgebra.weilRestrictionAlgEquiv_jetCoord`. -/
def weilRestrictionAlgEquiv :
    JetAlgebra R A m ≃ₐ[R] WeilRestriction R (AdjoinRoot (X ^ (m + 1) : R[X]))
      (AdjoinRoot (X ^ (m + 1) : R[X]) ⊗[R] A) :=
  AlgEquiv.ofAlgHom ((homEquivWeil R A m _).symm (AlgHom.id R _))
    (homEquivWeil R A m _ (AlgHom.id R _))
    -- the Yoneda argument: both composites are determined by naturality of `homEquivWeil`
    (by rw [← homEquivWeil_comp, AlgHom.comp_id, Equiv.apply_symm_apply])
    ((homEquivWeil R A m _).injective <| by
      rw [homEquivWeil_comp, Equiv.apply_symm_apply, AlgHom.comp_id])

variable {R A m}

/-- `TauCeti.JetAlgebra.weilRestrictionAlgEquiv` is compatible with the universal properties: for
`g` out of the Weil restriction, the `T[u]/(u^{m+1})`-point of `Spec A` classified by
`g ∘ weilRestrictionAlgEquiv` sends `a` to the image in `T[u]/(u^{m+1})` of the value at `1 ⊗ a`
of the point `R[u]/(u^{m+1}) ⊗[R] A → R[u]/(u^{m+1}) ⊗[R] T` classified by `g`. -/
theorem homEquiv_comp_weilRestrictionAlgEquiv {T : Type*} [CommRing T] [Algebra R T]
    (g : WeilRestriction R (AdjoinRoot (X ^ (m + 1) : R[X]))
      (AdjoinRoot (X ^ (m + 1) : R[X]) ⊗[R] A) →ₐ[R] T) (a : A) :
    homEquiv R A m T (g.comp (weilRestrictionAlgEquiv R A m).toAlgHom) a =
      AdjoinRoot.tensorXPowAlgEquiv R T (m + 1)
        (Algebra.WeilRestriction.homEquiv R _ _ T g (1 ⊗ₜ a)) := by
  have h : homEquivWeil R A m T (g.comp (weilRestrictionAlgEquiv R A m).toAlgHom) = g := by
    rw [weilRestrictionAlgEquiv, AlgEquiv.toAlgHom_ofAlgHom, homEquivWeil_comp,
      Equiv.apply_symm_apply, AlgHom.comp_id]
  rw [← AlgEquiv.apply_symm_apply (tensorEquiv R m T) (homEquiv R A m T _ a),
    ← tensorHomEquiv_homEquivWeil, h, tensorHomEquiv_apply, tensorEquiv_comm]

/-- The isomorphism `TauCeti.JetAlgebra.weilRestrictionAlgEquiv` sends the jet coordinate `a⁽ᵏ⁾`
to the coefficient of `uᵏ` of the universal point at `1 ⊗ a`, extracted by the functional
`p ↦ coeff k (p mod u^{m+1})` on `R[u]/(u^{m+1})`. -/
@[simp]
theorem weilRestrictionAlgEquiv_jetCoord (a : A) (k : ℕ) :
    weilRestrictionAlgEquiv R A m (jetCoord R m a k) =
      universalCoefficient ((lcoeff R k).comp (AdjoinRoot.modByMonicHom (monic_X_pow (m + 1))))
        ((1 : AdjoinRoot (X ^ (m + 1) : R[X])) ⊗ₜ[R] a) := by
  -- the jet classified by `weilRestrictionAlgEquiv` is the universal point at `1 ⊗ a`, read in
  -- `W[u]/(u^{m+1})`; its coefficients are the universal coefficients
  have h := homEquiv_comp_weilRestrictionAlgEquiv (m := m) (AlgHom.id R _) a
  rw [AlgHom.id_comp, ← tensorEquiv_comm] at h
  rw [← AlgEquiv.toAlgHom_apply,
    ← (homEquiv R A m _).symm_apply_apply (weilRestrictionAlgEquiv R A m).toAlgHom,
    homEquiv_symm_apply_jetCoord, h, coeff_modByMonicHom_tensorEquiv,
    ← AlgEquiv.toLinearEquiv_apply, Algebra.TensorProduct.comm_toLinearEquiv,
    ← map_universalCoefficient (AlgHom.id R _), AlgHom.id_apply]

/-- The inverse of `TauCeti.JetAlgebra.weilRestrictionAlgEquiv` sends the coefficient of `uᵏ` of
the universal point at `1 ⊗ a` to the jet coordinate `a⁽ᵏ⁾`. -/
@[simp]
theorem weilRestrictionAlgEquiv_symm_universalCoefficient (a : A) (k : ℕ) :
    (weilRestrictionAlgEquiv R A m).symm
        (universalCoefficient ((lcoeff R k).comp (AdjoinRoot.modByMonicHom (monic_X_pow (m + 1))))
          ((1 : AdjoinRoot (X ^ (m + 1) : R[X])) ⊗ₜ[R] a)) =
      jetCoord R m a k := by
  rw [AlgEquiv.symm_apply_eq, weilRestrictionAlgEquiv_jetCoord]

/-- `TauCeti.JetAlgebra.weilRestrictionAlgEquiv` is natural in `A`: it identifies the map of jet
algebras induced by `φ : A →ₐ[R] A'` with the map of Weil restrictions induced by
`R[u]/(u^{m+1}) ⊗ φ`. -/
theorem weilRestrictionAlgEquiv_comp_map {A' : Type*} [CommRing A'] [Algebra R A']
    (φ : A →ₐ[R] A') :
    (weilRestrictionAlgEquiv R A' m).toAlgHom.comp (HasseSchmidtAlgebra.map φ) =
      (Algebra.WeilRestriction.map R (AdjoinRoot (X ^ (m + 1) : R[X]))
        (Algebra.TensorProduct.map (AlgHom.id _ _) φ)).comp
        (weilRestrictionAlgEquiv R A m).toAlgHom := by
  ext a k
  rw [AlgHom.comp_apply, AlgHom.comp_apply, map_jetCoord, AlgEquiv.toAlgHom_apply,
    AlgEquiv.toAlgHom_apply, weilRestrictionAlgEquiv_jetCoord, weilRestrictionAlgEquiv_jetCoord,
    map_universalCoefficient, homEquiv_map, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, universalCoefficient_def]

/-- The jet algebra of an algebra of finite type is of finite type (Vojta, Corollary 5.3). -/
instance instFiniteType [Algebra.FiniteType R A] : Algebra.FiniteType R (JetAlgebra R A m) :=
  .equiv inferInstance (weilRestrictionAlgEquiv R A m).symm

/-- The jet algebra of a finitely presented algebra is finitely presented (Vojta,
Corollary 5.3). -/
instance instFinitePresentation [Algebra.FinitePresentation R A] :
    Algebra.FinitePresentation R (JetAlgebra R A m) :=
  .equiv (weilRestrictionAlgEquiv R A m).symm

end TauCeti.JetAlgebra
