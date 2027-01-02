/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Derivation.Lie
public import TauCeti.RingTheory.QCalculus.Framing.Connection
import TauCeti.RingTheory.Derivation.Quotient.Basic

/-!
# Flat `q`-connections modulo `q - 1`

Let `E` be a commutative `D`-algebra with a `q`-framing `F` (`TauCeti.QFraming`): coordinates
`x_s`, automorphisms `γ_s` and `q`-derivatives `∇_s f = (γ_s f - f) / ((q - 1) x_s)`. Let `J` be an
ideal of `D` containing `q - 1`, for instance `(q - 1)` itself, and write `JE` for its extension to
`E`. Since `γ_s f - f = (q - 1) x_s ∇_s f`, the automorphisms `γ_s` are the identity modulo `JE`,
so the twisted Leibniz rule `∇_s (f g) = ∇_s f g + γ_s f ∇_s g` becomes the ordinary one: the
`q`-derivatives reduce to commuting `D`-linear derivations `∂_s` of `E / JE`
(`TauCeti.QFraming.reducedDeriv`), with `∂_s x_t = δ_st`.

Likewise a flat `q`-connection `∇_s` on an `E`-module `M` (`TauCeti.QConnection`) reduces to
commuting operators on `M / JM` (`TauCeti.QConnection.reducedNabla`) satisfying
`∇_s (f m) = f ∇_s m + ∂_s f m`: an integrable connection on the `E / JE`-module `M / JM` along the
derivations `∂_s`. Horizontal maps reduce to horizontal maps.

For `E = S⟦h⟧` with an étale framing over `A⟦h⟧`, `q = 1 + h` and `J = (h)`, the derivations `∂_s`
are the partial derivatives of `S` in the coordinates
(`TauCeti.QFraming.constantCoeff_qDeriv`), so this recovers the reduction of Scholze's flat
`q`-connections to integrable connections.

## Main definitions

* `TauCeti.QFraming.reducedDeriv`: the derivation of `E / JE` induced by `∇_s`.
* `TauCeti.QConnection.reducedNabla`: the operator on `M / JM` induced by `∇_s`.

## Main results

* `TauCeti.QFraming.mk_gamma`: `γ_s` is the identity modulo `JE`.
* `TauCeti.QFraming.reducedDeriv_coord_self`, `TauCeti.QFraming.reducedDeriv_coord_of_ne`,
  `TauCeti.QFraming.lie_reducedDeriv_eq_zero`, `TauCeti.QFraming.pairwise_commute_reducedDeriv`:
  `∂_s x_t = δ_st`, and the `∂_s` commute.
* `TauCeti.QConnection.reducedNabla_smul`: the Leibniz rule `∇_s (f m) = f ∇_s m + ∂_s f m`.
* `TauCeti.QConnection.reducedNabla_comm`: the reduced operators commute.
* `TauCeti.QConnection.mapQ_reducedNabla`: horizontal maps commute with the reduced operators.

## References

* P. Scholze, *Canonical q-deformations in arithmetic geometry*, Ann. Fac. Sci. Toulouse Math.
  (6) 26 (2017), no. 5, Definition 7.3 and Remark 7.4.
-/

public noncomputable section

namespace TauCeti

variable {ι D E : Type*} [CommRing D] [CommRing E] [Algebra D E] {q : D} {J : Ideal D}

namespace QFraming

variable (F : QFraming ι E q)

/-- If `q - 1 ∈ J`, the automorphism `γ_s` is the identity modulo `JE`. -/
theorem gamma_sub_mem_map (hq : q - 1 ∈ J) (s : ι) (f : E) :
    F.gamma s f - f ∈ J.map (algebraMap D E) := by
  rw [← smul_coord_mul_qDeriv, Algebra.smul_def, mul_assoc]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hq)

/-- If `q - 1 ∈ J`, then `γ_s f ≡ f` modulo `JE`. -/
@[simp]
theorem mk_gamma (hq : q - 1 ∈ J) (s : ι) (f : E) :
    Ideal.Quotient.mk (J.map (algebraMap D E)) (F.gamma s f) = Ideal.Quotient.mk _ f :=
  Ideal.Quotient.eq.2 (F.gamma_sub_mem_map hq s f)

variable (J) in
/-- The **reduction modulo `JE`** of the `q`-derivative `∇_s`, for an ideal `J` of `D` containing
`q - 1`: a derivation `∂_s` of `E / JE`. -/
def reducedDeriv (hq : q - 1 ∈ J) (s : ι) :
    Derivation D (E ⧸ J.map (algebraMap D E)) (E ⧸ J.map (algebraMap D E)) :=
  (Derivation.mk' ((Ideal.Quotient.mkₐ D (J.map (algebraMap D E))).toLinearMap ∘ₗ F.qDeriv s)
    fun f g ↦ by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk,
        qDeriv_mul, map_add, map_mul, F.mk_gamma hq, Algebra.smul_def,
        Ideal.Quotient.algebraMap_eq]
      ring).liftQuotient _ fun f hf ↦ by
    have h := Submodule.smul_top_le_comap_smul_top J (F.qDeriv s)
    rw [Ideal.smul_top_eq_map] at h
    exact Ideal.Quotient.eq_zero_iff_mem.2 (h hf)

variable (hq : q - 1 ∈ J)

/-- `∂_s (f mod JE) = ∇_s f mod JE`. -/
@[simp]
theorem reducedDeriv_mk (s : ι) (f : E) :
    F.reducedDeriv J hq s (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk _ (F.qDeriv s f) :=
  Derivation.liftQuotient_mk _ _ _ f

/-- `∂_s x_s = 1`. -/
theorem reducedDeriv_coord_self (s : ι) :
    F.reducedDeriv J hq s (Ideal.Quotient.mk _ (F.coord s)) = 1 := by
  rw [reducedDeriv_mk, qDeriv_coord_self, map_one]

/-- `∂_s x_t = 0` for `t ≠ s`. -/
theorem reducedDeriv_coord_of_ne {s t : ι} (h : t ≠ s) :
    F.reducedDeriv J hq s (Ideal.Quotient.mk _ (F.coord t)) = 0 := by
  rw [reducedDeriv_mk, qDeriv_coord_of_ne F h, map_zero]

/-- The reduced derivations `∂_s` commute. -/
theorem lie_reducedDeriv_eq_zero (s t : ι) :
    ⁅F.reducedDeriv J hq s, F.reducedDeriv J hq t⁆ = 0 := by
  ext a
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [Derivation.commutator_apply, reducedDeriv_mk, reducedDeriv_mk, reducedDeriv_mk,
    reducedDeriv_mk, qDeriv_comm, sub_self, zero_apply]

/-- The reduced derivations `∂_s` are a commuting family of endomorphisms, so that they have a
Koszul complex. -/
theorem pairwise_commute_reducedDeriv : Pairwise fun s t ↦ Commute
    (F.reducedDeriv J hq s : Module.End D (E ⧸ J.map (algebraMap D E))) (F.reducedDeriv J hq t) :=
  fun s t _ ↦ commute_iff_lie_eq.2 <| by
    rw [← Derivation.commutator_coe_linear_map, lie_reducedDeriv_eq_zero,
      Derivation.coe_zero_linearMap]

end QFraming

namespace QConnection

variable {F : QFraming ι E q} {M N : Type*} [AddCommGroup M] [Module D M] [Module E M]
  [AddCommGroup N] [Module D N] [Module E N] (C : QConnection F M) (C' : QConnection F N)

variable [IsScalarTower D E M] [IsScalarTower D E N]

variable (J) in
/-- The **reduction modulo `JM`** of the operator `∇_s` of a flat `q`-connection on `M`, for an
ideal `J` of `D`. If `q - 1 ∈ J`, these operators form an integrable connection along the reduced
derivations `TauCeti.QFraming.reducedDeriv` (`TauCeti.QConnection.reducedNabla_smul`,
`TauCeti.QConnection.reducedNabla_comm`). -/
def reducedNabla (s : ι) :
    (M ⧸ J.map (algebraMap D E) • (⊤ : Submodule E M)) →ₗ[D]
      M ⧸ J.map (algebraMap D E) • (⊤ : Submodule E M) :=
  (Submodule.Quotient.restrictScalarsEquiv D _).toLinearMap ∘ₗ
    ((J.map (algebraMap D E) • (⊤ : Submodule E M)).restrictScalars D).mapQ _ (C.nabla s)
      (by
        rw [Ideal.smul_restrictScalars, Submodule.restrictScalars_top]
        exact Submodule.smul_top_le_comap_smul_top J (C.nabla s)) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv D _).symm.toLinearMap

/-- `∇_s (m mod JM) = ∇_s m mod JM`. -/
@[simp]
theorem reducedNabla_mk (s : ι) (m : M) :
    C.reducedNabla J s (Submodule.Quotient.mk m) = Submodule.Quotient.mk (C.nabla s m) := by
  simp only [reducedNabla, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    Submodule.Quotient.restrictScalarsEquiv_symm_mk, Submodule.mapQ_apply,
    Submodule.Quotient.restrictScalarsEquiv_mk]

variable (hq : q - 1 ∈ J)

/-- **The Leibniz rule modulo `J`.** The reduced operators form a connection along the reduced
derivations: `∇_s (f m) = f ∇_s m + ∂_s f m`. -/
theorem reducedNabla_smul (s : ι) (f : E ⧸ J.map (algebraMap D E))
    (m : M ⧸ J.map (algebraMap D E) • (⊤ : Submodule E M)) :
    C.reducedNabla J s (f • m) = f • C.reducedNabla J s m + F.reducedDeriv J hq s f • m := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  rw [Module.Quotient.mk_smul_mk, reducedNabla_mk, reducedNabla_mk, QFraming.reducedDeriv_mk,
    ← F.mk_gamma hq s f, Module.Quotient.mk_smul_mk, Module.Quotient.mk_smul_mk, nabla_smul,
    Submodule.Quotient.mk_add]

/-- **Flatness modulo `J`.** The reduced operators commute. -/
theorem reducedNabla_comm (s t : ι) (m : M ⧸ J.map (algebraMap D E) • (⊤ : Submodule E M)) :
    C.reducedNabla J s (C.reducedNabla J t m) =
      C.reducedNabla J t (C.reducedNabla J s m) := by
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  simp only [reducedNabla_mk, C.nabla_comm s t]

/-- A horizontal map commutes with the reduced operators. -/
theorem mapQ_reducedNabla {s : ι} (φ : M →ₗ[E] N) (hφ : ∀ m, φ (C.nabla s m) = C'.nabla s (φ m))
    (m : M ⧸ J.map (algebraMap D E) • (⊤ : Submodule E M)) :
    Submodule.mapQ _ _ φ (Submodule.smul_top_le_comap_smul_top _ φ) (C.reducedNabla J s m) =
      C'.reducedNabla J s
        (Submodule.mapQ _ _ φ (Submodule.smul_top_le_comap_smul_top _ φ) m) := by
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  simp only [reducedNabla_mk, Submodule.mapQ_apply, hφ]

end QConnection

end TauCeti
