/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Derivation.Lie
public import TauCeti.RingTheory.QCalculus.Framing.Connection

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
(`TauCeti.QFraming.constantCoeff_qDeriv_C`), so this recovers the reduction of Scholze's flat
`q`-connections to integrable connections.

## Main definitions

* `TauCeti.QFraming.reducedDeriv`: the derivation of `E / JE` induced by `∇_s`.
* `TauCeti.QConnection.reducedNabla`: the operator on `M / JM` induced by `∇_s`.

## Main results

* `TauCeti.QFraming.reducedDeriv_coord_self`, `TauCeti.QFraming.reducedDeriv_coord_of_ne`,
  `TauCeti.QFraming.lie_reducedDeriv_eq_zero`: `∂_s x_t = δ_st`, and the `∂_s` commute.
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

/-- The `q`-derivatives preserve the extension `JE` of an ideal `J` of `D`. -/
theorem qDeriv_mem_map {s : ι} {f : E} (hf : f ∈ J.map (algebraMap D E)) :
    F.qDeriv s f ∈ J.map (algebraMap D E) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨j, -, rfl⟩ := hf
    rw [qDeriv_algebraMap]
    exact zero_mem _
  | zero => simp
  | add f g _ _ hf hg => simpa using add_mem hf hg
  | smul a f hf' hf =>
    rw [smul_eq_mul, qDeriv_mul]
    exact add_mem (Ideal.mul_mem_left _ _ hf') (Ideal.mul_mem_left _ _ hf)

/-- If `q - 1 ∈ J`, the automorphism `γ_s` is the identity modulo `JE`. -/
theorem gamma_sub_mem_map (hq : q - 1 ∈ J) (s : ι) (f : E) :
    F.gamma s f - f ∈ J.map (algebraMap D E) := by
  rw [← smul_coord_mul_qDeriv, Algebra.smul_def, mul_assoc]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hq)

/-- The automorphism `γ_s` preserves the extension `JE` of an ideal `J` of `D`. -/
theorem gamma_mem_map {s : ι} {f : E} (hf : f ∈ J.map (algebraMap D E)) :
    F.gamma s f ∈ J.map (algebraMap D E) := by
  have h := Ideal.mem_map_of_mem ((F.gamma s : E →ₐ[D] E) : E →+* E) hf
  rwa [Ideal.map_map, AlgHom.comp_algebraMap] at h

variable (J) in
/-- The `D`-linear map of `E / JE` induced by `∇_s`. -/
private def reducedQDeriv (s : ι) :
    (E ⧸ J.map (algebraMap D E)) →ₗ[D] E ⧸ J.map (algebraMap D E) :=
  (Submodule.Quotient.restrictScalarsEquiv D _).toLinearMap ∘ₗ
    ((J.map (algebraMap D E)).restrictScalars D).mapQ _ (F.qDeriv s)
      (fun _ hf ↦ F.qDeriv_mem_map hf) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv D _).symm.toLinearMap

private theorem reducedQDeriv_mk (s : ι) (f : E) :
    F.reducedQDeriv J s (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk _ (F.qDeriv s f) :=
  (rfl)

variable (J) in
/-- The **reduction modulo `JE`** of the `q`-derivative `∇_s`, for an ideal `J` of `D` containing
`q - 1`: a derivation `∂_s` of `E / JE`. -/
def reducedDeriv (hq : q - 1 ∈ J) (s : ι) :
    Derivation D (E ⧸ J.map (algebraMap D E)) (E ⧸ J.map (algebraMap D E)) where
  toLinearMap := F.reducedQDeriv J s
  map_one_eq_zero' := by
    rw [← map_one (Ideal.Quotient.mk (J.map (algebraMap D E))), reducedQDeriv_mk, qDeriv_one,
      map_zero]
  leibniz' a b := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hγ : Ideal.Quotient.mk (J.map (algebraMap D E)) (F.gamma s f) = Ideal.Quotient.mk _ f :=
      Ideal.Quotient.eq.2 (F.gamma_sub_mem_map hq s f)
    rw [← map_mul, reducedQDeriv_mk, reducedQDeriv_mk, reducedQDeriv_mk, qDeriv_mul, map_add,
      map_mul, map_mul, hγ, smul_eq_mul, smul_eq_mul]
    ring

variable (hq : q - 1 ∈ J)

/-- `∂_s (f mod JE) = ∇_s f mod JE`. -/
@[simp]
theorem reducedDeriv_mk (s : ι) (f : E) :
    F.reducedDeriv J hq s (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk _ (F.qDeriv s f) :=
  (rfl)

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

end QFraming

namespace QConnection

variable {F : QFraming ι E q} {M N : Type*} [AddCommGroup M] [Module D M] [Module E M]
  [AddCommGroup N] [Module D N] [Module E N] (C : QConnection F M) (C' : QConnection F N)

/-- The operators of a flat `q`-connection preserve `JM`. -/
theorem nabla_mem_smul_top {s : ι} {m : M}
    (hm : m ∈ J.map (algebraMap D E) • (⊤ : Submodule E M)) :
    C.nabla s m ∈ J.map (algebraMap D E) • (⊤ : Submodule E M) := by
  refine Submodule.smul_induction_on hm (fun f hf n _ ↦ ?_) fun m n hm hn ↦ ?_
  · rw [nabla_smul]
    exact add_mem (Submodule.smul_mem_smul (F.gamma_mem_map hf) Submodule.mem_top)
      (Submodule.smul_mem_smul (F.qDeriv_mem_map hf) Submodule.mem_top)
  · rw [map_add]
    exact add_mem hm hn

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
      (fun _ hm ↦ C.nabla_mem_smul_top hm) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv D _).symm.toLinearMap

/-- `∇_s (m mod JM) = ∇_s m mod JM`. -/
@[simp]
theorem reducedNabla_mk (s : ι) (m : M) :
    C.reducedNabla J s (Submodule.Quotient.mk m) = Submodule.Quotient.mk (C.nabla s m) :=
  (rfl)

variable (hq : q - 1 ∈ J)

/-- **The Leibniz rule modulo `J`.** The reduced operators form a connection along the reduced
derivations: `∇_s (f m) = f ∇_s m + ∂_s f m`. -/
theorem reducedNabla_smul (s : ι) (f : E ⧸ J.map (algebraMap D E))
    (m : M ⧸ J.map (algebraMap D E) • (⊤ : Submodule E M)) :
    C.reducedNabla J s (f • m) = f • C.reducedNabla J s m + F.reducedDeriv J hq s f • m := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  have hγ : Ideal.Quotient.mk (J.map (algebraMap D E)) (F.gamma s f) = Ideal.Quotient.mk _ f :=
    Ideal.Quotient.eq.2 (F.gamma_sub_mem_map hq s f)
  rw [Module.Quotient.mk_smul_mk, reducedNabla_mk, reducedNabla_mk, QFraming.reducedDeriv_mk, ← hγ,
    Module.Quotient.mk_smul_mk, Module.Quotient.mk_smul_mk, nabla_smul, Submodule.Quotient.mk_add]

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
