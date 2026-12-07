/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.BaseChange
public import TauCeti.RepresentationTheory.PeriodRing.LinearExtension.Basic

/-!
# Scalar extension of linear extensions on Fontaine's period invariants

For a representation `ρ : Representation R G V` over an `F`-algebra `R`, a free `R`-algebra `S`
(with no finiteness hypothesis, covering infinite coefficient-field extensions such as `R = L`,
`S = ℚ_p^alg` for a finite extension `L/ℚ_p`), and a period ring `B` over `F` with `G`-invariant
scalar subring `E`, this file shows how `Representation.periodLinearExt` and annihilating
polynomials behave under scalar extension from `R` to `S`.

Using an `R`-basis `bS : Module.Basis ι R S`, the equivalence
`periodBaseChangeEquiv B bS : B ⊗[F] (S ⊗[R] V) ≃ₗ[B] (ι →₀ (B ⊗[F] V))` intertwines
`periodLinearExt` of any operator `T_S` on `D_B(S ⊗[R] V)` compatible with `T` on `D_B(V)`
(in particular `periodInvariantsEnd` of `φ ⊗ f.baseChange S`) with the coordinatewise
`periodLinearExt` of `T`. For `P ∈ R[X]`, `P.map (algebraMap R S)` annihilates the linear
extension on `S ⊗[R] V` if and only if `P` annihilates it on `V` (provided `ι` is nonempty).

## Main results

* `Representation.periodInvariantsBaseChangeEquiv_periodInvariantsEnd`: coordinatewise action of
  `periodInvariantsEnd` for `φ ⊗ f.baseChange S` on `D_B(S ⊗[R] V)`.
* `Representation.periodBaseChangeEquiv_comp_periodLinearExt`,
  `Representation.periodBaseChangeEquiv_periodLinearExt_apply`,
  `Representation.periodBaseChangeEquiv_periodLinearExt_periodInvariantsEnd`: compatibility of
  `periodLinearExt` with scalar extension.
* `Representation.periodBaseChangeEquiv_eval₂_periodLinearExt`,
  `Representation.eval₂_map_periodLinearExt_baseChange_eq_zero_iff`: preservation and reflection
  of annihilating polynomials under scalar extension.

## References

* J.-M. Fontaine, *Représentations ℓ-adiques potentiellement semi-stables*, Astérisque 223 (1994),
  Exp. VIII; O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009).
* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/PadicHodge/Crystalline/Regularity.lean`.
-/

public section

open Module TensorProduct
open scoped TensorProduct

namespace Representation

variable {F G R S V ι : Type*} (B E : Type*) [Field F] [CommRing B] [Algebra F B]
  [CommSemiring R] [Algebra F R] [Ring S] [Algebra F S] [Algebra R S] [IsScalarTower F R S]
  [AddCommGroup V] [Module F V] [Module R V] [IsScalarTower F R V]
  [Monoid G] [MulSemiringAction G B] [SMulCommClass G F B]
  [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]

/-- `periodInvariantsBaseChangeEquiv` intertwines `periodInvariantsEnd` of `φ ⊗ f.baseChange S`
with the coordinatewise `periodInvariantsEnd` of `φ ⊗ f`. -/
theorem periodInvariantsBaseChangeEquiv_periodInvariantsEnd (bS : Module.Basis ι R S)
    (ρ : Representation R G V) (φ : B →ₐ[F] B) (f : Module.End R V)
    (hφE : ∀ e : E, φ (algebraMap E B e) = algebraMap E B e)
    (hmem : ∀ x ∈ (ρ.restrictScalars F).periodInvariants B E,
      TensorProduct.map φ.toLinearMap (f.restrictScalars F) x ∈
        (ρ.restrictScalars F).periodInvariants B E)
    (x : ((ρ.baseChange S).restrictScalars F).periodInvariants B E) (i : ι) :
    periodInvariantsBaseChangeEquiv B E bS ρ
        (((ρ.baseChange S).restrictScalars F).periodInvariantsEnd B E φ
          ((f.baseChange S).restrictScalars F) hφE
          (fun _ hx ↦ tensorMap_baseChange_mem_periodInvariants B E bS ρ φ f hmem hx) x) i =
      (ρ.restrictScalars F).periodInvariantsEnd B E φ (f.restrictScalars F) hφE hmem
        (periodInvariantsBaseChangeEquiv B E bS ρ x i) := by
  ext
  simp

/-- Elementwise compatibility of `periodLinearExt` with `periodBaseChangeEquiv`. -/
theorem periodBaseChangeEquiv_periodLinearExt_apply (bS : Module.Basis ι R S)
    (ρ : Representation R G V)
    (hbij : Function.Bijective ((ρ.restrictScalars F).periodComparison B E))
    (hbijS : Function.Bijective (((ρ.baseChange S).restrictScalars F).periodComparison B E))
    (T : Module.End E ((ρ.restrictScalars F).periodInvariants B E))
    (T_S : Module.End E (((ρ.baseChange S).restrictScalars F).periodInvariants B E))
    (hT : ∀ (x : ((ρ.baseChange S).restrictScalars F).periodInvariants B E) (i : ι),
      periodInvariantsBaseChangeEquiv B E bS ρ (T_S x) i =
        T (periodInvariantsBaseChangeEquiv B E bS ρ x i))
    (y : B ⊗[F] (S ⊗[R] V)) (i : ι) :
    periodBaseChangeEquiv B bS
        (((ρ.baseChange S).restrictScalars F).periodLinearExt B E hbijS T_S y) i =
      (ρ.restrictScalars F).periodLinearExt B E hbij T (periodBaseChangeEquiv B bS y i) :=
  LinearMap.congr_fun
    (((ρ.baseChange S).restrictScalars F).comp_periodLinearExt_eq hbijS hbij
      (ψ := (Finsupp.lapply (R := B) i).comp (periodBaseChangeEquiv B bS).toLinearMap)
      (fun x ↦ by
        rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Finsupp.lapply_apply,
          ← coe_periodInvariantsBaseChangeEquiv_apply B E bS ρ]
        exact (periodInvariantsBaseChangeEquiv B E bS ρ x i).prop)
      fun x ↦ by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Finsupp.lapply_apply,
          ← coe_periodInvariantsBaseChangeEquiv_apply B E bS ρ, hT x i]) y

/-- If `T_S` on `D_B(S ⊗[R] V)` corresponds coordinatewise to `T` on `D_B(V)` under
`periodInvariantsBaseChangeEquiv`, then `periodBaseChangeEquiv` intertwines their `B`-linear
extensions on `B ⊗[F] (S ⊗[R] V)` and `ι →₀ (B ⊗[F] V)`. -/
theorem periodBaseChangeEquiv_comp_periodLinearExt (bS : Module.Basis ι R S)
    (ρ : Representation R G V)
    (hbij : Function.Bijective ((ρ.restrictScalars F).periodComparison B E))
    (hbijS : Function.Bijective (((ρ.baseChange S).restrictScalars F).periodComparison B E))
    (T : Module.End E ((ρ.restrictScalars F).periodInvariants B E))
    (T_S : Module.End E (((ρ.baseChange S).restrictScalars F).periodInvariants B E))
    (hT : ∀ (x : ((ρ.baseChange S).restrictScalars F).periodInvariants B E) (i : ι),
      periodInvariantsBaseChangeEquiv B E bS ρ (T_S x) i =
        T (periodInvariantsBaseChangeEquiv B E bS ρ x i)) :
    (periodBaseChangeEquiv B bS).toLinearMap ∘ₗ
        ((ρ.baseChange S).restrictScalars F).periodLinearExt B E hbijS T_S =
      Finsupp.mapRange.linearMap ((ρ.restrictScalars F).periodLinearExt B E hbij T) ∘ₗ
        (periodBaseChangeEquiv B bS).toLinearMap :=
  LinearMap.ext fun y ↦ Finsupp.ext fun i ↦
    periodBaseChangeEquiv_periodLinearExt_apply B E bS ρ hbij hbijS T T_S hT y i

/-- The `B`-linear extension of `φ ⊗ f.baseChange S` on `B ⊗[F] (S ⊗[R] V)` corresponds
coordinatewise under `periodBaseChangeEquiv` to the `B`-linear extension of `φ ⊗ f` on
`B ⊗[F] V`. -/
theorem periodBaseChangeEquiv_periodLinearExt_periodInvariantsEnd (bS : Module.Basis ι R S)
    (ρ : Representation R G V)
    (hbij : Function.Bijective ((ρ.restrictScalars F).periodComparison B E))
    (hbijS : Function.Bijective (((ρ.baseChange S).restrictScalars F).periodComparison B E))
    (φ : B →ₐ[F] B) (f : Module.End R V)
    (hφE : ∀ e : E, φ (algebraMap E B e) = algebraMap E B e)
    (hmem : ∀ x ∈ (ρ.restrictScalars F).periodInvariants B E,
      TensorProduct.map φ.toLinearMap (f.restrictScalars F) x ∈
        (ρ.restrictScalars F).periodInvariants B E)
    (y : B ⊗[F] (S ⊗[R] V)) (i : ι) :
    periodBaseChangeEquiv B bS
        (((ρ.baseChange S).restrictScalars F).periodLinearExt B E hbijS
          (((ρ.baseChange S).restrictScalars F).periodInvariantsEnd B E φ
            ((f.baseChange S).restrictScalars F) hφE
            (fun _ hx ↦ tensorMap_baseChange_mem_periodInvariants B E bS ρ φ f hmem hx)) y) i =
      (ρ.restrictScalars F).periodLinearExt B E hbij
        ((ρ.restrictScalars F).periodInvariantsEnd B E φ (f.restrictScalars F) hφE hmem)
        (periodBaseChangeEquiv B bS y i) :=
  periodBaseChangeEquiv_periodLinearExt_apply B E bS ρ hbij hbijS _ _
    (periodInvariantsBaseChangeEquiv_periodInvariantsEnd B E bS ρ φ f hφE hmem) y i

/-- `periodBaseChangeEquiv` intertwines evaluation of `P.map (algebraMap R S)` at the linear
extension on `S ⊗[R] V` with coordinatewise evaluation of `P` at the linear extension on `V`. -/
theorem periodBaseChangeEquiv_eval₂_periodLinearExt (bS : Module.Basis ι R S)
    (ρ : Representation R G V)
    (hbij : Function.Bijective ((ρ.restrictScalars F).periodComparison B E))
    (hbijS : Function.Bijective (((ρ.baseChange S).restrictScalars F).periodComparison B E))
    (T : Module.End E ((ρ.restrictScalars F).periodInvariants B E))
    (T_S : Module.End E (((ρ.baseChange S).restrictScalars F).periodInvariants B E))
    (hT : ∀ (x : ((ρ.baseChange S).restrictScalars F).periodInvariants B E) (i : ι),
      periodInvariantsBaseChangeEquiv B E bS ρ (T_S x) i =
        T (periodInvariantsBaseChangeEquiv B E bS ρ x i))
    (P : Polynomial R) (y : B ⊗[F] (S ⊗[R] V)) (i : ι) :
    periodBaseChangeEquiv B bS
        (Polynomial.eval₂
          ((Module.End.baseChangeHom F B (S ⊗[R] V)).comp (Algebra.lsmul F F (S ⊗[R] V))).toRingHom
          (((ρ.baseChange S).restrictScalars F).periodLinearExt B E hbijS T_S)
          (P.map (algebraMap R S)) y) i =
      Polynomial.eval₂ ((Module.End.baseChangeHom F B V).comp (Algebra.lsmul F F V)).toRingHom
        ((ρ.restrictScalars F).periodLinearExt B E hbij T) P (periodBaseChangeEquiv B bS y i) := by
  rw [Polynomial.eval₂_map]
  simpa [Polynomial.map_id] using LinearMap.congr_fun
    (((ρ.baseChange S).restrictScalars F).comp_eval₂_periodLinearExt hbijS hbij
      (ψ := (Finsupp.lapply (R := B) i).comp (periodBaseChangeEquiv B bS).toLinearMap)
      (fun x ↦ by
        rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Finsupp.lapply_apply,
          ← coe_periodInvariantsBaseChangeEquiv_apply B E bS ρ]
        exact (periodInvariantsBaseChangeEquiv B E bS ρ x i).prop)
      (fun x ↦ by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Finsupp.lapply_apply,
          ← coe_periodInvariantsBaseChangeEquiv_apply B E bS ρ, hT x i])
      (φ := RingHom.id R)
      (c := (((Module.End.baseChangeHom F B (S ⊗[R] V)).comp
        (Algebra.lsmul F F (S ⊗[R] V))).toRingHom).comp (algebraMap R S))
      (c' := ((Module.End.baseChangeHom F B V).comp (Algebra.lsmul F F V)).toRingHom)
      (fun r ↦ LinearMap.ext fun z ↦
        periodBaseChangeEquiv_lsmul_baseChange_algebraMap B bS r z i) P) y

/-- For a nonempty `R`-basis `bS` of `S`, a polynomial `P ∈ R[X]` mapped to `S[X]` annihilates the
linear extension of `T_S` on `B ⊗[F] (S ⊗[R] V)` if and only if `P` annihilates the linear
extension of `T` on `B ⊗[F] V`. -/
theorem eval₂_map_periodLinearExt_baseChange_eq_zero_iff [Nonempty ι] (bS : Module.Basis ι R S)
    (ρ : Representation R G V)
    (hbij : Function.Bijective ((ρ.restrictScalars F).periodComparison B E))
    (hbijS : Function.Bijective (((ρ.baseChange S).restrictScalars F).periodComparison B E))
    (T : Module.End E ((ρ.restrictScalars F).periodInvariants B E))
    (T_S : Module.End E (((ρ.baseChange S).restrictScalars F).periodInvariants B E))
    (hT : ∀ (x : ((ρ.baseChange S).restrictScalars F).periodInvariants B E) (i : ι),
      periodInvariantsBaseChangeEquiv B E bS ρ (T_S x) i =
        T (periodInvariantsBaseChangeEquiv B E bS ρ x i))
    (P : Polynomial R) :
    Polynomial.eval₂
        ((Module.End.baseChangeHom F B (S ⊗[R] V)).comp (Algebra.lsmul F F (S ⊗[R] V))).toRingHom
        (((ρ.baseChange S).restrictScalars F).periodLinearExt B E hbijS T_S)
        (P.map (algebraMap R S)) = 0 ↔
      Polynomial.eval₂ ((Module.End.baseChangeHom F B V).comp (Algebra.lsmul F F V)).toRingHom
        ((ρ.restrictScalars F).periodLinearExt B E hbij T) P = 0 := by
  constructor
  · intro h
    refine LinearMap.ext fun y ↦ ?_
    obtain ⟨i⟩ := ‹Nonempty ι›
    have hy := periodBaseChangeEquiv_eval₂_periodLinearExt B E bS ρ hbij hbijS T T_S hT P
      ((periodBaseChangeEquiv B bS).symm (Finsupp.single i y)) i
    simp only [h, LinearMap.zero_apply, map_zero, Finsupp.zero_apply,
      LinearEquiv.apply_symm_apply, Finsupp.single_eq_same] at hy
    exact hy.symm
  · intro h
    refine LinearMap.ext fun y ↦ (periodBaseChangeEquiv B bS).injective (Finsupp.ext fun i ↦ ?_)
    rw [periodBaseChangeEquiv_eval₂_periodLinearExt B E bS ρ hbij hbijS T T_S hT, h]
    simp

end Representation
