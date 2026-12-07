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
(with no finiteness hypothesis, covering infinite coefficient-field extensions such as
`E ⊆ ℚ_p^alg`), and a period ring `B` over `F` with `G`-invariant scalar subring `E`, this file
shows how `Representation.periodLinearExt` and annihilating polynomials behave under scalar
extension from `R` to `S`.

First, for any `R`-representation `ρ`, the commuting `R`-action on `B ⊗[F] V` preserves `D_B(ρ)`,
giving a ring homomorphism `ρ.periodInvariantsLsmul B E : R →+* Module.End E D_B(ρ)` whose
`B`-linear extension is the `R`-action on `B ⊗[F] V`; consequently a polynomial `P ∈ R[X]`
annihilates `periodLinearExt T` on `B ⊗[F] V` if and only if it annihilates `T` on `D_B(ρ)`.
Applied to `ρ.baseChange S`, this identifies polynomials over `S` killing the linear extension on
`B ⊗[F] (S ⊗[R] V)` with those killing the operator on `D_B(S ⊗[R] V)`.

Second, using an `R`-basis `bS : Module.Basis ι R S`, the equivalence
`periodBaseChangeEquiv B bS : B ⊗[F] (S ⊗[R] V) ≃ₗ[B] (ι →₀ (B ⊗[F] V))` intertwines
`periodLinearExt` of any operator `T_S` on `D_B(S ⊗[R] V)` compatible with `T` on `D_B(V)`
(in particular `periodInvariantsEnd` of `φ ⊗ f.baseChange S`) with the coordinatewise
`periodLinearExt` of `T`. For `P ∈ R[X]`, `P.map (algebraMap R S)` annihilates the linear
extension on `S ⊗[R] V` if and only if `P` annihilates it on `V` (provided `ι` is nonempty).

## Main definitions

* `Representation.periodInvariantsLsmul`: the commuting coefficient action
  `R →+* Module.End E ((ρ.restrictScalars F).periodInvariants B E)`.

## Main results

* `Representation.lsmul_baseChange_mem_periodInvariants`,
  `Representation.periodLinearExt_comp_periodInvariantsLsmul`,
  `Representation.eval₂_lsmul_baseChange_periodLinearExt_eq_zero_iff`: `R`-invariance of `D_B(ρ)`,
  compatibility of `periodInvariantsLsmul` with `periodLinearExt`, and equivalence of annihilating
  polynomials `P ∈ R[X]` on `B ⊗[F] V` and `D_B(ρ)`.
* `Representation.periodBaseChangeEquiv_tensorMap_baseChange`,
  `Representation.tensorMap_baseChange_mem_periodInvariants`,
  `Representation.periodInvariantsBaseChangeEquiv_periodInvariantsEnd`: coordinatewise action of
  `φ ⊗ f.baseChange S` on `B ⊗[F] (S ⊗[R] V)` and `D_B(S ⊗[R] V)`.
* `Representation.periodBaseChangeEquiv_comp_periodLinearExt`,
  `Representation.periodBaseChangeEquiv_periodLinearExt_apply`,
  `Representation.periodBaseChangeEquiv_periodLinearExt_periodInvariantsEnd`: compatibility of
  `periodLinearExt` with scalar extension.
* `Representation.periodBaseChangeEquiv_lsmul_baseChange_algebraMap`,
  `Representation.periodBaseChangeEquiv_eval₂_periodLinearExt`,
  `Representation.eval₂_map_periodLinearExt_baseChange_eq_zero_iff`: scalar-action intertwining
  and preservation/reflection of annihilating polynomials under scalar extension.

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

section CoeffAction

variable {F G R V : Type*} (B E : Type*) [Field F] [CommRing B] [Algebra F B]
  [CommRing R] [Algebra F R] [AddCommGroup V] [Module F V] [Module R V] [IsScalarTower F R V]
  [Monoid G] [MulSemiringAction G B] [SMulCommClass G F B]
  [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]

/-- The commuting `R`-action on `B ⊗[F] V` preserves the `G`-period invariants `D_B(ρ)`. -/
theorem lsmul_baseChange_mem_periodInvariants (ρ : Representation R G V) (r : R)
    {x : B ⊗[F] V} (hx : x ∈ (ρ.restrictScalars F).periodInvariants B E) :
    (Algebra.lsmul F F V r).baseChange B x ∈ (ρ.restrictScalars F).periodInvariants B E := by
  have hmap : ∀ y : B ⊗[F] V, (Algebra.lsmul F F V r).baseChange B y =
      TensorProduct.map (AlgHom.id F B).toLinearMap (Algebra.lsmul F F V r) y := fun y ↦ by
    induction y using TensorProduct.inductionOn with
    | tmul b v => simp
    | add _ _ hy₁ hy₂ => simp [hy₁, hy₂]
  rw [hmap x]
  exact (ρ.restrictScalars F).tensorMap_mem_periodInvariants (AlgHom.id F B)
    (Algebra.lsmul F F V r) (fun g ↦ ⟨g, fun _ ↦ rfl, fun v ↦ by simp⟩) hx

/-- The commuting coefficient action `R →+* Module.End E D_B(ρ)` obtained by restricting
`(Algebra.lsmul F F V r).baseChange B` to the period invariants `D_B(ρ)`. -/
def periodInvariantsLsmul (ρ : Representation R G V) :
    R →+* Module.End E ((ρ.restrictScalars F).periodInvariants B E) where
  toFun r := (ρ.restrictScalars F).periodInvariantsEnd B E (AlgHom.id F B)
    (Algebra.lsmul F F V r) (fun _ ↦ AlgHom.id_apply _)
    (fun _ hx ↦ (ρ.restrictScalars F).tensorMap_mem_periodInvariants (AlgHom.id F B)
      (Algebra.lsmul F F V r) (fun g ↦ ⟨g, fun _ ↦ rfl, fun v ↦ by simp⟩) hx)
  map_one' := LinearMap.ext fun x ↦ Subtype.ext <| by
    rw [periodInvariantsEnd_apply_coe, map_one, Module.End.one_eq_id, AlgHom.toLinearMap_id,
      TensorProduct.map_id, LinearMap.id_apply, one_apply_eq_self]
  map_mul' r₁ r₂ := LinearMap.ext fun x ↦ Subtype.ext <| by
    rw [mul_apply_eq_comp, periodInvariantsEnd_apply_coe, periodInvariantsEnd_apply_coe,
      periodInvariantsEnd_apply_coe, map_mul, Module.End.mul_eq_comp, AlgHom.toLinearMap_id]
    induction (x : B ⊗[F] V) using TensorProduct.inductionOn with
    | tmul b v => simp
    | add _ _ hx₁ hx₂ => simp [hx₁, hx₂]
  map_zero' := LinearMap.ext fun x ↦ Subtype.ext <| by
    rw [periodInvariantsEnd_apply_coe, map_zero, LinearMap.zero_apply, ZeroMemClass.coe_zero]
    simp
  map_add' r₁ r₂ := LinearMap.ext fun x ↦ Subtype.ext <| by
    rw [LinearMap.add_apply, Submodule.coe_add, periodInvariantsEnd_apply_coe,
      periodInvariantsEnd_apply_coe, periodInvariantsEnd_apply_coe, map_add,
      TensorProduct.map_add_right, LinearMap.add_apply]

/-- Evaluation of `periodInvariantsLsmul` as an element of `B ⊗[F] V`. -/
@[simp]
theorem coe_periodInvariantsLsmul_apply (ρ : Representation R G V) (r : R)
    (x : (ρ.restrictScalars F).periodInvariants B E) :
    (ρ.periodInvariantsLsmul B E r x : B ⊗[F] V) = (Algebra.lsmul F F V r).baseChange B x := by
  rw [periodInvariantsLsmul, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    periodInvariantsEnd_apply_coe, AlgHom.toLinearMap_id, LinearMap.baseChange_eq_lTensor]
  rfl

/-- Composing `periodInvariantsLsmul` with `periodLinearExt` recovers the `R`-action on
`B ⊗[F] V`. -/
theorem periodLinearExt_comp_periodInvariantsLsmul (ρ : Representation R G V)
    (hbij : Function.Bijective ((ρ.restrictScalars F).periodComparison B E)) :
    ((ρ.restrictScalars F).periodLinearExt B E hbij).toRingHom.comp
        (ρ.periodInvariantsLsmul B E) =
      ((Module.End.baseChangeHom F B V).comp (Algebra.lsmul F F V)).toRingHom :=
  RingHom.ext fun _ ↦ (ρ.restrictScalars F).periodLinearExt_periodInvariantsEnd_id hbij _ _

/-- A polynomial `P ∈ R[X]` annihilates `periodLinearExt T` on `B ⊗[F] V` (with `R` acting through
`V`) if and only if it annihilates `T` on `D_B(ρ)` (with `R` acting via `periodInvariantsLsmul`). -/
theorem eval₂_lsmul_baseChange_periodLinearExt_eq_zero_iff (ρ : Representation R G V)
    (hbij : Function.Bijective ((ρ.restrictScalars F).periodComparison B E))
    (T : Module.End E ((ρ.restrictScalars F).periodInvariants B E)) (P : Polynomial R) :
    Polynomial.eval₂ ((Module.End.baseChangeHom F B V).comp (Algebra.lsmul F F V)).toRingHom
        ((ρ.restrictScalars F).periodLinearExt B E hbij T) P = 0 ↔
      Polynomial.eval₂ (ρ.periodInvariantsLsmul B E) T P = 0 := by
  rw [← ρ.periodLinearExt_comp_periodInvariantsLsmul B E hbij]
  exact (ρ.restrictScalars F).eval₂_periodLinearExt_eq_zero_iff hbij
    (ρ.periodInvariantsLsmul B E) T P

end CoeffAction

section BaseChange

variable {F G R S V ι : Type*} (B E : Type*) [Field F] [CommRing B] [Algebra F B]
  [CommRing R] [Algebra F R] [CommRing S] [Algebra F S] [Algebra R S] [IsScalarTower F R S]
  [AddCommGroup V] [Module F V] [Module R V] [IsScalarTower F R V]
  [Monoid G] [MulSemiringAction G B] [SMulCommClass G F B]
  [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]

/-- `periodBaseChangeEquiv` intertwines `φ ⊗ f.baseChange S` on `B ⊗[F] (S ⊗[R] V)` with the
coordinatewise action of `φ ⊗ f` on `B ⊗[F] V`. -/
@[simp]
theorem periodBaseChangeEquiv_tensorMap_baseChange (bS : Module.Basis ι R S)
    (φ : B →ₐ[F] B) (f : Module.End R V) (x : B ⊗[F] (S ⊗[R] V)) (i : ι) :
    periodBaseChangeEquiv B bS
        (TensorProduct.map φ.toLinearMap ((f.baseChange S).restrictScalars F) x) i =
      TensorProduct.map φ.toLinearMap (f.restrictScalars F) (periodBaseChangeEquiv B bS x i) := by
  induction x using TensorProduct.inductionOn with
  | tmul b w =>
    induction w using TensorProduct.inductionOn with
    | tmul s v => simp
    | add _ _ hw₁ hw₂ => simp only [TensorProduct.tmul_add, map_add, Finsupp.add_apply, hw₁, hw₂]
  | add _ _ hx₁ hx₂ => simp [hx₁, hx₂]

/-- If `φ ⊗ f` preserves `D_B(ρ)`, then `φ ⊗ f.baseChange S` preserves `D_B(ρ.baseChange S)`. -/
theorem tensorMap_baseChange_mem_periodInvariants (bS : Module.Basis ι R S)
    (ρ : Representation R G V) (φ : B →ₐ[F] B) (f : Module.End R V)
    (hmem : ∀ x ∈ (ρ.restrictScalars F).periodInvariants B E,
      TensorProduct.map φ.toLinearMap (f.restrictScalars F) x ∈
        (ρ.restrictScalars F).periodInvariants B E)
    {x : B ⊗[F] (S ⊗[R] V)}
    (hx : x ∈ ((ρ.baseChange S).restrictScalars F).periodInvariants B E) :
    TensorProduct.map φ.toLinearMap ((f.baseChange S).restrictScalars F) x ∈
      ((ρ.baseChange S).restrictScalars F).periodInvariants B E := by
  rw [← periodInvariantsFilter_top, mem_periodInvariantsFilter_baseChange_iff B E bS ρ] at hx ⊢
  intro i
  rw [periodInvariantsFilter_top (B := B) (E := E), periodBaseChangeEquiv_tensorMap_baseChange]
  exact hmem _ ((periodInvariantsFilter_top (B := B) (E := E) (ρ := ρ.restrictScalars F)) ▸ hx i)

/-- `periodInvariantsBaseChangeEquiv` intertwines `periodInvariantsEnd` of `φ ⊗ f.baseChange S`
with the coordinatewise `periodInvariantsEnd` of `φ ⊗ f`. -/
@[simp]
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
        (periodBaseChangeEquiv B bS).toLinearMap := by
  refine ((ρ.baseChange S).restrictScalars F).ext_of_periodComparison_surjective hbijS.surjective
    fun x ↦ Finsupp.ext fun i ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, periodLinearExt_apply_coe,
    Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply,
    ← coe_periodInvariantsBaseChangeEquiv_apply B E bS ρ]
  rw [hT x i]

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
  congrFun (congrArg DFunLike.coe
    (LinearMap.congr_fun
      (periodBaseChangeEquiv_comp_periodLinearExt B E bS ρ hbij hbijS T T_S hT) y)) i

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

/-- `periodBaseChangeEquiv` intertwines scalar multiplication by `algebraMap R S r` on
`B ⊗[F] (S ⊗[R] V)` with coordinatewise scalar multiplication by `r` on `B ⊗[F] V`. -/
@[simp]
theorem periodBaseChangeEquiv_lsmul_baseChange_algebraMap (bS : Module.Basis ι R S)
    (r : R) (x : B ⊗[F] (S ⊗[R] V)) (i : ι) :
    periodBaseChangeEquiv B bS
        ((Algebra.lsmul F F (S ⊗[R] V) (algebraMap R S r)).baseChange B x) i =
      (Algebra.lsmul F F V r).baseChange B (periodBaseChangeEquiv B bS x i) := by
  induction x using TensorProduct.inductionOn with
  | tmul b w =>
    induction w using TensorProduct.inductionOn with
    | tmul s v =>
      simp only [LinearMap.baseChange_tmul, Algebra.lsmul_coe,
        periodBaseChangeEquiv_tmul, TensorProduct.smul_tmul', ← Algebra.smul_def, map_smul,
        Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul]
    | add _ _ hw₁ hw₂ => simp only [TensorProduct.tmul_add, map_add, Finsupp.add_apply, hw₁, hw₂]
  | add _ _ hx₁ hx₂ => simp [hx₁, hx₂]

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
  induction P using Polynomial.induction_on' generalizing y with
  | add p q hp hq =>
    simp only [Polynomial.map_add, Polynomial.eval₂_add, LinearMap.add_apply, map_add,
      Finsupp.add_apply, hp, hq]
  | monomial n r =>
    simp only [Polynomial.map_monomial, Polynomial.eval₂_monomial, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, AlgHom.comp_apply, Module.End.mul_eq_comp, LinearMap.comp_apply]
    refine (periodBaseChangeEquiv_lsmul_baseChange_algebraMap B bS r _ i).trans (congrArg _ ?_)
    induction n generalizing y with
    | zero => simp
    | succ n ih =>
      simp only [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply,
        periodBaseChangeEquiv_periodLinearExt_apply B E bS ρ hbij hbijS T T_S hT, ih]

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

end BaseChange

end Representation
