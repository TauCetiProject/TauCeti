/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Maschke
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.OfModule
import TauCeti.RingTheory.KrullSchmidt.Indecomposable

/-!
# Central idempotents and irreducible representations

A central idempotent of the monoid algebra `k[G]` over a field acts on an irreducible
representation of `G` as `0` or as `1`, since its action is an idempotent endomorphism of a simple
`k[G]`-module. When `G` is a finite group and `|G|` is nonzero in `k`, the algebra `k[G]` is
semisimple, so its elements are determined by their action on the irreducible representations;
together, the two facts say that a central idempotent of `k[G]` is determined by the irreducible
representations on which it acts as `1`.

## Main results

* `Representation.IsIrreducible.asAlgebraHom_eq_zero_or_eq_one`: a central idempotent acts on an
  irreducible representation as `0` or `1`.
* `MonoidAlgebra.eq_of_forall_asAlgebraHom_eq`: elements of a semisimple group algebra acting
  equally on every irreducible representation are equal.
-/

public section

open scoped MonoidAlgebra

/-- **A central idempotent acts on an irreducible representation as `0` or `1`.** -/
theorem Representation.IsIrreducible.asAlgebraHom_eq_zero_or_eq_one {k G V : Type*}
    [Field k] [Monoid G] [AddCommGroup V] [Module k V] {ρ : Representation k G V}
    (hρ : ρ.IsIrreducible) {z : k[G]} (hz : z ∈ Set.center k[G]) (hi : IsIdempotentElem z) :
    ρ.asAlgebraHom z = 0 ∨ ρ.asAlgebraHom z = 1 := by
  have : IsSimpleModule k[G] ρ.asModule := (irreducible_iff_isSimpleModule_asModule ρ).mp hρ
  have hidem : IsIdempotentElem (Module.End.smulLeft (M := ρ.asModule) z hz) :=
    LinearMap.ext fun m ↦ by simp [Module.End.smulLeft_apply, smul_smul, hi.eq]
  have key (v : V) : ρ.asAlgebraHom z v =
      ρ.asModuleEquiv (Module.End.smulLeft z hz (ρ.asModuleEquiv.symm v)) := by
    rw [Module.End.smulLeft_apply, asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply]
  refine (TauCeti.IsSimpleModule.isIndecomposableModule.eq_zero_or_eq_one_of_isIdempotentElem
    hidem).imp (fun h ↦ LinearMap.ext fun v ↦ ?_) fun h ↦ LinearMap.ext fun v ↦ ?_ <;>
  simp [key, h]

/-- **Elements of a semisimple group algebra are determined by their action on the irreducible
representations**, which may be taken on coordinate spaces `Fin n → k`. -/
theorem MonoidAlgebra.eq_of_forall_asAlgebraHom_eq {k G : Type*} [Field k] [Group G] [Finite G]
    [NeZero (Nat.card G : k)] {x y : k[G]}
    (h : ∀ (n : ℕ) (ρ : Representation k G (Fin n → k)), ρ.IsIrreducible →
      ρ.asAlgebraHom x = ρ.asAlgebraHom y) : x = y := by
  rw [← sub_eq_zero, ← Submodule.mem_bot (R := k[G]), ← IsSemisimpleRing.jacobson_eq_bot k[G]]
  -- `x - y` lies in every maximal left ideal `I`, since it kills the class of `1` in `k[G] / I`.
  refine Submodule.mem_sInf.2 fun I hI ↦ ?_
  let M := k[G] ⧸ I
  have : IsSimpleModule k[G] M := isSimpleModule_iff_isCoatom.2 hI
  have : Module.Finite k M := Module.Finite.trans k[G] M
  let σ := Representation.ofModule' (k := k) (G := G) M
  have hσ : σ.IsIrreducible := (TauCeti.Representation.isIrreducible_ofModule'_iff M).mpr ‹_›
  -- Transport `σ` to a coordinate space.
  let e := (Module.finBasis k M).equivFun
  let ρ : Representation k G (Fin (Module.finrank k M) → k) :=
    (e.conjAlgEquiv k : Module.End k M →* _).comp σ
  let φ : σ.Equiv ρ := .mk e fun g ↦ LinearMap.ext fun v ↦ by simp [ρ]
  have hρ : ρ.IsIrreducible :=
    Representation.isIrreducible_of_linearEquiv e (fun g v ↦ by simp [ρ]) hσ
  have hxy : σ.asAlgebraHom (x - y) = 0 := by
    refine (φ.toLinearEquiv.conjAlgEquiv k).injective ?_
    rw [φ.conjAlgEquiv_asAlgebraHom, map_sub, h _ ρ hρ, sub_self, map_zero]
  have := LinearMap.congr_fun hxy (Submodule.Quotient.mk 1)
  rwa [TauCeti.Representation.asAlgebraHom_ofModule'_apply, ← Submodule.Quotient.mk_smul,
    smul_eq_mul, mul_one, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero] at this
