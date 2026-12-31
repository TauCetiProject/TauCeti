/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Valuation.LocalSubring
import TauCeti.RingTheory.Henselian.IntegrallyClosed
import TauCeti.RingTheory.Henselization.Lift
import TauCeti.RingTheory.Henselization.Local
import TauCeti.RingTheory.Henselization.Noetherian
import TauCeti.RingTheory.Henselization.Residue

/-!
# Henselizations of finitely generated subalgebras of a separably closed field

Let `k` be an algebraically closed field, `K` a separably closed extension field and `B` a finitely
generated `k`-subalgebra of `K`. By the Nullstellensatz `B` has a `k`-rational point, that is, a
maximal ideal `m` with `B ⧸ m = k`. Let `R` be the henselization of `B` along `m`, a Noetherian
henselian local `k`-algebra with residue field `k`. The inclusion of `B` in `K` extends to `R`:
there is a valuation ring `V` of `K` containing `B` whose maximal ideal contains `m`, and `V` is
henselian since `K` is separably closed, so `B ⟶ V` factors through `R` by the universal property
of the henselization.

## Main results

* `Subalgebra.exists_henselianLocalRing_factorization`: the inclusion of `B` in `K` factors through
  a Noetherian henselian local `k`-algebra which has a `k`-algebra map to `k`.
-/

public section

open IsLocalRing

universe u

/-- **Factoring through a henselian local ring with a rational point.** Let `k` be an algebraically
closed field, `K` a separably closed extension field and `B` a finitely generated `k`-subalgebra of
`K`. The inclusion `B → K` factors as `ψ ∘ φ` through a Noetherian henselian local `k`-algebra `R`
which has a `k`-algebra map `σ` to `k`. -/
theorem Subalgebra.exists_henselianLocalRing_factorization {k K : Type u} [Field k] [IsAlgClosed k]
    [Field K] [IsSepClosed K] [Algebra k K] (B : Subalgebra k K) (hB : B.FG) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (_ : IsNoetherianRing R)
      (_ : HenselianLocalRing R) (φ : B →ₐ[k] R) (ψ : R →ₐ[k] K) (_ : R →ₐ[k] k),
      ψ.comp φ = B.val := by
  have : Algebra.FiniteType k B := B.fg_iff_finiteType.mp hB
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  -- A maximal ideal `m` of `B`, with `B ⧸ m = k`.
  obtain ⟨m, hm⟩ := Ideal.exists_maximal B
  let : Field (B ⧸ m) := Ideal.Quotient.field m
  have : Module.Finite k (B ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (B ⧸ m)
  let e : k ≃ₐ[k] B ⧸ m := AlgEquiv.ofBijective (Algebra.ofId k (B ⧸ m))
    (IsAlgClosed.algebraMap_bijective_of_isIntegral)
  -- A valuation ring `V` of `K` containing `B` whose maximal ideal contains `m`.
  obtain ⟨V, hBV, hmV⟩ :=
    Ideal.image_subset_nonunits_valuationSubring (A := B.toSubring) m hm.ne_top
  let ι : B →+* V := Subring.inclusion hBV
  let := ι.toAlgebra
  have : HenselianLocalRing V :=
    (TauCeti.ValuationRing.isStrictlyHenselianLocalRing V K).toHenselianLocalRing
  have hι : m.map (algebraMap B V) ≤ maximalIdeal V := by
    refine Ideal.map_le_iff_le_comap.mpr fun b hb ↦ ?_
    exact V.mem_nonunits_iff_exists_mem_maximalIdeal.mp (hmV ⟨b, hb, rfl⟩) |>.choose_spec
  let R := TauCeti.Henselization.algebra m
  let : Algebra k R := ((algebraMap B R).comp (algebraMap k B)).toAlgebra
  let l : R →ₐ[B] V := TauCeti.Henselization.lift hι
  refine ⟨R, inferInstance, inferInstance, inferInstance, inferInstance,
    { algebraMap B R with commutes' := fun _ ↦ rfl },
    { V.subtype.comp (l : R →+* V) with
      commutes' := fun a ↦ congrArg V.subtype (l.commutes (algebraMap k B a)) },
    e.symm.toAlgHom.comp
      { (TauCeti.Henselization.toQuotient m : R →+* B ⧸ m) with
        commutes' := fun a ↦ (TauCeti.Henselization.toQuotient m).commutes (algebraMap k B a) },
    AlgHom.ext fun b ↦ congrArg V.subtype (l.commutes b)⟩
