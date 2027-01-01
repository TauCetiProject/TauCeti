/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Dagger.Omega.DeRham
public import TauCeti.RingTheory.Dagger.Omega.Quotient
public import TauCeti.RingTheory.Derivation.DifferentialEndomorphism
public import TauCeti.RingTheory.Kaehler.MapSemilinear

import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.Algebra.Module.LinearMap.Descend
import TauCeti.RingTheory.Artinian.FiniteLength
import TauCeti.RingTheory.Dagger.NoetherNormalization
import TauCeti.RingTheory.Ideal.KrullIntersection
import TauCeti.RingTheory.Length.SMulTop

/-!
# Semilinear functoriality of universally finite differentials

Let `K → K'` and `g : A → B` be ring homomorphisms forming a commutative square with the algebra
structures `K → A` and `K' → B`. Pulling back differentials along `g` and composing with the
canonical surjection `Ω[B⁄K'] → Ω¹_{B/K'}` defines a `g`-semilinear map
`TauCeti.Dagger.Omega.ofKaehlerSemilinear : Ω[A⁄K] →ₛₗ[g] Ω¹_{B/K'}` sending `D a` to `d (g a)`.

This map descends to a `g`-semilinear map
`TauCeti.Dagger.Omega.mapSemilinear : Ω¹_{A/K} →ₛₗ[g] Ω¹_{B/K'}` whenever it annihilates the kernel
of `ofKaehler K A : Ω[A⁄K] → Ω¹_{A/K}`. Three sufficient conditions are proved without assuming
`K` is noetherian or `Ω¹_{B/K'}` is finite:

* `B` is noetherian and every maximal-ideal quotient `B ⧸ m` is finite over `A`
  (`ker_ofKaehler_le_ker_ofKaehlerSemilinear`), using Krull's intersection theorem
  (`Ideal.iInf_isMaximal_pow_smul_eq_bot`) and
  `Ideal.isFiniteLength_quotient_pow_smul_top_of_finite`;
* `B` is noetherian and `g` is finite (`ker_ofKaehler_le_ker_ofKaehlerSemilinear_of_finite`);
* `g` is surjective (`ker_ofKaehler_le_ker_ofKaehlerSemilinear_of_surjective`).

The first condition holds automatically when `B` is a dagger algebra over a complete ultrametric
field `K'` and `K → K'` is finite (`ker_ofKaehler_le_ker_ofKaehlerSemilinear_of_isDaggerAlgebra`).
For a `K`-algebra homomorphism `g : A →ₐ[K] B` into a `K`-dagger algebra, this packages as
`TauCeti.Dagger.Omega.map`, which respects identities, composition, and `K`-algebra equivalences.

Separately, for any `K`-algebra equivalence `e : A ≃ₐ[K] B` over a commutative ring `K`,
surjectivity of `e` and `e.symm` yields a semilinear equivalence `TauCeti.Dagger.Omega.mapEquiv`.

The main motivation is semilinear Frobenius action: a Frobenius lift `σ : A → A` on a dagger
algebra is generally only semilinear over a Frobenius endomorphism `f : K → K` of the base field,
so its pullback on `Ω¹_{A/K}` requires base-changing semilinear functoriality, and
`differentialEndomorphism` bundles `(σ, mapSemilinear f σ)` as the `(σ, dσ)` datum used for
Frobenius structures on modules with connection (Asakura–Miyatani, Definition 2.1 and (2.2)).

The induced maps on exterior algebras intertwine the exterior derivatives:
`extDeriv_semilinearMap_ofKaehlerSemilinear` compares the algebraic de Rham complex of `A` with the
universally finite de Rham complex of `B`, and `extDeriv_semilinearMap_mapSemilinear` /
`extDeriv_semilinearMap_map` compare universally finite de Rham complexes.

## Main definitions

* `TauCeti.Dagger.Omega.ofKaehlerSemilinear`: the `g`-semilinear map `Ω[A⁄K] →ₛₗ[g] Ω¹_{B/K'}`
  sending `D a` to `d (g a)`.
* `TauCeti.Dagger.Omega.mapSemilinear`: its descent `Ω¹_{A/K} →ₛₗ[g] Ω¹_{B/K'}` under the kernel
  condition.
* `TauCeti.Dagger.Omega.mapEquiv`: the semilinear equivalence `Ω¹_{A/K} ≃ₛₗ[e] Ω¹_{B/K}` induced
  by a `K`-algebra equivalence `e : A ≃ₐ[K] B` over any commutative ring `K`.
* `TauCeti.Dagger.Omega.differentialEndomorphism`: a ring endomorphism lifting `f : K → K` bundled
  with its induced semilinear map on `Ω¹_{A/K}` as a `DifferentialEndomorphism`.
* `TauCeti.Dagger.Omega.map`: functoriality for `K`-algebra homomorphisms into a `K`-dagger
  algebra.

## Main results

* `TauCeti.Dagger.Omega.ofKaehlerSemilinear_mapSemilinearOfRingHom`: compatibility of
  `ofKaehlerSemilinear` with composition against `KaehlerDifferential.mapSemilinearOfRingHom`.
* `TauCeti.Dagger.Omega.ker_ofKaehler_le_ker_ofKaehlerSemilinear`,
  `TauCeti.Dagger.Omega.ker_ofKaehler_le_ker_ofKaehlerSemilinear_of_finite`,
  `TauCeti.Dagger.Omega.ker_ofKaehler_le_ker_ofKaehlerSemilinear_of_surjective`,
  `TauCeti.Dagger.Omega.ker_ofKaehler_le_ker_ofKaehlerSemilinear_of_isDaggerAlgebra`: sufficient
  conditions for descent to `Ω¹_{A/K}`.
* `TauCeti.Dagger.Omega.extDeriv_semilinearMap_ofKaehlerSemilinear`,
  `TauCeti.Dagger.Omega.extDeriv_semilinearMap_mapSemilinear`,
  `TauCeti.Dagger.Omega.extDeriv_semilinearMap_map`: compatibility with the exterior derivatives.
* `TauCeti.Dagger.Omega.mapSemilinear_id`, `TauCeti.Dagger.Omega.mapSemilinear_comp`,
  `TauCeti.Dagger.Omega.mapEquiv_refl_apply`, `TauCeti.Dagger.Omega.mapEquiv_trans_apply`,
  `TauCeti.Dagger.Omega.mapEquiv_symm`, `TauCeti.Dagger.Omega.map_eq_mapSemilinear`,
  `TauCeti.Dagger.Omega.map_id`, `TauCeti.Dagger.Omega.map_comp`,
  `TauCeti.Dagger.Omega.map_apply_symm_apply`, `TauCeti.Dagger.Omega.map_symm_apply_apply`:
  specialization, identity, composition, symmetry, and inverse cancellation laws.

## Provenance

* `ofKaehlerSemilinear` and `mapSemilinear` are the universally finite analogues of
  `KaehlerDifferential.mapSemilinearOfRingHom` (`TauCeti.RingTheory.Kaehler.MapSemilinear`),
  while `map` and `mapEquiv` are the fixed-base universally finite analogues of
  `KaehlerDifferential.mapSemilinear` and `KaehlerDifferential.mapSemilinearEquiv`.
* `ker_ofKaehler_le_ker_ofKaehlerSemilinear_of_surjective` rests on
  `TauCeti.Dagger.Omega.ofKaehler_kaehlerDifferentialMap_eq_zero_of_surjective`
  (`TauCeti.RingTheory.Dagger.Omega.Basic`), the shared finite-quotient kernel lemma also used
  by `TauCeti.Dagger.Omega.finite_of_surjective` (`TauCeti.RingTheory.Dagger.Omega.Quotient`).

## References

* E. Grosse-Klönne, *Rigid analytic spaces with overconvergent structure sheaf*,
  J. reine angew. Math. 519 (2000), §4.1.
* E. Grosse-Klönne, *Finiteness of de Rham cohomology in rigid analysis*, Duke Math. J. 113
  (2002), §1.2.
* M. Asakura and K. Miyatani, *Milnor K-theory, F-isocrystals and syntomic regulators*,
  arXiv:2007.14255, Definition 2.1 and (2.2).
-/

public section

namespace TauCeti.Dagger.Omega

section OfKaehler

variable {K K' A B : Type*} [CommRing K] [CommRing K'] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K' B]

/-- The `g`-semilinear map `Ω[A⁄K] →ₛₗ[g] Ω¹_{B/K'}` induced by a commutative square of ring
homomorphisms `(f, g)`, sending `D a` to `d (g a)`. -/
noncomputable def ofKaehlerSemilinear (f : K →+* K') (g : A →+* B)
    (hg : g.comp (algebraMap K A) = (algebraMap K' B).comp f) : Ω[A⁄K] →ₛₗ[g] Omega K' B :=
  (ofKaehler K' B).comp (KaehlerDifferential.mapSemilinearOfRingHom f g hg)

/-- `ofKaehlerSemilinear` applies `KaehlerDifferential.mapSemilinearOfRingHom` followed by
`ofKaehler`. -/
theorem ofKaehlerSemilinear_apply (f : K →+* K') (g : A →+* B)
    (hg : g.comp (algebraMap K A) = (algebraMap K' B).comp f) (ω : Ω[A⁄K]) :
    ofKaehlerSemilinear f g hg ω =
      ofKaehler K' B (KaehlerDifferential.mapSemilinearOfRingHom f g hg ω) :=
  (rfl)

/-- `ofKaehlerSemilinear` sends `D a` to `d (g a)`. -/
@[simp]
theorem ofKaehlerSemilinear_D (f : K →+* K') (g : A →+* B)
    (hg : g.comp (algebraMap K A) = (algebraMap K' B).comp f) (a : A) :
    ofKaehlerSemilinear f g hg (KaehlerDifferential.D K A a) = d K' B (g a) := by
  rw [ofKaehlerSemilinear_apply, KaehlerDifferential.mapSemilinearOfRingHom_D, ofKaehler_D]

/-- Along the identity square, `ofKaehlerSemilinear` is the canonical surjection `ofKaehler`. -/
@[simp]
theorem ofKaehlerSemilinear_id :
    (ofKaehlerSemilinear (RingHom.id K) (RingHom.id A) rfl : Ω[A⁄K] →ₗ[A] Omega K A) =
      ofKaehler K A :=
  LinearMap.ext_on_range (KaehlerDifferential.span_range_derivation K A) fun _ ↦ by simp

/-- Compatibility of `ofKaehlerSemilinear` with the algebraic and universally finite exterior
derivatives on the exterior algebras. -/
theorem extDeriv_semilinearMap_ofKaehlerSemilinear [IsNoetherianRing B]
    [Module.Finite B (Omega K' B)] (f : K →+* K') (g : A →+* B)
    (hg : g.comp (algebraMap K A) = (algebraMap K' B).comp f) (x : ExteriorAlgebra A Ω[A⁄K]) :
    extDeriv K' B (ExteriorAlgebra.semilinearMap (ofKaehlerSemilinear f g hg) x) =
      ExteriorAlgebra.semilinearMap (ofKaehlerSemilinear f g hg)
        (KaehlerDeRham.extDeriv K A x) := by
  have hD := KaehlerDeRham.isExtDeriv_extDeriv K A
  have hD' := isExtDeriv_extDeriv K' B
  exact hD.apply_semilinearMap hD' (ofKaehlerSemilinear_D f g hg)
    (hD.map_ι_semilinearMap_of_span_range_eq_top hD'
      (KaehlerDifferential.span_range_derivation K A) (ofKaehlerSemilinear_D f g hg)) x

/-- Composing `ofKaehlerSemilinear` with `KaehlerDifferential.mapSemilinearOfRingHom` yields
`ofKaehlerSemilinear` along the composed commutative square. -/
theorem ofKaehlerSemilinear_mapSemilinearOfRingHom {K'' C : Type*} [CommRing K'']
    [CommRing C] [Algebra K'' C] {f : K →+* K'} {f' : K' →+* K''} {g : A →+* B} {g' : B →+* C}
    (hg : g.comp (algebraMap K A) = (algebraMap K' B).comp f)
    (hg' : g'.comp (algebraMap K' B) = (algebraMap K'' C).comp f') (ω : Ω[A⁄K]) :
    ofKaehlerSemilinear f' g' hg' (KaehlerDifferential.mapSemilinearOfRingHom f g hg ω) =
      ofKaehlerSemilinear (f'.comp f) (g'.comp g)
        (by rw [RingHom.comp_assoc, hg, ← RingHom.comp_assoc, hg', RingHom.comp_assoc]) ω := by
  rw [ofKaehlerSemilinear_apply, ofKaehlerSemilinear_apply,
    KaehlerDifferential.mapSemilinearOfRingHom_comp_apply]

/-- For a `K`-algebra homomorphism `g`, `ofKaehlerSemilinear` agrees with
`KaehlerDifferential.mapSemilinear g` followed by `ofKaehler`. -/
theorem ofKaehlerSemilinear_algHom_apply {C : Type*} [CommRing C] [Algebra K C] (g : A →ₐ[K] C)
    (ω : Ω[A⁄K]) :
    ofKaehlerSemilinear (RingHom.id K) g.toRingHom
      (g.comp_algebraMap.trans (RingHom.comp_id _).symm) ω =
      ofKaehler K C (KaehlerDifferential.mapSemilinear g ω) :=
  (ofKaehlerSemilinear_apply (RingHom.id K) g.toRingHom _ ω).trans <|
    congrArg (ofKaehler K C) <|
      DFunLike.congr_fun (KaehlerDifferential.mapSemilinearOfRingHom_toRingHom g _) ω

end OfKaehler

section MapSemilinear

variable {K K' A B : Type*} [CommRing K] [CommRing K'] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K' B]

private theorem map_mem_pow_smul_of_mem_ker_ofKaehler {K A B M : Type*} [CommRing K]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module B M] [Module.Finite B M] [Module A M] [IsScalarTower A B M]
    [IsNoetherianRing B] {x : Ω[A⁄K]} (hx : x ∈ LinearMap.ker (ofKaehler K A))
    {φ : Ω[A⁄K] →ₗ[A] M} (m : Ideal B) [IsArtinianRing (B ⧸ m)] [Module.Finite A (B ⧸ m)]
    (n : ℕ) :
    φ x ∈ m ^ n • (⊤ : Submodule B M) := by
  set Q : Submodule B M := m ^ n • (⊤ : Submodule B M)
  have hM : IsFiniteLength B (M ⧸ (m • (⊤ : Submodule B M))) :=
    TauCeti.isFiniteLength_of_isTorsionBySet (Module.isTorsionBySet_quotient_ideal_smul M m)
  have hfl : IsFiniteLength A (M ⧸ Q) :=
    m.isFiniteLength_quotient_pow_smul_top_of_finite (IsNoetherian.noetherian m) hM n
  have : IsNoetherian A (M ⧸ Q) := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfl).1
  let ψ : Ω[A⁄K] →ₗ[A] (M ⧸ Q) := (Q.mkQ.restrictScalars A).comp φ
  have : Module.Finite A (Ω[A⁄K] ⧸ LinearMap.ker ψ) :=
    Module.Finite.equiv ψ.quotKerEquivRange.symm
  exact (Submodule.Quotient.mk_eq_zero Q).mp (map_eq_zero_of_mem_ker_ofKaehler ψ hx)

private theorem mapSemilinearOfRingHom_mem_of_finite_quotient {K K' A B : Type*} [CommRing K]
    [CommRing K'] [CommRing A] [Algebra K A] [CommRing B] [Algebra K' B] [Algebra A B]
    [IsNoetherianRing B] {f : K →+* K'}
    (hg : (algebraMap A B).comp (algebraMap K A) = (algebraMap K' B).comp f)
    (hmax : ∀ m : Ideal B, m.IsMaximal → Module.Finite A (B ⧸ m))
    {N : Submodule B Ω[B⁄K']} [Module.Finite B (Ω[B⁄K'] ⧸ N)]
    {x : Ω[A⁄K]} (hx : x ∈ LinearMap.ker (ofKaehler K A)) :
    KaehlerDifferential.mapSemilinearOfRingHom f (algebraMap A B) hg x ∈ N := by
  set M := Ω[B⁄K'] ⧸ N
  rw [← Submodule.Quotient.mk_eq_zero N, ← Submodule.mem_bot B,
    ← Ideal.iInf_isMaximal_pow_smul_eq_bot (R := B) (M := M)]
  simp only [Submodule.mem_iInf]
  intro m hm n _
  let : Field (B ⧸ m) := Ideal.Quotient.field m
  have : Module.Finite A (B ⧸ m) := hmax m hm
  let φ : Ω[A⁄K] →ₗ[A] M :=
    (N.mkQ.comp (KaehlerDifferential.mapSemilinearOfRingHom f (algebraMap A B) hg))
      |>.toLinearMapOfCompHom fun a y ↦ (algebraMap_smul B a y).symm
  have hφx : φ x = N.mkQ (KaehlerDifferential.mapSemilinearOfRingHom f (algebraMap A B) hg x) :=
    congrFun (LinearMap.coe_toLinearMapOfCompHom _ _) x
  rw [← Submodule.mkQ_apply, ← hφx]
  exact map_mem_pow_smul_of_mem_ker_ofKaehler hx m n

/-- When `B` is noetherian and every maximal-ideal quotient `B ⧸ m` is finite over `A`,
`ofKaehlerSemilinear f g hg` annihilates the kernel of `ofKaehler K A` and hence descends to a
semilinear map on universally finite differentials. -/
theorem ker_ofKaehler_le_ker_ofKaehlerSemilinear [IsNoetherianRing B] (f : K →+* K') (g : A →+* B)
    (hg : g.comp (algebraMap K A) = (algebraMap K' B).comp f)
    (hmax : ∀ m : Ideal B, m.IsMaximal → ((Ideal.Quotient.mk m).comp g).Finite) :
    LinearMap.ker (ofKaehler K A) ≤ LinearMap.ker (ofKaehlerSemilinear f g hg) := by
  -- For each finite `B`-module quotient `M` of `Ω[B⁄K']`, each `M ⧸ m ^ n M` has finite length
  -- over `A` (hence is a noetherian `A`-module), and the `m ^ n M` separate `M` by Krull's
  -- intersection theorem.
  intro x hx
  rw [LinearMap.mem_ker, ofKaehlerSemilinear_apply, ofKaehler_eq_zero_iff]
  intro N hN
  let : Algebra A B := g.toAlgebra
  have hg' : (algebraMap A B).comp (algebraMap K A) = (algebraMap K' B).comp f := by
    rw [RingHom.algebraMap_toAlgebra]
    exact hg
  -- Under `g.toAlgebra`, `algebraMap A B` is definitionally `g` (`RingHom.algebraMap_toAlgebra`),
  -- while dependent typing of `hg` blocks rewriting `g` inside `mapSemilinearOfRingHom`.
  exact mapSemilinearOfRingHom_mem_of_finite_quotient hg' (fun m hm ↦
    RingHom.finite_algebraMap.mp <| by
      rw [← Ideal.Quotient.mk_comp_algebraMap, RingHom.algebraMap_toAlgebra]
      exact hmax m hm) hx

/-- Descent criterion when `B` is noetherian and `g : A → B` is a finite ring homomorphism. -/
theorem ker_ofKaehler_le_ker_ofKaehlerSemilinear_of_finite [IsNoetherianRing B] (f : K →+* K')
    (g : A →+* B) (hg : g.comp (algebraMap K A) = (algebraMap K' B).comp f) (hg_fin : g.Finite) :
    LinearMap.ker (ofKaehler K A) ≤ LinearMap.ker (ofKaehlerSemilinear f g hg) :=
  ker_ofKaehler_le_ker_ofKaehlerSemilinear f g hg fun _ _ ↦
    (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective).comp hg_fin

/-- Descent criterion when `g : A → B` is surjective; no noetherian hypotheses are needed. -/
theorem ker_ofKaehler_le_ker_ofKaehlerSemilinear_of_surjective (f : K →+* K') (g : A →+* B)
    (hg : g.comp (algebraMap K A) = (algebraMap K' B).comp f)
    (hg_surj : Function.Surjective g) :
    LinearMap.ker (ofKaehler K A) ≤ LinearMap.ker (ofKaehlerSemilinear f g hg) := by
  intro x hx
  rw [LinearMap.mem_ker, ofKaehlerSemilinear_apply]
  let : Algebra K K' := f.toAlgebra
  let : Algebra A B := g.toAlgebra
  let : Algebra K B := (g.comp (algebraMap K A)).toAlgebra
  have : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower K K' B := IsScalarTower.of_algebraMap_eq' hg
  have hsurj : Function.Surjective (algebraMap A B) := by
    rw [RingHom.algebraMap_toAlgebra]
    exact hg_surj
  -- Under `f.toAlgebra` and `g.toAlgebra`, `algebraMap K K'` and `algebraMap A B` are
  -- definitionally `f` and `g` (`RingHom.algebraMap_toAlgebra`), while dependent typing of `hg`
  -- blocks rewriting them inside `mapSemilinearOfRingHom`.
  exact (congrArg (ofKaehler K' B)
    (KaehlerDifferential.mapSemilinearOfRingHom_algebraMap_apply (R := K) (R' := K')
      (A := A) (B := B) x)).trans
    (ofKaehler_kaehlerDifferentialMap_eq_zero_of_surjective hsurj hx)

/-- The `g`-semilinear map `Ω¹_{A/K} →ₛₗ[g] Ω¹_{B/K'}` obtained by descending
`ofKaehlerSemilinear` along the surjection `ofKaehler K A : Ω[A⁄K] → Ω¹_{A/K}`. -/
noncomputable def mapSemilinear (f : K →+* K') (g : A →+* B)
    (hg : g.comp (algebraMap K A) = (algebraMap K' B).comp f)
    (hker : LinearMap.ker (ofKaehler K A) ≤ LinearMap.ker (ofKaehlerSemilinear f g hg)) :
    Omega K A →ₛₗ[g] Omega K' B :=
  (ofKaehler K A).descend (ofKaehler_surjective K A) (ofKaehlerSemilinear f g hg)
    fun _ _ h ↦ LinearMap.sub_mem_ker_iff.mp (hker (LinearMap.sub_mem_ker_iff.mpr h))

/-- On the image of a Kähler differential, `mapSemilinear` agrees with `ofKaehlerSemilinear`. -/
@[simp]
theorem mapSemilinear_ofKaehler (f : K →+* K') (g : A →+* B)
    (hg : g.comp (algebraMap K A) = (algebraMap K' B).comp f)
    (hker : LinearMap.ker (ofKaehler K A) ≤ LinearMap.ker (ofKaehlerSemilinear f g hg))
    (ω : Ω[A⁄K]) :
    mapSemilinear f g hg hker (ofKaehler K A ω) = ofKaehlerSemilinear f g hg ω :=
  (ofKaehler K A).descend_apply (ofKaehler_surjective K A) _ _ ω

/-- `mapSemilinear` sends `d a` to `d (g a)`. -/
@[simp]
theorem mapSemilinear_d (f : K →+* K') (g : A →+* B)
    (hg : g.comp (algebraMap K A) = (algebraMap K' B).comp f)
    (hker : LinearMap.ker (ofKaehler K A) ≤ LinearMap.ker (ofKaehlerSemilinear f g hg)) (a : A) :
    mapSemilinear f g hg hker (d K A a) = d K' B (g a) := by
  rw [← ofKaehler_D, mapSemilinear_ofKaehler, ofKaehlerSemilinear_D]

/-- The descent condition is preserved by composing commutative squares. -/
theorem ker_ofKaehler_le_ker_ofKaehlerSemilinear_comp {K'' C : Type*} [CommRing K''] [CommRing C]
    [Algebra K'' C] {f : K →+* K'} {f' : K' →+* K''} {g : A →+* B} {g' : B →+* C}
    {g'' : A →+* C} (heq : g'.comp g = g'')
    (hg : g.comp (algebraMap K A) = (algebraMap K' B).comp f)
    (hg' : g'.comp (algebraMap K' B) = (algebraMap K'' C).comp f')
    (hker : LinearMap.ker (ofKaehler K A) ≤ LinearMap.ker (ofKaehlerSemilinear f g hg))
    (hker' : LinearMap.ker (ofKaehler K' B) ≤ LinearMap.ker (ofKaehlerSemilinear f' g' hg')) :
    LinearMap.ker (ofKaehler K A) ≤ LinearMap.ker (ofKaehlerSemilinear (f'.comp f) g''
      (by rw [← heq, RingHom.comp_assoc, hg, ← RingHom.comp_assoc, hg', RingHom.comp_assoc])) := by
  subst heq
  intro x hx
  rw [LinearMap.mem_ker, ← ofKaehlerSemilinear_mapSemilinearOfRingHom hg hg',
    ← mapSemilinear_ofKaehler f' g' hg' hker']
  have hx0 : ofKaehler K' B (KaehlerDifferential.mapSemilinearOfRingHom f g hg x) = 0 :=
    LinearMap.mem_ker.mp (hker hx)
  rw [hx0, map_zero]

/-- Along the identity square, `mapSemilinear` is the identity on `Ω¹_{A/K}`. -/
@[simp]
theorem mapSemilinear_id :
    (mapSemilinear (RingHom.id K) (RingHom.id A) rfl (by rw [ofKaehlerSemilinear_id]) :
      Omega K A →ₗ[A] Omega K A) = LinearMap.id :=
  hom_ext fun a ↦ by simp

/-- Along the identity square, `mapSemilinear` fixes every differential. -/
theorem mapSemilinear_id_apply (ω : Omega K A) :
    mapSemilinear (RingHom.id K) (RingHom.id A) rfl (by rw [ofKaehlerSemilinear_id]) ω = ω :=
  LinearMap.congr_fun mapSemilinear_id ω

/-- Functoriality of `mapSemilinear` under composition of commutative squares. -/
theorem mapSemilinear_comp {K'' C : Type*} [CommRing K''] [CommRing C] [Algebra K'' C]
    {f : K →+* K'} {f' : K' →+* K''} {g : A →+* B} {g' : B →+* C} {g'' : A →+* C}
    [RingHomCompTriple g g' g'']
    (hg : g.comp (algebraMap K A) = (algebraMap K' B).comp f)
    (hg' : g'.comp (algebraMap K' B) = (algebraMap K'' C).comp f')
    (hker : LinearMap.ker (ofKaehler K A) ≤ LinearMap.ker (ofKaehlerSemilinear f g hg))
    (hker' : LinearMap.ker (ofKaehler K' B) ≤ LinearMap.ker (ofKaehlerSemilinear f' g' hg')) :
    mapSemilinear (f'.comp f) g''
      (by rw [← RingHomCompTriple.comp_eq (σ₁₂ := g) (σ₂₃ := g'), RingHom.comp_assoc, hg,
        ← RingHom.comp_assoc, hg', RingHom.comp_assoc])
      (ker_ofKaehler_le_ker_ofKaehlerSemilinear_comp
        (RingHomCompTriple.comp_eq (σ₁₂ := g) (σ₂₃ := g')) hg hg' hker hker') =
      (mapSemilinear f' g' hg' hker').comp (mapSemilinear f g hg hker) :=
  LinearMap.ext_on_range (span_range_d K A) fun a ↦ by
    rw [LinearMap.comp_apply, mapSemilinear_d, mapSemilinear_d, mapSemilinear_d,
      ← RingHomCompTriple.comp_eq (σ₁₂ := g) (σ₂₃ := g'), RingHom.comp_apply]

/-- Pointwise functoriality of `mapSemilinear` under composition of commutative squares. -/
@[simp]
theorem mapSemilinear_comp_apply {K'' C : Type*} [CommRing K''] [CommRing C] [Algebra K'' C]
    {f : K →+* K'} {f' : K' →+* K''} {g : A →+* B} {g' : B →+* C}
    (hg : g.comp (algebraMap K A) = (algebraMap K' B).comp f)
    (hg' : g'.comp (algebraMap K' B) = (algebraMap K'' C).comp f')
    (hker : LinearMap.ker (ofKaehler K A) ≤ LinearMap.ker (ofKaehlerSemilinear f g hg))
    (hker' : LinearMap.ker (ofKaehler K' B) ≤ LinearMap.ker (ofKaehlerSemilinear f' g' hg'))
    (ω : Omega K A) :
    mapSemilinear (f'.comp f) (g'.comp g)
      (by rw [RingHom.comp_assoc, hg, ← RingHom.comp_assoc, hg', RingHom.comp_assoc])
      (ker_ofKaehler_le_ker_ofKaehlerSemilinear_comp rfl hg hg' hker hker') ω =
      mapSemilinear f' g' hg' hker' (mapSemilinear f g hg hker ω) := by
  let : RingHomCompTriple g g' (g'.comp g) := ⟨rfl⟩
  exact LinearMap.congr_fun (mapSemilinear_comp hg hg' hker hker') ω

/-- Compatibility of `mapSemilinear` with the exterior derivatives on the universally finite
exterior algebras. -/
theorem extDeriv_semilinearMap_mapSemilinear [IsNoetherianRing A] [Module.Finite A (Omega K A)]
    [IsNoetherianRing B] [Module.Finite B (Omega K' B)] (f : K →+* K') (g : A →+* B)
    (hg : g.comp (algebraMap K A) = (algebraMap K' B).comp f)
    (hker : LinearMap.ker (ofKaehler K A) ≤ LinearMap.ker (ofKaehlerSemilinear f g hg))
    (x : ExteriorAlgebra A (Omega K A)) :
    extDeriv K' B (ExteriorAlgebra.semilinearMap (mapSemilinear f g hg hker) x) =
      ExteriorAlgebra.semilinearMap (mapSemilinear f g hg hker) (extDeriv K A x) := by
  have hD := isExtDeriv_extDeriv K A
  have hD' := isExtDeriv_extDeriv K' B
  exact hD.apply_semilinearMap hD' (mapSemilinear_d f g hg hker)
    (hD.map_ι_semilinearMap_of_span_range_eq_top hD' (span_range_d K A)
      (mapSemilinear_d f g hg hker)) x

/-- An endomorphism `σ` of `A` covering `f : K → K`, bundled with its induced semilinear map on
`Ω¹_{A/K}`, as a `DifferentialEndomorphism (d K A)`. -/
noncomputable def differentialEndomorphism (f : K →+* K) (σ : A →+* A)
    (hσ : σ.comp (algebraMap K A) = (algebraMap K A).comp f)
    (hker : LinearMap.ker (ofKaehler K A) ≤ LinearMap.ker (ofKaehlerSemilinear f σ hσ)) :
    DifferentialEndomorphism (d K A) where
  ringHom := σ
  formMap := mapSemilinear f σ hσ hker
  formMap_d := mapSemilinear_d f σ hσ hker

/-- The underlying ring endomorphism of `differentialEndomorphism` is `σ`. -/
@[simp]
theorem differentialEndomorphism_ringHom (f : K →+* K) (σ : A →+* A)
    (hσ : σ.comp (algebraMap K A) = (algebraMap K A).comp f)
    (hker : LinearMap.ker (ofKaehler K A) ≤ LinearMap.ker (ofKaehlerSemilinear f σ hσ)) :
    (differentialEndomorphism f σ hσ hker).ringHom = σ :=
  (rfl)

/-- The underlying map on one-forms of `differentialEndomorphism` acts as `mapSemilinear`. -/
@[simp]
theorem differentialEndomorphism_formMap_apply (f : K →+* K) (σ : A →+* A)
    (hσ : σ.comp (algebraMap K A) = (algebraMap K A).comp f)
    (hker : LinearMap.ker (ofKaehler K A) ≤ LinearMap.ker (ofKaehlerSemilinear f σ hσ))
    (ω : Omega K A) :
    (differentialEndomorphism f σ hσ hker).formMap ω = mapSemilinear f σ hσ hker ω :=
  (rfl)

end MapSemilinear

section MapEquiv

variable {K A B : Type*} [CommRing K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]

attribute [local instance] RingHomInvPair.of_ringEquiv in
-- Stated with `e.toRingEquiv.symm` rather than `e.symm.toRingEquiv` so that
-- `RingHomInvPair.of_ringEquiv` synthesizes the `RingHomCompTriple` instance for `.comp`.
private theorem mapSemilinear_comp_symm (e : A ≃ₐ[K] B) :
    ((mapSemilinear (RingHom.id K) (e.toRingEquiv : A →+* B)
      (e.toAlgHom.comp_algebraMap.trans (RingHom.comp_id _).symm)
      (ker_ofKaehler_le_ker_ofKaehlerSemilinear_of_surjective _ _ _ e.surjective)).comp
    (mapSemilinear (RingHom.id K) (e.toRingEquiv.symm : B →+* A)
      (e.symm.toAlgHom.comp_algebraMap.trans (RingHom.comp_id _).symm)
      (ker_ofKaehler_le_ker_ofKaehlerSemilinear_of_surjective _ _ _ e.symm.surjective)) :
      Omega K B →ₗ[B] Omega K B) = LinearMap.id :=
  hom_ext fun b ↦ by
    rw [LinearMap.comp_apply, LinearMap.id_apply]
    -- `mapSemilinear_d` is applied via `congrArg`/`trans` because the `hg` proof compares
    -- `(e.toRingEquiv : A →+* B)` with `e.toAlgHom.toRingHom` (`AlgEquiv.toRingEquiv_toRingHom`),
    -- which `rw` rejects at implicit transparency.
    refine (congrArg _ (mapSemilinear_d _ _ _ _ b)).trans ?_
    refine (mapSemilinear_d _ _ _ _ ((e.toRingEquiv.symm : B →+* A) b)).trans ?_
    rw [← RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      ← RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, e.toRingEquiv.apply_symm_apply]

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- The semilinear isomorphism of universally finite differentials induced by a `K`-algebra
equivalence over any commutative ring `K`. -/
noncomputable def mapEquiv (e : A ≃ₐ[K] B) :
    Omega K A ≃ₛₗ[(e.toRingEquiv : A →+* B)] Omega K B :=
  -- `e.symm.toRingEquiv` is definitionally `e.toRingEquiv.symm` (`AlgEquiv.toRingEquiv_symm`)
  -- and `e.symm.symm` is definitionally `e` (`AlgEquiv.symm_symm`), which identifies the
  -- `RingHomInvPair` instances and aligns `mapSemilinear_comp_symm e` and
  -- `mapSemilinear_comp_symm e.symm`.
  LinearEquiv.ofLinearMap
    (mapSemilinear (RingHom.id K) (e.toRingEquiv : A →+* B)
      (e.toAlgHom.comp_algebraMap.trans (RingHom.comp_id _).symm)
      (ker_ofKaehler_le_ker_ofKaehlerSemilinear_of_surjective _ _ _ e.surjective))
    (mapSemilinear (RingHom.id K) (e.symm.toRingEquiv : B →+* A)
      (e.symm.toAlgHom.comp_algebraMap.trans (RingHom.comp_id _).symm)
      (ker_ofKaehler_le_ker_ofKaehlerSemilinear_of_surjective _ _ _ e.symm.surjective))
    (mapSemilinear_comp_symm e) (mapSemilinear_comp_symm e.symm)

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- `mapEquiv e` acts as `mapSemilinear` along `e`. -/
theorem mapEquiv_eq_mapSemilinear (e : A ≃ₐ[K] B) (ω : Omega K A) :
    mapEquiv e ω = mapSemilinear (RingHom.id K) (e.toRingEquiv : A →+* B)
      (e.toAlgHom.comp_algebraMap.trans (RingHom.comp_id _).symm)
      (ker_ofKaehler_le_ker_ofKaehlerSemilinear_of_surjective _ _ _ e.surjective) ω :=
  (rfl)

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- The inverse of `mapEquiv e` acts as `mapSemilinear` along `e.symm`. -/
theorem mapEquiv_symm_eq_mapSemilinear (e : A ≃ₐ[K] B) (ω : Omega K B) :
    (mapEquiv e).symm ω = mapSemilinear (RingHom.id K) (e.symm.toRingEquiv : B →+* A)
      (e.symm.toAlgHom.comp_algebraMap.trans (RingHom.comp_id _).symm)
      (ker_ofKaehler_le_ker_ofKaehlerSemilinear_of_surjective _ _ _ e.symm.surjective) ω :=
  (rfl)

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- On the image of a Kähler differential, `mapEquiv e` agrees with
`KaehlerDifferential.mapSemilinear e.toAlgHom` followed by `ofKaehler`. -/
@[simp]
theorem mapEquiv_ofKaehler (e : A ≃ₐ[K] B) (ω : Ω[A⁄K]) :
    mapEquiv e (ofKaehler K A ω) =
      ofKaehler K B (KaehlerDifferential.mapSemilinear e.toAlgHom ω) := by
  rw [mapEquiv_eq_mapSemilinear]
  refine (mapSemilinear_ofKaehler _ _ _ _ ω).trans ?_
  -- `(e.toRingEquiv : A →+* B)` is definitionally `e.toAlgHom.toRingHom`
  -- (`AlgEquiv.toRingEquiv_toRingHom`).
  exact ofKaehlerSemilinear_algHom_apply e.toAlgHom ω

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- On the image of a Kähler differential, `(mapEquiv e).symm` agrees with
`KaehlerDifferential.mapSemilinear e.symm.toAlgHom` followed by `ofKaehler`. -/
@[simp]
theorem mapEquiv_symm_ofKaehler (e : A ≃ₐ[K] B) (ω : Ω[B⁄K]) :
    (mapEquiv e).symm (ofKaehler K B ω) =
      ofKaehler K A (KaehlerDifferential.mapSemilinear e.symm.toAlgHom ω) := by
  rw [mapEquiv_symm_eq_mapSemilinear]
  refine (mapSemilinear_ofKaehler _ _ _ _ ω).trans ?_
  -- `(e.symm.toRingEquiv : B →+* A)` is definitionally `e.symm.toAlgHom.toRingHom`
  -- (`AlgEquiv.toRingEquiv_toRingHom`).
  exact ofKaehlerSemilinear_algHom_apply e.symm.toAlgHom ω

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- `mapEquiv e` sends `d a` to `d (e a)`. -/
@[simp]
theorem mapEquiv_d (e : A ≃ₐ[K] B) (a : A) :
    mapEquiv e (d K A a) = d K B (e a) := by
  rw [mapEquiv_eq_mapSemilinear]
  exact (mapSemilinear_d _ _ _ _ a).trans <| by
    rw [← RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv]

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- The inverse of `mapEquiv e` sends `d b` to `d (e.symm b)`. -/
@[simp]
theorem mapEquiv_symm_d (e : A ≃ₐ[K] B) (b : B) :
    (mapEquiv e).symm (d K B b) = d K A (e.symm b) := by
  rw [mapEquiv_symm_eq_mapSemilinear]
  exact (mapSemilinear_d _ _ _ _ b).trans <| by
    rw [← RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv]

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- The semilinearity law of `mapEquiv e`, stated with `e` applied rather than
`(e.toRingEquiv : A →+* B)`. -/
@[simp]
theorem mapEquiv_smul (e : A ≃ₐ[K] B) (a : A) (ω : Omega K A) :
    mapEquiv e (a • ω) = e a • mapEquiv e ω :=
  (mapEquiv e).map_smulₛₗ a ω

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- The semilinearity law of `(mapEquiv e).symm`, stated with `e.symm` applied rather than
`(e.symm.toRingEquiv : B →+* A)`. -/
@[simp]
theorem mapEquiv_symm_smul (e : A ≃ₐ[K] B) (b : B) (ω : Omega K B) :
    (mapEquiv e).symm (b • ω) = e.symm b • (mapEquiv e).symm ω :=
  (mapEquiv e).symm.map_smulₛₗ b ω

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- The map induced by the identity algebra equivalence fixes every differential. -/
@[simp]
theorem mapEquiv_refl_apply (ω : Omega K A) :
    mapEquiv (AlgEquiv.refl : A ≃ₐ[K] A) ω = ω := by
  obtain ⟨ω, rfl⟩ := ofKaehler_surjective K A ω
  rw [mapEquiv_ofKaehler, AlgEquiv.refl_toAlgHom, KaehlerDifferential.mapSemilinear_id_apply]

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- Pointwise functoriality of `mapEquiv` under composition of `K`-algebra equivalences. -/
@[simp]
theorem mapEquiv_trans_apply {C : Type*} [CommRing C] [Algebra K C]
    (e : A ≃ₐ[K] B) (e' : B ≃ₐ[K] C) (ω : Omega K A) :
    mapEquiv (e.trans e') ω = mapEquiv e' (mapEquiv e ω) := by
  obtain ⟨ω, rfl⟩ := ofKaehler_surjective K A ω
  have htrans : (e.trans e').toAlgHom = e'.toAlgHom.comp e.toAlgHom :=
    AlgHom.ext fun a ↦ by
      rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.toAlgHom_apply,
        AlgEquiv.toAlgHom_apply, AlgEquiv.trans_apply]
  rw [mapEquiv_ofKaehler, mapEquiv_ofKaehler, mapEquiv_ofKaehler, htrans,
    KaehlerDifferential.mapSemilinear_comp_apply]

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- The inverse of `mapEquiv e` acts as `mapEquiv e.symm`. -/
theorem mapEquiv_symm (e : A ≃ₐ[K] B) (ω : Omega K B) :
    (mapEquiv e).symm ω = mapEquiv e.symm ω :=
  (mapEquiv_symm_eq_mapSemilinear e ω).trans (mapEquiv_eq_mapSemilinear e.symm ω).symm

end MapEquiv

section Dagger

/-- Whenever the target `B` is a dagger algebra over a complete ultrametric field `K'` and
`f : K → K'` is a finite ring homomorphism, `ofKaehlerSemilinear` automatically kills the kernel
of `ofKaehler K A`. -/
theorem ker_ofKaehler_le_ker_ofKaehlerSemilinear_of_isDaggerAlgebra {K K' A B : Type*} [CommRing K]
    [NormedField K'] [IsUltrametricDist K'] [CompleteSpace K'] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K' B] [IsDaggerAlgebra K' B] (f : K →+* K') (hf : f.Finite)
    (g : A →+* B) (hg : g.comp (algebraMap K A) = (algebraMap K' B).comp f) :
    LinearMap.ker (ofKaehler K A) ≤ LinearMap.ker (ofKaehlerSemilinear f g hg) := by
  have := IsDaggerAlgebra.isNoetherianRing (K := K') (A := B)
  refine ker_ofKaehler_le_ker_ofKaehlerSemilinear f g hg fun m _ ↦ ?_
  have hBm : ((Ideal.Quotient.mk m).comp (algebraMap K' B)).Finite := by
    rw [Ideal.Quotient.mk_comp_algebraMap, RingHom.finite_algebraMap]
    exact IsDaggerAlgebra.finite_quotient_of_isMaximal K' m
  have hcomp : (((Ideal.Quotient.mk m).comp g).comp (algebraMap K A)).Finite := by
    rw [RingHom.comp_assoc, hg, ← RingHom.comp_assoc]
    exact hBm.comp hf
  exact RingHom.Finite.of_comp_finite hcomp

variable {K A B C : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]

/-- The `g`-semilinear map `Ω¹_{A/K} →ₛₗ[g.toRingHom] Ω¹_{B/K}` induced by a `K`-algebra
homomorphism `g : A →ₐ[K] B` into a `K`-dagger algebra. -/
noncomputable def map [IsDaggerAlgebra K B] (g : A →ₐ[K] B) :
    Omega K A →ₛₗ[g.toRingHom] Omega K B :=
  mapSemilinear (RingHom.id K) g.toRingHom (g.comp_algebraMap.trans (RingHom.comp_id _).symm)
    (ker_ofKaehler_le_ker_ofKaehlerSemilinear_of_isDaggerAlgebra (RingHom.id K)
      (RingHom.Finite.id K) g.toRingHom (g.comp_algebraMap.trans (RingHom.comp_id _).symm))

/-- `map g` is the specialization of `mapSemilinear` along the identity base map. -/
theorem map_eq_mapSemilinear [IsDaggerAlgebra K B] (g : A →ₐ[K] B) :
    map g = mapSemilinear (RingHom.id K) g.toRingHom
      (g.comp_algebraMap.trans (RingHom.comp_id _).symm)
      (ker_ofKaehler_le_ker_ofKaehlerSemilinear_of_isDaggerAlgebra (RingHom.id K)
        (RingHom.Finite.id K) g.toRingHom (g.comp_algebraMap.trans (RingHom.comp_id _).symm)) :=
  (rfl)

/-- `map g` sends `d a` to `d (g a)`. -/
@[simp]
theorem map_d [IsDaggerAlgebra K B] (g : A →ₐ[K] B) (a : A) :
    map g (d K A a) = d K B (g a) := by
  rw [map_eq_mapSemilinear]
  exact (mapSemilinear_d _ _ _ _ a).trans (by rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom])

/-- The semilinearity law of `map g`, stated with `g` applied rather than `g.toRingHom`. -/
@[simp]
theorem map_smul [IsDaggerAlgebra K B] (g : A →ₐ[K] B) (a : A) (ω : Omega K A) :
    map g (a • ω) = g a • map g ω :=
  (map g).map_smulₛₗ a ω

/-- On the image of a Kähler differential, `map g` agrees with
`KaehlerDifferential.mapSemilinear g` followed by `ofKaehler`. -/
@[simp]
theorem map_ofKaehler [IsDaggerAlgebra K B] (g : A →ₐ[K] B) (ω : Ω[A⁄K]) :
    map g (ofKaehler K A ω) = ofKaehler K B (KaehlerDifferential.mapSemilinear g ω) := by
  rw [map_eq_mapSemilinear]
  exact (mapSemilinear_ofKaehler _ _ _ _ ω).trans (ofKaehlerSemilinear_algHom_apply g ω)

/-- The map induced by the identity algebra homomorphism is the identity on `Ω¹_{A/K}`. -/
theorem map_id [IsDaggerAlgebra K A] :
    (map (AlgHom.id K A) : Omega K A →ₗ[A] Omega K A) = LinearMap.id := by
  rw [map_eq_mapSemilinear]
  -- `(AlgHom.id K A).toRingHom` is definitionally `RingHom.id A`, and the kernel proofs agree
  -- by proof irrelevance.
  exact mapSemilinear_id

/-- The map induced by the identity fixes every differential. -/
@[simp]
theorem map_id_apply [IsDaggerAlgebra K A] (ω : Omega K A) :
    map (AlgHom.id K A) ω = ω :=
  LinearMap.congr_fun map_id ω

/-- Functoriality of `map` under composition of `K`-algebra homomorphisms. -/
theorem map_comp [IsDaggerAlgebra K B] [IsDaggerAlgebra K C] (g' : B →ₐ[K] C) (g : A →ₐ[K] B) :
    map (g'.comp g) = (map g').comp (map g) := by
  simp only [map_eq_mapSemilinear]
  let : RingHomCompTriple g.toRingHom g'.toRingHom (g'.comp g).toRingHom := ⟨rfl⟩
  -- `(RingHom.id K).comp (RingHom.id K)` is definitionally `RingHom.id K`, and the kernel proofs
  -- agree by proof irrelevance.
  exact mapSemilinear_comp (f := RingHom.id K) (f' := RingHom.id K) _ _ _ _

/-- Pointwise functoriality of `map` under composition of `K`-algebra homomorphisms. -/
@[simp]
theorem map_comp_apply [IsDaggerAlgebra K B] [IsDaggerAlgebra K C] (g' : B →ₐ[K] C)
    (g : A →ₐ[K] B) (ω : Omega K A) :
    map (g'.comp g) ω = map g' (map g ω) :=
  LinearMap.congr_fun (map_comp g' g) ω

/-- Mapping along `e.symm` and then along `e` fixes every differential. -/
@[simp]
theorem map_apply_symm_apply [IsDaggerAlgebra K A] [IsDaggerAlgebra K B] (e : A ≃ₐ[K] B)
    (ω : Omega K B) :
    map e.toAlgHom (map e.symm.toAlgHom ω) = ω := by
  rw [← map_comp_apply, AlgEquiv.comp_symm, map_id_apply]

/-- Mapping along `e` and then along `e.symm` fixes every differential. -/
@[simp]
theorem map_symm_apply_apply [IsDaggerAlgebra K A] [IsDaggerAlgebra K B] (e : A ≃ₐ[K] B)
    (ω : Omega K A) :
    map e.symm.toAlgHom (map e.toAlgHom ω) = ω := by
  rw [← map_comp_apply, AlgEquiv.symm_comp, map_id_apply]

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- `mapEquiv e` acts as `map e.toAlgHom` when the target is a `K`-dagger algebra. -/
theorem mapEquiv_apply [IsDaggerAlgebra K B] (e : A ≃ₐ[K] B) (ω : Omega K A) :
    mapEquiv e ω = map e.toAlgHom ω := by
  rw [mapEquiv_eq_mapSemilinear, map_eq_mapSemilinear]
  -- `(e.toRingEquiv : A →+* B)` is definitionally `e.toAlgHom.toRingHom`
  -- (`AlgEquiv.toRingEquiv_toRingHom`), and the kernel proofs agree by proof irrelevance.
  rfl

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- The inverse of `mapEquiv e` acts as `map e.symm.toAlgHom` when the source is a `K`-dagger
algebra. -/
theorem mapEquiv_symm_apply [IsDaggerAlgebra K A] (e : A ≃ₐ[K] B) (ω : Omega K B) :
    (mapEquiv e).symm ω = map e.symm.toAlgHom ω := by
  rw [mapEquiv_symm_eq_mapSemilinear, map_eq_mapSemilinear]
  -- `(e.symm.toRingEquiv : B →+* A)` is definitionally `e.symm.toAlgHom.toRingHom`
  -- (`AlgEquiv.toRingEquiv_toRingHom`), and the kernel proofs agree by proof irrelevance.
  rfl

/-- Compatibility of `map g` with the exterior derivatives on the universally finite exterior
algebras. -/
theorem extDeriv_semilinearMap_map [IsNoetherianRing A] [Module.Finite A (Omega K A)]
    [IsDaggerAlgebra K B] [IsNoetherianRing B] (g : A →ₐ[K] B)
    (x : ExteriorAlgebra A (Omega K A)) :
    extDeriv K B (ExteriorAlgebra.semilinearMap (map g) x) =
      ExteriorAlgebra.semilinearMap (map g) (extDeriv K A x) := by
  rw [map_eq_mapSemilinear]
  exact extDeriv_semilinearMap_mapSemilinear _ _ _ _ x

end Dagger

end TauCeti.Dagger.Omega
