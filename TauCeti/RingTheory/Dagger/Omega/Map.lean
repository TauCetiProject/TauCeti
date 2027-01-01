/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.RingTheory.Dagger.Omega.DeRham
public import TauCeti.RingTheory.Dagger.Omega.Quotient
public import TauCeti.RingTheory.Derivation.DifferentialEndomorphism
public import TauCeti.RingTheory.Kaehler.MapSemilinear

import Mathlib.RingTheory.FiniteLength
import TauCeti.RingTheory.Dagger.NoetherNormalization
import TauCeti.RingTheory.Ideal.KrullIntersection
import TauCeti.RingTheory.Ideal.Quotient.Finite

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

* `B` is noetherian and every maximal-ideal quotient `B ⧸ m` is finite over `K`
  (`ker_ofKaehler_le_ker_ofKaehlerSemilinear`), using Krull's intersection theorem
  (`Ideal.iInf_isMaximal_pow_smul_eq_bot`) and `Ideal.isFiniteLength_quotient_pow_smul`;
* `A` is noetherian and `g` is finite (`ker_ofKaehler_le_ker_ofKaehlerSemilinear_of_finite`);
* `g` is surjective (`ker_ofKaehler_le_ker_ofKaehlerSemilinear_of_surjective`).

In particular, when `B` is a dagger algebra over a complete ultrametric field `K'` and `K → K'` is
finite, the descent condition holds automatically
(`ker_ofKaehler_le_ker_ofKaehlerSemilinear_of_isDaggerAlgebra`). For a `K`-algebra homomorphism
`g : A →ₐ[K] B` into a `K`-dagger algebra, this packages as `TauCeti.Dagger.Omega.map`, which
respects identities, composition, and `K`-algebra equivalences (`mapEquiv`).

The induced maps on exterior algebras intertwine the exterior derivatives:
`extDeriv_semilinearMap_ofKaehlerSemilinear` compares the algebraic de Rham complex of `A` with the
universally finite de Rham complex of `B`, and `extDeriv_semilinearMap` /
`extDeriv_semilinearMap_map` compare universally finite de Rham complexes. For an endomorphism `σ`
of `A` over `f : K → K`, `differentialEndomorphism` bundles `(σ, mapSemilinear f σ)` as a
`TauCeti.DifferentialEndomorphism (d K A)`.

## Main definitions

* `TauCeti.Dagger.Omega.ofKaehlerSemilinear`: the `g`-semilinear map `Ω[A⁄K] →ₛₗ[g] Ω¹_{B/K'}`
  sending `D a` to `d (g a)`.
* `TauCeti.Dagger.Omega.mapSemilinear`: its descent `Ω¹_{A/K} →ₛₗ[g] Ω¹_{B/K'}` under the kernel
  condition.
* `TauCeti.Dagger.Omega.differentialEndomorphism`: a ring endomorphism lifting `f : K → K` bundled
  with its induced semilinear map on `Ω¹_{A/K}` as a `DifferentialEndomorphism`.
* `TauCeti.Dagger.Omega.map` and `TauCeti.Dagger.Omega.mapEquiv`: functoriality for `K`-algebra
  homomorphisms into a `K`-dagger algebra and for `K`-algebra equivalences between `K`-dagger
  algebras.

## Main results

* `TauCeti.Dagger.Omega.ker_ofKaehler_le_ker_ofKaehlerSemilinear`,
  `TauCeti.Dagger.Omega.ker_ofKaehler_le_ker_ofKaehlerSemilinear_of_finite`,
  `TauCeti.Dagger.Omega.ker_ofKaehler_le_ker_ofKaehlerSemilinear_of_surjective`,
  `TauCeti.Dagger.Omega.ker_ofKaehler_le_ker_ofKaehlerSemilinear_of_isDaggerAlgebra`: sufficient
  conditions for descent to `Ω¹_{A/K}`.
* `TauCeti.Dagger.Omega.extDeriv_semilinearMap_ofKaehlerSemilinear`,
  `TauCeti.Dagger.Omega.extDeriv_semilinearMap`,
  `TauCeti.Dagger.Omega.extDeriv_semilinearMap_map`: compatibility with the exterior derivatives.
* `TauCeti.Dagger.Omega.mapSemilinear_id`, `TauCeti.Dagger.Omega.mapSemilinear_comp`,
  `TauCeti.Dagger.Omega.map_id`, `TauCeti.Dagger.Omega.map_comp`: identity and composition laws.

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

/-- Mathlib's `KaehlerDifferential.map` along a commutative square `(f, g)`, packaged as a
`g`-semilinear map so no local `Algebra` instances leak into public signatures. -/
private noncomputable def kaehlerMapSemilinear (f : K →+* K') (g : A →+* B)
    (hg : g.comp (algebraMap K A) = (algebraMap K' B).comp f) : Ω[A⁄K] →ₛₗ[g] Ω[B⁄K'] :=
  letI : Algebra K K' := f.toAlgebra
  letI : Algebra A B := g.toAlgebra
  letI : Algebra K B := (g.comp (algebraMap K A)).toAlgebra
  haveI : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower K K' B := IsScalarTower.of_algebraMap_eq' hg
  { toFun := KaehlerDifferential.map K K' A B
    map_add' := map_add _
    map_smul' := fun a ω ↦ by
      rw [LinearMap.map_smul]
      exact (IsScalarTower.algebraMap_smul B a (KaehlerDifferential.map K K' A B ω)).symm }

private theorem kaehlerMapSemilinear_D (f : K →+* K') (g : A →+* B)
    (hg : g.comp (algebraMap K A) = (algebraMap K' B).comp f) (a : A) :
    kaehlerMapSemilinear f g hg (KaehlerDifferential.D K A a) =
      KaehlerDifferential.D K' B (g a) :=
  letI : Algebra K K' := f.toAlgebra
  letI : Algebra A B := g.toAlgebra
  letI : Algebra K B := (g.comp (algebraMap K A)).toAlgebra
  haveI : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower K K' B := IsScalarTower.of_algebraMap_eq' hg
  KaehlerDifferential.map_D K K' A B a

/-- The `g`-semilinear map `Ω[A⁄K] →ₛₗ[g] Ω¹_{B/K'}` induced by a commutative square of ring
homomorphisms `(f, g)`, sending `D a` to `d (g a)`. -/
noncomputable def ofKaehlerSemilinear (f : K →+* K') (g : A →+* B)
    (hg : g.comp (algebraMap K A) = (algebraMap K' B).comp f) : Ω[A⁄K] →ₛₗ[g] Omega K' B :=
  (ofKaehler K' B).comp (kaehlerMapSemilinear f g hg)

/-- `ofKaehlerSemilinear` sends `D a` to `d (g a)`. -/
@[simp]
theorem ofKaehlerSemilinear_D (f : K →+* K') (g : A →+* B)
    (hg : g.comp (algebraMap K A) = (algebraMap K' B).comp f) (a : A) :
    ofKaehlerSemilinear f g hg (KaehlerDifferential.D K A a) = d K' B (g a) := by
  rw [ofKaehlerSemilinear, LinearMap.comp_apply, kaehlerMapSemilinear_D, ofKaehler_D]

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

private theorem ofKaehlerSemilinear_comp_kaehlerMapSemilinear {K'' C : Type*} [CommRing K'']
    [CommRing C] [Algebra K'' C] {f : K →+* K'} {f' : K' →+* K''} {g : A →+* B} {g' : B →+* C}
    (hg : g.comp (algebraMap K A) = (algebraMap K' B).comp f)
    (hg' : g'.comp (algebraMap K' B) = (algebraMap K'' C).comp f') (ω : Ω[A⁄K]) :
    ofKaehlerSemilinear f' g' hg' (kaehlerMapSemilinear f g hg ω) =
      ofKaehlerSemilinear (f'.comp f) (g'.comp g)
        (by rw [RingHom.comp_assoc, hg, ← RingHom.comp_assoc, hg', RingHom.comp_assoc]) ω := by
  let : RingHomCompTriple g g' (g'.comp g) := ⟨rfl⟩
  have h : (ofKaehlerSemilinear f' g' hg').comp (kaehlerMapSemilinear f g hg) =
      ofKaehlerSemilinear (f'.comp f) (g'.comp g)
        (by rw [RingHom.comp_assoc, hg, ← RingHom.comp_assoc, hg', RingHom.comp_assoc]) :=
    LinearMap.ext_on_range (KaehlerDifferential.span_range_derivation K A) fun a ↦ by
      rw [LinearMap.comp_apply, kaehlerMapSemilinear_D, ofKaehlerSemilinear_D,
        ofKaehlerSemilinear_D]
      rfl
  exact LinearMap.congr_fun h ω

/-- For a `K`-algebra homomorphism `g`, `ofKaehlerSemilinear` agrees with
`KaehlerDifferential.mapSemilinear g` followed by `ofKaehler`. -/
theorem ofKaehlerSemilinear_algHom_apply {C : Type*} [CommRing C] [Algebra K C] (g : A →ₐ[K] C)
    (ω : Ω[A⁄K]) :
    ofKaehlerSemilinear (RingHom.id K) g.toRingHom
      (g.comp_algebraMap.trans (RingHom.comp_id _).symm) ω =
      ofKaehler K C (KaehlerDifferential.mapSemilinear g ω) := by
  have h : ofKaehlerSemilinear (RingHom.id K) g.toRingHom
      (g.comp_algebraMap.trans (RingHom.comp_id _).symm) =
      (ofKaehler K C).comp (KaehlerDifferential.mapSemilinear g) :=
    LinearMap.ext_on_range (KaehlerDifferential.span_range_derivation K A) fun a ↦ by
      rw [LinearMap.comp_apply, KaehlerDifferential.mapSemilinear_D, ofKaehler_D]
      exact ofKaehlerSemilinear_D (RingHom.id K) g.toRingHom _ a
  exact LinearMap.congr_fun h ω

end OfKaehler

section MapSemilinear

variable {K K' A B : Type*} [CommRing K] [CommRing K'] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K' B]

private theorem map_eq_zero_of_mem_ker_ofKaehler {K A Q : Type*} [CommRing K] [CommRing A]
    [Algebra K A] [AddCommGroup Q] [Module A Q] (ψ : Ω[A⁄K] →ₗ[A] Q)
    [Module.Finite A (Ω[A⁄K] ⧸ LinearMap.ker ψ)] {x : Ω[A⁄K]}
    (hx : x ∈ LinearMap.ker (ofKaehler K A)) : ψ x = 0 :=
  LinearMap.mem_ker.mp <|
    ofKaehler_eq_zero_iff.mp (LinearMap.mem_ker.mp hx) (LinearMap.ker ψ) inferInstance

private theorem mem_pow_smul_of_isFiniteLength {K A B M : Type*} [CommRing K]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra A B] [Algebra K B]
    [AddCommGroup M] [Module B M] [Module.Finite B M] [Module A M]
    [Module K M] [IsScalarTower A B M] [IsScalarTower K B M] [IsScalarTower K A M]
    [IsNoetherianRing B] {x : Ω[A⁄K]} (hx : x ∈ LinearMap.ker (ofKaehler K A))
    {φ : Ω[A⁄K] →ₗ[A] M} (m : Ideal B) [m.IsMaximal] [Module.Finite K (B ⧸ m)] (n : ℕ) :
    φ x ∈ m ^ n • (⊤ : Submodule B M) := by
  have : Module.Finite B m := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian m)
  set Q : Submodule B M := m ^ n • (⊤ : Submodule B M)
  have hfl : IsFiniteLength K (M ⧸ Q) :=
    Ideal.isFiniteLength_quotient_pow_smul (A := K) (R := B) (M := M) m n
  have : IsNoetherian K (M ⧸ Q) := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfl).1
  have : IsNoetherian A (M ⧸ Q) := isNoetherian_of_tower K inferInstance
  let ψ : Ω[A⁄K] →ₗ[A] (M ⧸ Q) := (Q.mkQ.restrictScalars A).comp φ
  have : Module.Finite A (Ω[A⁄K] ⧸ LinearMap.ker ψ) :=
    Module.Finite.equiv ψ.quotKerEquivRange.symm
  exact (Submodule.Quotient.mk_eq_zero Q).mp (map_eq_zero_of_mem_ker_ofKaehler ψ hx)

/-- Descent criterion when `B` is noetherian and every residue field `B ⧸ m` is finite over `K`:
for each finite `B`-module quotient `M` of `Ω[B⁄K']`, each `M ⧸ m ^ n M` has finite length over
`K` (hence is a noetherian `A`-module), and the `m ^ n M` separate `M` by Krull's intersection
theorem. -/
theorem ker_ofKaehler_le_ker_ofKaehlerSemilinear [IsNoetherianRing B] (f : K →+* K') (g : A →+* B)
    (hg : g.comp (algebraMap K A) = (algebraMap K' B).comp f)
    (hmax : ∀ m : Ideal B, m.IsMaximal →
      ((Ideal.Quotient.mk m).comp (g.comp (algebraMap K A))).Finite) :
    LinearMap.ker (ofKaehler K A) ≤ LinearMap.ker (ofKaehlerSemilinear f g hg) := by
  intro x hx
  rw [LinearMap.mem_ker, ofKaehlerSemilinear, LinearMap.comp_apply, ofKaehler_eq_zero_iff]
  intro N hN
  set M := Ω[B⁄K'] ⧸ N
  rw [← Submodule.Quotient.mk_eq_zero N, ← Submodule.mem_bot B,
    ← Ideal.iInf_isMaximal_pow_smul_eq_bot (R := B) (M := M)]
  simp only [Submodule.mem_iInf]
  intro m hm n _
  let algAB : Algebra A B := g.toAlgebra
  let algKB : Algebra K B := (g.comp (algebraMap K A)).toAlgebra
  let modAM : Module A M := Module.compHom M g
  let modKM : Module K M := Module.compHom M (g.comp (algebraMap K A))
  have hABM : IsScalarTower A B M := ⟨fun a b y ↦ mul_smul (g a) b y⟩
  have hKBM : IsScalarTower K B M := ⟨fun k b y ↦ mul_smul (g (algebraMap K A k)) b y⟩
  have hKAM : IsScalarTower K A M := ⟨fun k a y ↦ by
    -- Unfold the compHom `A`- and `K`-actions to `g` and `g ∘ algebraMap K A`.
    change g (k • a) • y = g (algebraMap K A k) • g a • y
    rw [Algebra.smul_def, map_mul, mul_smul]⟩
  have hBm : Module.Finite K (B ⧸ m) := hmax m hm
  let φ : Ω[A⁄K] →ₗ[A] M :=
    { toFun := fun ω ↦ N.mkQ (kaehlerMapSemilinear f g hg ω)
      map_add' := fun ω₁ ω₂ ↦ by simp
      map_smul' := fun a ω ↦ by
        simp only [map_smulₛₗ, RingHom.id_apply]
        rfl }
  exact @mem_pow_smul_of_isFiniteLength K A B M _ _ _ _ algAB algKB _ _ _ modAM modKM
    hABM hKBM hKAM _ x hx φ m hm hBm n

private theorem mem_ker_of_moduleFinite {K K' A B : Type*} [CommRing K] [CommRing K']
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K' B] [Algebra A B] [IsNoetherianRing A]
    [Module.Finite A B] {f : K →+* K'} (hg : (algebraMap A B).comp (algebraMap K A) =
      (algebraMap K' B).comp f) {N : Submodule B Ω[B⁄K']} [Module.Finite B (Ω[B⁄K'] ⧸ N)]
    {x : Ω[A⁄K]} (hx : x ∈ LinearMap.ker (ofKaehler K A)) :
    kaehlerMapSemilinear f (algebraMap A B) hg x ∈ N := by
  have : Module.Finite A (Ω[B⁄K'] ⧸ N) := Module.Finite.trans B _
  let ψ : Ω[A⁄K] →ₗ[A] (Ω[B⁄K'] ⧸ N) :=
    { toFun := fun ω ↦ N.mkQ (kaehlerMapSemilinear f (algebraMap A B) hg ω)
      map_add' := fun ω₁ ω₂ ↦ by simp
      map_smul' := fun a ω ↦ by
        simp only [map_smulₛₗ, RingHom.id_apply]
        exact algebraMap_smul B a _ }
  have : Module.Finite A (Ω[A⁄K] ⧸ LinearMap.ker ψ) :=
    Module.Finite.equiv ψ.quotKerEquivRange.symm
  exact (Submodule.Quotient.mk_eq_zero N).mp (map_eq_zero_of_mem_ker_ofKaehler ψ hx)

/-- Descent criterion when `A` is noetherian and `g : A → B` is a finite ring homomorphism. -/
theorem ker_ofKaehler_le_ker_ofKaehlerSemilinear_of_finite [IsNoetherianRing A] (f : K →+* K')
    (g : A →+* B) (hg : g.comp (algebraMap K A) = (algebraMap K' B).comp f) (hg_fin : g.Finite) :
    LinearMap.ker (ofKaehler K A) ≤ LinearMap.ker (ofKaehlerSemilinear f g hg) := by
  intro x hx
  rw [LinearMap.mem_ker, ofKaehlerSemilinear, LinearMap.comp_apply, ofKaehler_eq_zero_iff]
  intro N hN
  let : Algebra A B := g.toAlgebra
  have : Module.Finite A B := hg_fin
  exact mem_ker_of_moduleFinite hg hx

/-- Descent criterion when `g : A → B` is surjective; no noetherian hypotheses are needed. -/
theorem ker_ofKaehler_le_ker_ofKaehlerSemilinear_of_surjective (f : K →+* K') (g : A →+* B)
    (hg : g.comp (algebraMap K A) = (algebraMap K' B).comp f)
    (hg_surj : Function.Surjective g) :
    LinearMap.ker (ofKaehler K A) ≤ LinearMap.ker (ofKaehlerSemilinear f g hg) := by
  intro x hx
  rw [LinearMap.mem_ker, ofKaehlerSemilinear, LinearMap.comp_apply, ofKaehler_eq_zero_iff]
  intro N hN
  let : Algebra K K' := f.toAlgebra
  let : Algebra A B := g.toAlgebra
  let : Algebra K B := (g.comp (algebraMap K A)).toAlgebra
  have : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower K K' B := IsScalarTower.of_algebraMap_eq' hg
  have : Module.Finite A B := RingHom.Finite.of_surjective g hg_surj
  have : Module.Finite A (Ω[B⁄K'] ⧸ N) := Module.Finite.trans B _
  let ψ : Ω[A⁄K] →ₗ[A] (Ω[B⁄K'] ⧸ N) :=
    (N.mkQ.restrictScalars A).comp (KaehlerDifferential.map K K' A B)
  have hψ_surj : Function.Surjective ψ :=
    N.mkQ_surjective.comp (KaehlerDifferential.map_surjective_of_surjective K K' A B hg_surj)
  have : Module.Finite A (Ω[A⁄K] ⧸ LinearMap.ker ψ) :=
    Module.Finite.equiv (ψ.quotKerEquivOfSurjective hψ_surj).symm
  exact (Submodule.Quotient.mk_eq_zero N).mp (map_eq_zero_of_mem_ker_ofKaehler ψ hx)

/-- The `g`-semilinear map `Ω¹_{A/K} →ₛₗ[g] Ω¹_{B/K'}` obtained by descending
`ofKaehlerSemilinear` along the surjection `ofKaehler K A : Ω[A⁄K] → Ω¹_{A/K}`. -/
noncomputable def mapSemilinear (f : K →+* K') (g : A →+* B)
    (hg : g.comp (algebraMap K A) = (algebraMap K' B).comp f)
    (hker : LinearMap.ker (ofKaehler K A) ≤ LinearMap.ker (ofKaehlerSemilinear f g hg)) :
    Omega K A →ₛₗ[g] Omega K' B :=
  letI : Module A (Omega K' B) := Module.compHom _ g
  let φ : Ω[A⁄K] →ₗ[A] Omega K' B :=
    { toFun := ofKaehlerSemilinear f g hg
      map_add' := map_add _
      map_smul' := fun a ω ↦ by
        simp only [map_smulₛₗ, RingHom.id_apply]
        rfl }
  let u : Omega K A →ₗ[A] Omega K' B :=
    (ofKaehler K A).liftOfSurjective (ofKaehler_surjective K A) ⟨φ, hker⟩
  { toFun := u
    map_add' := map_add u
    map_smul' := fun a ω ↦ u.map_smul a ω }

/-- On the image of a Kähler differential, `mapSemilinear` agrees with `ofKaehlerSemilinear`. -/
@[simp]
theorem mapSemilinear_ofKaehler (f : K →+* K') (g : A →+* B)
    (hg : g.comp (algebraMap K A) = (algebraMap K' B).comp f)
    (hker : LinearMap.ker (ofKaehler K A) ≤ LinearMap.ker (ofKaehlerSemilinear f g hg))
    (ω : Ω[A⁄K]) :
    mapSemilinear f g hg hker (ofKaehler K A ω) = ofKaehlerSemilinear f g hg ω := by
  let : Module A (Omega K' B) := Module.compHom _ g
  exact LinearMap.equivOfSurjective_apply (ofKaehler_surjective K A) hker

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
    (hg : g.comp (algebraMap K A) = (algebraMap K' B).comp f)
    (hg' : g'.comp (algebraMap K' B) = (algebraMap K'' C).comp f')
    (hker : LinearMap.ker (ofKaehler K A) ≤ LinearMap.ker (ofKaehlerSemilinear f g hg))
    (hker' : LinearMap.ker (ofKaehler K' B) ≤ LinearMap.ker (ofKaehlerSemilinear f' g' hg')) :
    LinearMap.ker (ofKaehler K A) ≤ LinearMap.ker (ofKaehlerSemilinear (f'.comp f) (g'.comp g)
      (by rw [RingHom.comp_assoc, hg, ← RingHom.comp_assoc, hg', RingHom.comp_assoc])) := by
  intro x hx
  rw [LinearMap.mem_ker, ← ofKaehlerSemilinear_comp_kaehlerMapSemilinear hg hg',
    ← mapSemilinear_ofKaehler f' g' hg' hker']
  have hx0 : ofKaehler K' B (kaehlerMapSemilinear f g hg x) = 0 :=
    LinearMap.mem_ker.mp (hker hx)
  rw [hx0, map_zero]

/-- Along the identity square, `mapSemilinear` is the identity on `Ω¹_{A/K}`. -/
@[simp]
theorem mapSemilinear_id
    (hker : LinearMap.ker (ofKaehler K A) ≤
      LinearMap.ker (ofKaehlerSemilinear (RingHom.id K) (RingHom.id A) rfl)) :
    (mapSemilinear (RingHom.id K) (RingHom.id A) rfl hker : Omega K A →ₗ[A] Omega K A) =
      LinearMap.id :=
  hom_ext fun a ↦ by simp

/-- Along the identity square, `mapSemilinear` fixes every differential. -/
theorem mapSemilinear_id_apply
    (hker : LinearMap.ker (ofKaehler K A) ≤
      LinearMap.ker (ofKaehlerSemilinear (RingHom.id K) (RingHom.id A) rfl))
    (ω : Omega K A) :
    mapSemilinear (RingHom.id K) (RingHom.id A) rfl hker ω = ω :=
  LinearMap.congr_fun (mapSemilinear_id hker) ω

/-- Functoriality of `mapSemilinear` under composition of commutative squares. -/
theorem mapSemilinear_comp {K'' C : Type*} [CommRing K''] [CommRing C] [Algebra K'' C]
    {f : K →+* K'} {f' : K' →+* K''} {g : A →+* B} {g' : B →+* C} {g'' : A →+* C}
    [RingHomCompTriple g g' g'']
    (hg : g.comp (algebraMap K A) = (algebraMap K' B).comp f)
    (hg' : g'.comp (algebraMap K' B) = (algebraMap K'' C).comp f')
    (hker : LinearMap.ker (ofKaehler K A) ≤ LinearMap.ker (ofKaehlerSemilinear f g hg))
    (hker' : LinearMap.ker (ofKaehler K' B) ≤ LinearMap.ker (ofKaehlerSemilinear f' g' hg'))
    (hker'' : LinearMap.ker (ofKaehler K A) ≤ LinearMap.ker (ofKaehlerSemilinear (f'.comp f) g''
      (by rw [← RingHomCompTriple.comp_eq (σ₁₂ := g) (σ₂₃ := g'), RingHom.comp_assoc, hg,
        ← RingHom.comp_assoc, hg', RingHom.comp_assoc]))) :
    mapSemilinear (f'.comp f) g'' _ hker'' =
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
    (hker'' : LinearMap.ker (ofKaehler K A) ≤ LinearMap.ker (ofKaehlerSemilinear (f'.comp f)
      (g'.comp g)
      (by rw [RingHom.comp_assoc, hg, ← RingHom.comp_assoc, hg', RingHom.comp_assoc])))
    (ω : Omega K A) :
    mapSemilinear (f'.comp f) (g'.comp g) _ hker'' ω =
      mapSemilinear f' g' hg' hker' (mapSemilinear f g hg hker ω) := by
  let : RingHomCompTriple g g' (g'.comp g) := ⟨rfl⟩
  exact LinearMap.congr_fun (mapSemilinear_comp hg hg' hker hker' hker'') ω

/-- Compatibility of `mapSemilinear` with the exterior derivatives on the universally finite
exterior algebras. -/
theorem extDeriv_semilinearMap [IsNoetherianRing A] [Module.Finite A (Omega K A)]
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
  rw [hg, ← RingHom.comp_assoc]
  have hBm : ((Ideal.Quotient.mk m).comp (algebraMap K' B)).Finite :=
    RingHom.finite_algebraMap.mpr (IsDaggerAlgebra.finite_quotient_of_isMaximal K' m)
  exact hBm.comp hf

variable {K A B C : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]

/-- The `g`-semilinear map `Ω¹_{A/K} →ₛₗ[g.toRingHom] Ω¹_{B/K}` induced by a `K`-algebra
homomorphism `g : A →ₐ[K] B` into a `K`-dagger algebra. -/
noncomputable def map [IsDaggerAlgebra K B] (g : A →ₐ[K] B) :
    Omega K A →ₛₗ[g.toRingHom] Omega K B :=
  mapSemilinear (RingHom.id K) g.toRingHom (g.comp_algebraMap.trans (RingHom.comp_id _).symm)
    (ker_ofKaehler_le_ker_ofKaehlerSemilinear_of_isDaggerAlgebra (RingHom.id K)
      (RingHom.Finite.id K) g.toRingHom (g.comp_algebraMap.trans (RingHom.comp_id _).symm))

/-- `map g` sends `d a` to `d (g a)`. -/
@[simp]
theorem map_d [IsDaggerAlgebra K B] (g : A →ₐ[K] B) (a : A) :
    map g (d K A a) = d K B (g a) :=
  mapSemilinear_d _ _ _ _ a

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
  rw [map]
  exact (mapSemilinear_ofKaehler _ _ _ _ ω).trans (ofKaehlerSemilinear_algHom_apply g ω)

/-- The map induced by the identity algebra homomorphism is the identity on `Ω¹_{A/K}`. -/
@[simp]
theorem map_id [IsDaggerAlgebra K A] :
    (map (AlgHom.id K A) : Omega K A →ₗ[A] Omega K A) = LinearMap.id :=
  mapSemilinear_id _

/-- The map induced by the identity fixes every differential. -/
theorem map_id_apply [IsDaggerAlgebra K A] (ω : Omega K A) :
    map (AlgHom.id K A) ω = ω :=
  LinearMap.congr_fun map_id ω

/-- Functoriality of `map` under composition of `K`-algebra homomorphisms. -/
theorem map_comp [IsDaggerAlgebra K B] [IsDaggerAlgebra K C] (g' : B →ₐ[K] C) (g : A →ₐ[K] B) :
    map (g'.comp g) = (map g').comp (map g) :=
  LinearMap.ext_on_range (span_range_d K A) fun a ↦ by
    rw [LinearMap.comp_apply, map_d, map_d, map_d, AlgHom.comp_apply]

/-- Pointwise functoriality of `map` under composition of `K`-algebra homomorphisms. -/
@[simp]
theorem map_comp_apply [IsDaggerAlgebra K B] [IsDaggerAlgebra K C] (g' : B →ₐ[K] C)
    (g : A →ₐ[K] B) (ω : Omega K A) :
    map (g'.comp g) ω = map g' (map g ω) :=
  LinearMap.congr_fun (map_comp g' g) ω

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- The semilinear isomorphism of universally finite differentials induced by a `K`-algebra
isomorphism between `K`-dagger algebras. -/
noncomputable def mapEquiv [IsDaggerAlgebra K A] [IsDaggerAlgebra K B] (e : A ≃ₐ[K] B) :
    Omega K A ≃ₛₗ[(e.toRingEquiv : A →+* B)] Omega K B where
  toFun := map e.toAlgHom
  map_add' := map_add _
  map_smul' := (map e.toAlgHom).map_smul'
  invFun := map e.symm.toAlgHom
  left_inv ω := by
    rw [← map_comp_apply, AlgEquiv.symm_comp, map_id_apply]
  right_inv ω := by
    rw [← map_comp_apply, AlgEquiv.comp_symm, map_id_apply]

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- `mapEquiv e` acts as `map e.toAlgHom`. -/
@[simp]
theorem mapEquiv_apply [IsDaggerAlgebra K A] [IsDaggerAlgebra K B] (e : A ≃ₐ[K] B)
    (ω : Omega K A) :
    mapEquiv e ω = map e.toAlgHom ω :=
  (rfl)

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- The inverse of `mapEquiv e` acts as `map e.symm.toAlgHom`. -/
@[simp]
theorem mapEquiv_symm_apply [IsDaggerAlgebra K A] [IsDaggerAlgebra K B] (e : A ≃ₐ[K] B)
    (ω : Omega K B) :
    (mapEquiv e).symm ω = map e.symm.toAlgHom ω :=
  (rfl)

/-- Compatibility of `map g` with the exterior derivatives on the universally finite exterior
algebras. -/
theorem extDeriv_semilinearMap_map [IsNoetherianRing A] [Module.Finite A (Omega K A)]
    [IsDaggerAlgebra K B] [IsNoetherianRing B] (g : A →ₐ[K] B)
    (x : ExteriorAlgebra A (Omega K A)) :
    extDeriv K B (ExteriorAlgebra.semilinearMap (map g) x) =
      ExteriorAlgebra.semilinearMap (map g) (extDeriv K A x) :=
  extDeriv_semilinearMap _ _ _ _ x

end Dagger

end TauCeti.Dagger.Omega
