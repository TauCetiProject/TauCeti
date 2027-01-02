/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Kaehler.JacobiZariski
public import Mathlib.RingTheory.Kaehler.TensorProduct
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Unramified.Basic
import Mathlib.Algebra.Exact.Basic
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.RingTheory.Kaehler.Basic

/-!
# Base-change maps for Kähler differentials

This file identifies the base-change map `B ⊗[A] Ω[A⁄R] → Ω[B⁄R]` with the `liftBaseChange`
of `KaehlerDifferential.map R R A B`, gives an extensionality criterion for `B`-linear maps out of
`B ⊗[A] Ω[A⁄R]`, and records reusable consequences of the Jacobi–Zariski sequence:

* the base-change map onto `Ω[B⁄R]` is surjective exactly when `Ω[B⁄A]` vanishes, and if `Ω[A⁄R]`
  is spanned by a set `s` then its range is spanned by the image of `s`;
* when `H¹(L_{B/A}) = 0` (for example, when `B` is formally smooth over `A`), the base-change map
  `B ⊗[A] Ω[A⁄R] → Ω[B⁄R]` is injective, and if in addition `B` is faithfully flat over `A` then
  `KaehlerDifferential.map R R A B : Ω[A⁄R] → Ω[B⁄R]` is injective;
* when `B` is formally smooth over `A`, the first fundamental exact sequence splits, so
  the base-change map `B ⊗[A] Ω[A⁄R] → Ω[B⁄R]` admits a `B`-linear retraction
  (`KaehlerDifferential.exists_retraction_mapBaseChange`).

For a base change `B = S ⊗[R] A`, Mathlib's isomorphism `B ⊗[A] Ω[A⁄R] ≃ Ω[B⁄S]`
(`KaehlerDifferential.tensorKaehlerEquiv`) is the base-change map into `Ω[B⁄R]` followed by the
map `Ω[B⁄R] → Ω[B⁄S]` sending `d_R b` to `d_S b`.

For a formally unramified algebra `B` over `S`, the images of algebra generators of `S`
over `A` give differentials spanning `Ω[B⁄A]`. For `S = A ⊗[R] C` one can use `1 ⊗ c`.

The theorem `TauCeti.KaehlerDifferential.formallyUnramified_of_span_eq_top` adapts the criterion
in the GromovWitten contributors' `GromovWitten/AlgebraicGeometry/Stacks/EtaleSlice.lean`
at pinned revision
<https://github.com/Paul-Lez/GromovWitten/commit/f27f369076556f42df6f09bb02cdd802fc0bfa2f>
(Apache 2.0). Its proof uses the existing Kähler base-change map,
`Submodule.span_image_eq_top_of_surjective` and `Submodule.subsingleton_iff` to reduce the spanning
family of killed differentials to vanishing of the target module, yielding
`Algebra.FormallyUnramified`.

## Main results

* `TauCeti.KaehlerDifferential.span_image_D_algebraMap_eq_top_of_adjoin_eq_top`
* `TauCeti.KaehlerDifferential.span_range_D_algebraMap_eq_top_of_formallyUnramified`
* `TauCeti.KaehlerDifferential.span_range_D_algebraMap_one_tmul_eq_top_of_formallyUnramified`

* `TauCeti.mapBaseChange_eq_liftBaseChange`
* `TauCeti.kaehlerBaseChange_linearMap_ext`
* `TauCeti.subsingleton_kaehlerDifferential_iff_range_mapBaseChange_eq_top`
* `TauCeti.range_mapBaseChange_eq_span_image`
* `TauCeti.injective_mapBaseChange_of_subsingleton_h1Cotangent`
* `TauCeti.injective_kaehlerDifferential_map_of_subsingleton_h1Cotangent`
* `TauCeti.map_comp_mapBaseChange_eq_tensorKaehlerEquiv`
* `KaehlerDifferential.D_algebraMap_eq_zero_of_formallyUnramified`: base differentials vanish
  on the image of a formally unramified intermediate algebra.
* `KaehlerDifferential.mapBaseChange_surjective_of_formallyUnramified`: if `B` is formally
  unramified over `A`, then `B ⊗[A] Ω[A⁄R] → Ω[B⁄R]` is surjective.
* `TauCeti.KaehlerDifferential.formallyUnramified_of_span_eq_top`: if `A ⊗[S] Ω[S⁄R] → Ω[A⁄R]`
  is surjective and the base-changed differentials of elements of `S` that vanish in `A` span
  `A ⊗[S] Ω[S⁄R]`, then `A` is formally unramified over `R`.
* `KaehlerDifferential.tensorKaehlerEquiv_tmul`: for `B = S ⊗[R] A`, the isomorphism
  `B ⊗[A] Ω[A⁄R] ≃ Ω[B⁄S]` sends `b ⊗ ω` to `b • map R S A B ω`.
* `KaehlerDifferential.tensorKaehlerEquiv_symm_map`: its inverse sends `map R S A B ω` to `1 ⊗ ω`.
* `KaehlerDifferential.isBaseChange_map`: for `B = S ⊗[R] A`, the map `Ω[A⁄R] → Ω[B⁄S]` is a base
  change along `A → B`.
* `KaehlerDifferential.isBaseChange_map_iff_bijective_mapBaseChange`: base change of differentials
  as an `IsBaseChange` statement and as bijectivity of `mapBaseChange`.
* `KaehlerDifferential.exists_retraction_mapBaseChange`: when `B` is formally smooth over `A`,
  the base-change map `B ⊗[A] Ω[A⁄R] → Ω[B⁄R]` admits a `B`-linear retraction.
* `TauCeti.finrank_kaehlerDifferential_le_of_formallyUnramified_mvPolynomial`: a field formally
  unramified over a polynomial ring `K[X_i]` has Kähler differentials over `K` of dimension at most
  the number of variables.
-/

public section

noncomputable section

namespace TauCeti

open _root_.KaehlerDifferential TensorProduct

variable (R A B : Type*) [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  [Algebra A B] [IsScalarTower R A B]

/-- The base-change map `B ⊗[A] Ω[A⁄R] → Ω[B⁄R]` is the `B`-linear extension of the
`A`-linear map `KaehlerDifferential.map R R A B : Ω[A⁄R] → Ω[B⁄R]`. -/
theorem mapBaseChange_eq_liftBaseChange :
    mapBaseChange R A B = (map R R A B).liftBaseChange B := by
  ext; simp

/-- Two `B`-linear maps out of `B ⊗[A] Ω[A⁄R]` agree as soon as they agree on `1 ⊗ₜ D R A a` for
all `a : A`. -/
theorem kaehlerBaseChange_linearMap_ext
    {R A B M : Type*} [CommRing R] [CommRing A] [CommRing B] [AddCommGroup M]
    [Algebra R A] [Algebra A B] [Module B M]
    {L₁ L₂ : B ⊗[A] Ω[A⁄R] →ₗ[B] M}
    (h : ∀ a : A, L₁ (1 ⊗ₜ[A] D R A a) = L₂ (1 ⊗ₜ[A] D R A a)) :
    L₁ = L₂ := by
  let : Module A M := Module.compHom M (algebraMap A B)
  have : IsScalarTower A B M := .of_algebraMap_smul fun _ _ ↦ rfl
  exact AlgebraTensorModule.curry_injective <| LinearMap.ext_ring <|
    LinearMap.ext_on_range (span_range_derivation R A) fun a ↦ by
      simpa using h a

/-- In a tower `R → A → B`, the first map in the Jacobi–Zariski sequence is surjective
exactly when the relative differential module `Ω[B⁄A]` vanishes. -/
theorem subsingleton_kaehlerDifferential_iff_range_mapBaseChange_eq_top :
    Subsingleton Ω[B⁄A] ↔ (mapBaseChange R A B).range = ⊤ := by
  -- The range of `mapBaseChange` is the kernel of `map R A B B : Ω[B⁄R] → Ω[B⁄A]`. That map
  -- is surjective, so it vanishes exactly when its range `⊤` is `⊥`, i.e. when `Ω[B⁄A]` is
  -- trivial.
  rw [range_mapBaseChange, LinearMap.ker_eq_top, ← LinearMap.range_eq_bot,
    LinearMap.range_eq_top.mpr (map_surjective R A B)]
  grind [subsingleton_iff_bot_eq_top, Submodule.subsingleton_iff]

/-- If `Ω[A⁄R]` is spanned by `s`, then the range of the base-change map to `Ω[B⁄R]` is
spanned by the image of `s`. -/
theorem range_mapBaseChange_eq_span_image {s : Set Ω[A⁄R]} (hs : Submodule.span A s = ⊤) :
    (mapBaseChange R A B).range = Submodule.span B (map R R A B '' s) := by
  rw [mapBaseChange_eq_liftBaseChange, LinearMap.range_liftBaseChange, LinearMap.range_eq_map,
    ← hs, ← Submodule.span_image, Submodule.span_span_of_tower]

/-- In a tower `R → A → B` with `H¹(L_{B/A}) = 0` (in particular when `B` is formally smooth over
`A`), the base-change map `B ⊗[A] Ω[A⁄R] → Ω[B⁄R]` is injective. -/
theorem injective_mapBaseChange_of_subsingleton_h1Cotangent
    [Subsingleton (Algebra.H1Cotangent A B)] :
    Function.Injective (mapBaseChange R A B) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange R A B x).mp hx
  rw [Subsingleton.elim y 0, map_zero]

/-- Vanishing of the first cotangent homology over the ground ring and injectivity on
base-changed differentials imply vanishing over the intermediate algebra. -/
theorem subsingleton_h1Cotangent_of_injective_mapBaseChange
    {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    [Algebra S T] [IsScalarTower R S T] [Subsingleton (Algebra.H1Cotangent R T)]
    (hinj : Function.Injective (mapBaseChange R S T)) :
    Subsingleton (Algebra.H1Cotangent S T) :=
  ((LinearMap.surjective_iff_eq_zero_of_exact (Algebra.H1Cotangent.exact_map_δ R S T)).mpr
    ((LinearMap.injective_iff_eq_zero_of_exact
      (Algebra.H1Cotangent.exact_δ_mapBaseChange R S T)).mp hinj)).subsingleton

/-- In a tower `R → A → B` where `H¹(L_{B/A}) = 0` and `B` is faithfully flat over `A` (for
instance, a formally smooth extension of fields), `KaehlerDifferential.map R R A B : Ω[A⁄R] →
Ω[B⁄R]` is injective. -/
theorem injective_kaehlerDifferential_map_of_subsingleton_h1Cotangent
    [Subsingleton (Algebra.H1Cotangent A B)] [Module.FaithfullyFlat A B] :
    Function.Injective (map R R A B) := by
  rw [injective_iff_map_eq_zero]
  intro ω hω
  have h0 : mapBaseChange R A B (1 ⊗ₜ[A] ω) = 0 := by
    simpa [mapBaseChange_tmul] using hω
  simpa using
    (map_eq_zero_iff _ (injective_mapBaseChange_of_subsingleton_h1Cotangent R A B)).mp h0

/-- For a base change `B = S ⊗[R] A`, Mathlib's isomorphism
`KaehlerDifferential.tensorKaehlerEquiv : B ⊗[A] Ω[A⁄R] ≃ Ω[B⁄S]` is the base-change map
`B ⊗[A] Ω[A⁄R] → Ω[B⁄R]` followed by `KaehlerDifferential.map R S B B : Ω[B⁄R] → Ω[B⁄S]`, which
sends `d_R b` to `d_S b`. Neither factor need be an isomorphism. -/
theorem map_comp_mapBaseChange_eq_tensorKaehlerEquiv (S : Type*) [CommRing S] [Algebra R S]
    [Algebra S B] [IsScalarTower R S B] [Algebra.IsPushout R S A B] :
    (map R S B B).comp (mapBaseChange R A B) = (tensorKaehlerEquiv R S A B).toLinearMap :=
  kaehlerBaseChange_linearMap_ext fun a ↦ by simp

end TauCeti

namespace KaehlerDifferential

/-- In a tower `R → S → A`, the `R`-differential vanishes on the image of a formally
unramified `R`-algebra `S`. -/
@[simp]
theorem D_algebraMap_eq_zero_of_formallyUnramified (R S A : Type*) [CommRing R] [CommRing S]
    [CommRing A] [Algebra R S] [Algebra R A] [Algebra S A] [IsScalarTower R S A]
    [Algebra.FormallyUnramified R S] (s : S) : D R A (algebraMap S A s) = 0 := by
  rw [← map_D R R S A, Subsingleton.elim (D R S s) 0, map_zero]

/-- If `A` is formally unramified over `S`, then `A ⊗[S] Ω[S⁄R] → Ω[A⁄R]` is surjective. This
generalizes `KaehlerDifferential.mapBaseChange_surjective`, for `S → A` surjective. -/
theorem mapBaseChange_surjective_of_formallyUnramified (R S A : Type*) [CommRing R] [CommRing S]
    [CommRing A] [Algebra R S] [Algebra R A] [Algebra S A] [IsScalarTower R S A]
    [Algebra.FormallyUnramified S A] :
    Function.Surjective (mapBaseChange R S A) :=
  LinearMap.range_eq_top.mp <|
    (TauCeti.subsingleton_kaehlerDifferential_iff_range_mapBaseChange_eq_top R S A).mp
      inferInstance

end KaehlerDifferential

namespace TauCeti.KaehlerDifferential

open _root_.KaehlerDifferential

/-- If `A ⊗[S] Ω[S⁄R] → Ω[A⁄R]` is surjective, and a family of elements of `S` vanishes in `A`
with base-changed differentials spanning `A ⊗[S] Ω[S⁄R]`, then `A` is formally unramified over
`R`. -/
theorem formallyUnramified_of_span_eq_top (R S A : Type*) [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra R A] [Algebra S A] [IsScalarTower R S A] {ι : Type*} (b : ι → S)
    (hsurj : Function.Surjective (mapBaseChange R S A))
    (hspan : Submodule.span A
      (Set.range fun i ↦ (1 : A) ⊗ₜ[S] D R S (b i)) = ⊤)
    (hzero : ∀ i, algebraMap S A (b i) = 0) : Algebra.FormallyUnramified R A := by
  have htop : (⊤ : Submodule A Ω[A⁄R]) = ⊥ := by
    rw [← Submodule.span_image_eq_top_of_surjective hspan hsurj, Submodule.span_eq_bot]
    rintro x ⟨i, hi, rfl⟩
    obtain ⟨j, rfl⟩ := hi
    simp [hzero j]
  exact ⟨(Submodule.subsingleton_iff A).mp (subsingleton_of_bot_eq_top htop.symm)⟩

end TauCeti.KaehlerDifferential

namespace KaehlerDifferential

section Pushout

variable {R S A B : Type*} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R S] [Algebra R A] [Algebra R B] [Algebra A B] [Algebra S B] [IsScalarTower R A B]
  [IsScalarTower R S B] [Algebra.IsPushout R S A B]

/-- For a base change `B = S ⊗[R] A`, the isomorphism
`KaehlerDifferential.tensorKaehlerEquiv : B ⊗[A] Ω[A⁄R] ≃ Ω[B⁄S]` sends `b ⊗ ω` to `b` times the
image of `ω` under `KaehlerDifferential.map R S A B`. This extends Mathlib's
`KaehlerDifferential.tensorKaehlerEquiv_tmul_D` from exact forms to all forms. -/
@[simp]
theorem tensorKaehlerEquiv_tmul (b : B) (ω : Ω[A⁄R]) :
    tensorKaehlerEquiv R S A B (b ⊗ₜ ω) = b • map R S A B ω := by
  suffices h : (tensorKaehlerEquiv R S A B).toLinearMap.restrictScalars A ∘ₗ
      TensorProduct.mk A B Ω[A⁄R] 1 = map R S A B by
    have hb : b ⊗ₜ[A] ω = b • ((1 : B) ⊗ₜ[A] ω) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hb, LinearEquiv.map_smul]
    exact congrArg (b • ·) (LinearMap.congr_fun h ω)
  ext a
  simp

/-- For a base change `B = S ⊗[R] A`, the inverse of
`KaehlerDifferential.tensorKaehlerEquiv : B ⊗[A] Ω[A⁄R] ≃ Ω[B⁄S]` sends the image of `ω` under
`KaehlerDifferential.map R S A B` back to `1 ⊗ ω`. -/
@[simp]
theorem tensorKaehlerEquiv_symm_map (ω : Ω[A⁄R]) :
    (tensorKaehlerEquiv R S A B).symm (map R S A B ω) = 1 ⊗ₜ ω :=
  (LinearEquiv.symm_apply_eq _).2 (by simp)

variable (R S A B) in
/-- For a base change `B = S ⊗[R] A`, the map `KaehlerDifferential.map R S A B : Ω[A⁄R] → Ω[B⁄S]`
exhibits `Ω[B⁄S]` as the base change of `Ω[A⁄R]` along `A → B`. Compare
`KaehlerDifferential.isBaseChange`, the base change along `R → S`. -/
theorem isBaseChange_map : IsBaseChange B (map R S A B) :=
  .of_equiv (tensorKaehlerEquiv R S A B) fun ω => by rw [tensorKaehlerEquiv_tmul, one_smul]

end Pushout

/-- The map `Ω[A⁄k] → Ω[B⁄k]` exhibits `Ω[B⁄k]` as the base change of `Ω[A⁄k]` along `A → B` exactly
when `B ⊗[A] Ω[A⁄k] → Ω[B⁄k]` is bijective. -/
theorem isBaseChange_map_iff_bijective_mapBaseChange {k A B : Type*} [CommRing k] [CommRing A]
    [CommRing B] [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B] :
    IsBaseChange B (map k k A B) ↔ Function.Bijective (mapBaseChange k A B) := by
  refine ⟨fun h ↦ ?_, fun h ↦ .of_equiv (.ofBijective _ h) (by simp)⟩
  have e : h.equiv.toLinearMap = mapBaseChange k A B :=
    TauCeti.kaehlerBaseChange_linearMap_ext fun a ↦ by simp [IsBaseChange.equiv_tmul]
  rw [← e]
  exact h.equiv.bijective

open TensorProduct in
/-- In a tower `k → R → S` with `S` formally smooth over `R`, the base-change map
`S ⊗[R] Ω[R⁄k] → Ω[S⁄k]` admits an `S`-linear retraction. -/
theorem exists_retraction_mapBaseChange
    (k R S : Type*) [CommRing k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
    [Algebra.FormallySmooth R S] :
    ∃ ρ : Ω[S⁄k] →ₗ[S] S ⊗[R] Ω[R⁄k],
      ρ ∘ₗ KaehlerDifferential.mapBaseChange k R S = LinearMap.id := by
  have hexact := KaehlerDifferential.exact_mapBaseChange_map k R S
  have hinj := TauCeti.injective_mapBaseChange_of_subsingleton_h1Cotangent k R S
  have hsurj := KaehlerDifferential.map_surjective k R S
  exact ((hexact.split_tfae hinj hsurj).out 1 2).mp
    (Module.projective_lifting_property (KaehlerDifferential.map k R S S) LinearMap.id hsurj)

end KaehlerDifferential

namespace TauCeti

open _root_.KaehlerDifferential TensorProduct

/-- **Differentials of a field unramified over a polynomial ring.** If a field `L` over a ring `K`
is a formally unramified algebra over the polynomial ring `K[X_i]`, then `Ω[L⁄K]` is spanned by the
images of the `d X_i`, so its dimension is at most the number of variables. -/
theorem finrank_kaehlerDifferential_le_of_formallyUnramified_mvPolynomial {σ K L : Type*}
    [Finite σ] [CommRing K] [Field L] [Algebra K L] [Algebra (MvPolynomial σ K) L]
    [IsScalarTower K (MvPolynomial σ K) L] [Algebra.FormallyUnramified (MvPolynomial σ K) L] :
    Module.finrank L Ω[L⁄K] ≤ Nat.card σ := by
  have hsurj := mapBaseChange_surjective_of_formallyUnramified K (MvPolynomial σ K) L
  have b := (mvPolynomialBasis K σ).baseChange L
  have : Module.Finite L (L ⊗[MvPolynomial σ K] Ω[MvPolynomial σ K⁄K]) := .of_basis b
  calc Module.finrank L Ω[L⁄K]
      ≤ Module.finrank L (L ⊗[MvPolynomial σ K] Ω[MvPolynomial σ K⁄K]) :=
        LinearMap.finrank_le_finrank_of_surjective hsurj
    _ = Nat.card σ := by rw [Module.finrank_eq_nat_card_basis b]

end TauCeti

namespace TauCeti.KaehlerDifferential

open _root_.KaehlerDifferential TensorProduct

/-- If `B` is formally unramified over `S` and the differentials of the elements of `s` span
`Ω[S⁄A]`, then the differentials of their images in `B` span `Ω[B⁄A]`. -/
theorem span_image_D_algebraMap_eq_top_of_span_image_D_eq_top {A S B : Type*}
    [CommRing A] [CommRing S] [CommRing B] [Algebra A S] [Algebra A B] [Algebra S B]
    [IsScalarTower A S B] [Algebra.FormallyUnramified S B] {s : Set S}
    (hs : Submodule.span S (D A S '' s) = ⊤) :
    Submodule.span B ((fun x ↦ D A B (algebraMap S B x)) '' s) = ⊤ := by
  have h := TauCeti.range_mapBaseChange_eq_span_image A S B hs
  rw [LinearMap.range_eq_top.mpr (mapBaseChange_surjective_of_formallyUnramified A S B)] at h
  simpa only [Set.image_image, map_D] using h.symm

/-- If `B` is formally unramified over `S`, the differentials of the images of any family of
`A`-algebra generators of `S` span `Ω[B⁄A]`. -/
theorem span_image_D_algebraMap_eq_top_of_adjoin_eq_top {A S B : Type*}
    [CommRing A] [CommRing S] [CommRing B] [Algebra A S] [Algebra A B] [Algebra S B]
    [IsScalarTower A S B] [Algebra.FormallyUnramified S B] {s : Set S}
    (hs : Algebra.adjoin A s = ⊤) :
    Submodule.span B ((fun x ↦ D A B (algebraMap S B x)) '' s) = ⊤ :=
  span_image_D_algebraMap_eq_top_of_span_image_D_eq_top (span_image_D_eq_top_of_adjoin_eq_top hs)

/-- If `B` is formally unramified over `S`, the differentials over `A` of the images of `S`
span `Ω[B⁄A]`. The maps from `A` and `S` to `B` need not form a tower.

Adapted from Claude's `GromovWitten/AlgebraicGeometry/Stacks/EtaleSliceGeneration.lean` at
<https://github.com/Paul-Lez/GromovWitten/commit/f27f369076556f42df6f09bb02cdd802fc0bfa2f>
(Apache 2.0). -/
theorem span_range_D_algebraMap_eq_top_of_formallyUnramified (A S B : Type*)
    [CommRing A] [CommRing S] [CommRing B] [Algebra A B] [Algebra S B]
    [Algebra.FormallyUnramified S B] :
    Submodule.span B (Set.range fun x : S ↦ D A B (algebraMap S B x)) = ⊤ := by
  have hs := span_image_D_algebraMap_eq_top_of_adjoin_eq_top (B := B) (Algebra.adjoin_univ ℤ S)
  rw [Set.image_univ] at hs
  have hm := congrArg (Submodule.map (map ℤ A B B)) hs
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top,
    LinearMap.range_eq_top.mpr (map_surjective ℤ A B)] at hm
  simpa only [Function.comp_def, map_D, Algebra.algebraMap_self_apply] using hm

/-- An `S`-algebra `B` is formally unramified if the differentials over `A` of the images of `S`
span `Ω[B⁄A]`. This is the converse of `span_range_D_algebraMap_eq_top_of_formallyUnramified`, for
maps from `A` and `S` to `B` that form a tower. -/
theorem formallyUnramified_of_span_range_D_algebraMap_eq_top {A S B : Type*}
    [CommRing A] [CommRing S] [CommRing B] [Algebra A S] [Algebra A B] [Algebra S B]
    [IsScalarTower A S B]
    (h : Submodule.span B (Set.range fun x : S ↦ D A B (algebraMap S B x)) = ⊤) :
    Algebra.FormallyUnramified S B := by
  -- The map `Ω[B⁄A] ⟶ Ω[B⁄S]` kills the differentials of the images of `S`.
  have h₀ : map A S B B = 0 := LinearMap.ext_on_range h fun x ↦ by simp
  exact ⟨(TauCeti.subsingleton_kaehlerDifferential_iff_range_mapBaseChange_eq_top A S B).2
    (by rw [range_mapBaseChange, h₀, LinearMap.ker_zero])⟩

/-- If `B` is formally unramified over `A ⊗[R] C`, the differentials over `A` of the images
in `B` of the second factor `C` span `Ω[B⁄A]`.

Adapted from Claude's `GromovWitten/AlgebraicGeometry/Stacks/EtaleSliceGeneration.lean` at
<https://github.com/Paul-Lez/GromovWitten/commit/f27f369076556f42df6f09bb02cdd802fc0bfa2f>
(Apache 2.0). -/
theorem span_range_D_algebraMap_one_tmul_eq_top_of_formallyUnramified (R A C B : Type*)
    [CommSemiring R] [CommRing A] [CommSemiring C] [CommRing B]
    [Algebra R A] [Algebra R C] [Algebra A B] [Algebra (A ⊗[R] C) B]
    [IsScalarTower A (A ⊗[R] C) B] [Algebra.FormallyUnramified (A ⊗[R] C) B] :
    Submodule.span B (Set.range fun c : C ↦ D A B
      (algebraMap (A ⊗[R] C) B ((1 : A) ⊗ₜ[R] c))) = ⊤ := by
  have hadj := Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := A) Set.univ
    (Algebra.adjoin_univ R C)
  rw [Set.image_univ] at hadj
  simpa only [← Set.range_comp, Function.comp_def] using
    span_image_D_algebraMap_eq_top_of_adjoin_eq_top (B := B) hadj

end TauCeti.KaehlerDifferential
