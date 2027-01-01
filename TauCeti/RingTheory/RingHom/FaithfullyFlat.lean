/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.Spectrum.Prime.TensorProduct
public import TauCeti.RingTheory.Spectrum.Prime.Topology

import Mathlib.Algebra.Algebra.Epi
import Mathlib.Algebra.Algebra.Subalgebra.Operations
import Mathlib.RingTheory.Finiteness.FinitePresentationLocal
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.Stability
import Mathlib.Tactic.Algebraize
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.RingHom.Flat
import TauCeti.RingTheory.Flat.Pi
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.RingHom.Flat

/-!
# Faithful flatness of ring homomorphisms

Scalar extension `Algebra.TensorProduct.lTensor` preserves faithful flatness of algebra
homomorphisms, via the pushout identification used by Mathlib's `RingHom.Flat.lTensor`.
A finite family of flat ring homomorphisms `f i : R →+* S i` combines into a faithfully flat ring
homomorphism `RingHom.pi f : R →+* ∀ i, S i` as soon as every maximal ideal of `R` stays proper
under some `f i`. A single flat ring homomorphism is faithfully flat as soon as every maximal
ideal is contracted from a prime of the target. For a flat algebra whose spectral image has
complement `V(I)`, faithful flatness after base change is equivalent to the extension of `I`
being the unit ideal.
Faithful flatness of `f : A →+* B` is also detected on finitely generated pieces: it suffices
that any finitely many elements of `A` and of `B` lie in subrings `A' ⊆ A` and `B' ⊆ B` with
`f(A') ⊆ B'` and `A' → B'` faithfully flat. This reduces faithful flatness of a filtered union to
faithful flatness of its finite-type stages.

## Main results

* `Ideal.faithfullyFlat_baseChange_iff_map_eq_top`: the spectral-complement criterion for
  faithful flatness after base change.
* `RingHom.FaithfullyFlat.comp`: composition preserves faithful flatness across universes.
* `RingHom.FaithfullyFlat.range`: the target of a faithfully flat algebra homomorphism is faithfully
  flat over the range.
* `RingHom.FaithfullyFlat.of_flat_of_comap_comp_surjective`: a flat first factor is faithfully
  flat if the composite is surjective on prime spectra.
* `RingHom.FaithfullyFlat.of_flat_of_comp_eq_id`: a flat ring homomorphism with a retraction is
  faithfully flat.
* `RingHom.FaithfullyFlat.lTensor`: scalar extension preserves faithful flatness.
* `RingHom.FaithfullyFlat.tensorProductMap`: tensor products preserve faithful flatness.
* `RingHom.FaithfullyFlat.pi_of_exists_map_ne_top`: the criterion above.
* `TauCeti.faithfullyFlat_pi_iff_module`: faithful flatness of `RingHom.pi` is faithful
  flatness of the product module.
* `TauCeti.faithfullyFlat_pi_iff`: a map into a finite product is faithfully flat iff its
  components are flat and every prime lies under a prime of some factor.
* `TauCeti.faithfullyFlat_pi_finset_iff`, `TauCeti.faithfullyFlat_pi_iff_exists_finset`: the same
  criterion for a finite subfamily, and its comparison with the full family.
* `TauCeti.faithfullyFlat_pi_iff_of_unique`: the criterion for a family with one member.
* `TauCeti.faithfullyFlat_pi_comp_iff_of_surjective`: reindexing the factors along a surjection.
* `RingHom.FaithfullyFlat.pi_algebraMap_localizationAway`: in particular, the product of the
  localizations away from finitely many elements generating the unit ideal is faithfully flat.
* `TauCeti.exists_finset_faithfullyFlat_pi_localizationAway`: a property of elements of `R` which
  holds, for every maximal ideal `m`, for some `s ∉ m` holds on a finite set `t` for which
  `∏ s ∈ t, R[1/s]` is faithfully flat.
* `RingHom.FaithfullyFlat.of_flat_of_forall_isMaximal_mem_range_comap`: a flat ring homomorphism
  whose prime-spectrum map hits every maximal ideal is faithfully flat.
* `RingHom.FaithfullyFlat.isLocalizationAway_lift`: a flat ring homomorphism whose image on prime
  spectra is the basic open set `D(a)` is faithfully flat over the localization at `a`.
* `AlgHom.faithfullyFlat_range_of_flat_of_isClosed`: a flat algebra map with closed image
  on prime spectra is faithfully flat over its range.
* `RingHom.FaithfullyFlat.of_forall_finite_exists_restrict`: faithful flatness is detected on
  subrings containing any prescribed finite sets, by `RingHom.Flat.of_forall_finite_exists_restrict`
  and a finite equation `1 = ∑ cᵢ f(mᵢ)` for a maximal ideal `m`.
* `RingHom.FaithfullyFlat.of_basis_mul`: an algebra homomorphism `φ : A →ₐ[R] B` is faithfully
  flat if the products `v k * φ (b i)` of a nonempty family `v` in `B` with a basis `b` of `A`
  form a basis of `B` over `R`.
-/

public section

open scoped TensorProduct

namespace Ideal

/-- If the complement of the spectral image of a flat algebra is `V(I)`, its base change is
faithfully flat exactly when the extension of `I` is the unit ideal. -/
theorem faithfullyFlat_baseChange_iff_map_eq_top
    {A S T : Type*} [CommRing A] [CommRing S] [CommRing T]
    [Algebra A S] [Algebra A T] [Module.Flat A S] (I : Ideal A)
    (hI : (Set.range (PrimeSpectrum.comap (algebraMap A S)))ᶜ =
      PrimeSpectrum.zeroLocus (I : Set A)) :
    Module.FaithfullyFlat T (T ⊗[A] S) ↔ I.map (algebraMap A T) = ⊤ := by
  rw [← RingHom.faithfullyFlat_algebraMap_iff,
    RingHom.FaithfullyFlat.iff_flat_and_comap_surjective]
  have hflat : (algebraMap T (T ⊗[A] S)).Flat :=
    RingHom.flat_algebraMap_iff.mpr inferInstance
  simp only [hflat, true_and, ← Set.range_eq_univ,
    PrimeSpectrum.range_comap_algebraMap_tensorProduct]
  rw [← Set.compl_empty_iff, ← Set.preimage_compl, hI,
    PrimeSpectrum.preimage_comap_zeroLocus, ← PrimeSpectrum.zeroLocus_span,
    ← Ideal.map_span, Ideal.span_eq, PrimeSpectrum.zeroLocus_empty_iff_eq_top]

end Ideal

namespace RingHom.FaithfullyFlat

/-- The composite of faithfully flat ring homomorphisms is faithfully flat, even when the
three rings live in different universes. -/
theorem comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    {f : R →+* S} {g : S →+* T} (hf : f.FaithfullyFlat) (hg : g.FaithfullyFlat) :
    (g.comp f).FaithfullyFlat := by
  refine iff_flat_and_comap_surjective.mpr ⟨hf.flat.comp hg.flat, ?_⟩
  exact (iff_flat_and_comap_surjective.mp hf).2.comp
    (iff_flat_and_comap_surjective.mp hg).2

/-- If an algebra homomorphism `f` is faithfully flat, then its target is a faithfully flat module
over the subalgebra `f.range`. -/
theorem range {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    {f : A →ₐ[R] B} (hf : (f : A →+* B).FaithfullyFlat) : Module.FaithfullyFlat f.range B := by
  let e := AlgEquiv.ofInjective f hf.injective
  have h : algebraMap f.range B = (f : A →+* B).comp (e.symm : f.range →+* A) := by
    refine RingHom.ext fun x ↦ ?_
    obtain ⟨a, rfl⟩ := e.surjective x
    simp only [Subalgebra.algebraMap_apply, RingHom.comp_apply]
    exact (congrArg f (e.symm_apply_apply a)).symm
  rw [← faithfullyFlat_algebraMap_iff, h]
  exact .comp (.of_bijective e.symm.bijective) hf

/-- A flat ring homomorphism `f` is faithfully flat if it admits a composite `g.comp f`
that is surjective on prime spectra. -/
theorem of_flat_of_comap_comp_surjective {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    {f : R →+* S} {g : S →+* T} (hf : f.Flat)
    (h : Function.Surjective (PrimeSpectrum.comap (g.comp f))) : f.FaithfullyFlat := by
  rw [PrimeSpectrum.comap_comp] at h
  exact iff_flat_and_comap_surjective.mpr ⟨hf, h.of_comp⟩

/-- **A flat ring homomorphism with a retraction is faithfully flat**: if `g.comp f = id`, then
`g.comp f` is surjective on prime spectra. -/
theorem of_flat_of_comp_eq_id {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S}
    {g : S →+* R} (hf : f.Flat) (hg : g.comp f = RingHom.id R) : f.FaithfullyFlat :=
  of_flat_of_comap_comp_surjective hf (by
    rw [hg, PrimeSpectrum.comap_id]
    exact Function.surjective_id)

section lTensor

variable {R S : Type*} (A : Type*) {B D : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  [CommRing A] [Algebra R A] [Algebra S A] [IsScalarTower R S A] [CommRing B] [Algebra R B]
  [CommRing D] [Algebra R D]

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Tensoring an algebra homomorphism with an algebra preserves faithful flatness. -/
theorem lTensor {f : B →ₐ[R] D} (hf : f.FaithfullyFlat) :
    (Algebra.TensorProduct.lTensor (S := S) A f).FaithfullyFlat := by
  algebraize [f.toRingHom, (Algebra.TensorProduct.lTensor (S := A) A f).toRingHom]
  let e : A ⊗[R] D ≃ₐ[A ⊗[R] B] (A ⊗[R] B) ⊗[B] D :=
    .ofCommutes (Algebra.IsPushout.cancelBaseChangeAlg _ _ _ _ _).symm.toRingEquiv fun x ↦
      congr($(Algebra.IsPushout.cancelBaseChange_symm_comp_lTensor R B D A) x)
  exact Module.FaithfullyFlat.of_linearEquiv _ _ e.toLinearEquiv

variable {A} in
/-- A tensor product of faithfully flat homomorphisms of algebras is faithfully flat. As in
`RingHom.Flat.tensorProductMap`, the left factor may be linear over an `R`-algebra `S`. -/
theorem tensorProductMap {C : Type*} [CommRing C] [Algebra R C] [Algebra S C] [IsScalarTower R S C]
    {f : A →ₐ[S] C} {g : B →ₐ[R] D} (hf : f.FaithfullyFlat) (hg : g.FaithfullyFlat) :
    (Algebra.TensorProduct.map f g).FaithfullyFlat := by
  have heq : (Algebra.TensorProduct.map f g).toRingHom =
      (Algebra.TensorProduct.comm R D C).toRingHom.comp
        ((Algebra.TensorProduct.lTensor (S := R) D (f.restrictScalars R)).toRingHom.comp
          ((Algebra.TensorProduct.comm R A D).toRingHom.comp
            (Algebra.TensorProduct.lTensor (S := R) A g).toRingHom)) := by
    ext <;> simp
  have hA : (Algebra.TensorProduct.comm R A D).toRingHom.FaithfullyFlat :=
    .of_bijective (Algebra.TensorProduct.comm R A D).bijective
  have hC : (Algebra.TensorProduct.comm R D C).toRingHom.FaithfullyFlat :=
    .of_bijective (Algebra.TensorProduct.comm R D C).bijective
  rw [heq]
  exact comp (comp (comp (lTensor (S := R) A hg) hA) (lTensor (S := R) D hf)) hC

end lTensor

/-- **A flat ring homomorphism is faithfully flat as soon as every maximal ideal is contracted from
a prime of the target.** Compared with `RingHom.FaithfullyFlat.iff_flat_and_comap_surjective`, the
map `PrimeSpectrum.comap f` only has to hit the closed points. -/
theorem of_flat_of_forall_isMaximal_mem_range_comap {R S : Type*} [CommRing R] [CommRing S]
    {f : R →+* S} (hf : f.Flat)
    (h : ∀ (m : Ideal R) (hm : m.IsMaximal), ⟨m, hm.isPrime⟩ ∈ Set.range (PrimeSpectrum.comap f)) :
    f.FaithfullyFlat := by
  algebraize [f]
  rw [← RingHom.algebraMap_toAlgebra f, RingHom.faithfullyFlat_algebraMap_iff]
  refine ⟨fun m hm ↦ ?_⟩
  obtain ⟨q, hq⟩ := h m hm
  have hmq : m = q.asIdeal.comap (algebraMap R S) := congrArg PrimeSpectrum.asIdeal hq.symm
  -- so `m S ⊆ q ≠ S`, as in Mathlib's `Module.FaithfullyFlat.of_comap_surjective`
  rw [Ideal.smul_top_eq_map, hmq]
  exact (Submodule.restrictScalars_eq_top_iff _ _ _).ne.mpr
    fun htop ↦ q.isPrime.ne_top <| top_le_iff.mp <| htop ▸ Ideal.map_comap_le

/-- **A flat ring homomorphism is faithfully flat over its image if the image is a basic open set.**
Let the image of `f : R →+* S` on prime spectra be `D(a)`, and let `B` be the localization of `R`
at `a`. Then `f a` is a unit, and the induced homomorphism `B →+* S` is faithfully flat. -/
theorem isLocalizationAway_lift {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : f.Flat) {a : R}
    (ha : Set.range (PrimeSpectrum.comap f) = PrimeSpectrum.basicOpen a)
    (B : Type*) [CommRing B] [Algebra R B] [IsLocalization.Away a B] :
    (IsLocalization.Away.lift (S := B) a
      ((PrimeSpectrum.range_comap_subset_basicOpen_iff f a).1 ha.subset)).FaithfullyFlat := by
  have hu := (PrimeSpectrum.range_comap_subset_basicOpen_iff f a).1 ha.subset
  have hc : (IsLocalization.Away.lift (S := B) a hu).comp (algebraMap R B) = f :=
    IsLocalization.Away.lift_comp a hu
  refine iff_flat_and_comap_surjective.2 ⟨
    (RingHom.flat_comp_algebraMap_iff_of_isLocalization (.powers a)).1 (by rwa [hc]), fun p ↦ ?_⟩
  obtain ⟨q, hq⟩ : PrimeSpectrum.comap (algebraMap R B) p ∈ Set.range (PrimeSpectrum.comap f) := by
    rw [ha, ← PrimeSpectrum.localization_away_comap_range B a]
    exact ⟨p, rfl⟩
  refine ⟨q, PrimeSpectrum.localization_comap_injective B (.powers a) ?_⟩
  rw [← PrimeSpectrum.comap_comp_apply, hc, hq]

/-- **A finite product of flat ring homomorphisms is faithfully flat as soon as no maximal ideal
becomes the unit ideal under every factor.** No single `f i` need be faithfully flat: each maximal
ideal `m` of `R` only has to stay proper under *some* `f i`, and which one may depend on `m`. Since
`m` is maximal, `m.map (f i) ≠ ⊤` holds exactly when some prime of `S i` lies over `m`.

This is `Module.FaithfullyFlat.pi_of_exists_submodule_ne_top` for the `R`-algebra structures
induced by the `f i`, with its condition `m • ⊤ ≠ ⊤` rephrased as `m.map (f i) ≠ ⊤`. The finiteness
of `ι` cannot be dropped: an infinite product of flat modules need not be flat. -/
theorem pi_of_exists_map_ne_top {R ι : Type*} [CommRing R] [_root_.Finite ι] {S : ι → Type*}
    [∀ i, CommRing (S i)] {f : ∀ i, R →+* S i} (hf : ∀ i, (f i).Flat)
    (h : ∀ m : Ideal R, m.IsMaximal → ∃ i, m.map (f i) ≠ ⊤) : (RingHom.pi f).FaithfullyFlat := by
  let _ : ∀ i, Algebra R (S i) := fun i ↦ (f i).toAlgebra
  have _ : ∀ i, Module.Flat R (S i) := hf
  -- `RingHom.FaithfullyFlat` of `RingHom.pi` unfolds to `Module.FaithfullyFlat` of the product
  change Module.FaithfullyFlat R (∀ i, S i)
  refine Module.FaithfullyFlat.pi_of_exists_submodule_ne_top fun m hm ↦ (h m hm).imp fun i hi ↦ ?_
  rwa [Ideal.smul_top_eq_map, Ne, Submodule.restrictScalars_eq_top_iff]

/-- **A finite Zariski cover is faithfully flat.** If finitely many elements `f i` generate the
unit ideal of `R`, the ring homomorphism `R →+* ∏ i, R[1/f i]` is faithfully flat. -/
theorem pi_algebraMap_localizationAway {R ι : Type*} [CommRing R] [_root_.Finite ι] (f : ι → R)
    (hf : Ideal.span (Set.range f) = ⊤) :
    (RingHom.pi fun i ↦ algebraMap R (Localization.Away (f i))).FaithfullyFlat := by
  refine pi_of_exists_map_ne_top (fun i ↦ RingHom.flat_algebraMap_iff.2 inferInstance)
    fun m hm ↦ ?_
  obtain ⟨i, hi⟩ : ∃ i, f i ∉ m := by
    by_contra! h
    exact hm.ne_top (top_le_iff.1 (hf ▸ Ideal.span_le.2 (Set.range_subset_iff.2 h)))
  have := hm.isPrime
  exact ⟨i, (IsLocalization.map_algebraMap_ne_top_iff_disjoint (Submonoid.powers (f i))
    (Localization.Away (f i)) m).2
    ((Ideal.disjoint_powers_iff_notMem_of_isPrime _).2 hi)⟩

/-- **Faithful flatness is detected on finitely generated pieces.** Let `f : A →+* B` be a ring
homomorphism such that any finite subsets `s ⊆ A` and `t ⊆ B` lie in subrings `A' ⊇ s` and
`B' ⊇ t` with `f(A') ⊆ B'` and the restriction `A' →+* B'` faithfully flat. Then `f` is faithfully
flat. For instance, `B` may be a filtered union of faithfully flat algebras over a filtered union
of subrings of `A`. -/
theorem of_forall_finite_exists_restrict {A B σA σB : Type*} [CommRing A] [CommRing B]
    [SetLike σA A] [SubringClass σA A] [SetLike σB B] [SubringClass σB B] {f : A →+* B}
    (h : ∀ s : Set A, s.Finite → ∀ t : Set B, t.Finite → ∃ (A' : σA) (B' : σB)
      (hf : ∀ x ∈ A', f x ∈ B'), s ⊆ A' ∧ t ⊆ B' ∧ (f.restrict A' B' hf).FaithfullyFlat) :
    f.FaithfullyFlat := by
  have hflat : f.Flat := Flat.of_forall_finite_exists_restrict fun s hs t ht ↦ by
    obtain ⟨A', B', hAB, hs', ht', hff⟩ := h s hs t ht
    exact ⟨A', B', hAB, hs', ht', hff.flat⟩
  algebraize [f]
  rw [← RingHom.algebraMap_toAlgebra f, RingHom.faithfullyFlat_algebraMap_iff]
  refine ⟨fun m hm ↦ ?_⟩
  -- Suppose `1 ∈ m.map f`, that is, `1 = ∑ cᵢ f(aᵢ)` in `B` for a finite set of `aᵢ ∈ m`.
  rw [Ideal.smul_top_eq_map, Ne, Submodule.restrictScalars_eq_top_iff, Ideal.eq_top_iff_one,
    Ideal.mem_map_iff_exists_sum_mul_map]
  rintro ⟨a, ha, c, hcg⟩
  -- The same equation holds in a faithfully flat stage `A' → B'`, where `m ∩ A'` is proper.
  obtain ⟨A', B', hAB, hs, ht, hff⟩ := h _ a.finite_toSet _ (Set.finite_range c)
  let I : Ideal A' := m.comap (SubringClass.subtype A')
  have hI : I ≠ ⊤ := fun hI ↦ hm.ne_top <| (Ideal.eq_top_iff_one _).mpr <| by
    simpa [I] using (Ideal.eq_top_iff_one I).mp hI
  -- A prime `Q` of `B'` lies over a maximal ideal containing `m ∩ A'`, so `Q` contains `1`.
  obtain ⟨M, hM, hIM⟩ := I.exists_le_maximal hI
  obtain ⟨Q, hQ⟩ := (iff_flat_and_comap_surjective.mp hff).2 ⟨M, hM.isPrime⟩
  have hmem (i : a) : f.restrict A' B' hAB ⟨i, hs i.property⟩ ∈ Q.asIdeal := by
    rw [← Ideal.mem_comap, ← PrimeSpectrum.comap_asIdeal, hQ]
    exact hIM (by simpa [I] using ha i.property)
  have h1 : (1 : B') = ∑ i : a, (⟨c i, ht ⟨i, rfl⟩⟩ : B') *
      f.restrict A' B' hAB ⟨i, hs i.property⟩ :=
    Subtype.ext (by simpa [RingHom.algebraMap_toAlgebra] using hcg.symm)
  exact Q.isPrime.ne_top <| (Ideal.eq_top_iff_one _).mpr <|
    h1 ▸ Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (hmem i)

/-- Let `φ : A →ₐ[R] B` be a homomorphism of `R`-algebras, `b` a basis of `A` over `R` and `v` a
nonempty family in `B`. If the products `v k * φ (b i)` form a basis of `B` over `R`, then `φ` is
faithfully flat: `v` is a basis of `B` over `A` through `φ`. -/
theorem of_basis_mul {R A B ι κ : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] [Nonempty κ] (φ : A →ₐ[R] B) (b : Module.Basis ι R A) (v : κ → B)
    (β : Module.Basis (ι × κ) R B) (hβ : ∀ i k, β (i, k) = v k * φ (b i)) :
    φ.toRingHom.FaithfullyFlat := by
  algebraize [φ.toRingHom]
  have : IsScalarTower R A B := .of_algebraMap_eq fun r ↦ (φ.commutes r).symm
  -- As an `R`-linear map, `Finsupp.linearCombination A v` sends the basis of `κ →₀ A` built from
  -- `b` to the basis `β`, so it is an isomorphism.
  let P : Module.Basis (Σ _ : κ, ι) R (κ →₀ A) := Finsupp.basis fun _ ↦ b
  have hΨ : (Finsupp.linearCombination A v).restrictScalars R =
      (P.equiv β ((Equiv.sigmaEquivProd κ ι).trans (Equiv.prodComm κ ι))).toLinearMap :=
    P.ext fun ⟨k, i⟩ ↦ by
      rw [LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply]
      simp [P, hβ, Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_comm]
  have hbij : Function.Bijective (Finsupp.linearCombination A v) := by
    rw [← LinearMap.coe_restrictScalars R, hΨ]
    exact LinearEquiv.bijective _
  exact .of_linearEquiv _ _ (LinearEquiv.ofBijective _ hbij).symm

end RingHom.FaithfullyFlat

namespace TauCeti

/-- **From maximal ideals to a finite Zariski cover.** If for every maximal ideal `m` of `R` some
`s ∉ m` satisfies `P`, there is a finite set `t` of elements satisfying `P` for which the product of
the localizations `R[1/s]`, `s ∈ t`, is faithfully flat over `R`. -/
theorem exists_finset_faithfullyFlat_pi_localizationAway {R : Type*} [CommRing R] {P : R → Prop}
    (h : ∀ m : Ideal R, m.IsMaximal → ∃ s ∉ m, P s) :
    ∃ t : Finset R, (∀ s ∈ t, P s) ∧
      Module.FaithfullyFlat R (∀ s : t, Localization.Away (s : R)) := by
  have hP : Ideal.span {s | P s} = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨s, hsm, hs⟩ := h m hm
    exact hsm (hle (Ideal.subset_span hs))
  obtain ⟨t, htP, ht⟩ := (Ideal.span_eq_top_iff_finite _).mp hP
  refine ⟨t, fun s hs ↦ htP hs, ?_⟩
  rw [← RingHom.faithfullyFlat_algebraMap_iff]
  exact RingHom.FaithfullyFlat.pi_algebraMap_localizationAway _ (by simpa using ht)

/-- For the algebra structures induced by the components `f i`, faithful flatness of
`RingHom.pi f : A →+* ∏ Bᵢ` is faithful flatness of the product module `∏ Bᵢ`: the algebra
structure induced by `RingHom.pi f` is the product algebra structure. -/
theorem faithfullyFlat_pi_iff_module {ι : Type*} {A : Type*} {B : ι → Type*} [CommRing A]
    [∀ i, CommRing (B i)] (f : ∀ i, A →+* B i) :
    letI (i : ι) : Algebra A (B i) := (f i).toAlgebra
    (RingHom.pi f).FaithfullyFlat ↔ Module.FaithfullyFlat A (∀ i, B i) :=
  Iff.rfl

end TauCeti

namespace TauCeti

/-- **Faithful flatness of a map into a finite product.** `A → ∏ Bᵢ` is faithfully flat iff every
component `A → Bᵢ` is flat and every prime of `A` lies under a prime of some `Bᵢ`. The finiteness
of `ι` cannot be dropped from the forward direction: the primes of an infinite product are not all
pulled back from the factors (`PrimeSpectrum.sigmaToPi_not_surjective_of_infinite`). -/
theorem faithfullyFlat_pi_iff {ι : Type*} [_root_.Finite ι] {A : Type*} {B : ι → Type*}
    [CommRing A] [∀ i, CommRing (B i)] (f : ∀ i, A →+* B i) :
    (RingHom.pi f).FaithfullyFlat ↔ (∀ i, (f i).Flat) ∧
      ∀ p : PrimeSpectrum A, ∃ i, ∃ q : PrimeSpectrum (B i), q.comap (f i) = p := by
  refine ⟨fun hf ↦ ⟨hf.flat.of_pi, fun p ↦ ?_⟩, fun ⟨hflat, h⟩ ↦
    RingHom.FaithfullyFlat.pi_of_exists_map_ne_top hflat fun m hm ↦ ?_⟩
  · have hp : p ∈ Set.range (PrimeSpectrum.comap (RingHom.pi f)) :=
      (_root_.RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp hf).2 p
    rw [← PrimeSpectrum.iUnion_range_comap_comp_evalRingHom, Set.mem_iUnion] at hp
    obtain ⟨i, q, rfl⟩ := hp
    -- The projection of `RingHom.pi f` to the factor `Bᵢ` is `f i`.
    exact ⟨i, q, rfl⟩
  · -- A prime `q` of `Bᵢ` over `m` contains `m.map (f i)`, which is therefore proper.
    obtain ⟨i, q, hq⟩ := h ⟨m, hm.isPrime⟩
    refine ⟨i, ne_top_of_le_ne_top q.isPrime.ne_top (Ideal.map_le_iff_le_comap.mpr ?_)⟩
    exact (congrArg PrimeSpectrum.asIdeal hq).ge

/-- For a family with exactly one member, `RingHom.pi f` is faithfully flat iff that member is. -/
theorem faithfullyFlat_pi_iff_of_unique {ι : Type*} [Unique ι] {A : Type*} {B : ι → Type*}
    [CommRing A] [∀ i, CommRing (B i)] (f : ∀ i, A →+* B i) :
    (RingHom.pi f).FaithfullyFlat ↔ (f default).FaithfullyFlat := by
  rw [faithfullyFlat_pi_iff, RingHom.FaithfullyFlat.iff_flat_and_comap_surjective]
  simp only [Unique.forall_iff, Unique.exists_iff, Function.Surjective]

/-- For a finite subfamily `s` of a family of ring homomorphisms `f i : A →+* B i`, the map
`A → ∏ i ∈ s, B i` is faithfully flat iff the `f i` with `i ∈ s` are flat and every prime of `A`
lies under a prime of some `B i` with `i ∈ s`. -/
theorem faithfullyFlat_pi_finset_iff {ι : Type*} {A : Type*} {B : ι → Type*}
    [CommRing A] [∀ i, CommRing (B i)] (f : ∀ i, A →+* B i) (s : Finset ι) :
    (RingHom.pi fun i : s ↦ f i).FaithfullyFlat ↔ (∀ i ∈ s, (f i).Flat) ∧
      ∀ p : PrimeSpectrum A, ∃ i ∈ s, ∃ q : PrimeSpectrum (B i), q.comap (f i) = p :=
  (faithfullyFlat_pi_iff _).trans <| and_congr Subtype.forall <| forall_congr' fun _ ↦
    ⟨fun ⟨i, h⟩ ↦ ⟨i, i.property, h⟩, fun ⟨i, hi, h⟩ ↦ ⟨⟨i, hi⟩, h⟩⟩

/-- A map `A → ∏ i, B i` into a finite product is faithfully flat iff all its components are flat
and `A → ∏ i ∈ s, B i` is faithfully flat for some subfamily `s`. -/
theorem faithfullyFlat_pi_iff_exists_finset {ι : Type*} [_root_.Finite ι] {A : Type*}
    {B : ι → Type*} [CommRing A] [∀ i, CommRing (B i)] (f : ∀ i, A →+* B i) :
    (RingHom.pi f).FaithfullyFlat ↔ (∀ i, (f i).Flat) ∧
      ∃ s : Finset ι, (RingHom.pi fun i : s ↦ f i).FaithfullyFlat := by
  have := Fintype.ofFinite ι
  rw [faithfullyFlat_pi_iff]
  refine and_congr_right fun h ↦ ⟨fun h' ↦ ⟨Finset.univ, ?_⟩, fun ⟨s, hs⟩ p ↦ ?_⟩
  · exact (faithfullyFlat_pi_finset_iff f _).mpr ⟨fun i _ ↦ h i, by simpa using h'⟩
  · exact (((faithfullyFlat_pi_finset_iff f s).mp hs).2 p).imp fun _ ↦ And.right

/-- Faithful flatness of a map into a finite product does not change when the factors are reindexed,
possibly with repetitions, along a surjection `e`. -/
theorem faithfullyFlat_pi_comp_iff_of_surjective {ι κ : Type*} [_root_.Finite κ] {A : Type*}
    {B : ι → Type*} [CommRing A] [∀ i, CommRing (B i)] {e : κ → ι} (he : Function.Surjective e)
    (f : ∀ i, A →+* B i) :
    (RingHom.pi fun k ↦ f (e k)).FaithfullyFlat ↔ (RingHom.pi f).FaithfullyFlat := by
  have := Finite.of_surjective e he
  simp only [faithfullyFlat_pi_iff, he.forall, he.exists]

end TauCeti


namespace AlgHom

/-- If an algebra map is flat and its image on prime spectra is closed, the target
is faithfully flat over the range of the map. -/
public theorem faithfullyFlat_range_of_flat_of_isClosed {R A B : Type*}
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (f : A →ₐ[R] B) (hf : f.toRingHom.Flat)
    (hc : IsClosed (Set.range (PrimeSpectrum.comap f.toRingHom))) :
    Module.FaithfullyFlat f.range B := by
  let : Algebra A B := f.toAlgebra
  let : Algebra A f.range := f.rangeRestrict.toAlgebra
  -- The algebra map from the range is the ring map of f.range.val. The two local
  -- algebra structures above use f and its range restriction as their structure maps.
  have hfac : (algebraMap f.range B).comp f.rangeRestrict.toRingHom = f.toRingHom :=
    (AlgHom.comp_toRingHom f.range.val f.rangeRestrict).symm.trans
      (congrArg (fun g : A →ₐ[R] B ↦ g.toRingHom) (AlgHom.val_comp_rangeRestrict f))
  have : IsScalarTower A f.range B := IsScalarTower.of_algebraMap_eq' hfac.symm
  have : Module.Flat A B := hf
  have : Algebra.IsEpi A f.range :=
    Algebra.isEpi_of_surjective_algebraMap A f.range f.rangeRestrict_surjective
  have : Module.Flat f.range B :=
    Module.Flat.of_linearEquiv (TensorProduct.lid' A f.range B).symm
  apply Module.FaithfullyFlat.of_comap_surjective
  intro p
  have hp : PrimeSpectrum.comap f.rangeRestrict.toRingHom p ∈
      Set.range (PrimeSpectrum.comap f.toRingHom) := by
    have hker : RingHom.ker f.rangeRestrict.toRingHom = RingHom.ker f.toRingHom :=
      AlgHom.ker_rangeRestrict f
    rw [← hc.closure_eq, PrimeSpectrum.closure_range_comap, ← hker,
      ← range_comap_of_surjective _ f.rangeRestrict.toRingHom
        f.rangeRestrict_surjective]
    exact Set.mem_range_self p
  obtain ⟨q, hq⟩ := hp
  refine ⟨q, PrimeSpectrum.comap_injective_of_surjective f.rangeRestrict.toRingHom
    f.rangeRestrict_surjective ?_⟩
  rw [← PrimeSpectrum.comap_comp_apply, hfac]
  exact hq

/-- The product of the principal localizations of a finite Zariski cover is a faithfully flat,
finitely presented algebra extension. -/
public theorem faithfullyFlat_finitePresentation_pi_localizationAway
    (R : Type*) {A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (s : Finset A) (hs : Ideal.span (s : Set A) = ⊤) :
    (AlgHom.pi fun c : s ↦ IsScalarTower.toAlgHom R A
      (Localization.Away (c : A))).toRingHom.FaithfullyFlat ∧
    (AlgHom.pi fun c : s ↦ IsScalarTower.toAlgHom R A
      (Localization.Away (c : A))).toRingHom.FinitePresentation := by
  have hφ : (AlgHom.pi fun c : s ↦ IsScalarTower.toAlgHom R A
      (Localization.Away (c : A))).toRingHom =
      RingHom.pi fun c : s ↦ algebraMap A (Localization.Away (c : A)) := by
    ext
    simp
  rw [hφ]
  refine ⟨RingHom.FaithfullyFlat.pi_algebraMap_localizationAway _ ?_, ?_⟩
  · rwa [Subtype.range_coe_subtype, Finset.setOfPred_mem]
  · have (c : s) : Algebra.FinitePresentation A (Localization.Away (c : A)) :=
      IsLocalization.Away.finitePresentation (c : A)
    exact RingHom.finitePresentation_algebraMap.2 inferInstance

end AlgHom
