/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Kaehler.TensorProduct
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.TensorProduct.Finite
public import TauCeti.RingTheory.FittingIdeal.Generators
import Mathlib.RingTheory.Etale.Kaehler
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.RingTheory.Ideal.TensorProduct
import TauCeti.RingTheory.Kaehler.UnramifiedBase

/-!
# Base change of Fitting ideals

For an `R`-algebra `S` and a finite `R`-module `M`, the Fitting ideals of `S ⊗[R] M` are the
extensions of those of `M`: `Fitt_k(S ⊗[R] M) = Fitt_k(M) S`. A surjection from a finite free
module onto `M` base changes to a surjection onto `S ⊗[R] M`. By right exactness of the tensor
product, its kernel is the base change of the original kernel, and the minors of these relations
generate the extension of the ideal of minors of the original relations.

Since localization is a base change (`IsLocalizedModule.isBaseChange`), the Fitting ideals of a
module commute with localization. This is the compatibility needed for the Fitting ideals of a
quasi-coherent module of finite type to glue to a quasi-coherent ideal sheaf; for the sheaf of
relative differentials, this compatibility is used in constructing the intended singular-locus
ideal.

Base change to a field `K` detects the rank of the fibre: `Fitt_k(M)` extends to the zero ideal
of `K` exactly when `K ⊗[R] M` has dimension greater than `k`. For the residue field `κ(p)` of a
prime `p`, this identifies the zero locus of `Fitt_k(M)`: `Fitt_k(M) ⊆ p` exactly when the fibre
`κ(p) ⊗[R] M` has dimension greater than `k`.

The Kähler differentials of a base change are the base change of the Kähler differentials, so
their Fitting ideals, which cut out the singular locus of a relative curve, are compatible with
base change of the ground ring: if `B = S ⊗[R] A`, then `Fitt_k(Ω[B⁄S]) = Fitt_k(Ω[A⁄R]) B`.
They are also carried to each other by an isomorphism of `R`-algebras, and more generally by
compatible ring isomorphisms of the bases and of the algebras.

## Main results

* `IsBaseChange.minorsIdeal_span_image`: the minors ideals of the `S`-span of the image of a
  submodule `N` of a projective module under a base change are the extensions of the
  minors ideals of `N`.
* `Submodule.minorsIdeal_baseChange`: the same for `N.baseChange S`.
* `IsBaseChange.minorsIdeal_range`: the minors ideals of the base change of a linear map into a
  projective module are the extensions of those of the map.
* `TauCeti.fittingIdeal_baseChange`: `Fitt_k(S ⊗[R] M) = Fitt_k(M) S`.
* `IsBaseChange.fittingIdeal_eq_map`: the same for any base change of `M`, in particular for a
  localization of `M`.
* `Ideal.fittingIdeal_map_of_injective`: `Fitt_k(I B) = Fitt_k(I) B` for an ideal `I` of `A` with
  `B ⊗[A] I → B ⊗[A] A` injective.
* `Submonoid.fittingIdeal_localizedModule`: `Fitt_k(S⁻¹M) = S⁻¹ Fitt_k(M)`.
* `TauCeti.fittingIdeal_map_eq_bot_iff_lt_finrank`: `Fitt_k(M) K = 0` for a field `K` exactly
  when `k < dim_K K ⊗[R] M`.
* `TauCeti.fittingIdeal_le_iff_lt_finrank`: `Fitt_k(M) ⊆ p` exactly when
  `k < dim_{κ(p)} κ(p) ⊗[R] M`.
* `TauCeti.fittingIdeal_zero_eq_top_iff`: `Fitt₀(M) = R` exactly when `M = 0`, and
  `TauCeti.fittingIdeal_zero_map_eq_top_iff`: `Fitt₀(M) S = S` exactly when `S ⊗[R] M = 0`.
* `Submodule.minorsIdeal_finrank_eq_top_iff`: a submodule of a finite free module is everything
  exactly when its maximal minors generate the unit ideal.
* `TauCeti.fittingIdeal_zero_ne_bot_iff_isTorsion`: over a domain, `Fitt₀(M) ≠ 0` exactly when
  `M` is torsion.
* `TauCeti.fittingIdeal_kaehlerDifferential_eq_map`: `Fitt_k(Ω[B⁄S]) = Fitt_k(Ω[A⁄R]) B` for
  `B = S ⊗[R] A`.
* `TauCeti.fittingIdeal_kaehlerDifferential_eq_map_algEquiv`: `Fitt_k(Ω[B⁄R]) = e (Fitt_k(Ω[A⁄R]))`
  for an `R`-algebra isomorphism `e : A ≃ₐ[R] B`.
* `RingEquiv.fittingIdeal_kaehlerDifferential_eq_map`:
  `Fitt_k(Ω[B'⁄A']) = e_B (Fitt_k(Ω[B⁄A]))` for ring isomorphisms `e_A : A ≃+* A'` and
  `e_B : B ≃+* B'` compatible with the algebra maps.

## References

* [Stacks Project, Tag 07ZA](https://stacks.math.columbia.edu/tag/07ZA), part (3): Fitting ideals
  commute with base change.
* [Stacks Project, Tag 07ZC](https://stacks.math.columbia.edu/tag/07ZC), for the description of the
  zero locus of `Fitt_k(M)` by the dimensions of the fibres of `M`.
-/

public section

noncomputable section

open LinearMap Module TensorProduct

namespace IsBaseChange

variable {R S F W : Type*} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup F] [Module R F]
  [AddCommGroup W] [Module R W] [Module S W] [IsScalarTower R S W] {j : F →ₗ[R] W}

/-- The free case of `IsBaseChange.minorsIdeal_span_image`. -/
private theorem minorsIdeal_span_image_of_free [Free R F] [Module.Finite R F]
    (hj : IsBaseChange S j)
    (N : Submodule R F) (p : ℕ) :
    (Submodule.span S (j '' N)).minorsIdeal p = (N.minorsIdeal p).map (algebraMap R S) := by
  have hmap (f : Fin p → Dual R F) (v : Fin p → F) :
      (Matrix.of fun i k ↦ hj.toDual (f k) (j (v i))).det =
        algebraMap R S (Matrix.of fun i k ↦ f k (v i)).det := by
    rw [RingHom.map_det]
    congr 1
    ext i k
    simp [toDual_comp_apply]
  refine le_antisymm ?_ (Ideal.map_le_iff_le_comap.2 <| Submodule.minorsIdeal_le_iff.2 ?_)
  · rw [Submodule.minorsIdeal_span, TauCeti.minorsIdealOfSet_def]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨g, w, hw, rfl⟩
    choose v hv hvw using hw
    obtain rfl : w = fun i ↦ j (v i) := funext fun i ↦ (hvw i).symm
    -- The determinant is multilinear in the functionals `g k`, which are `S`-linear combinations
    -- of base changes of functionals on `F` since `Dual S W` is the base change of `Dual R F`.
    let μ : MultilinearMap (RingHom.id S) (fun _ : Fin p ↦ Dual S W) S :=
      (Matrix.detRowAlternating.compLinearMap
        (LinearMap.pi fun i ↦ LinearMap.applyₗ (j (v i)))).toMultilinearMap
    have hμ (g : Fin p → Dual S W) : μ g = (Matrix.of fun i k ↦ g k (j (v i))).det := by
      rw [← Matrix.det_transpose]
      simp only [μ, Matrix.detRowAlternating_compLinearMap_pi_apply,
        LinearMap.applyₗ_apply_apply]
      apply congrArg Matrix.det
      ext i k
      simp only [Matrix.transpose_apply, Matrix.of_apply]
    have hg (k : Fin p) : g k ∈ Submodule.span S (Set.range hj.toDual) :=
      hj.dual.inductionOn (g k) (fun f ↦ Submodule.subset_span ⟨f, rfl⟩)
        (fun s _ h ↦ Submodule.smul_mem _ s h) fun _ _ h₁ h₂ ↦ add_mem h₁ h₂
    rw [SetLike.mem_coe, ← hμ]
    refine Submodule.span_le.2 ?_ (μ.map_mem_span_image_pi (fun _ ↦ Set.range hj.toDual) hg)
    rintro _ ⟨g', hg', rfl⟩
    choose f hf using fun k ↦ hg' k trivial
    obtain rfl : g' = fun k ↦ hj.toDual (f k) := funext fun k ↦ (hf k).symm
    rw [SetLike.mem_coe, hμ, hmap]
    exact Ideal.mem_map_of_mem _ (Submodule.det_mem_minorsIdeal f hv)
  · intro f v hv
    rw [Ideal.mem_comap, ← hmap]
    exact Submodule.det_mem_minorsIdeal _ fun i ↦ Submodule.subset_span ⟨v i, hv i, rfl⟩

/-- Let `j : F → W` exhibit `W` as the base change of a projective `R`-module `F` to `S`.
The minors ideals of the `S`-submodule of `W` spanned by the image of a submodule `N` of `F` are
the extensions to `S` of the minors ideals of `N`. -/
theorem minorsIdeal_span_image [Projective R F] (hj : IsBaseChange S j)
    (N : Submodule R F) (p : ℕ) :
    (Submodule.span S (j '' N)).minorsIdeal p = (N.minorsIdeal p).map (algebraMap R S) := by
  refine le_antisymm ?_ (Ideal.map_le_iff_le_comap.2 <| Submodule.minorsIdeal_le_iff.2 ?_)
  · rw [Submodule.minorsIdeal_span, TauCeti.minorsIdealOfSet_def]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨g, w, hw, rfl⟩
    choose v hv hvw using hw
    obtain rfl : w = fun i ↦ j (v i) := funext fun i ↦ (hvw i).symm
    -- Finitely many vectors `v i` of the projective module `F` factor through a finite free
    -- module: `v i = B (A (v i))`, where `B ∘ A` is an endomorphism of `F` through `Rⁿ`.
    obtain ⟨n, A, B, hBA'⟩ :=
      (Fintype.linearCombination R v).exists_comp_comp_eq_self_of_projective
    have hBA (i : Fin p) : B (A (v i)) = v i := by
      simpa [Fintype.linearCombination_apply_single] using LinearMap.congr_fun hBA' (Pi.single i 1)
    have hj' := TensorProduct.isBaseChange R (Fin n → R) S
    let B' : S ⊗[R] (Fin n → R) →ₗ[S] W := hj'.lift (j ∘ₗ B)
    have hB' (t : Fin n → R) : B' (1 ⊗ₜ t) = j (B t) := hj'.lift_eq _ t
    have hdet : (Matrix.of fun i k ↦ g k (j (v i))).det ∈
        (Submodule.span S (TensorProduct.mk R S (Fin n → R) 1 '' (N.map A))).minorsIdeal p := by
      have hmem (i : Fin p) : (1 : S) ⊗ₜ[R] A (v i) ∈
          Submodule.span S (TensorProduct.mk R S (Fin n → R) 1 '' (N.map A)) :=
        Submodule.subset_span ⟨A (v i), Submodule.mem_map_of_mem (hv i), rfl⟩
      have := Submodule.det_mem_minorsIdeal (fun k ↦ g k ∘ₗ B') hmem
      simpa [hB', hBA] using this
    rw [minorsIdeal_span_image_of_free hj'] at hdet
    exact Ideal.map_mono (Submodule.minorsIdeal_map_le A N p) hdet
  · intro f v hv
    have hmap : (Matrix.of fun i k ↦ hj.toDual (f k) (j (v i))).det =
        algebraMap R S (Matrix.of fun i k ↦ f k (v i)).det := by
      rw [RingHom.map_det]
      congr 1
      ext i k
      simp [toDual_comp_apply]
    rw [Ideal.mem_comap, ← hmap]
    exact Submodule.det_mem_minorsIdeal _ fun i ↦ Submodule.subset_span ⟨v i, hv i, rfl⟩

/-- Let `j : F → W` exhibit `W` as the base change of a projective `R`-module `F` to `S`, and let
`ψ : M' → W` be an `S`-linear map compatible through `i : M → M'` and `j` with an `R`-linear map
`φ : M → F`. If the image of `i` spans `M'` over `S`, in particular if `M'` is the base change of
`M`, then the minors ideals of `ψ` are the extensions to `S` of those of `φ`. -/
theorem minorsIdeal_range [Projective R F] (hj : IsBaseChange S j) {M M' : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module S M'] {i : M → M'}
    (hi : Submodule.span S (Set.range i) = ⊤) {φ : M →ₗ[R] F} {ψ : M' →ₗ[S] W}
    (h : ∀ m, ψ (i m) = j (φ m)) (p : ℕ) :
    (range ψ).minorsIdeal p = ((range φ).minorsIdeal p).map (algebraMap R S) := by
  have hψ : ψ ∘ i = j ∘ φ := funext h
  rw [← hj.minorsIdeal_span_image, range_eq_map, ← hi, Submodule.map_span, ← Set.range_comp, hψ,
    coe_range, ← Set.range_comp]

end IsBaseChange

namespace Submodule

variable {R F : Type*} (S : Type*) [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup F]
  [Module R F]

/-- The minors ideals of the base change of a submodule of a projective module are the
extensions of its minors ideals. -/
@[simp]
theorem minorsIdeal_baseChange [Projective R F] (N : Submodule R F) (p : ℕ) :
    (N.baseChange S).minorsIdeal p = (N.minorsIdeal p).map (algebraMap R S) := by
  rw [baseChange_eq_span, map_coe]
  exact (TensorProduct.isBaseChange R F S).minorsIdeal_span_image N p

end Submodule

namespace TauCeti

variable {R M : Type*} (S : Type*) [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M]
  [Module R M] [Module.Finite R M]

variable (M) in
/-- **Fitting ideals commute with base change**: `Fitt_k(S ⊗[R] M) = Fitt_k(M) S`. -/
@[simp]
theorem fittingIdeal_baseChange (k : ℕ) :
    fittingIdeal S (S ⊗[R] M) k = (fittingIdeal R M k).map (algebraMap R S) := by
  nontriviality S
  have := (algebraMap R S).domain_nontrivial
  obtain ⟨n, φ, hφ⟩ := Module.Finite.exists_fin' R M
  -- By right exactness, `S ⊗ ker φ → S ⊗ Rⁿ → S ⊗ M → 0` is a presentation of `S ⊗ M`, so the
  -- kernel of `φ.baseChange S` is the range `(ker φ).baseChange S` of `S ⊗ ker φ`.
  have hker : ker (φ.baseChange S) = (ker φ).baseChange S :=
    exact_iff.1 (lTensor_exact S φ.exact_subtype_ker_map hφ)
  rw [fittingIdeal_eq_minorsIdeal_ker hφ,
    fittingIdeal_eq_minorsIdeal_ker (baseChange_surjective S hφ), hker, finrank_baseChange,
    Submodule.minorsIdeal_baseChange]

end TauCeti

namespace IsBaseChange

variable {R M M' : Type*} {S : Type*} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M]
  [Module R M] [Module.Finite R M] [AddCommGroup M'] [Module R M'] [Module S M']
  [IsScalarTower R S M'] {g : M →ₗ[R] M'}

open TauCeti in
/-- **Fitting ideals commute with base change**: if `g : M → M'` exhibits `M'` as the base change
of `M` to `S`, then `Fitt_k(M') = Fitt_k(M) S`. This applies to localizations of `M` by
`IsLocalizedModule.isBaseChange`. -/
theorem fittingIdeal_eq_map (hg : IsBaseChange S g) (k : ℕ) :
    (letI : Module.Finite S M' := Module.Finite.equiv hg.equiv
     fittingIdeal S M' k) = (fittingIdeal R M k).map (algebraMap R S) := by
  let : Module.Finite S M' := Module.Finite.equiv hg.equiv
  rw [← fittingIdeal_congr hg.equiv, fittingIdeal_baseChange]

end IsBaseChange

namespace Submonoid

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]

open TauCeti in
/-- **Fitting ideals commute with localization**: `Fitt_k(S⁻¹M) = S⁻¹ Fitt_k(M)` for a
submonoid `S` of `R`. -/
theorem fittingIdeal_localizedModule (S : Submonoid R) (k : ℕ) :
    fittingIdeal (Localization S) (LocalizedModule S M) k =
      (fittingIdeal R M k).map (algebraMap R (Localization S)) :=
  (IsLocalizedModule.isBaseChange S (Localization S)
    (LocalizedModule.mkLinearMap S M)).fittingIdeal_eq_map k

end Submonoid

namespace TauCeti

variable {R F M : Type*} [CommRing R] [AddCommGroup F] [Module R F] [AddCommGroup M]
  [Module R M] [Module.Finite R M]

/-- The extension of `Fitt_k(M)` to a field `K` vanishes exactly when the fibre `K ⊗[R] M` has
dimension greater than `k`. -/
@[simp]
theorem fittingIdeal_map_eq_bot_iff_lt_finrank (K : Type*) [Field K] [Algebra R K] (k : ℕ) :
    (fittingIdeal R M k).map (algebraMap R K) = ⊥ ↔ k < finrank K (K ⊗[R] M) := by
  rw [← not_le, ← fittingIdeal_eq_top_iff_finrank_le, fittingIdeal_baseChange]
  -- An ideal of the field `K` is `⊥` or `⊤`.
  rcases Ideal.eq_bot_or_top ((fittingIdeal R M k).map (algebraMap R K)) with h | h <;> simp [h]

/-- The zero locus of the `k`-th Fitting ideal of a finite module `M` is the set of primes `p` at
which the fibre `κ(p) ⊗[R] M` has dimension greater than `k`. -/
@[simp]
theorem fittingIdeal_le_iff_lt_finrank (p : Ideal R) [p.IsPrime] (k : ℕ) :
    fittingIdeal R M k ≤ p ↔ k < finrank p.ResidueField (p.ResidueField ⊗[R] M) := by
  rw [← fittingIdeal_map_eq_bot_iff_lt_finrank, Ideal.map_eq_bot_iff_le_ker,
    Ideal.ker_algebraMap_residueField]

/-- The zeroth Fitting ideal of a finite module `M` is the unit ideal exactly when `M = 0`. -/
@[simp]
theorem fittingIdeal_zero_eq_top_iff : fittingIdeal R M 0 = ⊤ ↔ Subsingleton M := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact iff_of_true (Subsingleton.elim _ _) (Module.subsingleton R M)
  refine ⟨fun h ↦ (support_eq_empty_iff (R := R)).mp <|
      Set.eq_empty_of_forall_notMem fun p hp ↦ ?_,
    fun _ ↦ fittingIdeal_eq_top_of_surjective (φ := (0 : (Fin 0 → R) →ₗ[R] M))
      (fun _ ↦ ⟨0, Subsingleton.elim _ _⟩) finrank_zero_of_subsingleton.le⟩
  -- at a prime `p` of the support the fibre `κ(p) ⊗[R] M` is nonzero, so `Fitt₀(M) ≤ p`
  rw [mem_support_iff_nontrivial_residueField_tensorProduct] at hp
  exact p.isPrime.ne_top <| top_le_iff.mp <|
    h ▸ (fittingIdeal_le_iff_lt_finrank p.asIdeal 0).mpr finrank_pos

/-- A submodule `N` of a finite free module is everything exactly when its ideal of maximal minors
is the unit ideal. -/
theorem _root_.Submodule.minorsIdeal_finrank_eq_top_iff [Free R F] [Module.Finite R F]
    {N : Submodule R F} : N.minorsIdeal (finrank R F) = ⊤ ↔ N = ⊤ := by
  rw [← Submodule.Quotient.subsingleton_iff (p := N),
    ← fittingIdeal_zero_eq_top_iff (R := R) (M := F ⧸ N),
    fittingIdeal_eq_minorsIdeal_ker N.mkQ_surjective, N.ker_mkQ, Nat.sub_zero]

/-- The base change `S ⊗[R] M` of a finite module `M` vanishes exactly when `Fitt₀(M)` extends to
the unit ideal of `S`. -/
theorem fittingIdeal_zero_map_eq_top_iff (S : Type*) [CommRing S] [Algebra R S] :
    (fittingIdeal R M 0).map (algebraMap R S) = ⊤ ↔ Subsingleton (S ⊗[R] M) := by
  rw [← fittingIdeal_baseChange, fittingIdeal_zero_eq_top_iff]

/-- Over a domain, the zeroth Fitting ideal of a finite module `M` is nonzero exactly when `M` is
torsion: both say that the generic fibre `Frac(R) ⊗[R] M` vanishes. -/
theorem fittingIdeal_zero_ne_bot_iff_isTorsion [IsDomain R] :
    fittingIdeal R M 0 ≠ ⊥ ↔ Module.IsTorsion R M := by
  have hb := (LocalizedModule.isBaseChange (nonZeroDivisors R) M).fittingIdeal_eq_map 0
  -- An ideal of the field `Frac(R)` is nonzero exactly when it is the unit ideal.
  have key : fittingIdeal R M 0 ≠ ⊥ ↔
      (fittingIdeal R M 0).map (algebraMap R (FractionRing R)) = ⊤ := by
    rw [Ne, ← Ideal.map_eq_bot_iff_of_injective (IsFractionRing.injective R (FractionRing R))]
    exact ⟨(Ideal.eq_bot_or_top _).resolve_left, fun h ↦ h ▸ top_ne_bot⟩
  rw [key, ← hb, fittingIdeal_zero_eq_top_iff,
    IsLocalizedModule.subsingleton_iff (nonZeroDivisors R) (LocalizedModule.mkLinearMap _ M)]
  exact ⟨fun h m ↦ let ⟨r, hr, h⟩ := h m; ⟨⟨r, hr⟩, h⟩,
    fun h m ↦ let ⟨r, h⟩ := h (x := m); ⟨r, r.property, h⟩⟩

section Ideal

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- If an ideal `I` of `A` stays injective in `B ⊗[A] A` after extension of scalars to `B`, for
instance if `B` is flat over `A`, then the Fitting ideals of the extended ideal `I B` are the
extensions of those of `I`. -/
theorem _root_.Ideal.fittingIdeal_map_of_injective (I : Ideal A) [Module.Finite A I]
    [Module.Finite B (I.map (algebraMap A B))]
    (h : Function.Injective (I.subtype.lTensor B)) (k : ℕ) :
    fittingIdeal B (I.map (algebraMap A B)) k = (fittingIdeal A I k).map (algebraMap A B) := by
  let f : B ⊗[A] I →ₗ[B] B := (AlgebraTensorModule.rid A B B).toLinearMap ∘ₗ I.subtype.baseChange B
  have hf : Function.Injective f := (AlgebraTensorModule.rid A B B).injective.comp h
  have hr : LinearMap.range f = I.map (algebraMap A B) := by
    rw [Ideal.map_eq_baseChange_map_rid, LinearMap.range_comp, Submodule.baseChange]
  rw [← fittingIdeal_congr ((LinearEquiv.ofInjective f hf).trans (LinearEquiv.ofEq _ _ hr)),
    fittingIdeal_baseChange]

end Ideal

section Kaehler

variable (R S A B : Type*) [CommRing R] [CommRing S] [Algebra R S] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra A B] [Algebra S B] [IsScalarTower R A B]
  [IsScalarTower R S B] [Algebra.IsPushout R S A B] [Module.Finite A Ω[A⁄R]]

/-- **Fitting ideals of Kähler differentials commute with base change**: if `B = S ⊗[R] A`, then
`Fitt_k(Ω[B⁄S]) = Fitt_k(Ω[A⁄R]) B`, since `Ω[B⁄S]` is the base change `B ⊗[A] Ω[A⁄R]`
(`KaehlerDifferential.tensorKaehlerEquiv`). -/
theorem fittingIdeal_kaehlerDifferential_eq_map (k : ℕ) :
    (haveI : Module.Finite B Ω[B⁄S] := .equiv (KaehlerDifferential.tensorKaehlerEquiv R S A B)
     fittingIdeal B Ω[B⁄S] k) = (fittingIdeal A Ω[A⁄R] k).map (algebraMap A B) := by
  have : Module.Finite B Ω[B⁄S] := .equiv (KaehlerDifferential.tensorKaehlerEquiv R S A B)
  rw [← fittingIdeal_congr (KaehlerDifferential.tensorKaehlerEquiv R S A B),
    fittingIdeal_baseChange]

end Kaehler

section KaehlerEquiv

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  [Module.Finite A Ω[A⁄R]] [Module.Finite B Ω[B⁄R]]

/-- **Fitting ideals of Kähler differentials are invariant under isomorphism**: an `R`-algebra
isomorphism `e : A ≃ₐ[R] B` carries `Fitt_k(Ω[A⁄R])` to `Fitt_k(Ω[B⁄R])`. -/
theorem fittingIdeal_kaehlerDifferential_eq_map_algEquiv (e : A ≃ₐ[R] B) (k : ℕ) :
    fittingIdeal B Ω[B⁄R] k = (fittingIdeal A Ω[A⁄R] k).map e := by
  -- Along `e`, which is étale, `Ω[B⁄R]` is the base change of `Ω[A⁄R]`.
  let : Algebra A B := e.toRingHom.toAlgebra
  have : IsScalarTower R A B := .of_algebraMap_eq fun r ↦ (e.commutes r).symm
  have : Algebra.FormallyEtale A B :=
    .of_equiv (AlgEquiv.ofCommutes (e := e.toRingEquiv) fun _ ↦ rfl : A ≃ₐ[A] B)
  exact (KaehlerDifferential.isBaseChange_of_formallyEtale R A B).fittingIdeal_eq_map k

omit [Algebra R A] [Algebra R B] [Module.Finite A Ω[A⁄R]] [Module.Finite B Ω[B⁄R]] in
/-- **Fitting ideals of Kähler differentials are invariant under isomorphism of pairs**: ring
isomorphisms `e_A : A ≃+* A'` and `e_B : B ≃+* B'` compatible with the algebra maps carry
`Fitt_k(Ω[B⁄A])` to `Fitt_k(Ω[B'⁄A'])`. -/
theorem _root_.RingEquiv.fittingIdeal_kaehlerDifferential_eq_map {A' B' : Type*} [CommRing A']
    [CommRing B'] [Algebra A B] [Algebra A' B'] [Module.Finite B Ω[B⁄A]]
    [Module.Finite B' Ω[B'⁄A']] (eA : A ≃+* A') (eB : B ≃+* B')
    (h : ∀ a, eB (algebraMap A B a) = algebraMap A' B' (eA a)) (k : ℕ) :
    fittingIdeal B' Ω[B'⁄A'] k = (fittingIdeal B Ω[B⁄A] k).map eB := by
  -- View `B'` as an `A`-algebra through `e_A`; then `e_B` is an isomorphism of `A`-algebras, and
  -- `Ω[B'⁄A] = Ω[B'⁄A']` because `A → A'` is bijective, hence formally unramified.
  let _ : Algebra A A' := eA.toRingHom.toAlgebra
  let _ : Algebra A B' := ((algebraMap A' B').comp eA.toRingHom).toAlgebra
  have : IsScalarTower A A' B' := .of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.FormallyUnramified A A' := .of_surjective (Algebra.ofId A A') eA.surjective
  let e := KaehlerDifferential.equivOfFormallyUnramifiedBase A A' B'
  have : Module.Finite B' Ω[B'⁄A] := .equiv e.symm
  rw [← fittingIdeal_congr e,
    fittingIdeal_kaehlerDifferential_eq_map_algEquiv (AlgEquiv.ofCommutes eB h)]
  -- `AlgEquiv.ofCommutes eB h` has the same underlying function as `eB`.
  rfl

end KaehlerEquiv

end TauCeti
