/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GroupAlgebra.BlockRows
public import TauCeti.RepresentationTheory.GroupAlgebra.CharacterRows
public import TauCeti.RepresentationTheory.GroupAlgebra.RibetElement
import TauCeti.Algebra.Algebra.Hom.Interpolation
import TauCeti.RepresentationTheory.GroupAlgebra.MatrixCoordinates
import TauCeti.RingTheory.MvPolynomial.RestrictSupport
import TauCeti.RingTheory.Noetherian.LinearMap
import TauCeti.RingTheory.Valuation.AddValuation

/-!
# Ribet's lemma to first order over a discrete valuation ring

Let `O` be a discrete valuation ring with valuation `v` and fraction field `K`, `L` an
`O`-algebra, `J` a finite linear order, `u x : G →* M_σ(O)` (`x ∈ Y`, `Y` finite) representations
of a monoid `G`, `S` an `O`-subalgebra of the families `Y → L[X_j : j ∈ J]` and `𝒥` an
`S`-submodule that is a trace ideal (`TauCeti.IsTraceIdeal`) for the `u x g` read over `L`, for
`p ≠ 0`, the tied elements `τ k`, `φ k` (`k ∈ J × Bool`) and the polynomials `ε j`. Suppose that:

1. on `𝓧 ⊆ Y`, every `u x` is, after reindexing along `e`, the block sum of a representation
   `ρ x` and of characters `ξ t` (`t` in a finite linear order `T`), with `ξ t₀ = 1`, and the image
   of `ρ π` spans all matrices, for one `π ∈ 𝓧`;
2. `γ x` acts on `ρ x` by a scalar `y x` with `y x - 1` a unit, and trivially on the characters;
3. `ε j (ξ t (φ k)) ≡ 1` modulo `p`;
4. `∏_{t' ≠ t} (ξ t a - ξ t' a)` divides `C` for every `t`, and `ty : J → T` is monotone;
5. the Ribet cocycles of `ρ π` with values in `(K / O)^r` that vanish at the `τ k` and at `γ π`
   have length at most `b₀`;
6. the `δ v` are trivial on the characters and `o v (X) (X - 1)` kills every `u x (δ v)`;
7. for each `t`, every module of character cocycles for `ξ t`, vanishing at the `δ v`, at `γ π`
   and `a`, has triangle cost `({ty j = t}, C, b t)` and is detected by the `s i`.

The main theorem `TauCeti.exists_isCommonRibetElement_addVal_le` gives a common Ribet element
(`TauCeti.IsCommonRibetElement`) at `π` for the determinants `det (∑_g θ_g (u x g - 1))`
(`θ : G →₀ O`), read over `L`, whose coefficient comes from some `c ∈ O` with

`v(c) ≤ b₀ + ∑_t b t + #T (∑_v v(o v (1)) + 2 #ι v(C)) + (#J + 1) v(C)`.

## Proof

The representations, the block and the characters extend to algebra maps on `R_J[G]`,
`R_J = O[X_j]`, and finitely many `u · g - 1` give coordinates for all of them
(`TauCeti.exists_finset_span_image_eq`); with the `δ v` and the `s i`, these are the generators.
The block step (`TauCeti.exists_tiedRows_addVal_det_le_length_ribetCocycles`), applied to the
block at `π` read at `X_j = 0`, gives a square matrix `B₀` of tied rows with
`v(det ρ π(B₀)(0)) ≤ b₀`. The character step (`TauCeti.exists_tiedRows_det_map_eq`), with the
elements of `R_J[G]` acting as `C` on one character and as `0` on the others
(`TauCeti.exists_forall_algHom_apply_eq_ite_of_prod_sub_dvd`), gives for every character `t`
weights `w t m` and square matrices whose weighted determinants are
`Γ t * ∏_{ty j = t} X j + ζ t`. The gluing (`TauCeti.exists_ribet_element_sum_of_isTraceIdeal`)
over all choices `i`, with weights `∏_t w t (i t)`, gives `f ∈ S` with value
`C D(x) k^{#T} ∏_t (Γ t * ∏_{ty j = t} X j + ζ t)` at `x ∈ 𝓧`, read over `L`, where
`D(x) = det ρ x(B₀)` and `k = (∏_v o v (1)) C^{#ι}`. Its coefficients at the monomials dividing
`∏_j X j` vanish except at `∏_j X j` itself (`MvPolynomial.coeff_mul_prod_add_eq_ite`), where it is
the constant term `c` of `C D(π) k^{#T} ∏_t Γ t`, and `f` is a common Ribet element by
`TauCeti.isCommonRibetElement_det`, the trivial character fixing a basis vector of every `u x`.

## References

* K. A. Ribet, *A modular construction of unramified p-extensions of `ℚ(μ_p)`*, Invent. Math.
  **34** (1976), 151–162.
* J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque **324** (2009), Chapter 1.

## Provenance

The statement and the gluing follow `New.Selmer.exists_isCommonRibetElement_addVal_le` (file
`src/New/Congruences/FirstOrder/RibetLemma.lean`) in grh-lean
(https://github.com/lsernau/grh-lean, at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC). Here the representations are monoid homomorphisms
over `O`, the coordinates come from the noetherianity of `O`, and the leading coefficient is read
off by `MvPolynomial.coeff_mul_prod_add_eq_ite`.
-/

public section

open Finset Matrix MonoidAlgebra
open scoped Matrix.Module

namespace TauCeti

section Stages

variable {O G J Y σ : Type*} [CommRing O] [Monoid G] [Fintype σ] [DecidableEq σ]
  {u : Y → G → Matrix σ σ O}
  {U : Y → (MvPolynomial J O)[G] →ₐ[MvPolynomial J O] Matrix σ σ (MvPolynomial J O)}

/-- The Ribet cocycles relative to the family `(U x g - 1)_x` of the extensions `U x` are those
relative to the family `(u x g - 1)_x` over `O`: reading matrices over `R_J` is injective. -/
private theorem ribetCocycles_map_sub_one {A V : Type*} [Semiring A] [Algebra O A]
    [AddCommMonoid V] [Module A V] [Module O V] [IsScalarTower O A V]
    (hU : ∀ x g, U x (single g 1) = (u x g).map (algebraMap O (MvPolynomial J O))) (ρ : G → A)
    (T : Set G) :
    ribetCocycles O V (fun h x ↦ U x (single h 1) - 1 : G → Y → Matrix σ σ (MvPolynomial J O))
      ρ T = ribetCocycles O V (fun h x ↦ u x h - 1 : G → Y → Matrix σ σ O) ρ T := by
  let F : Matrix σ σ O →ₗ[O] Matrix σ σ (MvPolynomial J O) :=
    (Algebra.linearMap O (MvPolynomial J O)).mapMatrix
  have hF : Function.Injective (LinearMap.compLeft F Y) := fun A B hAB ↦
    funext fun x ↦ Matrix.ext fun i j ↦
      MvPolynomial.C_injective J O (by simpa [F] using congr_fun₂ (congr_fun hAB x) i j)
  have hw : (fun h x ↦ U x (single h 1) - 1 : G → Y → Matrix σ σ (MvPolynomial J O)) =
      LinearMap.compLeft F Y ∘ fun h x ↦ u x h - 1 := by
    ext h x i j
    by_cases hij : i = j <;> simp [F, hU, hij]
  rw [hw, ribetCocycles_comp_of_injective hF]

/-- **Coordinates for the generators.** Over a noetherian ring and for finitely many `x`, there
are finitely many `g ∈ s₀` such that, with any further generators `δ v` and `s i`, some `z h`
gives coordinates of every `u x h - 1` in the `u x (gen i) - 1`; read in `R_J[G]`, `z h` gives
coordinates of `h - 1` in the `gen i - 1` up to an element that every `U x` kills. -/
private theorem exists_sub_one_eq_sum [IsNoetherianRing O] [Finite Y] {W ι : Type*} [Fintype W]
    [Fintype ι] (hU : ∀ x g, U x (single g 1) = (u x g).map (algebraMap O (MvPolynomial J O)))
    (δ : W → G) (s : ι → G) :
    ∃ (s₀ : Finset G) (z : G → W ⊕ s₀ ⊕ ι → O),
      (∀ h x, u x h - 1 = ∑ i, z h i • (u x (Sum.elim δ (Sum.elim Subtype.val s) i) - 1)) ∧
      ∀ h x, U x (∑ i, z h i • (1 : (MvPolynomial J O)[G]) *
        (single (Sum.elim δ (Sum.elim Subtype.val s) i) 1 - 1) - (single h 1 - 1)) = 0 := by
  classical
  -- Finitely many `u · g - 1` span all of them, as `Y → M_σ(O)` is a noetherian `O`-module.
  obtain ⟨s₀, hspan⟩ := exists_finset_span_image_eq O fun g x ↦ u x g - 1
  have hc (h : G) : ∃ c : s₀ → O, ∑ i, c i • (fun x ↦ u x i - 1) = fun x ↦ u x h - 1 := by
    have hh : (fun x ↦ u x h - 1) ∈ Submodule.span O
        ((fun g x ↦ u x g - 1) '' (s₀ : Set G)) :=
      hspan ▸ Submodule.subset_span (Set.mem_range_self h)
    rw [Set.image_eq_range] at hh
    exact (Submodule.mem_span_range_iff_exists_fun O).1 hh
  choose c hc using hc
  have hz (h : G) (x : Y) : u x h - 1 = ∑ i, Sum.elim (0 : W → O) (Sum.elim (c h) 0) i •
      (u x (Sum.elim δ (Sum.elim Subtype.val s) i) - 1) := by
    simpa [Fintype.sum_sum_type, Finset.sum_apply] using (congr_fun (hc h) x).symm
  refine ⟨s₀, fun h ↦ Sum.elim (0 : W → O) (Sum.elim (c h) 0), hz, fun h x ↦ ?_⟩
  -- Reading matrices over `R_J` is `O`-linear.
  let F : Matrix σ σ O →ₗ[O] Matrix σ σ (MvPolynomial J O) :=
    (Algebra.linearMap O (MvPolynomial J O)).mapMatrix
  have hF (A : Matrix σ σ O) : A.map (algebraMap O (MvPolynomial J O)) - 1 = F (A - 1) :=
    Matrix.ext fun i j ↦ by by_cases hij : i = j <;> simp [F, hij]
  calc _ = ∑ i, Sum.elim (0 : W → O) (Sum.elim (c h) 0) i •
        F (u x (Sum.elim δ (Sum.elim Subtype.val s) i) - 1) - F (u x h - 1) := by
        rw [map_sub, map_sum]
        simp only [smul_mul_assoc, one_mul, AlgHom.map_smul_of_tower, map_sub, hU, map_one, hF]
    _ = F (∑ i, Sum.elim (0 : W → O) (Sum.elim (c h) 0) i •
        (u x (Sum.elim δ (Sum.elim Subtype.val s) i) - 1) - (u x h - 1)) := by
        simp only [map_sub, map_sum, map_smul]
    _ = 0 := by rw [← hz, sub_self, map_zero]

/-- **The block step over `O`.** Let `z h` give coordinates of every `h - 1` in the `gen i - 1`
modulo the tie ideal of the tied normalizer of `(γ, a, c₁)`, and let `ψ` extend a representation
`ρ` over `O` whose image spans all matrices, under which `γ` acts by a scalar `y` with
`c₁ (y - 1) = 1`. If the Ribet cocycles of `ρ` vanishing at the `τ k` and at `γ` have length at
most `b₀`, then some square matrix `B` of tied rows has `v(det ψ(B)(0)) ≤ b₀`. -/
private theorem exists_tiedRows_addVal_constantCoeff_det_le [IsDomain O]
    [IsDiscreteValuationRing O] {K : Type*} [Field K] [Algebra O K] [IsFractionRing O K]
    {I ι r : Type*} [Fintype ι] [DecidableEq ι] [Fintype r] [DecidableEq r] {p : O} {κ : I → J}
    {τ φ : I → G} {ε : J → Polynomial O} {gen : ι → G} {z : G → ι → (MvPolynomial J O)[G]}
    {γ a : G} {c₁ : O}
    (hU : ∀ x g, U x (single g 1) = (u x g).map (algebraMap O (MvPolynomial J O)))
    (hz : ∀ h, ∑ i, z h i * (single (gen i) 1 - 1) - (single h 1 - 1) ∈
      tieIdeal U p κ τ φ ε (tiedNormalizer γ a c₁))
    {ρ : G → Matrix r r O}
    {ψ : (MvPolynomial J O)[G] →ₐ[MvPolynomial J O] Matrix r r (MvPolynomial J O)}
    (hψ : ∀ g, ψ (single g 1) = (ρ g).map (algebraMap O (MvPolynomial J O)))
    (hρ : Submodule.span O (Set.range ρ) = ⊤) {y : O} (hγ : ρ γ = y • 1) (hc₁ : c₁ * (y - 1) = 1)
    {b₀ : ℕ∞}
    (hb₀ : Module.length O (ribetCocycles O (r → K ⧸ LinearMap.range (Algebra.linearMap O K))
      (fun g x ↦ u x g - 1 : G → Y → Matrix σ σ O) ρ (insert γ (Set.range τ))) ≤ b₀) :
    ∃ B : Matrix ι ι (MvPolynomial J O)[G],
      (∀ i, B i ∈ MonoidAlgebra.tiedRows gen (tieIdeal U p κ τ φ ε (tiedNormalizer γ a c₁))) ∧
      IsDiscreteValuationRing.addVal O
        (MvPolynomial.constantCoeff (Matrix.comp ι ι r r _ (B.map ψ)).det) ≤ b₀ := by
  -- The block read at `X_j = 0`.
  let f : (MvPolynomial J O)[G] →ₐ[O] Matrix r r O :=
    (MvPolynomial.aeval (0 : J → O)).mapMatrix.comp (ψ.restrictScalars O)
  have hf (g : G) : f (single g 1) = ρ g := Matrix.ext fun i j ↦ by simp [f, hψ]
  have hf_surj : Function.Surjective f := by
    refine LinearMap.range_eq_top (f := f.toLinearMap).1
      (eq_top_iff.2 (hρ ▸ Submodule.span_le.2 ?_))
    rintro _ ⟨g, rfl⟩
    exact ⟨single g 1, hf g⟩
  have hX (k : I) : f (single 1 (MvPolynomial.X (κ k))) = 0 := by
    have h1 : MonoidAlgebra.single (1 : G) (MvPolynomial.X (κ k) : MvPolynomial J O) =
        algebraMap (MvPolynomial J O) _ (MvPolynomial.X (κ k)) := by
      rw [MonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self_apply]
    rw [h1, AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgHom.commutes]
    ext i j
    simp [Matrix.algebraMap_matrix_apply, apply_ite]
  obtain ⟨B, hB, hdet⟩ := exists_tiedRows_addVal_det_le_length_ribetCocycles (K := K) hz f
    hf_surj hX (by rw [hf, hγ]) hc₁
  refine ⟨B, hB, ?_⟩
  have hcc : MvPolynomial.constantCoeff (Matrix.comp ι ι r r _ (B.map ψ)).det =
      (Matrix.comp ι ι r r O (B.map f)).det := by
    rw [RingHom.map_det]
    congr 1
    ext ⟨i, i'⟩ ⟨j, j'⟩
    simp [f]
  rw [hcc]
  refine hdet.trans (le_of_eq_of_le ?_ hb₀)
  rw [ribetCocycles_map_sub_one hU, show (fun g ↦ f (single g 1)) = ρ from funext hf]

end Stages

/-- **Common Ribet elements from triangular products.** Let `𝒥` contain, with `f ∈ S`, the
products of `f` with the determinants `det (∑_g θ_g (u x g - 1))`, read over `L`, and let every
`u x`, `x ∈ 𝓧`, be the block sum of `ρ x` and of characters `ξ t`, with `ξ t₀ = 1`. If, at every
`x ∈ 𝓧`, `f x` is the image of `F x * ∏_t (Γ t * ∏_{ty j = t} X j + ζ t)`, where every
`ζ t * ∏_{ty j < t} X j` has no monomial dividing `∏_j X j`, then `f` is a common Ribet element
for these determinants at `π`, with coefficient the constant term of `F π * ∏_t Γ t`. -/
private theorem isCommonRibetElement_of_forall_eq_map {O L Y G J T σ r : Type*} [CommRing O]
    [CommRing L] [Algebra O L] [Monoid G] [Fintype J] [Fintype T] [LinearOrder T]
    [Fintype σ] [DecidableEq σ] {S : Subalgebra O (Y → MvPolynomial J L)}
    {𝒥 : Submodule S (Y → MvPolynomial J L)} {u : Y → G →* Matrix σ σ O} {𝓧 : Set Y} (π : 𝓧)
    {e : r ⊕ T ≃ σ} {ρ : 𝓧 → G → Matrix r r O} {ξ : T → G → O}
    (hu : ∀ (x : 𝓧) g, u x g = reindex e e (fromBlocks (ρ x g) 0 0 (diagonal fun t ↦ ξ t g)))
    {t₀ : T} (hξ₀ : ∀ g, ξ t₀ g = 1)
    (hS : ∀ g n, (fun x ↦ MvPolynomial.C (((u x g).map (algebraMap O L)).charpoly.coeff n)) ∈ S)
    {f : Y → MvPolynomial J L} (hfS : f ∈ S)
    (hf𝒥 : ∀ θ : G →₀ O, f * (fun x ↦ MvPolynomial.C
      (algebraMap O L (Finsupp.linearCombination O (fun g ↦ u x g - 1) θ).det)) ∈ 𝒥)
    (ty : J → T) {F : 𝓧 → MvPolynomial J O} {Γ ζ : T → MvPolynomial J O}
    (hζ : ∀ t, ∀ d ≤ ∑ j, Finsupp.single j 1,
      (ζ t * ∏ j with ty j < t, MvPolynomial.X j).coeff d = 0)
    (hf : ∀ x : 𝓧, f x = MvPolynomial.map (algebraMap O L)
      (F x * ∏ t, (Γ t * ∏ j with ty j = t, MvPolynomial.X j + ζ t))) :
    IsCommonRibetElement 𝒥 (fun (θ : G →₀ O) x ↦
        (Finsupp.linearCombination O (fun g ↦ (u x g).map (algebraMap O L) - 1) θ).det) π
      (algebraMap O L (MvPolynomial.constantCoeff (F π * ∏ t, Γ t))) ⟨f, hfS⟩ := by
  classical
  -- `isCommonRibetElement_det` reads `(u x g).map (algebraMap O L)` as the value at `g` of the
  -- composite of `u x` with the monoid homomorphism `(algebraMap O L).mapMatrix`.
  refine isCommonRibetElement_det (fun x ↦ (algebraMap O L).mapMatrix.toMonoidHom.comp (u x)) hS
    ?_ π (fun θ ↦ ?_) (fun x d hd ↦ ?_) ?_
  · -- Every `u x`, `x ∈ 𝓧`, fixes the basis vector of the trivial character.
    intro x hx
    refine ⟨e (Sum.inr t₀), fun g i ↦ ?_⟩
    obtain ⟨i, rfl⟩ := e.surjective i
    rcases i with i | t
    · simp [hu ⟨x, hx⟩ g]
    · rcases eq_or_ne t t₀ with rfl | ht
      · simp [hu ⟨x, hx⟩ g, hξ₀]
      · simp [hu ⟨x, hx⟩ g, ht]
  · have h := hf𝒥 θ
    simp only [RingHom.map_det (algebraMap O L), RingHom.mapMatrix_apply,
      ← linearCombination_map_sub_one] at h
    exact h
  · rw [Subtype.coe_mk, hf x, MvPolynomial.coeff_map,
      MvPolynomial.coeff_mul_prod_add_eq_ite ty _ hζ hd.le]
    simp [hd.ne]
  · rw [Subtype.coe_mk, hf π, MvPolynomial.coeff_map,
      MvPolynomial.coeff_mul_prod_add_eq_ite ty _ hζ le_rfl]
    simp

/-- **The valuation of the leading coefficient.** If `v(D(0)) ≤ b₀` and every
`v(Γ t (0)) ≤ b t + (#{j | ty j = t} + #ι) v(C)`, then the constant term of
`C D ((∏_v o v) C^{#ι})^{#T} ∏_t Γ t` has valuation at most
`b₀ + ∑_t b t + #T (∑_v v(o v) + 2 #ι v(C)) + (#J + 1) v(C)`. -/
private theorem addVal_constantCoeff_le {O J T W : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Fintype J] [Fintype T] [DecidableEq T] [Fintype W] (n : ℕ)
    (ty : J → T) (C : O) (o : W → O) {D : MvPolynomial J O} {Γ : T → MvPolynomial J O}
    {b₀ : ℕ∞} {b : T → ℕ∞}
    (hD : IsDiscreteValuationRing.addVal O (MvPolynomial.constantCoeff D) ≤ b₀)
    (hΓ : ∀ t, IsDiscreteValuationRing.addVal O (MvPolynomial.constantCoeff (Γ t)) ≤
      b t + (#{j | ty j = t} + n) • IsDiscreteValuationRing.addVal O C) :
    IsDiscreteValuationRing.addVal O (MvPolynomial.constantCoeff (MvPolynomial.C C * D *
        MvPolynomial.C ((∏ v, o v) * C ^ n) ^ Fintype.card T * ∏ t, Γ t)) ≤
      b₀ + ∑ t, b t + Fintype.card T • (∑ v, IsDiscreteValuationRing.addVal O (o v) +
        (2 * n) • IsDiscreteValuationRing.addVal O C) +
        (Fintype.card J + 1) • IsDiscreteValuationRing.addVal O C := by
  have hfib : ∑ t, #{j | ty j = t} = Fintype.card J :=
    (Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _).symm
  simp only [map_mul, map_pow, map_prod, MvPolynomial.constantCoeff_C,
    IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_pow, AddValuation.map_prod]
  calc _ ≤ IsDiscreteValuationRing.addVal O C + b₀ + Fintype.card T •
        (∑ v, IsDiscreteValuationRing.addVal O (o v) + n • IsDiscreteValuationRing.addVal O C) +
        ∑ t, (b t + (#{j | ty j = t} + n) • IsDiscreteValuationRing.addVal O C) := by
        gcongr with t _
        exact hΓ t
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_smul, Finset.sum_add_distrib, hfib,
          Finset.sum_const, Finset.card_univ]
        simp only [nsmul_eq_mul]
        push_cast
        ring

/-- **Ribet's lemma to first order.** Let `O` be a discrete valuation ring with fraction field `K`
and `𝒥` a trace ideal for the representations `u x : G →* M_σ(O)` (`x ∈ Y` finite), read over
`L`. Suppose that on `𝓧 ⊆ Y` every `u x` is the block sum, along `e`, of `ρ x` and of characters
`ξ t` with `ξ t₀ = 1`, that the image of `ρ π` spans all matrices, that `γ x` acts on `ρ x` by a
scalar `y x` with `y x - 1` a unit and trivially on the characters, that `ε j (ξ t (φ k)) ≡ 1`
modulo `p ≠ 0`, that `∏_{t' ≠ t} (ξ t a - ξ t' a)` divides `C`, that the Ribet cocycles of `ρ π`
vanishing at the `τ k` and at `γ π` have length at most `b₀`, that the `δ v` are trivial on the
characters with `o v (X) (X - 1)` killing every `u x (δ v)`, and that every module of character
cocycles for `ξ t` has triangle cost `({ty j = t}, C, b t)` and is detected by the `s i`. Then the
determinants `det (∑_g θ_g (u x g - 1))`, read over `L`, have a common Ribet element at `π` with
coefficient the image of some `c ∈ O` with
`v(c) ≤ b₀ + ∑_t b t + #T (∑_v v(o v (1)) + 2 #ι v(C)) + (#J + 1) v(C)`. -/
theorem exists_isCommonRibetElement_addVal_le {O L Y G J W T σ r ι : Type*} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [CommRing L] [Algebra O L] [Monoid G] [Finite Y]
    [Fintype J] [LinearOrder J] [Fintype W] [Fintype T] [LinearOrder T]
    [Fintype σ] [DecidableEq σ] [Fintype r] [DecidableEq r] [Fintype ι]
    {K : Type*} [Field K] [Algebra O K] [IsFractionRing O K]
    {S : Subalgebra O (Y → MvPolynomial J L)} {𝒥 : Submodule S (Y → MvPolynomial J L)}
    {u : Y → G →* Matrix σ σ O} {p : O} {τ φ : J × Bool → G} {ε : J → Polynomial O}
    (h𝒥 : IsTraceIdeal 𝒥 (fun x g ↦ (u x g).map (algebraMap O L)) p τ φ Prod.fst ε)
    (hp : p ≠ 0) {𝓧 : Set Y} (π : 𝓧) {e : r ⊕ T ≃ σ} {ρ : 𝓧 → G →* Matrix r r O}
    {ξ : T → G →* O}
    (hu : ∀ (x : 𝓧) g, u x g = reindex e e (fromBlocks (ρ x g) 0 0 (diagonal fun t ↦ ξ t g)))
    (hρ : Submodule.span O (Set.range (ρ π)) = ⊤) {t₀ : T} (hξ₀ : ξ t₀ = 1) {γ : 𝓧 → G}
    {y : 𝓧 → O} (hργ : ∀ x, ρ x (γ x) = y x • 1) (hy : ∀ x, IsUnit (y x - 1))
    (hξγ : ∀ x t, ξ t (γ x) = 1) (hε : ∀ t k, p ∣ (ε k.1).eval (ξ t (φ k)) - 1) {a : G} {C : O}
    (hC : ∀ t, ∏ t' ∈ {t}ᶜ, (ξ t a - ξ t' a) ∣ C) (ty : J →o T) {b₀ : ℕ∞}
    (hb₀ : Module.length O (ribetCocycles O (r → K ⧸ LinearMap.range (Algebra.linearMap O K))
      (fun g x ↦ u x g - 1 : G → Y → Matrix σ σ O) (ρ π) (insert (γ π) (Set.range τ))) ≤ b₀)
    {δ : W → G} {o : W → Polynomial O} (hξδ : ∀ t v, ξ t (δ v) = 1)
    (hδ : ∀ x v, Polynomial.aeval (u x (δ v)) (o v * (Polynomial.X - 1)) = 0) {s : ι → G}
    {b : T → ℕ∞}
    (h_cost : ∀ t (Z : Submodule O (G → O ⧸ Ideal.span {p})),
      (∀ c ∈ Z, IsCharacterCocycle (fun h x ↦ u x h - 1 : G → Y → Matrix σ σ O) (ξ t)
        (Set.range δ) (γ π) a c) →
      Z.HasTriangleCost (fun j ↦ τ (j, true)) (fun j ↦ τ (j, false)) (fun j ↦ φ (j, true))
        (fun j ↦ φ (j, false)) {j | ty j = t} C (b t))
    (h_detect : ∀ t (Z : Submodule O (G → O ⧸ Ideal.span {p})),
      (∀ c ∈ Z, IsCharacterCocycle (fun h x ↦ u x h - 1 : G → Y → Matrix σ σ O) (ξ t)
        (Set.range δ) (γ π) a c) → Z.IsDetectedBy (Set.range s)) :
    ∃ (c : O) (f : S), IsCommonRibetElement 𝒥 (fun (θ : G →₀ O) x ↦
        (Finsupp.linearCombination O (fun g ↦ (u x g).map (algebraMap O L) - 1) θ).det) π
        (algebraMap O L c) f ∧
      IsDiscreteValuationRing.addVal O c ≤ b₀ + ∑ t, b t + Fintype.card T •
        (∑ v, IsDiscreteValuationRing.addVal O ((o v).eval 1) +
          (2 * Fintype.card ι) • IsDiscreteValuationRing.addVal O C) +
        (Fintype.card J + 1) • IsDiscreteValuationRing.addVal O C := by
  classical
  have := Fintype.ofFinite Y
  -- Step 1: the representations, the block and the characters over `R_J[G]`, `R_J = O[X_j]`.
  let U (x : Y) : (MvPolynomial J O)[G] →ₐ[MvPolynomial J O] Matrix σ σ (MvPolynomial J O) :=
    MonoidAlgebra.lift _ _ G
      ((algebraMap O (MvPolynomial J O)).mapMatrix.toMonoidHom.comp (u x))
  let ψ (x : 𝓧) : (MvPolynomial J O)[G] →ₐ[MvPolynomial J O] Matrix r r (MvPolynomial J O) :=
    MonoidAlgebra.lift _ _ G
      ((algebraMap O (MvPolynomial J O)).mapMatrix.toMonoidHom.comp (ρ x))
  let η (t : T) : (MvPolynomial J O)[G] →ₐ[MvPolynomial J O] MvPolynomial J O :=
    MonoidAlgebra.lift _ _ G ((algebraMap O (MvPolynomial J O)).toMonoidHom.comp (ξ t))
  have hU (x : Y) (g : G) : U x (single g 1) = (u x g).map (algebraMap O (MvPolynomial J O)) := by
    simp [U]
  have hψ (x : 𝓧) (g : G) :
      ψ x (single g 1) = (ρ x g).map (algebraMap O (MvPolynomial J O)) := by
    simp [ψ]
  have hη (t : T) (g : G) : η t (single g 1) = MvPolynomial.C (ξ t g) := by
    simp [η, MvPolynomial.algebraMap_eq]
  have hblock (x : 𝓧) (v : (MvPolynomial J O)[G]) :
      U x v = reindex e e (fromBlocks (ψ x v) 0 0 (diagonal fun t ↦ η t v)) :=
    map_eq_reindex_fromBlocks (hu x) (hU x) (hψ x) (fun t g ↦ by simp [η]) v
  -- Step 2: the generators `δ v`, finitely many `g ∈ s₀` and the `s i`, with coordinates.
  obtain ⟨s₀, zO, hzO, hzU⟩ := exists_sub_one_eq_sum (O := O) hU δ s
  obtain ⟨c₁, hc₁⟩ := (hy π).exists_left_inv
  have hz (h : G) : _ ∈ tieIdeal U p Prod.fst τ φ ε (tiedNormalizer (γ π) a c₁) :=
    mem_tieIdeal_of_forall_eq_zero (hzU h)
  -- Step 3: the block at `π`.
  obtain ⟨B₀, hB₀, hB₀le⟩ :=
    exists_tiedRows_addVal_constantCoeff_det_le (K := K) hU hz (hψ π) hρ (hργ π) hc₁ hb₀
  -- Step 4: the characters, with `q t` acting as `C` on `η t` and as `0` on the others.
  choose q hq using fun t ↦ exists_forall_algHom_apply_eq_ite_of_prod_sub_dvd η
    (MonoidAlgebra.single a 1) (t := t) (C := MvPolynomial.C C)
    (by simpa only [hη, map_prod, map_sub] using map_dvd MvPolynomial.C (hC t))
  have ho (v : W) (x : Y) : U x (Polynomial.aeval (MonoidAlgebra.single (δ v)
      (1 : MvPolynomial J O)) (o v) * (MonoidAlgebra.single (δ v) 1 - 1)) = 0 := by
    have h := map_aeval_single_one_eq_mapMatrix hU x (δ v) (o v * (Polynomial.X - 1))
    rw [hδ, map_zero] at h
    simpa using h
  have hchar (t : T) (c : G → O ⧸ Ideal.span {p}) :
      IsCharacterCocycle (fun h x ↦ U x (single h 1) - 1 :
        G → Y → Matrix σ σ (MvPolynomial J O)) (ξ t) (Set.range δ) (γ π) a c ↔
      IsCharacterCocycle (fun h x ↦ u x h - 1 : G → Y → Matrix σ σ O) (ξ t)
        (Set.range δ) (γ π) a c := by
    simp only [isCharacterCocycle_iff, ribetCocycles_map_sub_one hU]
  obtain ⟨n, w, B, M, Γ, ζ, hM, hMdet, hsum, hζ, hΓ⟩ := exists_tiedRows_det_map_eq hz hη
    (fun t ↦ hξγ π t) hξδ ho hp hε hq ty
    (fun t Z hZ ↦ h_cost t Z fun c hc ↦ (hchar t c).1 (hZ c hc))
    (fun t Z hZ ↦ h_detect t Z fun c hc ↦ (hchar t c).1 (hZ c hc))
  -- Step 5: the element glued over all choices `i` of one weighted matrix per character.
  obtain ⟨f, hfS, hf𝒥, hf⟩ := exists_ribet_element_sum_of_isTraceIdeal (u := fun x g ↦ u x g)
    (e := e) h𝒥 hU hzO ψ η hblock t₀ (fun g ↦ by simp [hη, hξ₀]) γ y
    (fun x ↦ Matrix.ext fun i j ↦ by
      rw [Matrix.smul_apply, Matrix.one_apply]
      by_cases hij : i = j <;> simp [hψ, hργ, hij, MvPolynomial.smul_eq_C_mul])
    hy (fun x t ↦ by simp [hη, hξγ]) (γ π) a c₁ (q₀ := q t₀) (hq t₀) B₀ hB₀
    (fun i : (∀ t, Fin (n t)) ↦ ∏ t, w t (i t)) M hM
  -- Step 6: its value on `𝓧` is a triangular product, whose leading coefficient we bound.
  have hξ₀' (g : G) : ξ t₀ g = 1 := by simp [hξ₀]
  refine ⟨_, ⟨f, hfS⟩, isCommonRibetElement_of_forall_eq_map π (ρ := fun x ↦ ρ x)
    (ξ := fun t ↦ ξ t) (F := fun x ↦ MvPolynomial.C C * (comp _ _ r r _ (B₀.map (ψ x))).det *
      MvPolynomial.C ((∏ v, (o v).eval 1) * C ^ Fintype.card ι) ^ Fintype.card T) hu
    hξ₀' h𝒥.C_charpoly_coeff_mem hfS hf𝒥 ty hζ fun x ↦ ?_,
    addVal_constantCoeff_le _ ty C (fun v ↦ (o v).eval 1) hB₀le hΓ⟩
  rw [hf x]
  congr 1
  simp_rw [← hsum]
  rw [Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [hMdet, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  ring

end TauCeti
