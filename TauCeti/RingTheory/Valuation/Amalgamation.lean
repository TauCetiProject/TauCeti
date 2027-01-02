/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import TauCeti.RingTheory.Flat.NonZeroDivisors
import TauCeti.RingTheory.Flat.TensorProduct
import TauCeti.RingTheory.TensorProduct.LocalRing
import TauCeti.RingTheory.Valuation.ValuationRing.Basic
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Amalgamating valuation rings over a common subfield

Let `K₁` and `K₂` be field extensions of `K₀`, and let `V₁ ⊆ K₁`, `V₂ ⊆ K₂` be valuation subrings
with `V₁ ∩ K₀ = V₂ ∩ K₀`. Then some residue field `κ(P)` of `K₁ ⊗[K₀] K₂` has a valuation subring
`W` with `W ∩ K₁ = V₁` and `W ∩ K₂ = V₂`
(`ValuationSubring.exists_comap_eq_of_comap_eq`). This is the field case of amalgamating two
points of valuation spectra that agree on a common subring, which is how points of fibre products
of adic spaces are produced.

Write `V₀ = V₁ ∩ K₀`. Both `V₁` and `V₂` are torsion-free, hence flat, over the valuation ring `V₀`,
so `b ⊗ 1` and `1 ⊗ c` are nonzerodivisors of `V₁ ⊗[V₀] V₂` for nonzero `b` and `c`. The
extensions of the two maximal ideals generate a proper ideal, contained in a prime `Q`, and a
minimal prime `P₀ ⊆ Q` consists of zerodivisors. Hence `V₁` and `V₂`, and so `K₁` and `K₂`, embed
in the fraction field `L` of `(V₁ ⊗[V₀] V₂) ⧸ P₀`. A valuation subring of `L` whose nonunits contain
the image of `Q` dominates the images of `V₁` and `V₂`, so it restricts to them.

There is a consequence for homomorphisms `φ : R →+* V` and `ψ : R →+* W` from a ring to valuation
domains which define the same divisibility relation on `R`: they become equal after injective local
homomorphisms from `V` and `W` to a third valuation domain
(`RingHom.exists_comp_eq_comp_of_forall_dvd_iff`). Indeed `φ` and `ψ` have the same kernel `p`, the
domain `R ⧸ p` is the image of `R` in `V × W`, and `V` and `W` cut out the same valuation subring of
its fraction field.

## Main results

* `ValuationSubring.exists_residueField_of_ringHom`: two embeddings into a field `L` agreeing on
  `K₀` factor through a residue field of `K₁ ⊗[K₀] K₂`, which carries the pullback of any
  valuation subring of `L`.
* `ValuationSubring.exists_comap_eq_of_comap_eq`: the amalgamation of valuation subrings.
* `RingHom.exists_comp_eq_comp_of_forall_dvd_iff`: two homomorphisms from a ring to valuation
  domains which define the same divisibility relation on it become equal after injective local
  homomorphisms to a third valuation domain.

## References

* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, Aspects of
  Mathematics E30, Vieweg, 1996, (1.1.14)(f).
* R. Huber, *A generalization of formal schemes and rigid analytic varieties*, Math. Z. 217
  (1994), proof of Lemma 3.9(i).
* [Stacks Project, Tag 0539](https://stacks.math.columbia.edu/tag/0539) (torsion-free modules
  over valuation rings are flat) and [Tag 00IA](https://stacks.math.columbia.edu/tag/00IA)
  (valuation rings dominating a local ring).
-/

public section

universe u v

open scoped TensorProduct nonZeroDivisors

open Algebra.TensorProduct IsLocalRing

namespace ValuationSubring

section Amalgamation

variable {K₀ K₁ K₂ : Type*} [Field K₀] [Field K₁] [Field K₂] [Algebra K₀ K₁] [Algebra K₀ K₂]

/-- Two embeddings of `K₁` and `K₂` into a field `L`, agreeing on `K₀`, factor through a residue
field of `K₁ ⊗[K₀] K₂`; a valuation subring of `L` therefore pulls back to one of that residue field
with the same restrictions to `K₁` and `K₂`. -/
theorem exists_residueField_of_ringHom {L : Type*} [Field L] (W : ValuationSubring L)
    (g₁ : K₁ →+* L) (g₂ : K₂ →+* L) (hg : g₁.comp (algebraMap K₀ K₁) = g₂.comp (algebraMap K₀ K₂)) :
    ∃ (P : Ideal (K₁ ⊗[K₀] K₂)) (_ : P.IsPrime) (W' : ValuationSubring P.ResidueField),
      W'.comap ((algebraMap _ P.ResidueField).comp
          (includeLeftRingHom : K₁ →+* K₁ ⊗[K₀] K₂)) = W.comap g₁ ∧
        W'.comap ((algebraMap _ P.ResidueField).comp
          (includeRight : K₂ →ₐ[K₀] K₁ ⊗[K₀] K₂).toRingHom) = W.comap g₂ := by
  let : Algebra K₀ L := (g₁.comp (algebraMap K₀ K₁)).toAlgebra
  let G₁ : K₁ →ₐ[K₀] L := { g₁ with commutes' := fun _ ↦ rfl }
  let G₂ : K₂ →ₐ[K₀] L := { g₂ with commutes' := fun r ↦ (RingHom.congr_fun hg r).symm }
  let Φ : K₁ ⊗[K₀] K₂ →+* L := (lift G₁ G₂ fun _ _ ↦ .all _ _).toRingHom
  have : (RingHom.ker Φ).IsPrime := RingHom.ker_isPrime Φ
  let h : (RingHom.ker Φ).ResidueField →+* L :=
    IsFractionRing.lift (RingHom.kerLift_injective Φ)
  have hΦ (x : K₁ ⊗[K₀] K₂) : h (algebraMap _ _ x) = Φ x := by
    rw [IsScalarTower.algebraMap_apply _ (_ ⧸ RingHom.ker Φ), IsFractionRing.lift_algebraMap]
    exact RingHom.kerLift_mk Φ x
  refine ⟨RingHom.ker Φ, inferInstance, W.comap h, ?_, ?_⟩ <;>
  · rw [comap_comap]
    congr 1
    ext x
    rw [RingHom.comp_apply, RingHom.comp_apply, hΦ]
    simp [Φ, G₁, G₂]

/-- **Amalgamation of valuation rings.** Let `K₁` and `K₂` be field extensions of `K₀`, with
valuation subrings `V₁ ⊆ K₁` and `V₂ ⊆ K₂` cutting out the same valuation subring of `K₀`. Then
some residue field `κ(P)` of `K₁ ⊗[K₀] K₂` carries a valuation subring `W` whose restrictions to
`K₁` and `K₂` are `V₁` and `V₂`. -/
theorem exists_comap_eq_of_comap_eq (V₁ : ValuationSubring K₁) (V₂ : ValuationSubring K₂)
    (h : V₁.comap (algebraMap K₀ K₁) = V₂.comap (algebraMap K₀ K₂)) :
    ∃ (P : Ideal (K₁ ⊗[K₀] K₂)) (_ : P.IsPrime) (W : ValuationSubring P.ResidueField),
      W.comap ((algebraMap _ P.ResidueField).comp
          (includeLeftRingHom : K₁ →+* K₁ ⊗[K₀] K₂)) = V₁ ∧
        W.comap ((algebraMap _ P.ResidueField).comp
          (includeRight : K₂ →ₐ[K₀] K₁ ⊗[K₀] K₂).toRingHom) = V₂ := by
  -- `V₁` and `V₂` are local algebras over `V₀ = V₁ ∩ K₀ = V₂ ∩ K₀`, flat since torsion-free
  set V₀ := V₁.comap (algebraMap K₀ K₁)
  have h₂ (x) (hx : x ∈ V₀) : algebraMap K₀ K₂ x ∈ V₂ := by rw [h] at hx; exact hx
  let : Algebra V₀ V₁ := ((algebraMap K₀ K₁).restrict V₀ V₁ fun _ hx ↦ hx).toAlgebra
  let : Algebra V₀ V₂ := ((algebraMap K₀ K₂).restrict V₀ V₂ h₂).toAlgebra
  have : IsLocalHom (algebraMap V₀ V₁) := isLocalHom_restrict V₁ _ rfl
  have : IsLocalHom (algebraMap V₀ V₂) := isLocalHom_restrict V₂ _ h
  have : Module.Flat V₀ V₁ := Module.Flat.of_algebraMap_injective_of_isBezout fun _ _ hab ↦
    Subtype.ext ((algebraMap K₀ K₁).injective (congrArg Subtype.val hab))
  have : Module.Flat V₀ V₂ := Module.Flat.of_algebraMap_injective_of_isBezout fun _ _ hab ↦
    Subtype.ext ((algebraMap K₀ K₂).injective (congrArg Subtype.val hab))
  -- a minimal prime `P₀` of `V₁ ⊗[V₀] V₂` below a prime `Q` over both maximal ideals
  obtain ⟨Q, hQ, hJQ⟩ := Ideal.exists_le_maximal _
    (map_maximalIdeal_sup_map_maximalIdeal_ne_top (R := V₀) (A := V₁) (B := V₂))
  obtain ⟨P₀, hP₀, hP₀Q⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ Q)
  have := hP₀.1.1
  have hdisj := Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hP₀
  -- `L = Frac((V₁ ⊗[V₀] V₂) ⧸ P₀)` receives `V₁` and `V₂` injectively, hence `K₁` and `K₂`
  let ψ : V₁ ⊗[V₀] V₂ →+* FractionRing (V₁ ⊗[V₀] V₂ ⧸ P₀) :=
    (algebraMap _ _).comp (Ideal.Quotient.mk P₀)
  have hψ (x) : ψ x = 0 ↔ x ∈ P₀ := by
    simp [ψ, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨inj₁, inj₂⟩ := ψ.injective_comp_include_of_disjoint_nonZeroDivisors P₀ hψ hdisj
  let g₁ : K₁ →+* FractionRing (V₁ ⊗[V₀] V₂ ⧸ P₀) := IsFractionRing.lift inj₁
  let g₂ : K₂ →+* FractionRing (V₁ ⊗[V₀] V₂ ⧸ P₀) := IsFractionRing.lift inj₂
  have hg : g₁.comp (algebraMap K₀ K₁) = g₂.comp (algebraMap K₀ K₂) := by
    refine IsLocalization.ringHom_ext V₀⁰ (RingHom.ext fun a ↦ ?_)
    -- `algebraMap V₀ V₁` and `algebraMap V₀ V₂` are `RingHom.restrict`s of the field maps and
    -- `algebraMap V₁ K₁`, `algebraMap V₂ K₂` are subtype inclusions, so each side unfolds to
    -- the field map applied to `a`; restate it through `V₁` and `V₂`, where `g₁`, `g₂` compute
    change g₁ (algebraMap V₁ K₁ (algebraMap V₀ V₁ a)) = g₂ (algebraMap V₂ K₂ (algebraMap V₀ V₂ a))
    simp only [g₁, g₂, IsFractionRing.lift_algebraMap, RingHom.comp_apply,
      includeLeftRingHom_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, includeRight_apply]
    rw [← Algebra.TensorProduct.algebraMap_apply, algebraMap_apply']
  -- a valuation subring `W` of `L` containing the image of `V₁ ⊗[V₀] V₂`, with the image of `Q`
  -- among its nonunits
  obtain ⟨W, hmem, hnon'⟩ := ψ.exists_valuationSubring_mem_and_image_subset_nonunits hQ.ne_top
    fun x hx ↦ hP₀Q ((hψ x).mp hx)
  obtain ⟨P, _, W', h₁, h₂⟩ := W.exists_residueField_of_ringHom g₁ g₂ hg
  exact ⟨P, inferInstance, W',
    h₁.trans (comap_eq_of_map_maximalIdeal_le _ ψ (le_sup_left.trans hJQ) hmem hnon' g₁
      (IsFractionRing.lift_algebraMap inj₁)),
    h₂.trans (comap_eq_of_map_maximalIdeal_le _ ψ (le_sup_right.trans hJQ) hmem hnon' g₂
      (IsFractionRing.lift_algebraMap inj₂))⟩

end Amalgamation

end ValuationSubring

namespace ValuationRing

variable {V K : Type*} [CommRing V] [IsDomain V] [ValuationRing V] [Field K] [Algebra V K]
  [IsFractionRing V K]

/-- If a valuation subring `U` of a field `L` cuts out the valuation domain `V` on its fraction
field `K`, then `K →+* L` restricts to an injective local homomorphism `V →+* U`. -/
private theorem exists_injective_isLocalHom_of_comap_eq {L : Type*} [Field L]
    {U : ValuationSubring L} {ρ : K →+* L}
    (h : U.comap ρ = (ValuationRing.valuation V K).valuationSubring) :
    ∃ i : V →+* U, Function.Injective i ∧ IsLocalHom i ∧
      ∀ x, (i x : L) = ρ (algebraMap V K x) := by
  let r : (ValuationRing.valuation V K).valuationSubring →+* U :=
    ρ.restrict _ U fun x hx ↦ ValuationSubring.mem_comap.1 (h ▸ hx)
  have hr : IsLocalHom r := U.isLocalHom_restrict ρ h.symm
  let ε : V ≃+* (ValuationRing.valuation V K).valuationSubring := ValuationRing.equivInteger V K
  exact ⟨r.comp ε, .of_comp (f := U.subtype) (ρ.injective.comp (IsFractionRing.injective V K)),
    inferInstance, fun x ↦ congrArg ρ (ValuationRing.coe_equivInteger_apply V K x)⟩

end ValuationRing

/-- **Amalgamation of homomorphisms to valuation domains.** Let `φ : R →+* V` and `ψ : R →+* W` be
homomorphisms to valuation domains such that `φ x ∣ φ y` exactly when `ψ x ∣ ψ y`. Then there are
injective local homomorphisms `i : V →+* U` and `j : W →+* U` to a valuation domain `U` with
`i ∘ φ = j ∘ ψ`. The hypothesis says that `V` and `W` induce equivalent valuations on `R`; it is
necessary, because injective local homomorphisms of valuation domains reflect divisibility. -/
theorem RingHom.exists_comp_eq_comp_of_forall_dvd_iff {R : Type*} {V : Type u} {W : Type v}
    [Ring R] [CommRing V] [IsDomain V] [ValuationRing V] [CommRing W] [IsDomain W]
    [ValuationRing W] {φ : R →+* V} {ψ : R →+* W} (h : ∀ x y, φ x ∣ φ y ↔ ψ x ∣ ψ y) :
    ∃ (U : Type max u v) (_ : CommRing U) (_ : IsDomain U) (_ : ValuationRing U) (i : V →+* U)
      (j : W →+* U), Function.Injective i ∧ IsLocalHom i ∧ Function.Injective j ∧ IsLocalHom j ∧
        i.comp φ = j.comp ψ := by
  -- the image `S` of `R` in `V × W` is a domain which embeds in `V` and in `W`; let `K₀ = Frac S`
  have hker (x : R) : φ x = 0 ↔ ψ x = 0 := by simpa using h 0 x
  let S : Subring (V × W) := (φ.prod ψ).range
  have h₁ : Function.Injective ((RingHom.fst V W).comp S.subtype) := by
    refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨_, x, rfl⟩ hx
    exact Subtype.ext (Prod.ext hx ((hker x).1 hx))
  have h₂ : Function.Injective ((RingHom.snd V W).comp S.subtype) := by
    refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨_, x, rfl⟩ hx
    exact Subtype.ext (Prod.ext ((hker x).2 hx) hx)
  have : IsDomain S := h₁.isDomain
  have h₁' : Function.Injective ((algebraMap V (FractionRing V)).comp
      ((RingHom.fst V W).comp S.subtype)) := (IsFractionRing.injective V _).comp h₁
  have h₂' : Function.Injective ((algebraMap W (FractionRing W)).comp
      ((RingHom.snd V W).comp S.subtype)) := (IsFractionRing.injective W _).comp h₂
  let K₀ := FractionRing S
  let : Algebra K₀ (FractionRing V) := (IsFractionRing.lift h₁').toAlgebra
  let : Algebra K₀ (FractionRing W) := (IsFractionRing.lift h₂').toAlgebra
  let π : R →+* K₀ := (algebraMap S K₀).comp (φ.prod ψ).rangeRestrict
  have hπ₁ (x : R) : algebraMap K₀ (FractionRing V) (π x) = algebraMap V _ (φ x) :=
    IsFractionRing.lift_algebraMap h₁' _
  have hπ₂ (x : R) : algebraMap K₀ (FractionRing W) (π x) = algebraMap W _ (ψ x) :=
    IsFractionRing.lift_algebraMap h₂' _
  -- `V` and `W` cut out the same valuation subring of `K₀`
  have hcomap : (ValuationRing.valuation V (FractionRing V)).valuationSubring.comap
      (algebraMap K₀ _) =
        (ValuationRing.valuation W (FractionRing W)).valuationSubring.comap (algebraMap K₀ _) := by
    ext z
    obtain ⟨a, b, hb, rfl⟩ : ∃ a b : R, φ b ≠ 0 ∧ π a / π b = z := by
      obtain ⟨⟨_, a, rfl⟩, ⟨_, b, rfl⟩, hb, hz⟩ := IsFractionRing.div_surjective S z
      exact ⟨a, b, fun h0 ↦ nonZeroDivisors.ne_zero hb
        (Subtype.ext (Prod.ext h0 ((hker b).1 h0))), hz⟩
    have hV := ValuationRing.valuation_div_le_valuation_div_iff_dvd (K := FractionRing V)
      (x := φ a) (x' := 1) hb one_ne_zero
    have hW := ValuationRing.valuation_div_le_valuation_div_iff_dvd (K := FractionRing W)
      (x := ψ a) (x' := 1) ((hker b).not.1 hb) one_ne_zero
    simp only [map_one, div_one, one_mul, mul_one] at hV hW
    simp only [ValuationSubring.mem_comap, Valuation.mem_valuationSubring_iff,
      map_div₀ (algebraMap K₀ _), hπ₁, hπ₂, hV, hW, h]
  -- amalgamate `Frac V` and `Frac W` over `K₀`
  obtain ⟨P, _, U, hU₁, hU₂⟩ := ValuationSubring.exists_comap_eq_of_comap_eq _ _ hcomap
  obtain ⟨i, hi, hi', hi''⟩ := ValuationRing.exists_injective_isLocalHom_of_comap_eq hU₁
  obtain ⟨j, hj, hj', hj''⟩ := ValuationRing.exists_injective_isLocalHom_of_comap_eq hU₂
  refine ⟨U, inferInstance, inferInstance, inferInstance, i, j, hi, hi', hj, hj',
    RingHom.ext fun x ↦ Subtype.ext ?_⟩
  simp only [RingHom.comp_apply, hi'', hj'', ← hπ₁, ← hπ₂]
  simp
