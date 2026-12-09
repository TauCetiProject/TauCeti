/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CosetExpansion
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocalCoset
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocallyCompact
public import TauCeti.Topology.Algebra.RestrictedProduct.Finprod
public import TauCeti.Topology.Algebra.RestrictedProduct.Pi

/-!
# Factorisation of test functions on the finite adeles over the places

Let `R` be a Dedekind domain with fraction field `K` and `ι` a finite type. Combining the coset
expansion `IsDedekindDomain.FiniteAdeleRing.exists_eq_sum_prod_indicator_finiteAdelicIdeal` with
the factorisation of coset indicators over the places
(`IsDedekindDomain.FiniteAdeleRing.prod_indicator_finiteAdelicIdeal_sub_eq_finprod`), this file
shows that every locally constant compactly supported function on `𝔸_f^ι` is a finite linear
combination of products `x ↦ ∏ᶠ v, f_v (x_v)` over the places
(`IsDedekindDomain.FiniteAdeleRing.exists_eq_sum_finprod_indicator_pi_localCoset`). Each `f_v` is
the indicator of an open box `∏ᵢ (yᵢ,v + tᵢ,v O_v)` in `K_v^ι`, compact when `O_v` is, and `f_v`
is the indicator of `O_v^ι` for all but finitely many `v`
(`IsDedekindDomain.FiniteAdeleRing.eventually_pi_localCoset_eq`). On `𝔸_f` itself, each `f_v` is
the indicator of a local coset `y_v + t_v O_v`
(`IsDedekindDomain.FiniteAdeleRing.exists_eq_sum_finprod_indicator_localCoset`).

Conversely, if `f_v : K_v^ι → M` is locally constant with compact support for every `v` and
`f_v = 1_{O_v^ι}` for all but finitely many `v`, then `x ↦ ∏ᶠ v, f_v (x_v)` is locally constant
(`IsDedekindDomain.FiniteAdeleRing.isLocallyConstant_pi_finprod`) with compact support
(`IsDedekindDomain.FiniteAdeleRing.hasCompactSupport_pi_finprod`, which needs only the compact
supports and `f_v = 1_{O_v^ι}` for almost all `v`) on `𝔸_f^ι`.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels
  and A. Fröhlich, eds., *Algebraic Number Theory* (1967), §3.2.
-/

public section
noncomputable section

open Filter Set
open scoped RestrictedProduct

namespace IsDedekindDomain.FiniteAdeleRing

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- **Factorisation of test functions on `𝔸_f` over the places.** A locally constant compactly
supported function `g` on `𝔸_f` is a finite sum, over the points `y` of a finite set, of `g (y)`
times the product over the places `v` of the indicator of the local coset `y_v + t_v O_v` at
`x_v`. For each `y` this coset is `O_v` at all but finitely many places
(`eventually_localCoset_eq`), and its indicator is locally constant, with compact support when
`O_v` is compact. -/
theorem exists_eq_sum_finprod_indicator_localCoset {M : Type*} [CommSemiring M]
    {g : 𝔸ᶠ[R, K] → M} (hg : IsLocallyConstant g) (hgc : HasCompactSupport g) :
    ∃ (t : 𝔸ᶠ[R, K]ˣ) (s : Finset 𝔸ᶠ[R, K]), ∀ x, g x = ∑ y ∈ s, g y *
      ∏ᶠ v, (localCoset t y v).indicator 1 (x v) := by
  obtain ⟨t, s, hs⟩ := exists_eq_sum_indicator_finiteAdelicIdeal hg hgc
  refine ⟨t, s, fun x ↦ (hs x).trans (Finset.sum_congr rfl fun y _ ↦ ?_)⟩
  rw [← indicator_finiteAdelicIdeal_sub_eq_finprod, ← smul_eq_mul, smul_indicator_one_apply]

/-- **Factorisation of test functions on `𝔸_f^ι` over the places.** A locally constant compactly
supported function `g` on `𝔸_f^ι` is a finite sum, over the points `y` of a finite set, of
`g (y)` times the product over the places `v` of the indicator of the open box
`∏ᵢ (yᵢ,v + tᵢ,v O_v)` at `x_v`. For each `y` this box is `O_v^ι` at all but finitely many
places (`eventually_pi_localCoset_eq`), and its indicator is locally constant, with compact support
when `O_v` is compact. -/
theorem exists_eq_sum_finprod_indicator_pi_localCoset {ι M : Type*} [Finite ι] [CommSemiring M]
    {g : (ι → 𝔸ᶠ[R, K]) → M} (hg : IsLocallyConstant g) (hgc : HasCompactSupport g) :
    ∃ (t : ι → 𝔸ᶠ[R, K]ˣ) (s : Finset (ι → 𝔸ᶠ[R, K])), ∀ x, g x = ∑ y ∈ s, g y *
      ∏ᶠ v, ((univ : Set ι).pi fun i ↦ localCoset (t i) (y i) v).indicator 1 fun i ↦ x i v := by
  have := Fintype.ofFinite ι
  obtain ⟨t, s, hs⟩ := exists_eq_sum_prod_indicator_finiteAdelicIdeal hg hgc
  refine ⟨t, s, fun x ↦ (hs x).trans (Finset.sum_congr rfl fun y _ ↦ ?_)⟩
  rw [prod_indicator_finiteAdelicIdeal_sub_eq_finprod]

/-! ### Products of local test functions -/

section Finprod

variable {ι M : Type*} [Finite ι] [CommMonoidWithZero M]
  {f : ∀ v : HeightOneSpectrum R, (ι → v.adicCompletion K) → M}

/-- The swap of coordinates `𝔸_f^ι ≃ Πʳ v, [K_v^ι, O_v^ι]`. -/
private noncomputable abbrev piSwap :
    (ι → Πʳ v : HeightOneSpectrum R, [v.adicCompletion K, v.adicCompletionIntegers K]) ≃ₜ+
      Πʳ v : HeightOneSpectrum R, [ι → v.adicCompletion K,
        (AddSubgroup.pi univ fun _ : ι ↦ AddSubgroup.ofClass (v.adicCompletionIntegers K) :
          Set (ι → v.adicCompletion K))] :=
  TauCeti.addPiRestrictedProductContinuousAddEquiv _
    fun _ ↦ (instFactIsOpenAdicCompletionIntegers (R := R) (K := K)).out

/-- The `v`-coordinate of `piSwap x` is `(x_i,v)_i`. -/
private theorem piSwap_apply
    (x : ι → Πʳ v : HeightOneSpectrum R, [v.adicCompletion K, v.adicCompletionIntegers K])
    (v : HeightOneSpectrum R) :
    piSwap x v = fun i ↦ x i v := by
  funext i
  simp only [TauCeti.coe_addPiRestrictedProductContinuousAddEquiv,
    TauCeti.addPiRestrictedProduct_apply]

/-- Through `piSwap`, `x ↦ ∏ᶠ v, f_v (x_v)` is the restricted product of the `f_v`. -/
private theorem finprod_eq_comp_piSwap :
    (fun x : ι → 𝔸ᶠ[R, K] ↦ ∏ᶠ v, f v fun i ↦ x i v) =
      (fun y ↦ ∏ᶠ v, f v (y v)) ∘ piSwap (R := R) (K := K) (ι := ι) :=
  -- `𝔸ᶠ[R, K]` is by definition `Πʳ v, [K_v, O_v]`, with the same coordinates, so `piSwap_apply`
  -- applies to `x`.
  funext fun x ↦ finprod_congr fun v ↦ congrArg (f v) (piSwap_apply x v).symm

/-- **Restricted tensors of locally constant functions are locally constant.** If every
`f_v : K_v^ι → M` is locally constant and `f_v = 1_{O_v^ι}` for all but finitely many places `v`,
then `x ↦ ∏ᶠ v, f_v (x_v)` is locally constant on `𝔸_f^ι`. -/
theorem isLocallyConstant_pi_finprod (hf : ∀ v, IsLocallyConstant (f v))
    (hfO : ∀ᶠ v in cofinite, f v = ((univ : Set ι).pi fun _ ↦
      (v.adicCompletionIntegers K : Set (v.adicCompletion K))).indicator 1) :
    IsLocallyConstant fun x : ι → 𝔸ᶠ[R, K] ↦ ∏ᶠ v, f v fun i ↦ x i v := by
  rw [finprod_eq_comp_piSwap]
  refine (RestrictedProduct.isLocallyConstant_finprod hf ?_).comp_continuous (map_continuous _)
  simpa only [AddSubgroup.coe_pi, AddSubgroup.coe_ofClass] using hfO

/-- **Restricted tensors of compactly supported functions have compact support.** If every
`f_v : K_v^ι → M` has compact support and `f_v = 1_{O_v^ι}` for all but finitely many places `v`,
then `x ↦ ∏ᶠ v, f_v (x_v)` has compact support on `𝔸_f^ι`. -/
theorem hasCompactSupport_pi_finprod (hfc : ∀ v, HasCompactSupport (f v))
    (hfO : ∀ᶠ v in cofinite, f v = ((univ : Set ι).pi fun _ ↦
      (v.adicCompletionIntegers K : Set (v.adicCompletion K))).indicator 1) :
    HasCompactSupport fun x : ι → 𝔸ᶠ[R, K] ↦ ∏ᶠ v, f v fun i ↦ x i v := by
  rw [finprod_eq_comp_piSwap]
  refine (RestrictedProduct.hasCompactSupport_finprod hfc (.of_forall fun v ↦ ?_)
    ?_).comp_homeomorph piSwap.toHomeomorph
  · have hO : IsClosed (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
      Valued.isClosed_valuationSubring _
    simpa only [AddSubgroup.coe_pi, AddSubgroup.coe_ofClass] using
      isClosed_set_pi fun (_ : ι) _ ↦ hO
  · simpa only [AddSubgroup.coe_pi, AddSubgroup.coe_ofClass] using hfO

end Finprod

end IsDedekindDomain.FiniteAdeleRing
