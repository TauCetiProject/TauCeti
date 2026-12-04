/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CosetExpansion
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocalCoset

/-!
# Factorisation of test functions on the finite adeles over the places

Let `R` be a Dedekind domain with fraction field `K` and `ι` a finite type. Combining the coset
expansion `IsDedekindDomain.FiniteAdeleRing.exists_eq_sum_prod_indicator_finiteAdelicIdeal` with
the factorisation of coset indicators over the places
(`IsDedekindDomain.FiniteAdeleRing.prod_indicator_finiteAdelicIdeal_sub_eq_finprod`), this file
shows that every locally constant compactly supported function on `𝔸_f^ι` is a finite linear
combination of products `x ↦ ∏ᶠ v, f_v (x_v)` over the places
(`IsDedekindDomain.FiniteAdeleRing.exists_eq_sum_finprod_indicator_localCoset`). Each `f_v` is the
indicator of an open box `∏ᵢ (yᵢ,v + tᵢ,v O_v)` in `K_v^ι`, compact when `O_v` is, and `f_v` is
the indicator of `O_v^ι` for all but finitely many `v`
(`IsDedekindDomain.FiniteAdeleRing.eventually_pi_localCoset_eq`).

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels
  and A. Fröhlich, eds., *Algebraic Number Theory* (1967), §3.2.
-/

public section
noncomputable section

open Set

namespace IsDedekindDomain.FiniteAdeleRing

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- **Factorisation of test functions on `𝔸_f^ι` over the places.** A locally constant compactly
supported function `g` on `𝔸_f^ι` is a finite sum, over the points `y` of a finite set, of
`g (y)` times the product over the places `v` of the indicator of the open box
`∏ᵢ (yᵢ,v + tᵢ,v O_v)` at `x_v`. For each `y` this box is `O_v^ι` at all but finitely many
places (`eventually_pi_localCoset_eq`), and its indicator is locally constant, with compact support
when `O_v` is compact. -/
theorem exists_eq_sum_finprod_indicator_localCoset {ι M : Type*} [Finite ι] [CommSemiring M]
    {g : (ι → 𝔸ᶠ[R, K]) → M} (hg : IsLocallyConstant g) (hgc : HasCompactSupport g) :
    ∃ (t : ι → 𝔸ᶠ[R, K]ˣ) (s : Finset (ι → 𝔸ᶠ[R, K])), ∀ x, g x = ∑ y ∈ s, g y *
      ∏ᶠ v, ((univ : Set ι).pi fun i ↦ localCoset (t i) (y i) v).indicator 1 fun i ↦ x i v := by
  have := Fintype.ofFinite ι
  obtain ⟨t, s, hs⟩ := exists_eq_sum_prod_indicator_finiteAdelicIdeal hg hgc
  refine ⟨t, s, fun x ↦ (hs x).trans (Finset.sum_congr rfl fun y _ ↦ ?_)⟩
  rw [prod_indicator_finiteAdelicIdeal_sub_eq_finprod]

end IsDedekindDomain.FiniteAdeleRing
