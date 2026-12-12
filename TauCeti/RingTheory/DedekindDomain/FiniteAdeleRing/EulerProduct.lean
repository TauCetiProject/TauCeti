/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Submodule.Zeta
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SubmoduleLocal
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The Euler product of the submodule zeta function of `Ô^ι`

Let `R` be a Dedekind domain with fraction field `K`, `Ô` its integral finite adeles, `𝒪_v` the
integers of the completion of `K` at a height one prime `v` of `R`, and `ι` any type. The
submodules of finite index `M` of `Ô^ι` correspond to the families `(M_v)_v` of submodules of
finite index of the `𝒪_v^ι` that are `⊤` at almost all places
(`IsDedekindDomain.FiniteAdeleRing.finiteIndexSubmoduleEquiv`), and
`[Ô^ι : M] = ∏_v [𝒪_v^ι : M_v]`
(`IsDedekindDomain.FiniteAdeleRing.cardQuot_finiteIndexSubmoduleEquiv_symm_apply`).
Since `[𝒪_v^ι : ⊤] = 1`, the submodule zeta function `ζ_N(s) = ∑_M [N : M]^(-s)` of `Ô^ι` is
therefore the product over the places of the local zeta functions, read in `[0, ∞]` as the
supremum of the finite partial products (`ENNReal.tsum_finprod_eq_iSup_prod_tsum`):
`ζ_{Ô^ι}(s) = ⨆_S ∏_{v ∈ S} ζ_{𝒪_v^ι}(s)`. For `ι` with one element this is the Euler product of
the ideal zeta function of `Ô`.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.submoduleZeta_pi_integralAdeles_eq_iSup_prod`:
  `ζ_{Ô^ι}(s) = ⨆_S ∏_{v ∈ S} ζ_{𝒪_v^ι}(s)`, the supremum over the finite sets `S` of places.
* `IsDedekindDomain.FiniteAdeleRing.submoduleZeta_integralAdeles_eq_iSup_prod`:
  `ζ_Ô(s) = ⨆_S ∏_{v ∈ S} ζ_{𝒪_v}(s)`.

## References

* The folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207.
-/

public section

open IsDedekindDomain HeightOneSpectrum
open scoped ENNReal

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K]

variable (K) in
/-- The submodule `⊤` of `𝒪_v^ι`, as a submodule of finite index. -/
private noncomputable def topFiniteIndex (ι : Type*) (v : HeightOneSpectrum R) :
    {M : Submodule (v.adicCompletionIntegers K) (ι → v.adicCompletionIntegers K) //
      M.cardQuot ≠ 0} :=
  ⟨⊤, by simp⟩

/-- The submodule underlying `topFiniteIndex K ι v` is `⊤`. -/
private theorem coe_topFiniteIndex (ι : Type*) (v : HeightOneSpectrum R) :
    (topFiniteIndex K ι v).val = ⊤ :=
  rfl

variable (K) in
/-- The families of submodules of finite index of the `𝒪_v^ι` that differ from `⊤` at finitely
many places, written as families in the subtypes of submodules of finite index or as families of
submodules with two conditions. -/
private def finiteFamilyEquiv (ι : Type*) :
    {p : ∀ v : HeightOneSpectrum R,
        {M : Submodule (v.adicCompletionIntegers K) (ι → v.adicCompletionIntegers K) //
          M.cardQuot ≠ 0} //
      {v | p v ≠ topFiniteIndex K ι v}.Finite} ≃
    {p : ∀ v : HeightOneSpectrum R,
        Submodule (v.adicCompletionIntegers K) (ι → v.adicCompletionIntegers K) //
      {v | p v ≠ ⊤}.Finite ∧ ∀ v, (p v).cardQuot ≠ 0} where
  toFun p := ⟨fun v ↦ (p.val v).val, by
      simpa only [ne_eq, Subtype.ext_iff, coe_topFiniteIndex] using p.property,
    fun v ↦ (p.val v).property⟩
  invFun p := ⟨fun v ↦ ⟨p.val v, p.property.2 v⟩, by
    simpa only [ne_eq, Subtype.ext_iff, coe_topFiniteIndex] using p.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The submodules of the family `finiteFamilyEquiv K ι p` are those underlying `p`. -/
@[simp]
private theorem coe_finiteFamilyEquiv_apply {ι : Type*}
    (p : {p : ∀ v : HeightOneSpectrum R,
        {M : Submodule (v.adicCompletionIntegers K) (ι → v.adicCompletionIntegers K) //
          M.cardQuot ≠ 0} //
      {v | p v ≠ topFiniteIndex K ι v}.Finite}) (v : HeightOneSpectrum R) :
    (finiteFamilyEquiv K ι p).val v = (p.val v).val :=
  rfl

/-- **The Euler product of the submodule zeta function of `Ô^ι`.** For every type `ι` and every
`s`, `∑_M [Ô^ι : M]^(-s)`, the sum over the submodules of finite index of `Ô^ι`, is the
supremum over the finite sets `S` of height one primes of `∏_{v ∈ S} ∑_{M_v} [𝒪_v^ι : M_v]^(-s)`,
the inner sums running over the submodules of finite index of `𝒪_v^ι`. -/
theorem submoduleZeta_pi_integralAdeles_eq_iSup_prod (ι : Type*) (s : ℕ) :
    Module.submoduleZeta (integralAdeles R K) (ι → integralAdeles R K) s =
      ⨆ S : Finset (HeightOneSpectrum R), ∏ v ∈ S,
        Module.submoduleZeta (v.adicCompletionIntegers K) (ι → v.adicCompletionIntegers K) s := by
  have h_top (v : HeightOneSpectrum R) :
      ((topFiniteIndex K ι v).val.cardQuot : ℝ≥0∞)⁻¹ ^ s = 1 := by
    simp [coe_topFiniteIndex]
  simp only [Module.submoduleZeta_def]
  refine Eq.trans ?_ (ENNReal.tsum_finprod_eq_iSup_prod_tsum (topFiniteIndex K ι)
    (fun v M ↦ (M.val.cardQuot : ℝ≥0∞)⁻¹ ^ s) h_top)
  rw [← (finiteIndexSubmoduleEquiv K ι).symm.tsum_eq, ← (finiteFamilyEquiv K ι).tsum_eq]
  refine tsum_congr fun p ↦ ?_
  -- Outside the finite set `S` where `p` differs from `⊤`, the local factors are `1`.
  let S := p.property.toFinset
  have h_off {v : HeightOneSpectrum R} (hv : v ∉ S) : p.val v = topFiniteIndex K ι v := by
    simpa [S] using hv
  rw [cardQuot_finiteIndexSubmoduleEquiv_symm_apply _ (S := S) fun v hv ↦ by
      rw [coe_finiteFamilyEquiv_apply, h_off hv, coe_topFiniteIndex],
    finprod_eq_prod_of_mulSupport_subset (s := S) _ fun v hv ↦ by_contra fun h ↦
      hv ((congrArg (fun M ↦ (M.val.cardQuot : ℝ≥0∞)⁻¹ ^ s) (h_off h)).trans (h_top v))]
  simp only [coe_finiteFamilyEquiv_apply, Nat.cast_prod, Finset.prod_pow]
  rw [ENNReal.prod_inv_distrib fun _ _ _ _ _ ↦ .inr (ENNReal.natCast_ne_top _)]

/-- **The Euler product of the ideal zeta function of `Ô`.** For every `s`,
`∑_I [Ô : I]^(-s)`, the sum over the ideals of finite index of `Ô`, is the supremum over the
finite sets `S` of height one primes of `∏_{v ∈ S} ∑_{I_v} [𝒪_v : I_v]^(-s)`, the inner sums
running over the ideals of finite index of `𝒪_v`. -/
theorem submoduleZeta_integralAdeles_eq_iSup_prod (s : ℕ) :
    Module.submoduleZeta (integralAdeles R K) (integralAdeles R K) s =
      ⨆ S : Finset (HeightOneSpectrum R), ∏ v ∈ S,
        Module.submoduleZeta (v.adicCompletionIntegers K) (v.adicCompletionIntegers K) s := by
  -- `Unit → A` is linearly equivalent to `A`, globally and at every place.
  rw [← Module.submoduleZeta_congr
    (LinearEquiv.funUnique Unit (integralAdeles R K) (integralAdeles R K)) s,
    submoduleZeta_pi_integralAdeles_eq_iSup_prod]
  exact iSup_congr fun S ↦ Finset.prod_congr rfl fun v _ ↦ Module.submoduleZeta_congr
    (LinearEquiv.funUnique Unit (v.adicCompletionIntegers K) (v.adicCompletionIntegers K)) s

end IsDedekindDomain.FiniteAdeleRing
