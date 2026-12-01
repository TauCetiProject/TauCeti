/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Flat.EquationalCriterion
import TauCeti.RingTheory.Nakayama

/-!
# Lifting residue bases of flat modules across a nilpotent ideal

Let `I` be a nilpotent ideal of a commutative ring `R`, let `S` be a commutative `R`-algebra and let
`M` be an `S`-module which is flat over `R`. This file proves that any lifts to `M` of a basis of
`M ⧸ I M` over `S ⧸ I S`, or more generally of `M ⧸ J M` over `S ⧸ J` for an ideal `J ≤ I S`, form a
basis of `M` over `S`. Nothing is assumed finite: neither the module, nor the basis, nor the
algebra.

The lifts span by Nakayama's lemma for nilpotent ideals (`Submodule.le_of_le_smul_of_isNilpotent`).
For independence, let `K` be the kernel of the map `S ^ (ι) → M` given by the lifts. Reducing
modulo `J` shows that `K` lies in `I S ^ (ι)`. Flatness of `M` over `R`, through the vanishing of
`Tor₁^R(R ⧸ I, M)` in the form `K ∩ I F = I K` (`Module.Flat.ker_inf_smul_top_eq_smul_ker`), then
gives `K ≤ I K`, hence `K = 0`.

Taking `S = R` local with nilpotent maximal ideal, for instance Artinian local, every flat module
is free, of arbitrary rank. Taking `R = O ⧸ ϖⁿ` for a discrete valuation ring `O` with uniformizer
`ϖ` and `S = R[Δ]` the group ring of a finite abelian group, a module over `S` that is flat over `R`
is free over `S` as soon as its reduction modulo `ϖ` is free over `k[Δ]`, whatever its rank. This
is the lifting step in Calegari–Geraghty's proof that the integral Čech modules of a finite étale
Galois cover with group `Δ` are free over `(O ⧸ ϖⁿ)[Δ]`.

## Main results

* `Module.Flat.ker_inf_smul_top_eq_smul_ker`: for a surjection `f : F → M` onto a flat module,
  `ker f ∩ I F = I • ker f`.
* `Module.Flat.linearIndependent_of_isNilpotent`: a family spanning modulo `J ≤ I S` and linearly
  independent modulo `J` is linearly independent.
* `Module.Basis.liftOfIsNilpotent`: lifts of a basis of `M ⧸ J M` over `S ⧸ J` form a basis of `M`.
* `Module.free_of_flat_of_isNilpotent_maximalIdeal`, `Module.free_of_flat_of_isArtinianRing`: a flat
  module over a local ring with nilpotent maximal ideal, for instance an Artinian local ring, is
  free.

## References

* C. Calegari and D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*,
  Invent. Math. 211 (2018), Section 7.2, Lemmas 7.5 to 7.7.
* The Stacks Project, [Tag 00HK](https://stacks.math.columbia.edu/tag/00HK), the equational
  criterion for flatness.
-/

public section

open Submodule

namespace Module.Flat

section Kernel

variable {R M F : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Flat R M]
  [AddCommGroup F] [Module R F]

/-- **`Tor₁^R(R ⧸ I, M) = 0` for a flat module `M`.** For a surjection `f : F → M` onto a flat
module, the elements of `I F` killed by `f` are the elements of `I • ker f`. -/
theorem ker_inf_smul_top_eq_smul_ker (I : Ideal R) {f : F →ₗ[R] M} (hf : Function.Surjective f) :
    LinearMap.ker f ⊓ I • ⊤ = I • LinearMap.ker f := by
  classical
  refine le_antisymm ?_ (le_inf smul_le_right (smul_mono_right _ le_top))
  rintro x ⟨hxK, hxI⟩
  -- Write `x = ∑ c z • z` with coefficients `c z ∈ I`.
  rw [← span_univ, ← Set.range_id] at hxI
  obtain ⟨c, hcI, rfl⟩ := (mem_ideal_smul_span_iff_exists_sum I id x).mp hxI
  -- The relation `∑ c z • f z = 0` is trivial by flatness of `M`: `f z = ∑ a z j • y j` with
  -- `∑ c z * a z j = 0`.
  have hrel : ∑ z : c.support, c z • f z = 0 := by
    rw [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.sum, map_sum] at hxK
    rw [Finset.sum_coe_sort c.support fun z ↦ c z • f z]
    simpa only [map_smul, id_eq] using hxK
  obtain ⟨k, a, y, hy, ha⟩ := isTrivialRelation_of_sum_smul_eq_zero hrel
  choose w hw using fun j ↦ hf (y j)
  -- Then `x = ∑ c z • (z - ∑ a z j • w j)`, a combination of elements of `ker f`.
  have hx : c.sum (fun z r ↦ r • id z) =
      ∑ z : c.support, c z • ((z : F) - ∑ j, a z j • w j) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, ha, zero_smul, Finset.sum_const_zero, sub_zero]
    exact (Finset.sum_coe_sort c.support fun z ↦ c z • z).symm
  rw [hx]
  refine sum_mem fun z _ ↦ smul_mem_smul (hcI z) ?_
  simp [hy z, hw]

end Kernel

section Lift

variable {R S M ι : Type*} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M] [Module S M]
  [Module R M] [IsScalarTower R S M] [Flat R M] {I : Ideal R} {J : Ideal S}

/-- **Independence of lifted residue bases.** Let `I` be a nilpotent ideal of `R` and `M` an
`S`-module flat over `R`. If `J ≤ I S`, a family `v` spans `M` modulo `J M`, and every combination
of `v` lying in `J M` has all its coefficients in `J`, then `v` is linearly independent over `S`. -/
theorem linearIndependent_of_isNilpotent (hI : IsNilpotent I) (hJ : J ≤ I.map (algebraMap R S))
    {v : ι → M} (hspan : span S (Set.range v) ⊔ J • ⊤ = ⊤)
    (hv : ∀ c : ι →₀ S, Finsupp.linearCombination S v c ∈ J • (⊤ : Submodule S M) → ∀ i, c i ∈ J) :
    LinearIndependent S v := by
  classical
  set f := Finsupp.linearCombination S v
  set K := LinearMap.ker f
  have hIS : IsNilpotent (I.map (algebraMap R S)) := hI.map (Ideal.mapHom (algebraMap R S))
  have hf : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination]
    exact top_le_iff.mp <| le_of_le_smul_of_isNilpotent hIS <|
      hspan.ge.trans (sup_le_sup_left (smul_mono_left hJ) _)
  -- The kernel `K` lies in `I S ^ (ι)`, since its elements reduce to relations modulo `J`.
  have hKI : K ≤ I.map (algebraMap R S) • ⊤ := by
    intro c hc
    rw [← Finsupp.sum_single c]
    refine sum_mem fun i _ ↦ ?_
    rw [← Finsupp.smul_single_one]
    refine smul_mem_smul (hJ (hv c ?_ i)) mem_top
    rw [LinearMap.mem_ker.mp hc]
    exact zero_mem _
  -- Flatness over `R` gives `K ∩ I S ^ (ι) = I K`, so `K ≤ I K` and `K = 0`.
  have hKK : K ≤ I.map (algebraMap R S) • K := by
    have hR := ker_inf_smul_top_eq_smul_ker I (f := f.restrictScalars R) hf
    rw [← restrictScalars_top R S, ← Ideal.smul_restrictScalars, LinearMap.ker_restrictScalars,
      ← Ideal.smul_restrictScalars, ← restrictScalars_inf] at hR
    exact fun c hc ↦ (restrictScalars_injective R _ _ hR).le ⟨hc, hKI hc⟩
  rw [LinearIndependent, ← LinearMap.ker_eq_bot]
  exact eq_bot_of_le_smul_of_isNilpotent hIS hKK

end Lift

end Module.Flat

namespace Module.Basis

variable {R S M ι : Type*} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M] [Module S M]
  [Module R M] [IsScalarTower R S M] [Module.Flat R M] {I : Ideal R} {J : Ideal S}

/-- **Lifting a residue basis across a nilpotent ideal.** Let `I` be a nilpotent ideal of `R`, `M`
an `S`-module flat over `R` and `J ≤ I S`. Any lifts `v` of a basis `b` of `M ⧸ J M` over `S ⧸ J`
form a basis of `M` over `S`. -/
noncomputable def liftOfIsNilpotent (hI : IsNilpotent I) (hJ : J ≤ I.map (algebraMap R S))
    (b : Basis ι (S ⧸ J) (M ⧸ J • (⊤ : Submodule S M))) (v : ι → M)
    (hv : ∀ i, Submodule.Quotient.mk (v i) = b i) : Basis ι S M :=
  have hspan : span S (Set.range v) ⊔ J • ⊤ = ⊤ := by
    rw [sup_comm, ← comap_map_mkQ, map_span, ← Set.range_comp]
    have : (J • ⊤ : Submodule S M).mkQ ∘ v = b := funext hv
    rw [this, ← restrictScalars_span S (S ⧸ J) Ideal.Quotient.mk_surjective, b.span_eq,
      restrictScalars_top, comap_top]
  have hmk (c : ι →₀ S) : (J • ⊤ : Submodule S M).mkQ (Finsupp.linearCombination S v c) =
      Finsupp.linearCombination (S ⧸ J) b (c.mapRange (Ideal.Quotient.mk J) (map_zero _)) := by
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
      Finsupp.sum_mapRange_index (h := fun i a ↦ a • b i) fun _ ↦ zero_smul _ _, map_finsuppSum]
    refine Finsupp.sum_congr fun i _ ↦ ?_
    rw [map_smul, mkQ_apply, ← hv, Module.Quotient.mk_smul_mk, Submodule.Quotient.mk_smul]
  .mk (Flat.linearIndependent_of_isNilpotent hI hJ hspan fun c hc i ↦ by
      have h0 := linearIndependent_iff.mp b.linearIndependent
        (c.mapRange (Ideal.Quotient.mk J) (map_zero _))
        (by rw [← hmk, mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hc)
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      simpa using DFunLike.congr_fun h0 i)
    (le_of_le_smul_of_isNilpotent (hI.map (Ideal.mapHom (algebraMap R S))) <|
      hspan.ge.trans (sup_le_sup_left (smul_mono_left hJ) _))

@[simp]
theorem coe_liftOfIsNilpotent (hI : IsNilpotent I) (hJ : J ≤ I.map (algebraMap R S))
    (b : Basis ι (S ⧸ J) (M ⧸ J • (⊤ : Submodule S M))) (v : ι → M)
    (hv : ∀ i, Submodule.Quotient.mk (v i) = b i) : ⇑(b.liftOfIsNilpotent hI hJ v hv) = v := by
  simp [liftOfIsNilpotent]

end Module.Basis

namespace Module

open IsLocalRing

variable {R M : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M] [Flat R M]

/-- **Flat modules over a local ring with nilpotent maximal ideal are free**, of arbitrary rank:
any lifts of a basis of `M ⧸ 𝔪 M` over the residue field form a basis of `M`. Unlike
`Module.free_of_flat_of_isLocalRing`, `M` need not be finitely generated. -/
theorem free_of_flat_of_isNilpotent_maximalIdeal (h : IsNilpotent (maximalIdeal R)) : Free R M := by
  let := Ideal.Quotient.field (maximalIdeal R)
  let b := Free.chooseBasis (R ⧸ maximalIdeal R) (M ⧸ maximalIdeal R • (⊤ : Submodule R M))
  choose v hv using fun i ↦ Submodule.Quotient.mk_surjective _ (b i)
  exact .of_basis (b.liftOfIsNilpotent h (by rw [Algebra.algebraMap_self, Ideal.map_id]) v hv)

/-- **Flat modules over an Artinian local ring are free**, of arbitrary rank. -/
theorem free_of_flat_of_isArtinianRing [IsArtinianRing R] : Free R M :=
  free_of_flat_of_isNilpotent_maximalIdeal <| by
    simpa [← Ideal.jacobson_bot, jacobson_eq_maximalIdeal ⊥ bot_ne_top] using
      IsArtinianRing.isNilpotent_jacobson R

end Module
