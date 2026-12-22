/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.RingTheory.Jacobson.TNilpotent

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Smooth.Quotient
import TauCeti.LinearAlgebra.Basis.ExtendedIdeal
import TauCeti.RingTheory.AdicCompletion.Pi

/-!
# Lifting residue bases of flat modules across a nilpotent ideal

Let `I` be an ideal of a commutative ring `R`, let `S` be a commutative `R`-algebra such that `I S`
is left T-nilpotent (for instance `I` nilpotent), and let `M` be an `S`-module which is flat over
`R`. This file proves that any lifts to `M` of a basis of `M ⧸ I M` over `S ⧸ I S`, or more
generally of `M ⧸ J M` over `S ⧸ J` for an ideal `J ≤ I S`, form a basis of `M` over `S`. Nothing is
assumed finite: neither the module, nor the basis, nor the algebra.

The lifts span by Nakayama's lemma for all modules over a left T-nilpotent ideal
(`TauCeti.IsLeftTNilpotent.isSuperfluous_smul_top`). For independence, let `K` be the kernel of the
map `S ^ (ι) → M` given by the lifts. Reducing modulo `J` shows that `K` lies in `I S ^ (ι)`.
Flatness of `M` over `R`, through the vanishing of `Tor₁^R(R ⧸ I, M)` in the form `K ∩ I F = I K`
(Mathlib's `LinearMap.ker_inf_smul_top_eq_smul_of_flat`), then gives `K = I K`, hence `K = 0` by
the same Nakayama lemma (`TauCeti.IsLeftTNilpotent.subsingleton_of_smul_top_eq_top`).

Taking `S = R` local with left T-nilpotent maximal ideal, for instance Artinian local, every flat
module is free, of arbitrary rank. Taking `R = O ⧸ ϖⁿ` for a discrete valuation ring `O` with
uniformizer `ϖ` and `S = R[Δ]` the group ring of a finite abelian group, a module over `S` that is
flat over `R` is free over `S` as soon as its reduction modulo `ϖ` is free over `k[Δ]`, whatever its
rank. This is the lifting step in Calegari–Geraghty's proof that the integral Čech modules of a
finite étale Galois cover with group `Δ` are free over `(O ⧸ ϖⁿ)[Δ]`.

## Main results

* `Module.Flat.linearIndependent_of_isLeftTNilpotent`: a family spanning modulo `J ≤ I S` and
  linearly independent modulo `J` is linearly independent.
* `Module.Basis.liftOfIsLeftTNilpotent`: lifts of a basis of `M ⧸ J M` over `S ⧸ J` form a basis of
  `M`.
* `Module.free_of_flat_of_isLeftTNilpotent_maximalIdeal`: a flat module over a local ring with left
  T-nilpotent maximal ideal is free; `Module.free_of_flat_of_isNilpotent_maximalIdeal` and
  `Module.free_of_flat_of_isArtinianRing` are the nilpotent and Artinian cases.
* `Module.Flat.rank_baseChange_residueField_le`: over any local ring, the residue dimension
  `dim_k (k ⊗ M)` of a flat module is at most its rank, since lifts of linearly independent residues
  are linearly independent.
* `Module.Flat.finite_of_rank_lt_aleph0`: over a local ring `R` that is `𝔪`-adically precomplete,
  an `𝔪`-adically separated flat module of finite rank is finitely generated.

## References

* C. Calegari and D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*,
  Invent. Math. 211 (2018), Section 7.2, Lemmas 7.5 to 7.7.
-/

public section

open Submodule TauCeti

namespace Module.Flat

section Lift

variable {R S M ι : Type*} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M] [Module S M]
  [Module R M] [IsScalarTower R S M] [Flat R M] {I : Ideal R} {J : Ideal S}

omit [Module R M] [IsScalarTower R S M] [Flat R M] in
/-- A family spanning `M` modulo `J M`, for `J ≤ I S` with `I S` left T-nilpotent, spans `M`, by
Nakayama's lemma for all modules. -/
private theorem span_eq_top_of_isLeftTNilpotent
    (hI : IsLeftTNilpotent (I.map (algebraMap R S) : Set S)) (hJ : J ≤ I.map (algebraMap R S))
    {v : ι → M} (hspan : span S (Set.range v) ⊔ J • ⊤ = ⊤) : span S (Set.range v) = ⊤ :=
  (hI.mono hJ).isSuperfluous_smul_top.eq_top_of_sup_eq_top (by rwa [sup_comm] at hspan)

/-- **Independence of lifted residue bases.** Let `I` be an ideal of `R` whose extension `I S` is
left T-nilpotent, for instance a nilpotent ideal, and `M` an `S`-module flat over `R`. If `J ≤ I S`,
a family `v` spans `M` modulo `J M`, and every combination of `v` lying in `J M` has all its
coefficients in `J`, then `v` is linearly independent over `S`. -/
theorem linearIndependent_of_isLeftTNilpotent
    (hI : IsLeftTNilpotent (I.map (algebraMap R S) : Set S)) (hJ : J ≤ I.map (algebraMap R S))
    {v : ι → M} (hspan : span S (Set.range v) ⊔ J • ⊤ = ⊤)
    (hv : ∀ c : ι →₀ S, Finsupp.linearCombination S v c ∈ J • (⊤ : Submodule S M) → ∀ i, c i ∈ J) :
    LinearIndependent S v := by
  classical
  set f := Finsupp.linearCombination S v
  set K := LinearMap.ker f
  have hf : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination]
    exact span_eq_top_of_isLeftTNilpotent hI hJ hspan
  -- The kernel `K` lies in `I S ^ (ι)`, since its elements reduce to relations modulo `J`.
  have hKI : K ≤ I.map (algebraMap R S) • ⊤ := by
    intro c hc
    rw [← Finsupp.sum_single c]
    refine sum_mem fun i _ ↦ ?_
    rw [← Finsupp.smul_single_one]
    refine smul_mem_smul (hJ (hv c ?_ i)) mem_top
    rw [LinearMap.mem_ker.mp hc]
    exact zero_mem _
  -- Flatness over `R` gives `K ∩ I S ^ (ι) = I K`, so `K ≤ I K`.
  have hKK : K ≤ I.map (algebraMap R S) • K := by
    intro c hc
    have hR := LinearMap.ker_inf_smul_top_eq_smul_of_flat I (f.restrictScalars R) hf
    have hcI : c ∈ (I.map (algebraMap R S) • ⊤ : Submodule S (ι →₀ S)).restrictScalars R :=
      hKI hc
    rw [Ideal.smul_restrictScalars] at hcI
    have hcK : c ∈ I • K.restrictScalars R := hR.le ⟨hc, hcI⟩
    rwa [← Ideal.smul_restrictScalars] at hcK
  -- Then `I S • K = K`, and `K = 0` by Nakayama's lemma for all modules.
  have : Subsingleton K := hI.subsingleton_of_smul_top_eq_top <|
    map_injective_of_injective K.injective_subtype <| by
      rw [map_smul'', map_subtype_top]
      exact le_antisymm smul_le_right hKK
  rw [LinearIndependent, ← LinearMap.ker_eq_bot]
  exact eq_bot_of_subsingleton

end Lift

end Module.Flat

namespace Module.Basis

variable {R S M ι : Type*} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M] [Module S M]
  [Module R M] [IsScalarTower R S M] [Module.Flat R M] {I : Ideal R} {J : Ideal S}

/-- **Lifting a residue basis across a left T-nilpotent ideal.** Let `I` be an ideal of `R` whose
extension `I S` is left T-nilpotent, for instance a nilpotent ideal, `M` an `S`-module flat over
`R` and `J ≤ I S`. Any lifts `v` of a basis `b` of `M ⧸ J M` over `S ⧸ J` form a basis of `M` over
`S`. -/
noncomputable def liftOfIsLeftTNilpotent (hI : IsLeftTNilpotent (I.map (algebraMap R S) : Set S))
    (hJ : J ≤ I.map (algebraMap R S)) (b : Basis ι (S ⧸ J) (M ⧸ J • (⊤ : Submodule S M)))
    (v : ι → M) (hv : ∀ i, Submodule.Quotient.mk (v i) = b i) : Basis ι S M :=
  have hspan : span S (Set.range v) ⊔ J • ⊤ = ⊤ := by
    rw [sup_comm, ← comap_map_mkQ, map_span, ← Set.range_comp]
    simp [Function.comp_def, hv, ← restrictScalars_span S (S ⧸ J) Ideal.Quotient.mk_surjective]
  .mk (Flat.linearIndependent_of_isLeftTNilpotent hI hJ hspan fun c hc i ↦ by
      have h0 := linearIndependent_iff.mp b.linearIndependent
        (c.mapRange (Ideal.Quotient.mk J) (map_zero _))
        (by rw [← Quotient.mk_linearCombination_eq_linearCombination_mapRange hv,
          Quotient.mk_eq_zero]; exact hc)
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      simpa using DFunLike.congr_fun h0 i)
    (Flat.span_eq_top_of_isLeftTNilpotent hI hJ hspan).ge

@[simp]
theorem coe_liftOfIsLeftTNilpotent (hI : IsLeftTNilpotent (I.map (algebraMap R S) : Set S))
    (hJ : J ≤ I.map (algebraMap R S)) (b : Basis ι (S ⧸ J) (M ⧸ J • (⊤ : Submodule S M)))
    (v : ι → M) (hv : ∀ i, Submodule.Quotient.mk (v i) = b i) :
    ⇑(b.liftOfIsLeftTNilpotent hI hJ v hv) = v := by
  simp [liftOfIsLeftTNilpotent]

end Module.Basis

open IsLocalRing

namespace Module

variable {R M : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M] [Flat R M]

/-- **Flat modules over a local ring with left T-nilpotent maximal ideal are free**, of arbitrary
rank. Unlike `Module.free_of_flat_of_isLocalRing`, `M` need not be finitely generated. For an
explicit basis of `M` lifting a basis of `M ⧸ 𝔪 M` over the residue field, see
`Module.Basis.liftOfIsLeftTNilpotent` with `S = R` and `I = J = 𝔪`. Independence of such lifts holds
over any local ring by Mathlib's `IsLocalRing.linearIndependent_of_flat`. -/
theorem free_of_flat_of_isLeftTNilpotent_maximalIdeal
    (h : IsLeftTNilpotent (maximalIdeal R : Set R)) : Free R M := by
  let := Ideal.Quotient.field (maximalIdeal R)
  let b := Free.chooseBasis (R ⧸ maximalIdeal R) (M ⧸ maximalIdeal R • (⊤ : Submodule R M))
  choose v hv using fun i ↦ Submodule.Quotient.mk_surjective _ (b i)
  have hmap : (maximalIdeal R).map (algebraMap R R) = maximalIdeal R := by
    rw [Algebra.algebraMap_self, Ideal.map_id]
  exact .of_basis (b.liftOfIsLeftTNilpotent (by rwa [hmap]) hmap.ge v hv)

/-- **Flat modules over a local ring with nilpotent maximal ideal are free**, of arbitrary rank. -/
theorem free_of_flat_of_isNilpotent_maximalIdeal (h : IsNilpotent (maximalIdeal R)) : Free R M :=
  free_of_flat_of_isLeftTNilpotent_maximalIdeal (.of_isNilpotent h)

/-- **Flat modules over an Artinian local ring are free**, of arbitrary rank. -/
theorem free_of_flat_of_isArtinianRing [IsArtinianRing R] : Free R M :=
  free_of_flat_of_isNilpotent_maximalIdeal <|
    ringJacobson_eq_maximalIdeal R ▸ IsArtinianRing.isNilpotent_jacobson R

end Module

section Rank

universe u v

open IsLocalRing TensorProduct

variable {R : Type u} {M : Type v} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
  [Module.Flat R M]

/-- **The residue dimension of a flat module over a local ring is at most its rank.** Lifts to `M`
of linearly independent vectors of `k ⊗ M` are linearly independent
(`IsLocalRing.linearIndependent_of_flat`). Nothing is assumed finite. -/
theorem Module.Flat.rank_baseChange_residueField_le :
    Module.rank (ResidueField R) (ResidueField R ⊗[R] M) ≤ Cardinal.lift.{u} (Module.rank R M) := by
  let b := Module.Free.chooseBasis (ResidueField R) (ResidueField R ⊗[R] M)
  obtain ⟨v, hv⟩ := (TensorProduct.mk_surjective R M (ResidueField R)
    residue_surjective).comp_left b
  have hli := IsLocalRing.linearIndependent_of_flat v (hv ▸ b.linearIndependent)
  have h := hli.cardinal_lift_le_rank
  rwa [Cardinal.lift_id'.{v, u}, Cardinal.lift_umax.{v, u}, b.mk_eq_rank''] at h

/-- **Separated flat modules of finite rank over a complete local ring are finitely generated.** Let
`R` be a local ring with residue field `k`, precomplete for the topology of its maximal ideal `𝔪`,
and let `M` be a flat `𝔪`-adically separated module of finite rank. Then `k ⊗ M` is
finite-dimensional, and lifts of a finite spanning family of `k ⊗ M` generate `M` by the complete
version of Nakayama's lemma. -/
theorem Module.Flat.finite_of_rank_lt_aleph0 [IsPrecomplete (maximalIdeal R) R]
    [IsHausdorff (maximalIdeal R) M] (h : Module.rank R M < Cardinal.aleph0) :
    Module.Finite R M := by
  have : Module.Finite (ResidueField R) (ResidueField R ⊗[R] M) :=
    Module.rank_lt_aleph0_iff.mp <|
      rank_baseChange_residueField_le.trans_lt (Cardinal.lift_lt_aleph0.mpr h)
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := ResidueField R) (M := ResidueField R ⊗[R] M)
  choose b hb using fun i ↦
    TensorProduct.mk_surjective R M (ResidueField R) residue_surjective (s i)
  refine .of_surjective (Fintype.linearCombination R b)
    (surjective_of_mkQ_comp_surjective (I := maximalIdeal R) fun y ↦ ?_)
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  -- Lift the coefficients of `1 ⊗ y` in the spanning family `s = 1 ⊗ b`.
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp
    (hs ▸ Submodule.mem_top : (1 : ResidueField R) ⊗ₜ[R] y ∈ Submodule.span _ (Set.range s))
  choose a ha using fun i ↦ residue_surjective (c i)
  refine ⟨a, (Submodule.Quotient.eq _).mpr ?_⟩
  -- `ResidueField R` is by definition the quotient `R ⧸ 𝔪`.
  have hker : LinearMap.ker (TensorProduct.mk R (ResidueField R) M 1) = maximalIdeal R • ⊤ :=
    LinearMap.ker_tensorProductMk M
  rw [← hker, LinearMap.mem_ker, map_sub, sub_eq_zero, TensorProduct.mk_apply _ y, ← hc]
  simp [Fintype.linearCombination_apply, ← hb, ← ha, ← ResidueField.algebraMap_eq]

end Rank
