/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import TauCeti.Algebra.Module.SpanRank
import TauCeti.RingTheory.Ideal.Retraction
import TauCeti.RingTheory.KrullDimension.Fiber
import TauCeti.RingTheory.LocalRing.Retraction
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.RegularLocalRing.MiracleFlatness
import TauCeti.RingTheory.RegularLocalRing.Quotient
import TauCeti.RingTheory.RegularLocalRing.Smooth

/-!
# Regular local algebras with a retraction to the base

A commutative ring that is a retract of a regular local ring is regular local
(`RingHom.isRegularLocalRing_of_leftInverse`).

Let `A` be a regular local ring and an algebra over a commutative ring `R`, with an `R`-algebra
retraction `g : A →ₐ[R] R`. Then `R` is a retract of `A`, so it is a regular local ring too.
Geometrically, `A` is the local ring of a scheme over `Spec R` at a point through which a section
passes, and the scheme is regular there.

The closed fibre `A ⧸ 𝔪_R A` is then again a regular local ring and
`dim A = dim R + dim (A ⧸ 𝔪_R A)`. Indeed, the kernel of `g` is cut out by part of a regular system
of parameters of `A`, because its quotient `R` is regular. The remaining parameters are carried by
`g` onto generators of `𝔪_R`, so at least `dim R` of them remain. As `𝔪_A` is the sum of `𝔪_R A`
and the kernel of `g` (`AlgHom.maximalIdeal_eq_map_sup_ker`), the closed fibre has embedding
dimension at most `dim A - dim R`, which Krull's height theorem bounds by its dimension.

By miracle flatness `A` is flat over `R`. If `A` is moreover essentially of finite type over `R`,
it is formally smooth over `R`: the closed fibre is a regular local ring, essentially of finite type
over the residue field `k` of `R`, whose residue field is `k` itself, so it is formally smooth over
`k`, and a flat local algebra with formally smooth closed fibre is formally smooth.

So no flatness hypothesis is needed: a section of a morphism locally of finite presentation
through a point at which the source is regular lands in the smooth locus
(`AlgebraicGeometry.Scheme.Hom.mem_smoothLocus_of_isRegularLocalRing`).

## Main results

* `RingHom.isRegularLocalRing_of_leftInverse`: a commutative ring that is a retract of a regular
  local ring is regular local.
* `AlgHom.isRegularLocalRing_quotient_map_maximalIdeal`: the closed fibre is regular.
* `AlgHom.ringKrullDim_eq_add_ringKrullDim_quotient`: `dim A = dim R + dim (A ⧸ 𝔪_R A)`.
* `AlgHom.flat_of_isRegularLocalRing`: `A` is flat over `R`.
* `AlgHom.formallySmooth_residueField_tensor_of_isRegularLocalRing`: the closed fibre `k ⊗[R] A`
  is formally smooth over `k` when `A` is essentially of finite type over `R`.
* `AlgHom.formallySmooth_of_isRegularLocalRing`: `A` is formally smooth over `R` when it is
  essentially of finite type.
* `Algebra.IsSmoothAt.of_isRegularLocalRing`: the same at a prime of an algebra
  essentially of finite type, phrased with a left inverse of the map of localizations `R_p → S_q`.

## References

* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Section 9.1 (sections of regular fibred
  surfaces pass through the smooth locus).
* [The Stacks Project, Lemma 10.106.4](https://stacks.math.columbia.edu/tag/00NR) (regular
  quotients are cut out by parameters).
* [The Stacks Project, Lemma 10.128.1](https://stacks.math.columbia.edu/tag/00R4) (miracle
  flatness).
* [The Stacks Project, Tag 00TF](https://stacks.math.columbia.edu/tag/00TF) (flat with
  smooth fibre is smooth).
-/

public section

open IsLocalRing Ideal TensorProduct

/-- A commutative ring that is a retract of a regular local ring is regular local. -/
theorem RingHom.isRegularLocalRing_of_leftInverse {A R : Type*} [CommRing A] [CommRing R]
    [IsRegularLocalRing A] (g : A →+* R) (f : R →+* A) (h : Function.LeftInverse g f) :
    IsRegularLocalRing R := by
  have := f.domain_nontrivial
  have hker : RingHom.ker g ≤ maximalIdeal A := le_maximalIdeal (RingHom.ker_ne_top _)
  have := Ideal.isRegularLocalRing_quotient_of_inf_sq_le hker
    (g.ker_inf_sq_eq_of_leftInverse f h hker).le
  exact .of_ringEquiv (RingHom.quotientKerEquivOfSurjective h.surjective)

namespace AlgHom

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

section Regular

variable [IsRegularLocalRing A]

/-- The base of a regular local algebra with a retraction is regular local. -/
private theorem isRegularLocalRing_base (g : A →ₐ[R] R) : IsRegularLocalRing R :=
  (g : A →+* R).isRegularLocalRing_of_leftInverse (algebraMap R A) fun r ↦ by simp

/-- The closed fibre has embedding dimension at most `dim A - dim R`. -/
private theorem spanFinrank_map_add_spanFinrank_le [IsLocalRing R] (g : A →ₐ[R] R) :
    ((maximalIdeal A).map (Ideal.Quotient.mk ((maximalIdeal R).map (algebraMap R A)))).spanFinrank
      + (maximalIdeal R).spanFinrank ≤ (maximalIdeal A).spanFinrank := by
  set I := (maximalIdeal R).map (algebraMap R A)
  have := g.isRegularLocalRing_base
  have hsurj : Function.Surjective g := fun r ↦ ⟨algebraMap R A r, by simp⟩
  have : IsRegularLocalRing (A ⧸ RingHom.ker (g : A →+* R)) :=
    .of_ringEquiv (RingHom.quotientKerEquivOfSurjective hsurj).symm
  -- the kernel of `g` is cut out by the first `count` entries of a regular system of parameters
  obtain ⟨size, count, gens, hcount, hspan, hsize, hker⟩ :=
    exists_regularSystem_of_quotient (RingHom.ker (g : A →+* R))
  have hkerle : RingHom.ker (g : A →+* R) ≤ maximalIdeal A :=
    le_maximalIdeal (RingHom.ker_ne_top _)
  -- modulo `I`, the maximal ideal of `A` is generated by those `count` parameters
  have hfibre : (maximalIdeal A).map (Ideal.Quotient.mk I) =
      span (Set.range fun i : Fin count ↦ Ideal.Quotient.mk I (gens (Fin.castLE hcount i))) := by
    refine le_antisymm ?_ (le_trans ?_ (map_mono hkerle))
    · refine (map_mono (maximalIdeal_eq_map_sup_ker g).le).trans ?_
      rw [Ideal.map_sup, map_quotient_self, bot_sup_eq, hker, map_span]
      refine span_mono ?_
      rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
    · rw [hker, map_span]
      refine span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact subset_span ⟨_, ⟨_, i.isLt, rfl⟩, rfl⟩
  have h₁ : ((maximalIdeal A).map (Ideal.Quotient.mk I)).spanFinrank ≤ count :=
    (Submodule.FG.spanFinrank_le_iff_exists_fin_generating_family
      (Ideal.fg_of_isNoetherianRing _) _).mpr ⟨_, hfibre.symm⟩
  -- `g` kills those parameters and carries the remaining ones onto generators of `𝔪_R`
  have hR : span (Set.range fun i : Fin (size - count) ↦ g (gens ⟨count + i, by omega⟩)) =
      maximalIdeal R := by
    rw [← map_maximalIdeal_of_surjective (g : A →+* R) hsurj, ← hspan, map_span]
    refine le_antisymm (span_mono ?_) (span_le.mpr ?_)
    · rintro _ ⟨i, rfl⟩
      exact ⟨_, ⟨_, rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      by_cases hi : (i : ℕ) < count
      · have : gens i ∈ RingHom.ker (g : A →+* R) := hker ▸ subset_span ⟨i, hi, rfl⟩
        have h0 : g (gens i) = 0 := RingHom.mem_ker.mp this
        simp [h0]
      · exact subset_span
          ⟨⟨i - count, by omega⟩, congrArg (g ∘ gens) (Fin.ext (by dsimp only; omega))⟩
  have h₂ : (maximalIdeal R).spanFinrank ≤ size - count :=
    (Submodule.FG.spanFinrank_le_iff_exists_fin_generating_family
      (maximalIdeal R).fg_of_isNoetherianRing _).mpr ⟨_, hR⟩
  omega

/-- The closed fibre is regular and dimension adds up: its embedding dimension is at most
`dim A - dim R`, which Krull's height theorem bounds by its dimension. -/
private theorem isRegularLocalRing_quotient_and_ringKrullDim_eq [IsLocalRing R] (g : A →ₐ[R] R) :
    IsRegularLocalRing (A ⧸ (maximalIdeal R).map (algebraMap R A)) ∧
      ringKrullDim A = ringKrullDim R + ringKrullDim (A ⧸ (maximalIdeal R).map (algebraMap R A))
      := by
  have := g.isRegularLocalRing_base
  have := g.isLocalHom_algebraMap
  have hI : (maximalIdeal R).map (algebraMap R A) ≤ maximalIdeal A :=
    (maximalIdeal_eq_map_sup_ker g).ge.trans' le_sup_left
  have h₁ := g.spanFinrank_map_add_spanFinrank_le
  have hdim := TauCeti.ringKrullDim_le_ringKrullDim_add_ringKrullDim_quotient_map_maximalIdeal
    (R := R) (S := A)
  generalize (maximalIdeal R).map (algebraMap R A) = I at hI h₁ hdim ⊢
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top
    (maximalIdeal.isMaximal A).ne_top hI)
  have : IsLocalRing (A ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have hle := ringKrullDim_le_spanFinrank_maximalIdeal (A ⧸ I)
  rw [map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective] at h₁
  rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := A),
    ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)] at hdim ⊢
  -- the dimension of the closed fibre is a natural number, at most its embedding dimension
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ringKrullDim (A ⧸ I) = n := by
    obtain ⟨m, hm⟩ := WithBot.ne_bot_iff_exists.mp (ringKrullDim_ne_bot (R := A ⧸ I))
    obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp
      (show m ≠ ⊤ by rintro rfl; rw [← hm] at hle; exact absurd hle (by norm_cast))
    exact ⟨n, hm.symm⟩
  rw [hn] at hle hdim ⊢
  norm_cast at hle hdim ⊢
  exact ⟨.of_spanFinrank_maximalIdeal_le _ (by rw [hn]; exact_mod_cast (by omega)), by omega⟩

/-- **The closed fibre of a regular local algebra with a retraction is regular.** If `R` is
a local ring and `A` a regular local `R`-algebra with an `R`-algebra retraction `A →ₐ[R] R`, then
`A ⧸ 𝔪_R A` is a regular local ring. -/
theorem isRegularLocalRing_quotient_map_maximalIdeal [IsLocalRing R] (g : A →ₐ[R] R) :
    IsRegularLocalRing (A ⧸ (maximalIdeal R).map (algebraMap R A)) :=
  g.isRegularLocalRing_quotient_and_ringKrullDim_eq.1

/-- **Dimension is additive along a retraction.** If `R` is a local ring and `A` a regular
local `R`-algebra with an `R`-algebra retraction, then `dim A = dim R + dim (A ⧸ 𝔪_R A)`. -/
theorem ringKrullDim_eq_add_ringKrullDim_quotient [IsLocalRing R] (g : A →ₐ[R] R) :
    ringKrullDim A = ringKrullDim R + ringKrullDim (A ⧸ (maximalIdeal R).map (algebraMap R A)) :=
  g.isRegularLocalRing_quotient_and_ringKrullDim_eq.2

/-- **A regular local algebra with a retraction to its base is flat.** If a regular local ring `A`
is an algebra over a commutative ring `R` and has an `R`-algebra retraction, then `A` is flat
over `R`. -/
theorem flat_of_isRegularLocalRing (g : A →ₐ[R] R) : Module.Flat R A :=
  -- miracle flatness: `A` is Cohen–Macaulay and its dimension is that of `R` plus that of its
  -- closed fibre
  have := g.isRegularLocalRing_base
  have := g.isLocalHom_algebraMap
  TauCeti.Algebra.flat_of_isCohenMacaulay TauCeti.IsRegularLocalRing.isCohenMacaulay
    g.ringKrullDim_eq_add_ringKrullDim_quotient

/-- **The closed fibre of a regular local algebra with a retraction is formally smooth.** If `R`
is a local ring and `A` a regular local `R`-algebra, essentially of finite type, with an
`R`-algebra retraction, then the closed fibre `k ⊗[R] A` is formally smooth over the residue field
`k` of `R`: it is a regular local ring whose residue field is `k`. -/
theorem formallySmooth_residueField_tensor_of_isRegularLocalRing [IsLocalRing R] (g : A →ₐ[R] R)
    [Algebra.EssFiniteType R A] :
    Algebra.FormallySmooth (ResidueField R) (ResidueField R ⊗[R] A) := by
  have := g.isRegularLocalRing_quotient_map_maximalIdeal
  let k := ResidueField R
  let e : k ⊗[R] A ≃+* A ⧸ (maximalIdeal R).map (algebraMap R A) :=
    (Algebra.TensorProduct.comm R k A).toRingEquiv.trans
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot A (maximalIdeal R)).symm.toRingEquiv
  have : IsRegularLocalRing (k ⊗[R] A) := .of_ringEquiv e.symm
  have : Algebra.FormallySmooth k (ResidueField (k ⊗[R] A)) :=
    .of_equiv (AlgEquiv.ofBijective (Algebra.ofId k _) g.bijective_algebraMap_residueField_tensor)
  exact TauCeti.formallySmooth_of_isRegularLocalRing

/-- **A regular local algebra with a retraction to its base is formally smooth**, when it is
essentially of finite type: if a regular local ring `A` is an algebra essentially of finite type
over a commutative ring `R` and has an `R`-algebra retraction, then `A` is formally smooth
over `R`. -/
theorem formallySmooth_of_isRegularLocalRing (g : A →ₐ[R] R) [Algebra.EssFiniteType R A] :
    Algebra.FormallySmooth R A := by
  have := g.isRegularLocalRing_base
  have := g.isLocalHom_algebraMap
  have := g.flat_of_isRegularLocalRing
  have := g.formallySmooth_residueField_tensor_of_isRegularLocalRing
  -- `R` is Noetherian, so `A` is a localization of a finitely presented algebra
  have : Algebra.FinitePresentation R (Algebra.EssFiniteType.subalgebra R A) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact Algebra.FormallySmooth.of_formallySmooth_residueField_tensor
    (Algebra.EssFiniteType.submonoid R A)

end Regular

end AlgHom

/-- **Smoothness at a point through which a section passes.** Let `S` be an `R`-algebra
essentially of finite type and `q` a prime of `S` over the prime `p` of `R`, with regular local
ring `S_q`. If the map `R_p → S_q` has a left inverse ring homomorphism, then `S_q` is formally
smooth over `R`. -/
theorem Algebra.IsSmoothAt.of_isRegularLocalRing {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.EssFiniteType R S] (p : Ideal R) (q : Ideal S) [p.IsPrime]
    [q.IsPrime] [q.LiesOver p] [IsRegularLocalRing (Localization.AtPrime q)]
    (g : Localization.AtPrime q →+* Localization.AtPrime p)
    (hg : g.comp (Localization.localRingHom p q (algebraMap R S) Ideal.LiesOver.over) =
      RingHom.id _) :
    Algebra.IsSmoothAt R q := by
  let Rp := Localization.AtPrime p
  let Sq := Localization.AtPrime q
  let := Localization.AtPrime.algebraOfLiesOver p q
  let g' : Sq →ₐ[Rp] Rp := { g with
    commutes' := fun r ↦ by rw [Localization.AtPrime.algebraMap_eq p q]; exact congr($hg r) }
  have : Algebra.EssFiniteType Rp Sq := .of_comp R _ _
  have := g'.formallySmooth_of_isRegularLocalRing
  have : Algebra.FormallySmooth R Rp := .of_isLocalization p.primeCompl
  exact Algebra.FormallySmooth.comp R Rp Sq
