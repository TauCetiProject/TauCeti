/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CohenMacaulay.Basic
public import TauCeti.RingTheory.CohenMacaulay.Presentation
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.LocalProperties.Basic
import TauCeti.RingTheory.CohenMacaulay.RegularSequence
import TauCeti.RingTheory.Flat.LocalCriterion
import TauCeti.RingTheory.KrullDimension.Fiber
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Generator
import TauCeti.RingTheory.Localization.Normal
import TauCeti.RingTheory.RegularLocalRing.DimensionTwo

import TauCeti.RingTheory.Regular.Pair
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Miracle flatness

Let `R → S` be a local homomorphism of Noetherian local rings with `R` regular and `S`
Cohen–Macaulay. If `dim S = dim R + dim S ⧸ 𝔪_R S`, then `S` is flat over `R` (Stacks, Lemma
10.128.1 (00R4)). A regular system of parameters `x₁, …, x_d` of `R` generates `𝔪_R`, and the
dimension formula says that its image cuts the dimension of `S` down to that of the closed fibre
`S ⧸ 𝔪_R S`. As `S` is Cohen–Macaulay, the images of the `xᵢ` therefore form an `S`-regular
sequence (`Module.IsCohenMacaulay.isRegular_map_algebraMap`), and a local homomorphism carrying
generators of the maximal ideal of the source to a regular sequence is flat
(`Module.Flat.of_isWeaklyRegular_map_algebraMap`). The algebra `S` need not be finite over `R`;
this matters for the localizations `B_𝔮` of a finite algebra `B` at its maximal ideals, which are
in general not finite over `R`.

The file also proves finite normal cases in dimension two, where Cohen–Macaulayness of the target
comes from normality. A finite torsion-free algebra `B` over a two-dimensional regular local ring
`A` is free if every localization of `B` at a maximal ideal is a normal domain; here `B` need not be
local. As a corollary, a finite injective algebra over `A` that is a normal domain is flat.

The proof of freeness shows that a pair `x, y` generating the maximal ideal of `A` is a regular
sequence on `B`, and then applies `TauCeti.IsRegularLocalRing.free_of_isWeaklyRegular`. Here `x` is
regular because `B` is torsion free, and regularity of `y` modulo `x` may be checked after
localizing at the maximal ideals `𝔮` of `B`. As `A` is factorial, hence integrally closed, going
down along `A → B` gives `B_𝔮` dimension two, and the normal domain `B_𝔮` is then Cohen–Macaulay,
so `x, y` is a regular sequence on `B_𝔮`. For a normal domain `B`, every localization is a normal
domain, which gives the flatness corollary.

The last result is a criterion for a presentation. Let `A` be presented over a regular ring `R` by
`n + c` generators and `c` relations, with fibres of dimension at most `n`. At a maximal ideal `q`
of `A` over `p` in `R`, the number of the equations and the bound for the fibre give
`ht q = ht p + n`, and `A_q` is Cohen–Macaulay. Hence miracle flatness applies to `R_p → A_q`.

## Main results

* `TauCeti.Algebra.flat_of_isCohenMacaulay`: **miracle flatness**, Stacks, Lemma 10.128.1 (00R4).
* `TauCeti.Algebra.free_of_normal_dim_two`: a finite torsion-free algebra over a two-dimensional
  regular local ring whose localizations at maximal ideals are normal domains is free.
* `TauCeti.Algebra.flat_of_normal_dim_two`: a finite injective normal domain over a
  two-dimensional regular local ring is flat, as a corollary.
* `Algebra.Presentation.flat_of_ringKrullDim_fiber_le`: a complete intersection over a regular ring
  with fibres of the expected dimension is flat.

## References

* [The Stacks Project, Lemma 10.128.1](https://stacks.math.columbia.edu/tag/00R4), miracle
  flatness. Its induction on `dim R` is packaged here in the regular-sequence form of the local
  flatness criterion.
* The Stacks Project, Lemma 58.21.3 (0BMA), whose proof in dimension two needs the flatness of
  finite normal algebras that are not local.
-/

public section

open IsLocalRing Ideal RingTheory.Sequence

namespace TauCeti.Algebra

/-- **Miracle flatness.** Let `R → S` be a local homomorphism of Noetherian local rings with `R`
regular and `S` Cohen–Macaulay. If `dim S = dim R + dim S ⧸ 𝔪_R S`, then `S` is flat over `R`.
Here `S` need not be finite over `R`. -/
@[stacks 00R4]
theorem flat_of_isCohenMacaulay {R S : Type*} [CommRing R] [IsRegularLocalRing R] [CommRing S]
    [IsLocalRing S] [IsNoetherianRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
    (hS : Module.IsCohenMacaulay S S) (hdim : ringKrullDim S =
      ringKrullDim R + ringKrullDim (S ⧸ (maximalIdeal R).map (algebraMap R S))) :
    Module.Flat R S := by
  -- A regular system of parameters of `R` maps to an `S`-regular sequence.
  obtain ⟨s, hcard, hspan⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank (maximalIdeal R).fg_of_isNoetherianRing
  have hofList : ofList s.toList = maximalIdeal R := by simpa [ofList] using hspan
  refine Module.Flat.of_isWeaklyRegular_map_algebraMap hofList
    (hS.isRegular_map_algebraMap hofList ?_).toIsWeaklyRegular
  rw [Finset.length_toList, hcard, IsRegularLocalRing.spanFinrank_maximalIdeal, hdim, add_comm]

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [IsRegularLocalRing A]
  [Module.Finite A B]

/-- A finite torsion-free algebra over a two-dimensional regular local ring is free if its
localizations at maximal ideals are normal domains. The algebra need not be local, and its
localizations need not be finite over the base. -/
theorem free_of_normal_dim_two [Module.IsTorsionFree A B] (hdim : ringKrullDim A = 2)
    (hnormal : ∀ (𝔮 : Ideal B) [𝔮.IsMaximal],
      IsDomain (Localization.AtPrime 𝔮) ∧ IsIntegrallyClosed (Localization.AtPrime 𝔮)) :
    Module.Free A B := by
  -- The base is factorial, hence integrally closed, so going down applies to `A → B`.
  obtain ⟨x, y, hxy⟩ := TauCeti.IsRegularLocalRing.exists_span_pair_eq_maximalIdeal hdim
  have hx0 := TauCeti.IsLocalRing.ne_zero_of_span_pair_eq_maximalIdeal
    (not_isPrincipal_maximalIdeal_of_one_lt_ringKrullDim (R := A) (hdim ▸ by decide)) hxy
  refine TauCeti.IsRegularLocalRing.free_of_isWeaklyRegular hxy
    ((isWeaklyRegular_cons_iff B x [y]).mpr ⟨IsSMulRegular.of_ne_zero hx0,
      (isWeaklyRegular_singleton_iff _ _).mpr
        (TauCeti.isSMulRegular_quotSMulTop_iff.mpr fun b c hc ↦ ?_)⟩)
  -- It suffices to show `b ∈ (x)` after localizing at every maximal ideal of `B`.
  suffices hb : b ∈ span {algebraMap A B x} by
    obtain ⟨e, rfl⟩ := mem_span_singleton'.mp hb
    rw [Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨e, Submodule.mem_top, by rw [Algebra.smul_def, mul_comm]⟩
  refine Ideal.mem_of_localization_maximal fun 𝔮 _ ↦ ?_
  obtain ⟨_, _⟩ := hnormal 𝔮
  set L := Localization.AtPrime 𝔮
  -- The images of `x, y` form a regular sequence on `B_𝔮`, by going down and normality.
  have hreg := TauCeti.isRegular_pair_localization_of_isIntegrallyClosed hdim 𝔮 hxy
  obtain ⟨-, hyreg⟩ := (isWeaklyRegular_cons_iff L _ _).mp hreg.toIsWeaklyRegular
  replace hyreg := (isWeaklyRegular_singleton_iff _ _).mp hyreg
  have hcL : algebraMap A L x * algebraMap B L c = algebraMap A L y * algebraMap B L b := by
    simpa [Algebra.smul_def, IsScalarTower.algebraMap_apply A B L] using
      congrArg (algebraMap B L) hc
  obtain ⟨d, -, hd⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp
    (TauCeti.isSMulRegular_quotSMulTop_iff.mp hyreg _ _ hcL)
  rw [Ideal.map_span, Set.image_singleton, ← IsScalarTower.algebraMap_apply, ← hd]
  exact mem_span_singleton'.mpr ⟨d, mul_comm _ _⟩

/-- A finite injective algebra over a two-dimensional regular local ring is flat if it is a
normal domain. The algebra need not be local; see `free_of_normal_dim_two` for freeness. -/
theorem flat_of_normal_dim_two [IsDomain B] [IsIntegrallyClosed B]
    (hinj : Function.Injective (algebraMap A B)) (hdim : ringKrullDim A = 2) :
    Module.Flat A B := by
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hinj
  have := free_of_normal_dim_two (A := A) (B := B) hdim fun 𝔮 _ ↦
    forall_isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed B 𝔮
  infer_instance

end TauCeti.Algebra

namespace Algebra.Presentation

/-- **Flatness from the dimension of the fibres.** Let `R` be a regular ring, and let `A` be
presented over `R` by `n + c` generators and `c` relations. If every fibre of `A` over `R` has
dimension at most `n`, then `A` is flat over `R`. -/
theorem flat_of_ringKrullDim_fiber_le {n : ℕ} {R A ι σ : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Finite ι] [Finite σ] (P : Presentation R A ι σ) [IsRegularRing R]
    (hP : Nat.card ι = n + Nat.card σ)
    (hfib : ∀ (p : Ideal R) [p.IsPrime], ringKrullDim (p.Fiber A) ≤ n) : Module.Flat R A := by
  have := P.finitePresentation_of_isFinite
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing R A
  refine Module.flat_of_isLocalized_maximal A A (fun q _ ↦ Localization.AtPrime q)
    (fun q _ ↦ Algebra.linearMap A (Localization.AtPrime q)) fun q _ ↦ ?_
  let p := q.under R
  have : p.IsPrime := Ideal.IsPrime.under R q
  let B := Localization.AtPrime q
  let T := Localization.AtPrime p
  let : Algebra T B := Localization.AtPrime.algebraOfLiesOver p q
  have : IsLocalHom (algebraMap T B) := by
    rw [Localization.AtPrime.algebraMap_eq p q]
    infer_instance
  have hm : (maximalIdeal T).map (algebraMap T B) = p.map (algebraMap R B) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  have hflat : Module.Flat T B := by
    refine TauCeti.Algebra.flat_of_isCohenMacaulay
      (P.isCohenMacaulay_localization_of_ringKrullDim_fiber_le hP q (hfib p)) (le_antisymm
        TauCeti.ringKrullDim_le_ringKrullDim_add_ringKrullDim_quotient_map_maximalIdeal ?_)
    rw [hm, IsLocalization.AtPrime.ringKrullDim_eq_height q B,
      IsLocalization.AtPrime.ringKrullDim_eq_height p T,
      P.height_eq_height_under_add_of_isMaximal hP q (hfib p), WithBot.coe_add]
    exact add_le_add_right
      ((Ideal.ringKrullDim_localization_quotient_map_le_ringKrullDim_fiber p q).trans (hfib p)) _
  exact (Module.flat_iff_of_isLocalization T p.primeCompl B).mp hflat

end Algebra.Presentation
