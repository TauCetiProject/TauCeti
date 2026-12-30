/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.LocalRing.LocalSubring
public import TauCeti.RingTheory.Valuation.Dominates.RationalRank
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Localization.LocalizationLocalization
import TauCeti.RingTheory.KrullDimension.DimensionInequality

/-!
# Algebraically independent residues and the Abhyankar inequality for real valuations

Let `(R, 𝔪)` be a Noetherian local domain with fraction field `K`, and let `V` be a valuation
subring of `K` dominating `R`, given as a local homomorphism `R → V` compatible with the maps to
`K`, so that the residue field `κ_V` of `V` is an extension of the residue field `κ_R` of `R`.

Elements of `V` whose residues are algebraically independent over `κ_R` lower the dimension: if
`x₁, …, x_n ∈ V` have algebraically independent residues, the localization `S = R[x₁, …, x_n]_Q` of
the subring `R[x₁, …, x_n]` of `K` at the centre `Q` of `V` on it is again a Noetherian local domain
with fraction field `K` dominated by `V`, and `dim S + n ≤ dim R`. This is Cohen's dimension
inequality for `R ⊆ R[x₁, …, x_n]` (`Ideal.height_add_trdeg_residueField_le`): the subring is
algebraic over `R`, so `ht Q + trdeg(κ(Q) / κ_R) ≤ dim R`, and the residues of the `xᵢ` in `κ(Q)`
are algebraically independent because their images in `κ_V` are.

This reduces the Abhyankar inequality `rr(Γ_V) + trdeg(κ_V / κ_R) ≤ dim R` to the case of an
algebraic residue extension. For a valuation with archimedean value group (height at most one) the
rational rank of the value group is at most the dimension of any Noetherian local ring with fraction
field `K` that `V` dominates (`ValuationSubring.Dominates.rank_valueGroup_le_ringKrullDim`). Applied
to `S`, it gives `rr(Γ_V) + n ≤ dim S + n ≤ dim R` for every family of `n` elements with
algebraically independent residues, hence the Abhyankar inequality for real valuations, with its
residue transcendence-degree term.

## Main results

* `ValuationSubring.IsCenteredAt.height_add_card_le_ringKrullDim`: if `V` is centred at `Q` on a
  domain `B` of finite type over `R` inside `K`, and `y₁, …, y_n ∈ B` have algebraically independent
  residues in `κ_V`, then `ht Q + n ≤ dim R`.
* `ValuationSubring.exists_localSubring_ringKrullDim_add_card_le`: elements `x₁, …, x_n` of `V` with
  algebraically independent residues lie in a Noetherian local subring `S` of `K` containing `R`,
  with fraction field `K` and dominated by `V`, such that `dim S + n ≤ dim R`.
* `ValuationSubring.rank_valueGroup_add_trdeg_le_ringKrullDim`: the Abhyankar inequality
  `rr(Γ_V) + trdeg(κ_V / κ_R) ≤ dim R` for a valuation with archimedean value group.

## References

* C. Huneke and I. Swanson, *Integral Closure of Ideals, Rings, and Modules*, London Mathematical
  Society Lecture Note Series 336, Cambridge University Press, 2006, Theorem 6.6.7.
* S. Abhyankar, *On the valuations centered in a local domain*, Amer. J. Math. 78 (1956),
  321–348.
* [The Stacks Project], Tag 02IJ (the dimension inequality).
-/

public section

open IsLocalRing

namespace ValuationSubring

variable {K : Type*} [Field K] {V : ValuationSubring K}
  {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra R K] [IsFractionRing R K]
  [Algebra R V] [IsScalarTower R V K] [IsLocalHom (algebraMap R V)]

/-- **The dimension inequality at the centre of a dominating valuation.** Let `V` dominate the
Noetherian local domain `R` with fraction field `K`, and let `B` be a domain of finite type over
`R` embedded in `K`, on which `V` is centred at `Q`. If the residues in `κ_V` of
`y₁, …, y_n ∈ B` are algebraically independent over `κ_R`, then `ht Q + n ≤ dim R`. -/
theorem IsCenteredAt.height_add_card_le_ringKrullDim {B : Type*} [CommRing B] [Algebra R B]
    [Algebra B K] [IsScalarTower R B K] [FaithfulSMul B K] [Algebra.FiniteType R B] {Q : Ideal B}
    (hQ : V.IsCenteredAt Q) {ι : Type*} (y : ι → B)
    (hy : AlgebraicIndependent (ResidueField R) fun i ↦
      residue V ⟨algebraMap B K (y i), hQ.algebraMap_mem (y i)⟩) :
    (Q.height + Nat.card ι : ℕ∞) ≤ ringKrullDim R := by
  have : IsDomain B := IsDomain.of_faithfulSMul B K
  have : FaithfulSMul R B := .tower_bot R B K
  have : Algebra.IsAlgebraic R K := IsLocalization.isAlgebraic K (nonZeroDivisors R)
  have : Algebra.IsAlgebraic R B :=
    .tower_bot_of_injective (A := K) (FaithfulSMul.algebraMap_injective B K)
  have : Q.IsPrime := hQ.isPrime
  -- `V` dominates `R`, so `Q` lies over the maximal ideal of `R`.
  have hQR : Q.under R = maximalIdeal R :=
    hQ.under.unique (dominates_iff_isLocalHom.mpr inferInstance).isCenteredAt
  -- The dimension inequality for `R ⊆ B`, where `trdeg_R B = 0`.
  let : Algebra (Q.under R).ResidueField Q.ResidueField :=
    (Ideal.ResidueField.map (Q.under R) Q (algebraMap R B) rfl).toAlgebra
  have : IsScalarTower R (Q.under R).ResidueField Q.ResidueField :=
    .of_algebraMap_eq fun r ↦ by
      rw [RingHom.algebraMap_toAlgebra, Ideal.ResidueField.map_algebraMap,
        ← IsScalarTower.algebraMap_apply]
  have hdim := Ideal.height_add_trdeg_residueField_le (Q.under R) Q
  rw [trdeg_eq_zero (R := R) (A := B), map_zero, add_zero] at hdim
  -- The residues of the `y i` in `κ(Q)` are algebraically independent over `κ(Q ∩ R) = κ_R`,
  -- since their images in `κ_V` are.
  have hunit : (Q.under R).primeCompl ≤ (IsUnit.submonoid (ResidueField R)).comap (residue R) :=
    fun r hr ↦ by
      rw [Ideal.mem_primeCompl_iff, hQR] at hr
      exact (notMem_maximalIdeal.mp hr).map _
  let f : (Q.under R).ResidueField →+* ResidueField R :=
    Ideal.ResidueField.lift (Q.under R) (residue R) (by rw [hQR, ker_residue]) hunit
  have hz : AlgebraicIndependent (Q.under R).ResidueField (algebraMap B Q.ResidueField ∘ y) := by
    refine AlgebraicIndependent.of_ringHom_of_comp_eq f hQ.residueFieldMap ?_ f.injective ?_
    · simpa only [Function.comp_def, IsCenteredAt.residueFieldMap_algebraMap] using hy
    · ext r
      simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
        Ideal.ResidueField.lift_algebraMap, ResidueField.algebraMap_residue,
        RingHom.algebraMap_toAlgebra, Ideal.ResidueField.map_algebraMap,
        IsCenteredAt.residueFieldMap_algebraMap, f]
      exact congrArg _ (Subtype.ext ((IsScalarTower.algebraMap_apply R V K r).symm.trans
        (IsScalarTower.algebraMap_apply R B K r)))
  have hcard := OrderHomClass.mono Cardinal.toENat hz.lift_cardinalMk_le_trdeg
  rw [Cardinal.toENat_lift, Cardinal.toENat_lift, Cardinal.toENat_mk] at hcard
  rw [← maximalIdeal_height_eq_ringKrullDim, ← hQR, ← ENat.toNat_card]
  exact_mod_cast (add_le_add le_rfl (ENat.natCast_toNat_le_self _ |>.trans hcard)).trans hdim

/-- **Algebraically independent residues lower the dimension.** Let `V` dominate the Noetherian
local domain `R` with fraction field `K`. If `x₁, …, x_n ∈ V` have residues algebraically
independent over `κ_R`, there is a Noetherian local subring `S` of `K`, containing `R` and the
`xᵢ`, with fraction field `K` and dominated by `V`, such that `dim S + n ≤ dim R`. One such `S` is
the localization of `R[x₁, …, x_n]` at the centre of `V`. -/
theorem exists_localSubring_ringKrullDim_add_card_le {ι : Type*} [Finite ι] (x : ι → V)
    (hx : AlgebraicIndependent (ResidueField R) fun i ↦ residue V (x i)) :
    ∃ S : LocalSubring K, (∀ r, algebraMap R K r ∈ S.toSubring) ∧
      (∀ i, (x i : K) ∈ S.toSubring) ∧ S ≤ V.toLocalSubring ∧ IsNoetherianRing S.toSubring ∧
      IsFractionRing S.toSubring K ∧ ringKrullDim S.toSubring + Nat.card ι ≤ ringKrullDim R := by
  have hV : V.Dominates R := dominates_iff_isLocalHom.mpr inferInstance
  -- `A = R[x]`, a finitely generated `R`-subalgebra of `K` contained in `V`.
  obtain ⟨A, hAV, hxA, hA⟩ : ∃ A : Subalgebra R K, (∀ a : A, (a : K) ∈ V) ∧
      (∀ i, (x i : K) ∈ A) ∧ Algebra.FiniteType R A := by
    refine ⟨Algebra.adjoin R (Set.range fun i ↦ (x i : K)), fun a ↦ ?_,
      fun i ↦ Algebra.subset_adjoin ⟨i, rfl⟩, (Subalgebra.fg_iff_finiteType _).mp
        ⟨(Set.finite_range _).toFinset, by rw [Set.Finite.coe_toFinset]⟩⟩
    refine Algebra.adjoin_induction (p := fun a _ ↦ a ∈ V) ?_ hV.isCenteredAt.algebraMap_mem
      (fun _ _ _ _ ↦ V.add_mem _ _) (fun _ _ _ _ ↦ V.mul_mem _ _) a.property
    rintro _ ⟨i, rfl⟩
    exact (x i).property
  -- We regard `A` as a subring of `K`, to localize it with `LocalSubring.ofPrime`.
  let : Algebra R A.toSubring := inferInstanceAs (Algebra R A)
  have : IsScalarTower R A.toSubring K := inferInstanceAs (IsScalarTower R A K)
  have : Algebra.FiniteType R A.toSubring := inferInstanceAs (Algebra.FiniteType R A)
  have : IsNoetherianRing A.toSubring := Algebra.FiniteType.isNoetherianRing R A.toSubring
  have : IsDomain A.toSubring := inferInstanceAs (IsDomain A)
  have : IsFractionRing A.toSubring K := inferInstanceAs (IsFractionRing A K)
  -- `S = A_Q` for the centre `Q` of `V` on `A`.
  obtain ⟨Q, hQ⟩ : ∃ Q : Ideal A.toSubring, V.IsCenteredAt Q :=
    ⟨_, V.isCenteredAt_centerIdeal fun a ↦ (V.valuation_le_one_iff _).mpr (hAV a)⟩
  have : Q.IsPrime := hQ.isPrime
  let S := LocalSubring.ofPrime A.toSubring Q
  refine ⟨S, fun r ↦ LocalSubring.le_ofPrime _ _ (A.algebraMap_mem r),
    fun i ↦ LocalSubring.le_ofPrime _ _ (hxA i),
    (dominates_iff_le_toLocalSubring S).mp (hQ.dominates_of_isLocalization _),
    IsLocalization.isNoetherianRing Q.primeCompl _ inferInstance,
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization Q.primeCompl _ K, ?_⟩
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q S.toSubring]
  exact_mod_cast hQ.height_add_card_le_ringKrullDim (fun i ↦ ⟨x i, hxA i⟩) hx

/-- **The Abhyankar inequality for real valuations.** Let `V` be a valuation subring of `K` with
archimedean value group, dominating the Noetherian local domain `R` with fraction field `K`. Then
the rational rank of the value group of `V` plus the transcendence degree of the residue field of
`V` over that of `R` is at most the dimension of `R`: `rr(Γ_V) + trdeg(κ_V / κ_R) ≤ dim R`. -/
theorem rank_valueGroup_add_trdeg_le_ringKrullDim [MulArchimedean V.ValueGroupˣ] :
    ((Module.rank ℤ (Additive V.ValueGroupˣ)).toENat +
      (Algebra.trdeg (ResidueField R) (ResidueField V)).toENat : ℕ∞) ≤ ringKrullDim R := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis (ResidueField R) (ResidueField V)
  -- Every finite part `t` of a transcendence basis of `κ_V` gives `rr(Γ_V) + #t ≤ dim R`, through
  -- the local ring `S` of `exists_localSubring_ringKrullDim_add_card_le`.
  have key (t : Finset s) :
      ((Module.rank ℤ (Additive V.ValueGroupˣ)).toENat + t.card : ℕ∞) ≤ ringKrullDim R := by
    choose y hy using fun i : t ↦ residue_surjective (R := V) i.val.val
    have hind : AlgebraicIndependent (ResidueField R) fun i ↦ residue V (y i) := by
      simpa only [Function.comp_def, hy] using hs.1.comp _ Subtype.val_injective
    obtain ⟨S, -, -, hSV, hS, hSK, hdim⟩ := exists_localSubring_ringKrullDim_add_card_le y hind
    have h := ((dominates_iff_le_toLocalSubring S).mpr hSV).rank_valueGroup_le_ringKrullDim
    rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hdim
    push_cast
    exact (add_le_add h le_rfl).trans hdim
  rw [← hs.cardinalMk_eq_trdeg, Cardinal.toENat_mk]
  rcases finite_or_infinite s with hfin | hinf
  · have := Fintype.ofFinite s
    simpa [ENat.card_eq_coe_fintype_card] using key Finset.univ
  · -- An infinite transcendence basis would make the dimension of `R` infinite.
    have hD : ringKrullDim R = ⊤ := WithBot.eq_top_iff_forall_ge.mpr fun n ↦ by
      obtain ⟨t, ht⟩ := Infinite.exists_subset_card_eq s n
      refine le_trans ?_ (key t)
      rw [ht]
      exact WithBot.coe_le_coe.mpr (le_add_self (α := ℕ∞))
    rw [hD]
    exact _root_.le_top

end ValuationSubring
