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
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import TauCeti.RingTheory.AlgebraicIndependent.TranscendenceBasis
import TauCeti.RingTheory.KrullDimension.DimensionInequality
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.LocalRing.ResidueField.Ideal
import TauCeti.RingTheory.Valuation.Abhyankar
import TauCeti.RingTheory.Valuation.AlgebraicExtension
import TauCeti.RingTheory.Valuation.Composite.ResidueField
import TauCeti.RingTheory.Valuation.Height
import TauCeti.RingTheory.Valuation.RationalRank

/-!
# The Abhyankar inequality for Noetherian local domains

Let `(R, 𝔪)` be a Noetherian local domain with fraction field `K`, and let `V` be a valuation
subring of `K` dominating `R`, given as a local homomorphism `R → V` compatible with the maps to
`K`, so that the residue field `κ_V` of `V` is an extension of the residue field `κ_R` of `R`. The
Abhyankar inequality says that `rr(Γ_V) + trdeg(κ_V / κ_R) ≤ dim R`, where `rr(Γ_V)` is the rank
over `ℤ` of the value group of `V`.

Elements of `V` whose residues are algebraically independent over `κ_R` lower the dimension: if
`x₁, …, x_n ∈ V` have algebraically independent residues, the localization `S = R[x₁, …, x_n]_Q` of
the subring `R[x₁, …, x_n]` of `K` at the centre `Q` of `V` on it is again a Noetherian local domain
with fraction field `K` dominated by `V`, and `dim S + n ≤ dim R`. This is Cohen's dimension
inequality for `R ⊆ R[x₁, …, x_n]`, in the form
`Ideal.height_add_trdeg_residueField_le_height_of_isAlgebraic`: the subring is algebraic over `R`,
so `ht Q + trdeg(κ(Q) / κ_R) ≤ dim R`, and the residues of the `xᵢ` in `κ(Q)` are algebraically
independent because their images in `κ_V` are.

The inequality is proved by induction on `dim R`, following Huneke–Swanson. When `κ_V / κ_R` is
transcendental, the ring `S` above, for `n ≥ 1`, has smaller dimension. When `κ_V / κ_R` is
algebraic and `V` has archimedean value group, this is the bound
`ValuationSubring.Dominates.rank_valueGroup_le_ringKrullDim` on the rational rank. Otherwise `V` is
the composite `W ∘ O` of a proper nontrivial coarsening `W` with a valuation subring `O` of `κ_W`.
The centre `p` of `W` on `R` is nonzero, `W` dominates `R_p`, and the valuation subring `U` of
`κ(p)` induced by `O` dominates `R ⧸ p` (`ValuationSubring.Dominates.comap_dominates_quotient`).
Rational rank is additive along the composite, the Abhyankar inequality for the extension
`κ_W / κ(p)` (`Valuation.HasExtension.rank_valueGroup_add_trdeg_le_rank_add_trdeg`) bounds
`rr(Γ_O) + trdeg(κ_O / κ_U)` by `rr(Γ_U) + trdeg(κ_W / κ(p))`, and `ht p + dim (R ⧸ p) ≤ dim R`. If
`p ≠ 𝔪`, both `R_p` and `R ⧸ p` have smaller dimension than `R`. If `p = 𝔪`, then `κ_W` is
transcendental over `κ(𝔪)`, since `O` contains the image of `κ(𝔪)` and is not all of `κ_W`, so the
first case applies to `W` on `R_𝔪`.

## Main results

* `ValuationSubring.IsCenteredAt.height_add_card_le_ringKrullDim`: if `V` is centred at `Q` on a
  domain `B` of finite type over `R` inside `K`, and the elements `yᵢ ∈ B`, `i ∈ ι`, have
  algebraically independent residues in `κ_V`, then `ht Q + #ι ≤ dim R`.
* `ValuationSubring.exists_localSubring_ringKrullDim_add_card_le`: elements `x₁, …, x_n` of `V` with
  algebraically independent residues lie in a Noetherian local subring `S` of `K` containing `R`,
  with fraction field `K` and dominated by `V`, such that `dim S + n ≤ dim R`.
* `ValuationSubring.rank_valueGroup_add_trdeg_le_ringKrullDim`: the Abhyankar inequality
  `rr(Γ_V) + trdeg(κ_V / κ_R) ≤ dim R`.

## References

* C. Huneke and I. Swanson, *Integral Closure of Ideals, Rings, and Modules*, London Mathematical
  Society Lecture Note Series 336, Cambridge University Press, 2006, Theorem 6.6.7 and
  Lemma 6.6.8.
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
`R` embedded in `K`, on which `V` is centred at `Q`. If the residues in `κ_V` of a family
`(yᵢ)_{i ∈ ι}` in `B` are algebraically independent over `κ_R`, then `ht Q + #ι ≤ dim R`, where
`#ι` is `⊤` for infinite `ι`. -/
theorem IsCenteredAt.height_add_card_le_ringKrullDim {B : Type*} [CommRing B] [Algebra R B]
    [Algebra B K] [IsScalarTower R B K] [FaithfulSMul B K] [Algebra.FiniteType R B] {Q : Ideal B}
    (hQ : V.IsCenteredAt Q) {ι : Type*} (y : ι → B)
    (hy : AlgebraicIndependent (ResidueField R) fun i ↦
      residue V ⟨algebraMap B K (y i), hQ.algebraMap_mem (y i)⟩) :
    (Q.height + ENat.card ι : ℕ∞) ≤ ringKrullDim R := by
  have : IsDomain B := IsDomain.of_faithfulSMul B K
  have : FaithfulSMul R B := .tower_bot R B K
  have : Algebra.IsAlgebraic R K := IsLocalization.isAlgebraic K (nonZeroDivisors R)
  have : Algebra.IsAlgebraic R B :=
    .tower_bot_of_injective (A := K) (FaithfulSMul.algebraMap_injective B K)
  have : Q.IsPrime := hQ.isPrime
  -- `V` dominates `R`, so `Q` lies over the maximal ideal of `R`.
  have hQR : Q.under R = maximalIdeal R :=
    hQ.under.unique (dominates_iff_isLocalHom.mpr inferInstance).isCenteredAt
  have : Q.LiesOver (maximalIdeal R) := ⟨hQR.symm⟩
  let : Algebra (maximalIdeal R).ResidueField Q.ResidueField :=
    (Ideal.ResidueField.map (maximalIdeal R) Q (algebraMap R B) hQR.symm).toAlgebra
  have : IsScalarTower R (maximalIdeal R).ResidueField Q.ResidueField :=
    .of_algebraMap_eq fun r ↦ (Ideal.ResidueField.map_algebraMap _ _ _ _ r).symm
  -- The residues of the `y i` in `κ(Q)` are algebraically independent over `κ(𝔪_R) = κ_R`, since
  -- their images in `κ_V` are.
  let e := TauCeti.IsLocalRing.maximalIdealResidueFieldAlgEquiv R
  have hz : AlgebraicIndependent (maximalIdeal R).ResidueField
      (algebraMap B Q.ResidueField ∘ y) := by
    refine AlgebraicIndependent.of_ringHom_of_comp_eq (e : _ →+* ResidueField R)
      hQ.residueFieldMap ?_ e.injective ?_
    · simpa only [Function.comp_def, IsCenteredAt.residueFieldMap_algebraMap] using hy
    · ext r
      simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, e,
        TauCeti.IsLocalRing.maximalIdealResidueFieldAlgEquiv_algebraMap,
        ResidueField.algebraMap_residue, RingHom.algebraMap_toAlgebra,
        Ideal.ResidueField.map_algebraMap, IsCenteredAt.residueFieldMap_algebraMap]
      exact congrArg _ (Subtype.ext ((IsScalarTower.algebraMap_apply R V K r).symm.trans
        (IsScalarTower.algebraMap_apply R B K r)))
  have hcard := OrderHomClass.mono Cardinal.toENat hz.lift_cardinalMk_le_trdeg
  rw [Cardinal.toENat_lift, Cardinal.toENat_lift, Cardinal.toENat_mk] at hcard
  rw [← maximalIdeal_height_eq_ringKrullDim]
  exact WithBot.coe_le_coe.mpr ((add_le_add le_rfl hcard).trans
    (Ideal.height_add_trdeg_residueField_le_height_of_isAlgebraic (maximalIdeal R) Q))

variable (V) in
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
  have h := hQ.height_add_card_le_ringKrullDim (fun i ↦ ⟨x i, hxA i⟩) hx
  rw [ENat.card_eq_coe_natCard] at h
  exact_mod_cast h

/-- **The transcendental reduction.** Let `V` dominate the Noetherian local domain `R`, with
residue field transcendental over that of `R`. If the rational rank of `V` is at most the
dimension of every Noetherian local subring of `K` with fraction field `K`, dominated by `V`, of
smaller dimension than `R`, then `rr(Γ_V) + trdeg(κ_V / κ_R) ≤ dim R`. -/
private theorem rank_valueGroup_add_trdeg_le_of_forall_lt
    (hS : ∀ S : LocalSubring K, S ≤ V.toLocalSubring → IsNoetherianRing S.toSubring →
      IsFractionRing S.toSubring K → ringKrullDim S.toSubring + 1 ≤ ringKrullDim R →
      (Module.rank ℤ (Additive V.ValueGroupˣ)).toENat ≤ ringKrullDim S.toSubring)
    (htr : Algebra.trdeg (ResidueField R) (ResidueField V) ≠ 0) :
    ((Module.rank ℤ (Additive V.ValueGroupˣ)).toENat +
      (Algebra.trdeg (ResidueField R) (ResidueField V)).toENat : ℕ∞) ≤ ringKrullDim R := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis (ResidueField R) (ResidueField V)
  -- Every nonempty finite part `t` of a transcendence basis of `κ_V` gives `rr(Γ_V) + #t ≤ dim R`,
  -- through the local ring `S` of `exists_localSubring_ringKrullDim_add_card_le`.
  have key (t : Finset s) (ht : t.Nonempty) :
      ((Module.rank ℤ (Additive V.ValueGroupˣ)).toENat + t.card : ℕ∞) ≤ ringKrullDim R := by
    choose y hy using fun i : t ↦ residue_surjective (R := V) i.val.val
    have hind : AlgebraicIndependent (ResidueField R) fun i ↦ residue V (y i) := by
      simpa only [Function.comp_def, hy] using hs.1.comp _ Subtype.val_injective
    obtain ⟨S, -, -, hSV, hS', hSK, hdim⟩ := V.exists_localSubring_ringKrullDim_add_card_le y hind
    rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hdim
    have h1 : ringKrullDim S.toSubring + 1 ≤ ringKrullDim R := by
      refine le_trans ?_ hdim
      gcongr
      exact_mod_cast ht.card_pos
    push_cast
    exact (add_le_add (hS S hSV hS' hSK h1) le_rfl).trans hdim
  rw [← hs.cardinalMk_eq_trdeg, Cardinal.toENat_mk]
  rcases finite_or_infinite s with hfin | hinf
  · have := Fintype.ofFinite s
    have hne : (Finset.univ : Finset s).Nonempty := by
      rw [Finset.univ_nonempty_iff]
      by_contra h
      rw [not_nonempty_iff] at h
      exact htr (by rw [← hs.cardinalMk_eq_trdeg, Cardinal.mk_eq_zero])
    simpa [ENat.card_eq_coe_fintype_card] using key Finset.univ hne
  · -- An infinite transcendence basis would make the dimension of `R` infinite.
    have hD : ringKrullDim R = ⊤ := WithBot.eq_top_iff_forall_ge.mpr fun n ↦ by
      obtain ⟨t, ht⟩ := Infinite.exists_subset_card_eq s (n + 1)
      refine le_trans ?_ (key t (Finset.card_pos.mp (by omega)))
      rw [ht]
      exact WithBot.coe_le_coe.mpr (le_add_left (a := (n : ℕ∞)) (by exact_mod_cast n.le_succ))
    rw [hD]
    exact _root_.le_top

end ValuationSubring

namespace ValuationSubring

universe u

/-- Let `V = W ∘ O` dominate the local ring `R`, where `O` is the valuation subring of a valuation
`v` of `κ_W`, and let `W` be centred at `p` on `R`. If the valuation subring `U` of `κ(p)` induced
by `v` dominates `R ⧸ p`, then `trdeg(κ_V / κ_R) = trdeg(κ_U / κ_{R ⧸ p}) + trdeg(κ_O / κ_U)`: the
residue field of `V` is that of `O`, and `κ_{R ⧸ p}` is algebraic over `κ_R`. -/
private theorem trdeg_residueField_comapResidue_eq {K R : Type u} [Field K]
    [CommRing R] [IsLocalRing R] [Algebra R K] {W : ValuationSubring K} {Γ : Type*}
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation (ResidueField W) Γ)
    [Algebra R (W.comapResidue v.valuationSubring)]
    [IsScalarTower R (W.comapResidue v.valuationSubring) K]
    [IsLocalHom (algebraMap R (W.comapResidue v.valuationSubring))]
    {p : Ideal R} [p.IsPrime] (hp : W.IsCenteredAt p) [Algebra p.ResidueField (ResidueField W)]
    (hf : algebraMap p.ResidueField (ResidueField W) = hp.residueFieldMap) [IsLocalRing (R ⧸ p)]
    [Algebra (R ⧸ p) (v.comap (algebraMap p.ResidueField (ResidueField W))).valuationSubring]
    [IsScalarTower (R ⧸ p) (v.comap (algebraMap p.ResidueField (ResidueField W))).valuationSubring
      p.ResidueField]
    [IsLocalHom (algebraMap (R ⧸ p)
      (v.comap (algebraMap p.ResidueField (ResidueField W))).valuationSubring)]
    [(v.comap (algebraMap p.ResidueField (ResidueField W))).HasExtension v] :
    Algebra.trdeg (ResidueField R) (ResidueField (W.comapResidue v.valuationSubring)) =
      Algebra.trdeg (ResidueField (R ⧸ p))
          (ResidueField (v.comap (algebraMap p.ResidueField (ResidueField W))).valuationSubring) +
        Algebra.trdeg
          (ResidueField (v.comap (algebraMap p.ResidueField (ResidueField W))).valuationSubring)
          (ResidueField v.valuationSubring) := by
  have : IsLocalHom (Ideal.Quotient.mk p) := .of_surjective _ Ideal.Quotient.mk_surjective
  let q := ResidueField.map (Ideal.Quotient.mk p)
  let : Algebra (ResidueField R) (ResidueField (R ⧸ p)) := q.toAlgebra
  let : Algebra (ResidueField R)
      (ResidueField (v.comap (algebraMap p.ResidueField (ResidueField W))).valuationSubring) :=
    ((algebraMap (ResidueField (R ⧸ p)) _).comp q).toAlgebra
  let : Algebra (ResidueField R) (ResidueField v.valuationSubring) :=
    ((algebraMap (ResidueField (v.comap (algebraMap p.ResidueField
      (ResidueField W))).valuationSubring) _).comp (algebraMap (ResidueField R) _)).toAlgebra
  have : IsScalarTower (ResidueField R) (ResidueField (R ⧸ p))
      (ResidueField (v.comap (algebraMap p.ResidueField (ResidueField W))).valuationSubring) :=
    .of_algebraMap_eq' rfl
  have : IsScalarTower (ResidueField R)
      (ResidueField (v.comap (algebraMap p.ResidueField (ResidueField W))).valuationSubring)
      (ResidueField v.valuationSubring) := .of_algebraMap_eq' rfl
  have : Algebra.IsAlgebraic (ResidueField R) (ResidueField (R ⧸ p)) := ⟨fun y ↦ by
    obtain ⟨x, rfl⟩ := residue_surjective y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← ResidueField.map_residue]
    exact isAlgebraic_algebraMap (R := ResidueField R) (residue R r)⟩
  -- The isomorphism `κ_V ≅ κ_O` is compatible with the maps from `κ_R`.
  have hcomm (x : ResidueField R) : residueFieldComapResidueEquiv v.valuationSubring
      (algebraMap (ResidueField R) _ x) = algebraMap (ResidueField R) _ x := by
    obtain ⟨r, rfl⟩ := residue_surjective x
    simp only [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, q]
    rw [ResidueField.algebraMap_residue, residueFieldComapResidueEquiv_residue,
      ResidueField.map_residue, ResidueField.algebraMap_residue, ResidueField.algebraMap_residue]
    congr 1
    apply Subtype.ext
    rw [coe_residueComapResidue_apply, Valuation.HasExtension.coe_algebraMap_valuationSubring_eq]
    have hq : ((algebraMap (R ⧸ p)
        (v.comap (algebraMap p.ResidueField (ResidueField W))).valuationSubring
        (Ideal.Quotient.mk p r) : p.ResidueField)) = algebraMap R p.ResidueField r := by
      rw [← Ideal.algebraMap_quotient_residueField_mk]
      exact (IsScalarTower.algebraMap_apply (R ⧸ p)
        (v.comap (algebraMap p.ResidueField (ResidueField W))).valuationSubring
        p.ResidueField _).symm
    rw [hq, hf, hp.residueFieldMap_algebraMap]
    congr 1
    exact Subtype.ext
      (IsScalarTower.algebraMap_apply R (W.comapResidue v.valuationSubring) K r).symm
  rw [(AlgEquiv.ofCommutes _ hcomm).trdeg_eq, ← trdeg_add_eq (R := ResidueField R)
    (S := ResidueField (v.comap (algebraMap p.ResidueField (ResidueField W))).valuationSubring)
    (A := ResidueField v.valuationSubring),
    TauCeti.trdeg_eq_of_isAlgebraic_base (R := ResidueField R) (S := ResidueField (R ⧸ p))]

/-- **The composite reduction.** Let `V = W ∘ O` dominate the local ring `R`, where `O` is the
valuation subring of a valuation `v` of `κ_W`, and let `W` be centred at `p` on `R`. Write `U` for
the valuation subring of `κ(p)` induced by `v`, and suppose that it dominates `R ⧸ p`. Then
`rr(Γ_V) + trdeg(κ_V / κ_R)` is at most the sum of `rr(Γ_W) + trdeg(κ_W / κ(p))` and
`rr(Γ_U) + trdeg(κ_U / κ_{R ⧸ p})`. -/
private theorem rank_valueGroup_add_trdeg_le_of_isCenteredAt {K R : Type u} [Field K]
    [CommRing R] [IsLocalRing R] [Algebra R K] {W : ValuationSubring K} {Γ : Type*}
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation (ResidueField W) Γ)
    [Algebra R (W.comapResidue v.valuationSubring)]
    [IsScalarTower R (W.comapResidue v.valuationSubring) K]
    [IsLocalHom (algebraMap R (W.comapResidue v.valuationSubring))]
    {p : Ideal R} [p.IsPrime] (hp : W.IsCenteredAt p) [Algebra p.ResidueField (ResidueField W)]
    (hf : algebraMap p.ResidueField (ResidueField W) = hp.residueFieldMap) [IsLocalRing (R ⧸ p)]
    [Algebra (R ⧸ p) (v.comap (algebraMap p.ResidueField (ResidueField W))).valuationSubring]
    [IsScalarTower (R ⧸ p) (v.comap (algebraMap p.ResidueField (ResidueField W))).valuationSubring
      p.ResidueField]
    [IsLocalHom (algebraMap (R ⧸ p)
      (v.comap (algebraMap p.ResidueField (ResidueField W))).valuationSubring)] :
    ((Module.rank ℤ (Additive (W.comapResidue v.valuationSubring).ValueGroupˣ)).toENat +
      (Algebra.trdeg (ResidueField R)
        (ResidueField (W.comapResidue v.valuationSubring))).toENat : ℕ∞) ≤
      ((Module.rank ℤ (Additive W.ValueGroupˣ)).toENat +
        (Algebra.trdeg p.ResidueField (ResidueField W)).toENat) +
      ((Module.rank ℤ (Additive (v.comap (algebraMap p.ResidueField
        (ResidueField W))).valuationSubring.ValueGroupˣ)).toENat +
        (Algebra.trdeg (ResidueField (R ⧸ p)) (ResidueField (v.comap (algebraMap p.ResidueField
          (ResidueField W))).valuationSubring)).toENat) := by
  -- The Abhyankar inequality for the extension `κ_W / κ(p)`, valued by `v` over `U`.
  have : (v.comap (algebraMap p.ResidueField (ResidueField W))).HasExtension v :=
    ⟨Valuation.IsEquiv.refl⟩
  have hA := Valuation.HasExtension.rank_valueGroup_add_trdeg_le_rank_add_trdeg
    (v.comap (algebraMap p.ResidueField (ResidueField W))) v
  -- Additivity of the rational rank along the composite.
  have hrank := congrArg Cardinal.toENat (rank_valueGroup_comapResidue v.valuationSubring)
  rw [map_add] at hrank
  -- The residue field of `V` is that of `O`.
  have htd := trdeg_residueField_comapResidue_eq v hp hf
  rw [hrank, htd, map_add]
  generalize (Module.rank ℤ (Additive W.ValueGroupˣ)).toENat = a at *
  generalize (Module.rank ℤ (Additive v.valuationSubring.ValueGroupˣ)).toENat = b at *
  generalize (Module.rank ℤ (Additive (v.comap (algebraMap p.ResidueField
    (ResidueField W))).valuationSubring.ValueGroupˣ)).toENat = c at *
  generalize (Algebra.trdeg p.ResidueField (ResidueField W)).toENat = d at *
  generalize (Algebra.trdeg (ResidueField (R ⧸ p)) (ResidueField (v.comap (algebraMap
    p.ResidueField (ResidueField W))).valuationSubring)).toENat = e at *
  generalize (Algebra.trdeg (ResidueField (v.comap (algebraMap p.ResidueField
    (ResidueField W))).valuationSubring) (ResidueField v.valuationSubring)).toENat = f at *
  calc a + b + (e + f) = a + e + (b + f) := by ring
    _ ≤ a + e + (c + d) := add_le_add le_rfl hA
    _ = a + d + (c + e) := by ring

/-- The Abhyankar inequality for every Noetherian local ring `R` with `dim R + 1 ≤ d`, with `R` and
its fraction field in the universe `u`: the inductive hypothesis of the proof. -/
private def AbhyankarBelow (d : WithBot ℕ∞) : Prop :=
  ∀ {K : Type u} [Field K] (V : ValuationSubring K) (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [Algebra R K] [IsFractionRing R K] [Algebra R V] [IsScalarTower R V K]
    [IsLocalHom (algebraMap R V)], ringKrullDim R + 1 ≤ d →
    ((Module.rank ℤ (Additive V.ValueGroupˣ)).toENat +
      (Algebra.trdeg (ResidueField R) (ResidueField V)).toENat : ℕ∞) ≤ ringKrullDim R

/-- The transcendental reduction under the inductive hypothesis: if `dim R ≤ d` and `κ_V / κ_R` is
transcendental, then `rr(Γ_V) + trdeg(κ_V / κ_R) ≤ dim R`. -/
private theorem rank_valueGroup_add_trdeg_le_of_abhyankarBelow_of_trdeg_ne_zero {d : WithBot ℕ∞}
    (IH : AbhyankarBelow.{u} d) {K : Type u} [Field K] (V : ValuationSubring K) (R : Type u)
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra R K] [IsFractionRing R K]
    [Algebra R V] [IsScalarTower R V K] [IsLocalHom (algebraMap R V)] (h : ringKrullDim R ≤ d)
    (htr : Algebra.trdeg (ResidueField R) (ResidueField V) ≠ 0) :
    ((Module.rank ℤ (Additive V.ValueGroupˣ)).toENat +
      (Algebra.trdeg (ResidueField R) (ResidueField V)).toENat : ℕ∞) ≤ ringKrullDim R := by
  refine rank_valueGroup_add_trdeg_le_of_forall_lt (fun S hSV _ _ hS ↦ ?_) htr
  obtain ⟨_, _, _⟩ := ((dominates_iff_le_toLocalSubring S).mpr hSV).exists_isLocalHom_algebraMap
  exact le_trans (WithBot.coe_le_coe.mpr le_self_add) (IH V S.toSubring (hS.trans h))

/-- A valuation subring `V` whose value group is not archimedean is the composite of a proper
coarsening `W ≠ ⊤` with a proper valuation subring of `κ_W`. -/
private theorem exists_comapResidue_eq_of_not_mulArchimedean {K : Type u} [Field K]
    {V : ValuationSubring K} (harch : ¬MulArchimedean V.ValueGroupˣ) :
    ∃ (W : ValuationSubring K) (Γ : Type u) (_ : LinearOrderedCommGroupWithZero Γ)
      (v : Valuation (ResidueField W) Γ), W ≠ ⊤ ∧ v.valuationSubring ≠ ⊤ ∧
        W.comapResidue v.valuationSubring = V := by
  obtain ⟨W, hVW, hWtop⟩ : ∃ W : ValuationSubring K, V < W ∧ W ≠ ⊤ := by
    obtain ⟨H, hH⟩ : ∃ H : TauCeti.ConvexSubgroup V.ValueGroupˣ, ¬(H = ⊥ ∨ H = ⊤) := by
      by_contra! h
      exact harch (TauCeti.ConvexSubgroup.mulArchimedean_iff_forall_eq_bot_or_eq_top.mpr h)
    push Not at hH
    refine ⟨V.ofConvexSubgroup H, ?_,
      fun h ↦ hH.2 (V.ofConvexSubgroup_injective (h.trans V.ofConvexSubgroup_top.symm))⟩
    simpa using V.ofConvexSubgroup_strictMono (bot_lt_iff_ne_bot.mpr hH.1)
  refine ⟨W, _, inferInstance, (W.mapResidue hVW.le).valuation, hWtop, fun h ↦ hVW.ne ?_, ?_⟩
  · rw [valuationSubring_valuation] at h
    rw [← comapResidue_mapResidue hVW.le, h, comapResidue_top]
  · rw [valuationSubring_valuation, comapResidue_mapResidue]

/-- The step at the centre `p` of the coarsening `W`: under the inductive hypothesis, `W` dominates
`R_p`, the map `κ(p) → κ_W` it induces is the embedding `IsCenteredAt.residueFieldMap`, and
`rr(Γ_W) + trdeg(κ_W / κ(p)) ≤ ht p`. -/
private theorem exists_rank_valueGroup_add_trdeg_le_height {K R : Type u} [Field K] [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] [Algebra R K] [IsFractionRing R K]
    (IH : AbhyankarBelow.{u} (ringKrullDim R)) {W : ValuationSubring K} {Γ : Type*}
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation (ResidueField W) Γ)
    (hO : v.valuationSubring ≠ ⊤) (hV : (W.comapResidue v.valuationSubring).Dominates R)
    {p : Ideal R} [p.IsPrime] (hp : W.IsCenteredAt p) :
    ∃ _ : Algebra p.ResidueField (ResidueField W),
      algebraMap p.ResidueField (ResidueField W) = hp.residueFieldMap ∧
      ((Module.rank ℤ (Additive W.ValueGroupˣ)).toENat +
        (Algebra.trdeg p.ResidueField (ResidueField W)).toENat : ℕ∞) ≤ p.height := by
  have : FaithfulSMul R K :=
    (faithfulSMul_iff_algebraMap_injective R K).mpr (IsFractionRing.injective R K)
  have : IsDomain R := IsDomain.of_faithfulSMul R K
  -- The localization `R_p`, with fraction field `K`, dominated by `W`.
  let Rp := Localization.AtPrime p
  have hunit (y : p.primeCompl) : IsUnit (algebraMap R K y) :=
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero fun h ↦ y.property (by rw [h]; exact p.zero_mem))).isUnit
  let : Algebra Rp K := (IsLocalization.lift hunit).toAlgebra
  have : IsScalarTower R Rp K := .of_algebraMap_eq fun r ↦ (IsLocalization.lift_eq hunit r).symm
  have : IsFractionRing Rp K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.primeCompl Rp K
  obtain ⟨_, _, _⟩ := (hp.dominates_of_isLocalization Rp).exists_isLocalHom_algebraMap
  -- The map `κ(p) → κ_W` induced by `R_p → W` is the embedding of the residue field at the centre.
  have hf : algebraMap p.ResidueField (ResidueField W) = hp.residueFieldMap := by
    ext r
    rw [RingHom.comp_apply, RingHom.comp_apply, hp.residueFieldMap_algebraMap,
      IsScalarTower.algebraMap_apply R Rp p.ResidueField, ResidueField.algebraMap_eq,
      ResidueField.algebraMap_residue]
    congr 1
    exact Subtype.ext ((IsScalarTower.algebraMap_apply Rp W K _).symm.trans
      (IsScalarTower.algebraMap_apply R Rp K r).symm)
  refine ⟨inferInstance, hf, ?_⟩
  rw [← WithBot.coe_le_coe, ← IsLocalization.AtPrime.ringKrullDim_eq_height p Rp]
  rcases eq_or_ne p (maximalIdeal R) with hpm | hpm
  · refine rank_valueGroup_add_trdeg_le_of_abhyankarBelow_of_trdeg_ne_zero IH W Rp ?_ ?_
    · rw [IsLocalization.AtPrime.ringKrullDim_eq_height p Rp, hpm,
        maximalIdeal_height_eq_ringKrullDim]
    · -- `κ_W` is transcendental over `κ(p)`, or `v.valuationSubring` would contain `κ_W`.
      intro h0
      rw [trdeg_eq_zero_iff] at h0
      have : p.IsMaximal := hpm ▸ maximalIdeal.isMaximal R
      refine hO (eq_of_le_of_comap_eq (K := p.ResidueField) _root_.le_top ?_)
      ext x
      simp only [mem_comap, mem_top, iff_true]
      obtain ⟨r, rfl⟩ := Ideal.algebraMap_residueField_surjective p x
      rw [hf, hp.residueFieldMap_algebraMap, ← coe_mem_comapResidue_iff]
      exact hV.isCenteredAt.algebraMap_mem r
  · refine IH W Rp ?_
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p Rp, ← maximalIdeal_height_eq_ringKrullDim]
    exact_mod_cast Ideal.height_add_one_le_of_lt_of_isPrime
      (lt_of_le_of_ne (le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›)) hpm)

/-- The composite case under the inductive hypothesis: if `V = W ∘ O` dominates `R`, for a proper
coarsening `W` and a proper valuation subring `O` of `κ_W`, then
`rr(Γ_V) + trdeg(κ_V / κ_R) ≤ dim R`. -/
private theorem rank_valueGroup_add_trdeg_le_of_abhyankarBelow_of_comapResidue {K R : Type u}
    [Field K] [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra R K]
    [IsFractionRing R K] (IH : AbhyankarBelow.{u} (ringKrullDim R)) {W : ValuationSubring K}
    {Γ : Type u} [LinearOrderedCommGroupWithZero Γ] (v : Valuation (ResidueField W) Γ)
    [Algebra R (W.comapResidue v.valuationSubring)]
    [IsScalarTower R (W.comapResidue v.valuationSubring) K]
    [IsLocalHom (algebraMap R (W.comapResidue v.valuationSubring))] (hW : W ≠ ⊤)
    (hO : v.valuationSubring ≠ ⊤) :
    ((Module.rank ℤ (Additive (W.comapResidue v.valuationSubring).ValueGroupˣ)).toENat +
      (Algebra.trdeg (ResidueField R)
        (ResidueField (W.comapResidue v.valuationSubring))).toENat : ℕ∞) ≤ ringKrullDim R := by
  have hV : (W.comapResidue v.valuationSubring).Dominates R :=
    dominates_iff_isLocalHom.mpr inferInstance
  -- The centre `p ≠ ⊥` of `W` on `R`.
  have hRW (r : R) : W.valuation (algebraMap R K r) ≤ 1 :=
    (W.valuation_le_one_iff _).mpr (comapResidue_le (hV.isCenteredAt.algebraMap_mem r))
  set p := W.valuation.centerIdeal R hRW
  have hp : W.IsCenteredAt p := W.isCenteredAt_centerIdeal hRW
  have : p.IsPrime := hp.isPrime
  have hp0 : p ≠ ⊥ := by
    obtain ⟨x, hx⟩ : ∃ x, x ∉ W := by
      by_contra! h
      exact hW (top_unique fun x _ ↦ h x)
    have : W.valuation.IsNontrivial :=
      ⟨x, fun h0 ↦ hx ((W.valuation_le_one_iff x).mp (h0 ▸ zero_le_one)),
        fun h1 ↦ hx ((W.valuation_le_one_iff x).mp h1.le)⟩
    exact Valuation.centerIdeal_ne_bot hRW
  -- The inequality for `W` on `R_p`.
  obtain ⟨_, hf, h1⟩ := exists_rank_valueGroup_add_trdeg_le_height IH v hO hV hp
  -- The valuation `U` of `κ(p)` induced by `v` dominates `R ⧸ p`.
  have : IsLocalRing (R ⧸ p) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have hU : (v.comap (algebraMap p.ResidueField (ResidueField W))).valuationSubring =
      v.valuationSubring.comap hp.residueFieldMap := by
    ext x
    rw [Valuation.mem_valuationSubring_iff, Valuation.comap_apply, mem_comap, hf,
      Valuation.mem_valuationSubring_iff]
  obtain ⟨_, _, _⟩ := (hU ▸ hV.comap_dominates_quotient hp :
    (v.comap (algebraMap p.ResidueField (ResidueField W))).valuationSubring.Dominates
      (R ⧸ p)).exists_isLocalHom_algebraMap
  -- The inequality for `U` on `R ⧸ p`, which has smaller dimension since `p ≠ ⊥`.
  have : IsDomain R := IsDomain.of_faithfulSMul R K
  obtain ⟨r, hrp, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp0
  have h2 := IH (v.comap (algebraMap p.ResidueField (ResidueField W))).valuationSubring (R ⧸ p)
    (ringKrullDim_succ_le_of_surjective _ Ideal.Quotient.mk_surjective
      (mem_nonZeroDivisors_of_ne_zero hr0) (Ideal.Quotient.eq_zero_iff_mem.mpr hrp))
  -- Combine, using `ht p + dim (R ⧸ p) ≤ dim R`.
  refine (WithBot.coe_le_coe.mpr (rank_valueGroup_add_trdeg_le_of_isCenteredAt v hp hf)).trans ?_
  rw [WithBot.coe_add]
  exact (add_le_add (WithBot.coe_le_coe.mpr h1) h2).trans
    (Ideal.height_add_ringKrullDim_quotient_le p)

/-- The inductive step: the Abhyankar inequality for `R`, under the inductive hypothesis for rings
of smaller dimension. A transcendental residue extension lowers the dimension, a real valuation
with algebraic residue extension is the bound `Dominates.rank_valueGroup_le_ringKrullDim`, and
otherwise `V` is a composite. -/
private theorem rank_valueGroup_add_trdeg_le_of_abhyankarBelow {K : Type u} [Field K]
    (V : ValuationSubring K) (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [Algebra R K] [IsFractionRing R K] [Algebra R V] [IsScalarTower R V K]
    [IsLocalHom (algebraMap R V)] (IH : AbhyankarBelow.{u} (ringKrullDim R)) :
    ((Module.rank ℤ (Additive V.ValueGroupˣ)).toENat +
      (Algebra.trdeg (ResidueField R) (ResidueField V)).toENat : ℕ∞) ≤ ringKrullDim R := by
  by_cases htr : Algebra.trdeg (ResidueField R) (ResidueField V) ≠ 0
  · exact rank_valueGroup_add_trdeg_le_of_abhyankarBelow_of_trdeg_ne_zero IH V R le_rfl htr
  by_cases harch : MulArchimedean V.ValueGroupˣ
  · rw [not_not.mp htr, map_zero, add_zero]
    exact (dominates_iff_isLocalHom.mpr inferInstance).rank_valueGroup_le_ringKrullDim
  obtain ⟨W, Γ, _, v, hW, hO, rfl⟩ := exists_comapResidue_eq_of_not_mulArchimedean harch
  exact rank_valueGroup_add_trdeg_le_of_abhyankarBelow_of_comapResidue IH v hW hO

/-- The Abhyankar inequality for local rings, for `R` and `K` in one universe and by strong
induction on an upper bound `n` for the dimension of `R`. -/
private theorem rank_valueGroup_add_trdeg_le_ringKrullDim_of_le (n : ℕ) :
    ∀ {K : Type u} [Field K] (V : ValuationSubring K) (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [Algebra R K] [IsFractionRing R K] [Algebra R V] [IsScalarTower R V K]
    [IsLocalHom (algebraMap R V)], ringKrullDim R ≤ n →
    ((Module.rank ℤ (Additive V.ValueGroupˣ)).toENat +
      (Algebra.trdeg (ResidueField R) (ResidueField V)).toENat : ℕ∞) ≤ ringKrullDim R := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro K _ V R _ _ _ _ _ _ _ _ hRn
  refine rank_valueGroup_add_trdeg_le_of_abhyankarBelow V R fun V' R' _ _ _ _ _ _ _ _ h ↦ ?_
  -- `dim R' + 1 ≤ n` forces `dim R' ≤ m` for some `m < n`.
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp (ringKrullDim_ne_bot (R := R'))
  have h' := hd ▸ h.trans hRn
  induction d using ENat.recTopCoe with
  | top => norm_cast at h'
  | coe m => exact ih m (by exact_mod_cast h') V' R' hd.symm.le

/-- **The Abhyankar inequality for local rings.** Let `V` be a valuation subring of the fraction
field `K` of a Noetherian local domain `R`, dominating `R`, given as a local homomorphism `R → V`
compatible with the maps to `K`. Then the rational rank of the value group of `V` plus the
transcendence degree of the residue field of `V` over that of `R` is at most the dimension of `R`:
`rr(Γ_V) + trdeg(κ_V / κ_R) ≤ dim R`. In particular both terms are finite. -/
theorem rank_valueGroup_add_trdeg_le_ringKrullDim {K : Type*} [Field K] (V : ValuationSubring K)
    {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra R K]
    [IsFractionRing R K] [Algebra R V] [IsScalarTower R V K] [IsLocalHom (algebraMap R V)] :
    ((Module.rank ℤ (Additive V.ValueGroupˣ)).toENat +
      (Algebra.trdeg (ResidueField R) (ResidueField V)).toENat : ℕ∞) ≤ ringKrullDim R := by
  -- Replace `R` by its image `R'` in `K`, a ring in the universe of `K`.
  let R' := (algebraMap R K).range
  let e : R ≃+* R' := RingEquiv.ofBijective (algebraMap R K).rangeRestrict
    ⟨fun x y h ↦ IsFractionRing.injective R K (congrArg Subtype.val h),
      (algebraMap R K).rangeRestrict_surjective⟩
  have : IsLocalRing R' := .of_surjective' e.toRingHom e.surjective
  have : IsNoetherianRing R' := isNoetherianRing_of_ringEquiv R e
  let : Algebra R' K := ((algebraMap R K).comp (e.symm : R' →+* R)).toAlgebra
  have : IsFractionRing R' K :=
    (IsFractionRing.isFractionRing_iff_of_base_ringEquiv K e).mp inferInstance
  let : Algebra R' V := ((algebraMap R V).comp (e.symm : R' →+* R)).toAlgebra
  have : IsScalarTower R' V K := .of_algebraMap_eq fun x ↦
    IsScalarTower.algebraMap_apply R V K (e.symm x)
  have : IsLocalHom (algebraMap R' V) :=
    RingHom.isLocalHom_comp (algebraMap R V) (e.symm : R' →+* R)
  -- The residue fields of `R` and `R'` give the same transcendence degree.
  let : Algebra (ResidueField R) (ResidueField R') := (ResidueField.map (e : R →+* R')).toAlgebra
  have : IsScalarTower (ResidueField R) (ResidueField R') (ResidueField V) := by
    refine .of_algebraMap_eq fun x ↦ ?_
    obtain ⟨r, rfl⟩ := residue_surjective x
    simp only [ResidueField.algebraMap_residue, RingHom.algebraMap_toAlgebra,
      ResidueField.map_residue]
    congr 1
    simp
  have : Algebra.IsAlgebraic (ResidueField R) (ResidueField R') := ⟨fun y ↦ by
    obtain ⟨y, rfl⟩ := residue_surjective y
    obtain ⟨r, rfl⟩ := e.surjective y
    have : residue R' (e r) = algebraMap (ResidueField R) (ResidueField R') (residue R r) :=
      (ResidueField.map_residue (e : R →+* R') r).symm
    rw [this]
    exact isAlgebraic_algebraMap (residue R r)⟩
  rw [← TauCeti.trdeg_eq_of_isAlgebraic_base (R := ResidueField R) (S := ResidueField R'),
    ringKrullDim_eq_of_ringEquiv e]
  -- `R'` has finite dimension `n`, and the inequality holds in the universe of `K`.
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp (ringKrullDim_ne_bot (R := R'))
  have hd' : d ≠ ⊤ := fun h ↦ ringKrullDim_ne_top (R := R') (by rw [← hd, h]; rfl)
  obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp hd'
  exact rank_valueGroup_add_trdeg_le_ringKrullDim_of_le n V R' hd.symm.le

end ValuationSubring
