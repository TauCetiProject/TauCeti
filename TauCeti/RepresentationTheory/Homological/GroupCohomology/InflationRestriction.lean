/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.DimensionShift
import TauCeti.GroupTheory.Index.Exact
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction
import TauCeti.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# The inflation-restriction sequence in every positive degree

Let `S` be a normal subgroup of a group `G` and `A` a representation of `G`. Inflation and
restriction form Mathlib's complex `groupCohomology.HInfRes A S (n + 1)`,

`Hⁿ⁺¹(G ⧸ S, A^S) ⟶ Hⁿ⁺¹(G, A) ⟶ Hⁿ⁺¹(S, A)`,

and if `Hⁱ(S, A) = 0` for `0 < i ≤ n`, it is exact and inflation is injective (Milne II 1.34).
Mathlib proves the case `n = 0`, where there is no hypothesis, as
`groupCohomology.H1InfRes_exact`.

The hypotheses concern the cohomology of `A` restricted to `S` in degrees below the degree of
the complex. The file provides injectivity and exactness under these hypotheses.

When `Hⁱ(S, A)` vanishes also in degree `n + 1`, inflation is an isomorphism
(`isIso_HInfRes_f`). This is the form used for Tate's cohomological triviality criterion, where a
module is shown to be cohomologically trivial by induction along a normal series. Counting along
the exact sequence instead bounds the order of `Hⁿ⁺¹(G, A)` by those of its outer terms
(`natCard_groupCohomology_succ_dvd_mul`), the form used to bound the order of a cohomology group of
a solvable group by induction on the order of the group.

If moreover `A^S = 0`, the source of inflation is zero, so `Hⁿ(G, A) = 0` whenever
`Hⁱ(S, A) = 0` for `0 < i ≤ n` (`isZero_of_isZero_res_of_invariants_eq_bot`). Then `Hⁿ(G, A) = 0`
in every degree when multiplication by `Nat.card S` is bijective on `A`
(`isZero_of_bijective_nsmul_of_invariants_eq_bot`); an example is `S₃` acting on `𝔽₂²` through
`GL₂(𝔽₂)`, with `S = C₃`.

The same sequence is exact for any extension `1 → H → G → Q → 1` and representations `B` of `Q`
and `C` of `H` identified with `A^H` and with `A` restricted to `H`
(`range_map_succ_eq_ker_map_succ`). This is the form in which it applies to a tower of Galois
extensions `K ⊆ L ⊆ M`, where `Gal(M/L) → Gal(M/K) → Gal(L/K)` and the units of `M` fixed by
`Gal(M/L)` are the units of `L`.

## Main statements

* `TauCeti.groupCohomology.mono_HInfRes_f`: inflation is injective.
* `TauCeti.groupCohomology.HInfRes_exact`: the inflation-restriction sequence is exact.
* `TauCeti.groupCohomology.isIso_HInfRes_f`: inflation is an isomorphism when `Hⁱ(S, A) = 0` for
  `0 < i ≤ n + 1`.
* `TauCeti.groupCohomology.finrank_groupCohomology_succ_quotientToInvariants`: under the same
  hypothesis, `Hⁿ⁺¹(G ⧸ S, A^S)` and `Hⁿ⁺¹(G, A)` have the same rank.
* `TauCeti.groupCohomology.isIso_HInfRes_f_of_bijective_nsmul`: inflation is an isomorphism when
  multiplication by the order of `S` is bijective on `A`.
* `TauCeti.groupCohomology.finrank_groupCohomology_succ_quotientToInvariants_of_bijective_nsmul`:
  then `Hⁿ⁺¹(G ⧸ S, A^S)` and `Hⁿ⁺¹(G, A)` have the same rank.
* `TauCeti.groupCohomology.isIso_HInfRes_f_of_isUnit_natCard` and
  `TauCeti.groupCohomology.finrank_groupCohomology_succ_quotientToInvariants_of_isUnit_natCard`:
  the same two statements when the order of `S` is a unit of `k`.
* `TauCeti.groupCohomology.isIso_infNatTrans_zero_app`: inflation is an isomorphism in degree zero,
  for every normal subgroup `S`.
* `TauCeti.groupCohomology.cochainsInfNatTrans`,
  `TauCeti.groupCohomology.quasiIso_cochainsInfNatTrans_app`: inflation of inhomogeneous cochains,
  which is a quasi-isomorphism when `Hⁱ(S, A) = 0` for all `i > 0`.
* `TauCeti.groupCohomology.quasiIso_cochainsInfNatTrans_app_of_bijective_nsmul`: the same when
  multiplication by the order of `S` is bijective on `A`.
* `TauCeti.groupCohomology.natCard_groupCohomology_succ_dvd_mul`: the order of `Hⁿ⁺¹(G, A)` divides
  the product of the orders of `Hⁿ⁺¹(G ⧸ S, A^S)` and `Hⁿ⁺¹(S, A)`.
* `TauCeti.groupCohomology.isZero_of_isZero_res_of_invariants_eq_bot`: `Hⁿ(G, A) = 0` when
  `A^S = 0` and `Hⁱ(S, A) = 0` for `0 < i ≤ n`.
* `TauCeti.groupCohomology.isZero_of_bijective_nsmul_of_invariants_eq_bot`: `Hⁿ(G, A) = 0` for
  all `n` when `A^S = 0` and multiplication by `Nat.card S` is bijective on `A`.
* `TauCeti.groupCohomology.map_succ_injective`,
  `TauCeti.groupCohomology.map_succ_injective_of_extension`,
  `TauCeti.groupCohomology.range_map_succ_eq_ker_map_succ`: injectivity and exactness for an
  extension `1 → H → G → Q → 1`.

## References

* J. S. Milne, *Class Field Theory*, v4.03, Chapter II, Proposition 1.34.
* J.-P. Serre, *Local Fields*, Chapter VII, §6, Proposition 5.
* `ClassFieldTheory/Cohomology/Functors/InflationRestriction.lean` in `kbuzzard/ClassFieldTheory`,
  commit `ccc3323c6750abca25b49b35106f54eb3a398509`, states `inflation_restriction_mono` and
  `inflation_restriction_exact` and uses the same dimension-shifting argument.
-/

public noncomputable section

universe u

open CategoryTheory Limits Rep

namespace TauCeti.groupCohomology

open _root_.groupCohomology

variable {k G : Type u} [CommRing k] [Group G] (A : Rep k G) (S : Subgroup G) [S.Normal]

-- The two statements are proved together, by induction on the degree.
private theorem mono_HInfRes_f_and_exact (n : ℕ) : ∀ A : Rep k G,
    (∀ i < n, IsZero (groupCohomology (res S.subtype A) (i + 1))) →
      Mono (HInfRes A S (n + 1)).f ∧ (HInfRes A S (n + 1)).Exact := by
  induction n with
  | zero =>
    intro A _
    exact ⟨inferInstanceAs (Mono (H1InfRes A S).f), H1InfRes_exact A S⟩
  | succ n ih =>
    intro A hA
    -- The upward dimension-shifting sequence `0 ⟶ A ⟶ Coind_⊥^G A ⟶ dimensionShiftUp A ⟶ 0`.
    let X := ShortComplex.mk (coindBotUnit A) (dimensionShiftUpπ A)
      (coindBotUnit_comp_dimensionShiftUpπ A)
    have hX : X.ShortExact :=
      dimensionShiftUpSES_shortExact A
    have hXS : (X.map (resFunctor S.subtype)).ShortExact :=
      dimensionShiftUpSES_res_shortExact A S.subtype
    have hY : (X.map (quotientToInvariantsFunctor k S)).ShortExact :=
      shortExact_map_quotientToInvariantsFunctor S hX (hA 0 n.succ_pos)
    obtain ⟨hmono, hexact⟩ := ih (dimensionShiftUp A) fun i hi =>
      (isZero_res_dimensionShiftUp_iff A S i).2 (hA (i + 1) (by omega))
    let e₁ : (HInfRes (dimensionShiftUp A) S (n + 1)).X₁ ≅ (HInfRes A S (n + 1 + 1)).X₁ :=
      (map_cochainsFunctor_shortExact hY).δIso (n + 1) (n + 2) rfl
      (isZero_quotientToInvariants_coindBot_succ S A.V n)
      (isZero_quotientToInvariants_coindBot_succ S A.V (n + 1))
    let Φ : (X.map (quotientToInvariantsFunctor k S)).map (resFunctor (QuotientGroup.mk' S)) ⟶ X :=
      { τ₁ := ofHom (A.ρ.quotientToInvariants_lift S)
        τ₂ := ofHom ((coindBot k G A.V).ρ.quotientToInvariants_lift S)
        τ₃ := ofHom ((dimensionShiftUp A).ρ.quotientToInvariants_lift S)
        -- `quotientToInvariantsFunctor.map` acts by the underlying representation map.
        comm₁₂ := by ext; rfl
        comm₂₃ := by ext; rfl }
    have h₁₂ : e₁.hom ≫ (HInfRes A S (n + 1 + 1)).f =
        (HInfRes (dimensionShiftUp A) S (n + 1)).f ≫ (dimensionShiftUpIso A n).hom := by
      rw [dimensionShiftUpIso_hom]
      exact δ_naturality (QuotientGroup.mk' S) hY hX Φ (n + 1) (n + 2) rfl
    have h₂₃ : (dimensionShiftUpIso A n).hom ≫ (HInfRes A S (n + 1 + 1)).g =
        (HInfRes (dimensionShiftUp A) S (n + 1)).g ≫ (dimensionShiftUpResIso A S n).hom := by
      rw [dimensionShiftUpIso_hom, dimensionShiftUpResIso_hom]
      exact δ_naturality S.subtype hX hXS (𝟙 _) (n + 1) (n + 2) rfl
    have hf : (HInfRes A S (n + 1 + 1)).f =
        e₁.inv ≫ (HInfRes (dimensionShiftUp A) S (n + 1)).f ≫ (dimensionShiftUpIso A n).hom := by
      rw [← h₁₂]
      exact (e₁.inv_hom_id_assoc _).symm
    refine ⟨?_, ShortComplex.exact_of_iso ?_ hexact⟩
    · rw [hf]
      have : Mono (dimensionShiftUpIso A n).hom := IsIso.mono_of_iso _
      -- Instance search does not see through `(HInfRes _ S (n + 1)).X₂ = Hⁿ⁺¹(G, _)`, so the
      -- composite is assembled by hand.
      exact @mono_comp _ _ _ _ _ e₁.inv _ _ (@mono_comp _ _ _ _ _ _ hmono _ this)
    · exact ShortComplex.isoMk e₁ (dimensionShiftUpIso A n) (dimensionShiftUpResIso A S n) h₁₂ h₂₃

variable {S}

/-- **Inflation is injective** (Milne II 1.34): if `Hⁱ(S, A) = 0` for `0 < i ≤ n`, then inflation
`Hⁿ⁺¹(G ⧸ S, A^S) ⟶ Hⁿ⁺¹(G, A)` is a monomorphism. -/
theorem mono_HInfRes_f (n : ℕ)
    (hA : ∀ i < n, IsZero (groupCohomology (res S.subtype A) (i + 1))) :
    Mono (HInfRes A S (n + 1)).f :=
  (mono_HInfRes_f_and_exact S n A hA).1

/-- **The inflation-restriction sequence is exact** (Milne II 1.34): if `Hⁱ(S, A) = 0` for
`0 < i ≤ n`, then `Hⁿ⁺¹(G ⧸ S, A^S) ⟶ Hⁿ⁺¹(G, A) ⟶ Hⁿ⁺¹(S, A)` is exact. -/
theorem HInfRes_exact (n : ℕ)
    (hA : ∀ i < n, IsZero (groupCohomology (res S.subtype A) (i + 1))) :
    (HInfRes A S (n + 1)).Exact :=
  (mono_HInfRes_f_and_exact S n A hA).2

/-- **Inflation is an isomorphism** when `Hⁱ(S, A) = 0` for `0 < i ≤ n + 1`: then
`Hⁿ⁺¹(G ⧸ S, A^S) ⟶ Hⁿ⁺¹(G, A)` is injective, and surjective because restriction lands in
`Hⁿ⁺¹(S, A) = 0`. -/
theorem isIso_HInfRes_f (n : ℕ)
    (hA : ∀ i ≤ n, IsZero (groupCohomology (res S.subtype A) (i + 1))) :
    IsIso (HInfRes A S (n + 1)).f :=
  have := mono_HInfRes_f A n fun i hi => hA i hi.le
  have := (HInfRes_exact A n fun i hi => hA i hi.le).epi_f ((hA n le_rfl).eq_of_tgt _ _)
  isIso_of_mono_of_epi _

/-- `Hⁿ⁺¹(G ⧸ S, A^S)` and `Hⁿ⁺¹(G, A)` have the same rank over `k` when `Hⁱ(S, A) = 0` for
`0 < i ≤ n + 1`. -/
theorem finrank_groupCohomology_succ_quotientToInvariants (n : ℕ)
    (hA : ∀ i ≤ n, IsZero (groupCohomology (res S.subtype A) (i + 1))) :
    Module.finrank k (groupCohomology (A.quotientToInvariants S) (n + 1)) =
      Module.finrank k (groupCohomology A (n + 1)) :=
  have := isIso_HInfRes_f A n hA
  (asIso (HInfRes A S (n + 1)).f).toLinearEquiv.finrank_eq

/-- **Inflation is an isomorphism in positive degrees** when multiplication by the order of the
normal subgroup `S` is bijective on `A`, for instance when `S` is finite and its order is a unit of
`k`. -/
theorem isIso_HInfRes_f_of_bijective_nsmul (h : Function.Bijective fun a : A ↦ Nat.card S • a)
    (n : ℕ) : IsIso (HInfRes A S (n + 1)).f :=
  isIso_HInfRes_f A n fun i _ ↦
    have := subsingleton_of_bijective_nsmul (res S.subtype A) h i
    ModuleCat.isZero_of_subsingleton _

/-- `Hⁿ⁺¹(G ⧸ S, A^S)` and `Hⁿ⁺¹(G, A)` have the same rank over `k` when multiplication by the
order of the normal subgroup `S` is bijective on `A`. -/
theorem finrank_groupCohomology_succ_quotientToInvariants_of_bijective_nsmul
    (h : Function.Bijective fun a : A ↦ Nat.card S • a) (n : ℕ) :
    Module.finrank k (groupCohomology (A.quotientToInvariants S) (n + 1)) =
      Module.finrank k (groupCohomology A (n + 1)) :=
  finrank_groupCohomology_succ_quotientToInvariants A n fun i _ ↦
    ModuleCat.isZero_iff_subsingleton.2 (subsingleton_of_bijective_nsmul (res S.subtype A) h i)

/-- **Inflation is an isomorphism in positive degrees** when the order of the normal subgroup `S` is
a unit of `k`. -/
theorem isIso_HInfRes_f_of_isUnit_natCard (h : IsUnit (Nat.card S : k)) (n : ℕ) :
    IsIso (HInfRes A S (n + 1)).f :=
  isIso_HInfRes_f A n fun i _ ↦
    have := subsingleton_of_isUnit_natCard (res S.subtype A) h i
    ModuleCat.isZero_of_subsingleton _

/-- `Hⁿ⁺¹(G ⧸ S, A^S)` and `Hⁿ⁺¹(G, A)` have the same rank over `k` when the order of the normal
subgroup `S` is a unit of `k`. -/
theorem finrank_groupCohomology_succ_quotientToInvariants_of_isUnit_natCard
    (h : IsUnit (Nat.card S : k)) (n : ℕ) :
    Module.finrank k (groupCohomology (A.quotientToInvariants S) (n + 1)) =
      Module.finrank k (groupCohomology A (n + 1)) :=
  finrank_groupCohomology_succ_quotientToInvariants A n fun i _ ↦
    ModuleCat.isZero_iff_subsingleton.2 (subsingleton_of_isUnit_natCard (res S.subtype A) h i)

/-- Inflation of inhomogeneous cochains along `G → G ⧸ S`, from the cochains of `A^S` to the
cochains of `A`, as a natural transformation. -/
def cochainsInfNatTrans (k : Type u) [CommRing k] (S : Subgroup G) [S.Normal] :
    Rep.quotientToInvariantsFunctor k S ⋙ cochainsFunctor k (G ⧸ S) ⟶ cochainsFunctor k G where
  app A := cochainsMap (QuotientGroup.mk' S) (Rep.ofHom (A.ρ.quotientToInvariants_lift S))
  naturality A B f := by
    ext n x
    -- Both sides send a cochain `x` to `g ↦ f (x (mk ∘ g))`.
    rfl

@[simp]
theorem cochainsInfNatTrans_app :
    (cochainsInfNatTrans k S).app A = cochainsMap (QuotientGroup.mk' S)
      (Rep.ofHom (A.ρ.quotientToInvariants_lift S)) :=
  (rfl)

/-- On cohomology, inflation of cochains is the inflation map `groupCohomology.infNatTrans` of
Mathlib. -/
theorem homologyMap_cochainsInfNatTrans_app (n : ℕ) :
    HomologicalComplex.homologyMap ((cochainsInfNatTrans k S).app A) n =
      (infNatTrans k S n).app A :=
  -- Mathlib defines `groupCohomology.map` as the map on homology of `cochainsMap`.
  (rfl)

/-- Inflation `H⁰(G ⧸ S, A^S) → H⁰(G, A)` is an isomorphism, since both sides are the invariants
of `A`. -/
instance isIso_infNatTrans_zero_app : IsIso ((infNatTrans k S 0).app A) := by
  have h : (infNatTrans k S 0).app A = (H0Iso (A.quotientToInvariants S)).hom ≫
        (A.ρ.quotientToInvariantsInvariantsEquiv S).toModuleIso.hom ≫
          (H0Iso A).inv := by
    rw [infNatTrans_app, ← Category.assoc, Iso.eq_comp_inv, ← cancel_mono (shortComplexH0 A).f,
      Category.assoc, map_H0Iso_hom_f, Category.assoc]
    congr 1
    ext v
    -- Both maps send an invariant vector `v` to `v` as an element of `A`. The left one does so by
    -- the definition of `quotientToInvariants_lift` as the inclusion of the invariants of `S`.
    exact (A.ρ.coe_quotientToInvariantsInvariantsEquiv_apply S v).symm
  rw [h]
  infer_instance

/-- **Inflation of cochains is a quasi-isomorphism** along a normal subgroup `S` when `Hⁱ(S, A) = 0`
for all `i > 0`. -/
theorem quasiIso_cochainsInfNatTrans_app
    (hA : ∀ i, IsZero (groupCohomology (res S.subtype A) (i + 1))) :
    QuasiIso ((cochainsInfNatTrans k S).app A) where
  quasiIsoAt n := by
    rw [quasiIsoAt_iff_isIso_homologyMap, homologyMap_cochainsInfNatTrans_app]
    cases n with
    | zero =>
      -- The instance is named, since instance search does not see that the homology of the cochain
      -- complexes in degree zero is `groupCohomology _ 0`.
      exact isIso_infNatTrans_zero_app A
    | succ n =>
      -- By definition (`infNatTrans_app` and `HInfRes_f`), both maps are
      -- `map (QuotientGroup.mk' S) (ofHom (A.ρ.quotientToInvariants_lift S)) (n + 1)`.
      exact isIso_HInfRes_f A n fun i _ ↦ hA i

/-- **Inflation of cochains is a quasi-isomorphism** along a normal subgroup `S` when
multiplication by the order of `S` is bijective on `A`, for instance when the order is a unit of
`k`. -/
theorem quasiIso_cochainsInfNatTrans_app_of_bijective_nsmul
    (h : Function.Bijective fun a : A ↦ Nat.card S • a) :
    QuasiIso ((cochainsInfNatTrans k S).app A) :=
  quasiIso_cochainsInfNatTrans_app A fun i ↦
    have := subsingleton_of_bijective_nsmul (res S.subtype A) h i
    ModuleCat.isZero_of_subsingleton _

/-- **Counting along the inflation-restriction sequence.** If `Hⁱ(S, A) = 0` for `0 < i ≤ n`, the
order of `Hⁿ⁺¹(G, A)` divides the product of the orders of `Hⁿ⁺¹(G ⧸ S, A^S)` and `Hⁿ⁺¹(S, A)`.
No finiteness is assumed; in particular `Hⁿ⁺¹(G, A)` is finite when the two outer groups are. -/
theorem natCard_groupCohomology_succ_dvd_mul (n : ℕ)
    (hA : ∀ i < n, IsZero (groupCohomology (res S.subtype A) (i + 1))) :
    Nat.card (groupCohomology A (n + 1)) ∣
      Nat.card (groupCohomology (A.quotientToInvariants S) (n + 1)) *
        Nat.card (groupCohomology (res S.subtype A) (n + 1)) := by
  -- the middle term of an exact sequence of modules, counted through its underlying groups
  have key (T : ShortComplex (ModuleCat k)) (hT : T.Exact) :
      Nat.card T.X₂ ∣ Nat.card T.X₁ * Nat.card T.X₃ :=
    AddMonoidHom.card_dvd_card_mul_card_of_ker_le_range T.f.hom.toAddMonoidHom
      T.g.hom.toAddMonoidHom <| ge_of_eq <| by
      rw [← LinearMap.range_toAddSubgroup, ← LinearMap.ker_toAddSubgroup, hT.moduleCat_range_eq_ker]
  exact key _ (HInfRes_exact A n hA)

/-- **Vanishing from a normal subgroup without invariants.** If `A^S = 0` and `Hⁱ(S, A) = 0` for
`0 < i ≤ n`, then `Hⁿ(G, A) = 0`. -/
theorem isZero_of_isZero_res_of_invariants_eq_bot (n : ℕ)
    (hS : ∀ i < n, IsZero (groupCohomology (res S.subtype A) (i + 1)))
    (hA : Representation.invariants (A.ρ.comp S.subtype) = ⊥) :
    IsZero (groupCohomology A n) := by
  cases n with
  | zero =>
    have : Subsingleton A.ρ.invariants := Submodule.subsingleton_iff_eq_bot.mpr
      (le_bot_iff.mp ((A.ρ.invariants_le_invariants_comp S.subtype).trans hA.le))
    exact (ModuleCat.isZero_of_subsingleton _).of_iso (H0Iso A)
  | succ n =>
    have := isIso_HInfRes_f A n fun i hi => hS i (Nat.lt_succ_of_le hi)
    have : Subsingleton (Representation.invariants (A.ρ.comp S.subtype)) :=
      Submodule.subsingleton_iff_eq_bot.mpr hA
    exact ((groupCohomology.functor k (G ⧸ S) (n + 1)).map_isZero
      ((Rep.isZero_iff _).2 this)).of_iso (asIso (HInfRes A S (n + 1)).f).symm

/-- **Vanishing from a normal subgroup of invertible order without invariants.** If `A^S = 0` and
multiplication by `Nat.card S` is bijective on `A`, then `Hⁿ(G, A) = 0` for every `n`. -/
theorem isZero_of_bijective_nsmul_of_invariants_eq_bot
    (h : Function.Bijective fun a : A ↦ Nat.card S • a)
    (hA : Representation.invariants (A.ρ.comp S.subtype) = ⊥) (n : ℕ) :
    IsZero (groupCohomology A n) :=
  isZero_of_isZero_res_of_invariants_eq_bot A n (fun i _ =>
    have := subsingleton_of_bijective_nsmul (res S.subtype A) h i
    ModuleCat.isZero_of_subsingleton _) hA

section Extension

variable {A} {Q H : Type u} [Group Q] [Group H] {π : G →* Q} (hπ : Function.Surjective π)
  {B : Rep k Q} {φ : res π B ⟶ A} (hφ : Function.Injective φ.hom)
  (hφA : LinearMap.range φ.hom.toLinearMap = Representation.invariants (A.ρ.comp π.ker.subtype))
  {ι : H →* G} (hι : Function.Injective ι) (hιπ : ι.range = π.ker)
  {C : Rep k H} {ψ : res ι A ⟶ C} (hψ : Function.Bijective ψ.hom)

include hπ hφ hφA in
/-- The cohomology of `B` is that of the `ker π`-invariants of `A` over `G ⧸ ker π`. -/
private def quotientIso (m : ℕ) :
    groupCohomology B m ≅ groupCohomology (A.quotientToInvariants π.ker) m :=
  mapIso (QuotientGroup.quotientKerEquivOfSurjective π hπ).symm
    ((LinearEquiv.ofInjective φ.hom.toLinearMap hφ).trans (LinearEquiv.ofEq _ _ hφA)) (fun q => by
      obtain ⟨g, rfl⟩ := hπ q
      ext b
      have hg : (QuotientGroup.quotientKerEquivOfSurjective π hπ).symm (π g) = g :=
        (MulEquiv.symm_apply_eq _).2 rfl
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hg]
      exact hom_comm_apply φ g b) m

/-- Inflation along `π` is inflation along `G → G ⧸ ker π` after `quotientIso`. -/
private theorem map_eq_quotientIso_hom_comp (n : ℕ) :
    (map π φ (n + 1)).hom =
      (map (QuotientGroup.mk' π.ker) (ofHom <| A.ρ.quotientToInvariants_lift π.ker) (n + 1)).hom ∘ₗ
        (quotientIso hπ hφ hφA (n + 1)).hom.hom := by
  rw [← ModuleCat.hom_comp, quotientIso, mapIso_hom]
  refine congrArg ModuleCat.Hom.hom ?_
  refine Eq.symm <| (map_comp _ _ _ _ _).symm.trans (map_congr ?_ ?_ (n + 1))
  -- `G ⧸ ker π ≃* Q` is induced by `π`, and the coefficient map is `φ` followed by the inclusion
  -- of the invariants, both by definition.
  · ext g
    rfl
  · ext b
    rfl

include hι hιπ hψ in
/-- The cohomology of `A` restricted to `ker π` is that of `C` over `H`. -/
private def kerIso (m : ℕ) :
    groupCohomology (res π.ker.subtype A) m ≅ groupCohomology C m :=
  mapIso ((MonoidHom.ofInjective hι).trans (MulEquiv.subgroupCongr hιπ)).symm
    (LinearEquiv.ofBijective ψ.hom.toLinearMap hψ) (fun s => by
      obtain ⟨h, rfl⟩ :=
        ((MonoidHom.ofInjective hι).trans (MulEquiv.subgroupCongr hιπ)).surjective s
      ext a
      rw [LinearMap.comp_apply, LinearMap.comp_apply, MulEquiv.symm_apply_apply]
      exact hom_comm_apply ψ h a) m

/-- Restriction along `ι` is restriction to `ker π` followed by `kerIso`. -/
private theorem map_eq_kerIso_hom_comp (n : ℕ) :
    (map ι ψ (n + 1)).hom =
      (kerIso hι hιπ hψ (n + 1)).hom.hom ∘ₗ
        (map π.ker.subtype (𝟙 (res π.ker.subtype A)) (n + 1)).hom := by
  rw [← ModuleCat.hom_comp, kerIso, mapIso_hom]
  refine congrArg ModuleCat.Hom.hom ?_
  refine Eq.symm <| (map_comp _ _ _ _ _).symm.trans (map_congr ?_ ?_ (n + 1))
  -- `H ≃* ker π` is `ι` with its codomain restricted, and the coefficient map is `ψ`, both by
  -- definition.
  · ext h
    rfl
  · ext a
    rfl

include hπ hφ hφA in
/-- **Inflation along a quotient map is injective.** Let `π : G →* Q` be surjective and let
`φ : B ⟶ A` identify the `Q`-representation `B` with the invariants of `A` under `ker π`. If
`Hⁱ(ker π, A) = 0` for `0 < i ≤ n`, then inflation `Hⁿ⁺¹(Q, B) ⟶ Hⁿ⁺¹(G, A)` is injective. -/
theorem map_succ_injective (n : ℕ)
    (hA : ∀ i < n, IsZero (groupCohomology (res π.ker.subtype A) (i + 1))) :
    Function.Injective (map π φ (n + 1)).hom := by
  rw [map_eq_quotientIso_hom_comp hπ hφ hφA n, LinearMap.coe_comp]
  -- `(HInfRes A π.ker (n + 1)).f` is inflation along `G → G ⧸ ker π` by definition
  -- (`HInfRes_f`).
  exact ((ModuleCat.mono_iff_injective _).1 (mono_HInfRes_f A n hA)).comp
    (quotientIso hπ hφ hφA (n + 1)).toLinearEquiv.injective

include hπ hφ hφA hι hιπ hψ in
/-- **Inflation along a group extension is injective.** Let `1 → H → G → Q → 1` be exact, given
by `ι` and `π`, let `φ : B ⟶ A` identify the `Q`-representation `B` with the invariants of `A`
under `ker π`, and let `ψ : A ⟶ C` identify `A`, restricted to `H`, with `C`. If `Hⁱ(H, C) = 0` for
`0 < i ≤ n`, then inflation `Hⁿ⁺¹(Q, B) ⟶ Hⁿ⁺¹(G, A)` is injective. -/
theorem map_succ_injective_of_extension (n : ℕ)
    (hC : ∀ i < n, IsZero (groupCohomology C (i + 1))) :
    Function.Injective (map π φ (n + 1)).hom :=
  map_succ_injective hπ hφ hφA n fun i hi => (hC i hi).of_iso (kerIso hι hιπ hψ (i + 1))

include hπ hφ hφA hι hιπ hψ in
/-- **The inflation-restriction sequence of a group extension.** Let `1 → H → G → Q → 1` be exact,
given by `ι` and `π`, let `φ : B ⟶ A` identify the `Q`-representation `B` with the invariants of
`A` under `ker π`, and let `ψ : A ⟶ C` identify `A`, restricted to `H`, with `C`. If
`Hⁱ(H, C) = 0` for `0 < i ≤ n`, then inflation and restriction
`Hⁿ⁺¹(Q, B) ⟶ Hⁿ⁺¹(G, A) ⟶ Hⁿ⁺¹(H, C)` form an exact sequence. -/
theorem range_map_succ_eq_ker_map_succ (n : ℕ)
    (hC : ∀ i < n, IsZero (groupCohomology C (i + 1))) :
    LinearMap.range (map π φ (n + 1)).hom = LinearMap.ker (map ι ψ (n + 1)).hom := by
  have h := (HInfRes_exact A n fun i hi =>
    (hC i hi).of_iso (kerIso hι hιπ hψ (i + 1))).moduleCat_range_eq_ker
  rw [map_eq_quotientIso_hom_comp hπ hφ hφA n, map_eq_kerIso_hom_comp hι hιπ hψ n,
    LinearMap.range_comp_of_range_eq_top (f := (quotientIso hπ hφ hφA (n + 1)).hom.hom) _
      (LinearMap.range_eq_top.2 (quotientIso hπ hφ hφA (n + 1)).toLinearEquiv.surjective),
    LinearMap.ker_comp_of_ker_eq_bot _ (g := (kerIso hι hιπ hψ (n + 1)).hom.hom)
      (LinearMap.ker_eq_bot.2 (kerIso hι hιπ hψ (n + 1)).toLinearEquiv.injective)]
  -- The two maps of `HInfRes A π.ker (n + 1)` are these by definition (`HInfRes_f`,
  -- `HInfRes_g`); `simp` cannot rewrite them, as the terms of the short complex are not
  -- syntactically the cohomology groups.
  exact h

end Extension

end TauCeti.groupCohomology
