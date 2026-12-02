/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
public import TauCeti.RepresentationTheory.Induction.DimensionShift
import Mathlib.RepresentationTheory.Homological.GroupHomology.LongExactSequence
import TauCeti.RepresentationTheory.Homological.GroupHomology.Induced
import TauCeti.RepresentationTheory.Homological.GroupHomology.LongExactSequence
import TauCeti.RepresentationTheory.Homological.GroupHomology.LowDegree

/-!
# Coinflation is an isomorphism when the normal subgroup is acyclic

Let `S` be a normal subgroup of a group `G` and `A` a representation of `G`. Mathlib's coinflation
map `groupHomology.coinfNatTrans k S n`, `Hₙ(G, A) ⟶ Hₙ(G ⧸ S, A_S)`, is induced by the quotient
maps `G →* G ⧸ S` and `A → A_S` to the `S`-coinvariants. If the restriction of `A` to `S` has no
homology in positive degrees, coinflation is an isomorphism in every degree (Spiess). This is the
edge map of the Hochschild–Serre spectral sequence `H_p(G ⧸ S, H_q(S, A)) ⇒ H_{p+q}(G, A)` when
that sequence is concentrated in the row `q = 0`; the proof here needs no spectral sequence. It is
the homological counterpart of `TauCeti.groupCohomology.isIso_HInfRes_f` for inflation.

In degree `0` both sides are the `G`-coinvariants of `A`, with no hypothesis. In degree `1` the
statement is Mathlib's exactness of `H₁(S, A) ⟶ H₁(G, A) ⟶ H₁(G ⧸ S, A_S)` and surjectivity of
coinflation. Higher degrees follow by dimension shifting along
`0 ⟶ K ⟶ Ind_⊥^G A ⟶ A ⟶ 0` (`Rep.dimensionShiftDownSES`). The kernel `K` inherits the vanishing
hypothesis one degree lower, and the hypothesis `H₁(S, A) = 0` keeps the sequence exact after
taking `S`-coinvariants (`TauCeti.groupHomology.shortExact_map_quotientToCoinvariantsFunctor`).
The induced module is acyclic over `G`, and so are its `S`-coinvariants over `G ⧸ S`, since they
are induced from the trivial subgroup of `G ⧸ S`
(`TauCeti.groupHomology.isZero_quotientToCoinvariants_indBot_succ`). The connecting maps over `G`
and over `G ⧸ S` therefore identify coinflation for `A` with coinflation for `K` one degree lower,
using the naturality of the connecting map along the change of group
(`TauCeti.groupHomology.δ_naturality`).

## Main statements

* `TauCeti.groupHomology.isIso_coinfNatTrans_app_zero`: coinflation is an isomorphism in
  degree `0`.
* `TauCeti.groupHomology.isIso_coinfNatTrans_app_one`: coinflation is an isomorphism in degree
  `1` when `H₁(S, A) = 0`.
* `TauCeti.groupHomology.isIso_coinfNatTrans_app_succ`: coinflation is an isomorphism in degree
  `n + 1` when `Hᵢ(S, A) = 0` for `0 < i ≤ n + 1`.
* `TauCeti.groupHomology.isIso_coinfNatTrans_app_of_isZero_groupHomology_res`: Spiess's edge
  isomorphism, in every degree.
* `TauCeti.groupHomology.coinfNatTrans_app_hom_injective`: under the same hypothesis, a class of
  `Hₙ(G, A)` vanishes once its image under coinflation does.

## References

* P. Charollois and S. Dasgupta, *Integral Eisenstein cocycles on GLₙ, I: Sczech's cocycle and
  p-adic L-functions of totally real fields*, Cambridge Journal of Mathematics 2 (2014),
  Theorem 5.1 (after M. Spiess).
* K. S. Brown, *Cohomology of Groups*, Springer, 1982, Chapter VII, §6.
-/

public noncomputable section

universe u

open CategoryTheory Limits Rep Representation

namespace TauCeti.groupHomology

open _root_.groupHomology

variable {k G : Type u} [CommRing k] [Group G]

/-- In degree `0`, coinflation `H₀(G, A) ⟶ H₀(G ⧸ S, A_S)` is an isomorphism for every
representation `A`: both sides are the `G`-coinvariants of `A`. -/
theorem isIso_coinfNatTrans_app_zero (S : Subgroup G) [S.Normal] (A : Rep k G) :
    IsIso ((coinfNatTrans k S 0).app A) := by
  -- The inverse on coinvariants, `⟦⟦a⟧⟧ ↦ ⟦a⟧`.
  let L : (A.quotientToCoinvariants S).ρ.Coinvariants →ₗ[k] A.ρ.Coinvariants :=
    Coinvariants.lift _ (Coinvariants.lift _ (Coinvariants.mk A.ρ)
        fun s => LinearMap.ext fun a => Coinvariants.mk_self_apply A.ρ (s : G) a)
      fun q => by
        induction q using QuotientGroup.induction_on with | H g => ?_
        exact Coinvariants.hom_ext (LinearMap.ext fun a => Coinvariants.mk_self_apply A.ρ g a)
  have hL : (toCoinvariantsMkQ A S).toModuleCatHom ≫
      (coinvariantsMk k (G ⧸ S)).app (A.quotientToCoinvariants S) ≫ ModuleCat.ofHom L =
      (coinvariantsMk k G).app A :=
    -- Both lifts evaluate on classes of representatives by definition.
    ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  have h : H0π A ≫ (coinfNatTrans k S 0).app A =
      (Rep.toCoinvariantsMkQ A S).toModuleCatHom ≫ H0π (A.quotientToCoinvariants S) :=
    H0π_comp_map (QuotientGroup.mk' S) (B := A.quotientToCoinvariants S)
      (Rep.toCoinvariantsMkQ A S)
  have : IsSplitMono ((coinfNatTrans k S 0).app A) := IsSplitMono.mk'
    { retraction := (H0Iso (A.quotientToCoinvariants S)).hom ≫ ModuleCat.ofHom L ≫ (H0Iso A).inv
      id := by
        rw [← cancel_epi (H0π A), reassoc_of% h, H0π_comp_H0Iso_hom_assoc, reassoc_of% hL,
          coinvariantsMk_comp_H0Iso_inv]
        exact (Category.comp_id _).symm }
  have : Epi (Rep.toCoinvariantsMkQ A S).toModuleCatHom :=
    (ModuleCat.epi_iff_surjective _).2 (Coinvariants.mk_surjective _)
  have : Epi ((coinfNatTrans k S 0).app A) := epi_of_epi_fac h
  exact isIso_of_mono_of_epi _

/-- In degree `1`, coinflation `H₁(G, A) ⟶ H₁(G ⧸ S, A_S)` is an isomorphism as soon as
`H₁(S, A) = 0`: it is always surjective, and its kernel is the image of `H₁(S, A)` under
corestriction. -/
theorem isIso_coinfNatTrans_app_one (S : Subgroup G) [S.Normal] (A : Rep k G)
    (hA : IsZero (groupHomology (res S.subtype A) 1)) :
    IsIso ((coinfNatTrans k S 1).app A) := by
  have : Mono (H1CoresCoinf A S).g := (H1CoresCoinf_exact A S).mono_g (hA.eq_of_src _ _)
  exact isIso_of_mono_of_epi (H1CoresCoinf A S).g

/-- Positive-degree homology over `S` of the kernel of `Ind_⊥^G A ⟶ A` vanishes when that of `A`
does: the induced module has no positive-degree homology over any subgroup. -/
private theorem isZero_res_dimensionShiftDown_succ (S : Subgroup G) (A : Rep k G) (n : ℕ)
    (hA : IsZero (groupHomology (res S.subtype A) (n + 2))) :
    IsZero (groupHomology (res S.subtype (dimensionShiftDown A)) (n + 1)) :=
  (mapShortComplex₁_exact (dimensionShiftDownSES_res_shortExact A S.subtype) (i := n + 2)
    (j := n + 1) rfl).isZero_X₂ (hA.eq_of_src _ _)
    ((isZero_res_indBot_succ S A.V n).eq_of_tgt _ _)

/-- Coinflation `Hₙ₊₁(G, A) ⟶ Hₙ₊₁(G ⧸ S, A_S)` is an isomorphism when `Hᵢ(S, A) = 0` for
`0 < i ≤ n + 1`. The proof is by induction on `n`, generalizing over the representation: the
downward dimension shift `0 ⟶ K ⟶ Ind_⊥^G A ⟶ A ⟶ 0` identifies coinflation in degree `n + 2` for
`A` with coinflation in degree `n + 1` for `K`, through the connecting maps over `G` and over
`G ⧸ S`, which are isomorphisms because the induced module and its `S`-coinvariants are acyclic. -/
theorem isIso_coinfNatTrans_app_succ (S : Subgroup G) [S.Normal] (A : Rep k G) (n : ℕ)
    (hA : ∀ i ≤ n, IsZero (groupHomology (res S.subtype A) (i + 1))) :
    IsIso ((coinfNatTrans k S (n + 1)).app A) := by
  induction n generalizing A with
  | zero => exact isIso_coinfNatTrans_app_one S A (hA 0 le_rfl)
  | succ n ih =>
    let X := dimensionShiftDownSES A
    have hX : X.ShortExact := dimensionShiftDownSES_shortExact A
    have hY : (X.map (quotientToCoinvariantsFunctor k S)).ShortExact :=
      shortExact_map_quotientToCoinvariantsFunctor S hX (hA 0 n.succ.zero_le)
    have hK : IsIso ((coinfNatTrans k S (n + 1)).app X.X₁) := ih _ fun i hi =>
      isZero_res_dimensionShiftDown_succ S A i (hA (i + 1) (by omega))
    let Φ : X ⟶ (X.map (quotientToCoinvariantsFunctor k S)).map
        (resFunctor (QuotientGroup.mk' S)) :=
      { τ₁ := Rep.toCoinvariantsMkQ X.X₁ S
        τ₂ := Rep.toCoinvariantsMkQ X.X₂ S
        τ₃ := Rep.toCoinvariantsMkQ X.X₃ S
        -- `quotientToCoinvariantsFunctor.map` acts by the underlying map on coinvariants.
        comm₁₂ := by ext; rfl
        comm₂₃ := by ext; rfl }
    have hδX : IsIso (δ hX (n + 2) (n + 1) rfl) :=
      isIso_δ_of_isZero hX (n + 1) (isZero_indBot_succ A.V (n + 1)) (isZero_indBot_succ A.V n)
    have hδY : IsIso (δ hY (n + 2) (n + 1) rfl) :=
      isIso_δ_of_isZero hY (n + 1) (isZero_quotientToCoinvariants_indBot_succ S A.V (n + 1))
        (isZero_quotientToCoinvariants_indBot_succ S A.V n)
    have h := δ_naturality (QuotientGroup.mk' S) hX hY Φ (n + 2) (n + 1) rfl
    have e : (coinfNatTrans k S (n + 2)).app A =
        (δ hX (n + 2) (n + 1) rfl ≫ (coinfNatTrans k S (n + 1)).app X.X₁) ≫
          inv (δ hY (n + 2) (n + 1) rfl) := by
      rw [IsIso.eq_comp_inv]
      exact h.symm
    rw [e]
    infer_instance

/-- **Spiess's edge isomorphism.** Let `S` be a normal subgroup of a group `G` and `A` a
representation of `G` whose restriction to `S` has no homology in positive degrees. Then for every
`n` the coinflation map `Hₙ(G, A) ⟶ Hₙ(G ⧸ S, A_S)`, induced by the quotient maps `G →* G ⧸ S` and
`A → A_S`, is an isomorphism. This is the edge map of the Hochschild–Serre spectral sequence in
the case where it degenerates. -/
theorem isIso_coinfNatTrans_app_of_isZero_groupHomology_res (S : Subgroup G) [S.Normal]
    (A : Rep k G) (hA : ∀ q : ℕ, 0 < q → IsZero (groupHomology (res S.subtype A) q)) (n : ℕ) :
    IsIso ((coinfNatTrans k S n).app A) := by
  cases n with
  | zero => exact isIso_coinfNatTrans_app_zero S A
  | succ n => exact isIso_coinfNatTrans_app_succ S A n fun i _ => hA (i + 1) i.succ_pos

/-- Under the hypothesis of Spiess's edge isomorphism, a class of `Hₙ(G, A)` whose image under
coinflation in `Hₙ(G ⧸ S, A_S)` vanishes is itself zero. -/
theorem coinfNatTrans_app_hom_injective (S : Subgroup G) [S.Normal] (A : Rep k G)
    (hA : ∀ q : ℕ, 0 < q → IsZero (groupHomology (res S.subtype A) q)) (n : ℕ) :
    Function.Injective ((coinfNatTrans k S n).app A).hom :=
  have := isIso_coinfNatTrans_app_of_isZero_groupHomology_res S A hA n
  (ModuleCat.mono_iff_injective _).1 inferInstance

end TauCeti.groupHomology
