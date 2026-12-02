/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
public import TauCeti.RepresentationTheory.Induction.DimensionShift
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.RepresentationTheory.Homological.GroupHomology.LongExactSequence
import TauCeti.RepresentationTheory.Homological.GroupHomology.Induced
import TauCeti.RepresentationTheory.Homological.GroupHomology.LongExactSequence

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
hypothesis, and the hypothesis `H₁(S, A) = 0` keeps the sequence exact after taking
`S`-coinvariants. The induced module is acyclic over `G`, and so are its `S`-coinvariants over
`G ⧸ S`, since they are induced from the trivial subgroup of `G ⧸ S`
(`Rep.quotientToCoinvariantsIndBotIso`). The connecting maps over `G` and over `G ⧸ S` therefore
identify coinflation for `A` with coinflation for `K` one degree lower, using the naturality of
the connecting map along the change of group (`TauCeti.groupHomology.δ_naturality`).

## Main definitions

* `Rep.quotientToCoinvariantsIndBotIso`: the `S`-coinvariants of `Ind_⊥^G X` are
  `Ind_⊥^{G ⧸ S} X`.

## Main statements

* `TauCeti.groupHomology.shortExact_map_quotientToCoinvariantsFunctor`: taking `S`-coinvariants
  preserves a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` when `H₁(S, X₃) = 0`.
* `TauCeti.groupHomology.isIso_coinfNatTrans_app_zero`: coinflation is an isomorphism in
  degree `0`.
* `TauCeti.groupHomology.isIso_coinfNatTrans_app_one`: coinflation is an isomorphism in degree
  `1` when `H₁(S, A) = 0`.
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

namespace Rep

variable {k G : Type u} [CommRing k] [Group G] (S : Subgroup G) [S.Normal]
  (X : Type u) [AddCommGroup X] [Module k X]

/-- An element of `S` acts trivially on a representation of `G ⧸ S` restricted to `G`. -/
private theorem res_mk'_ρ_apply_of_mem {B : Rep k (G ⧸ S)} {g : G} (hg : g ∈ S) (b : B) :
    (res (QuotientGroup.mk' S) B).ρ g b = b := by
  simp [(QuotientGroup.eq_one_iff g).2 hg]

/-- The `G`-equivariant map `⟦g ⊗ₜ x⟧ ↦ ⟦g S ⊗ₜ x⟧` from `Ind_⊥^G X` to `Ind_⊥^{G ⧸ S} X`. -/
private def indBotToIndBotQuotient :
    indBot k G X ⟶ res (QuotientGroup.mk' S) (indBot k (G ⧸ S) X) :=
  fromIndBot _ (IndV.mk (⊥ : Subgroup (G ⧸ S)).subtype
    (Representation.trivial k (⊥ : Subgroup (G ⧸ S)) X) 1)

private theorem indBotToIndBotQuotient_hom_mk (g : G) (x : X) :
    (indBotToIndBotQuotient S X).hom
        (IndV.mk (⊥ : Subgroup G).subtype (Representation.trivial k (⊥ : Subgroup G) X) g x) =
      IndV.mk (⊥ : Subgroup (G ⧸ S)).subtype
        (Representation.trivial k (⊥ : Subgroup (G ⧸ S)) X) (g : G ⧸ S) x := by
  rw [indBotToIndBotQuotient, fromIndBot_hom_mk]
  exact (ind_mk _ _ _ _ x).trans (congrArg (fun q => IndV.mk _ _ q x) (by simp))

/-- The map `⟦g S ⊗ₜ x⟧ ↦ ⟦⟦g ⊗ₜ x⟧⟧` from `Ind_⊥^{G ⧸ S} X` to the `S`-coinvariants of
`Ind_⊥^G X`. -/
private def indBotQuotientToCoinvariants :
    indBot k (G ⧸ S) X ⟶ (indBot k G X).quotientToCoinvariants S :=
  fromIndBot _ (Coinvariants.mk _ ∘ₗ IndV.mk (⊥ : Subgroup G).subtype
    (Representation.trivial k (⊥ : Subgroup G) X) 1)

private theorem indBotQuotientToCoinvariants_hom_mk (g : G) (x : X) :
    (indBotQuotientToCoinvariants S X).hom
        (IndV.mk (⊥ : Subgroup (G ⧸ S)).subtype
          (Representation.trivial k (⊥ : Subgroup (G ⧸ S)) X) (g : G ⧸ S) x) =
      Coinvariants.mk _
        (IndV.mk (⊥ : Subgroup G).subtype (Representation.trivial k (⊥ : Subgroup G) X) g x) := by
  rw [indBotQuotientToCoinvariants, fromIndBot_hom_mk]
  exact congrArg (Coinvariants.mk _)
    ((ind_mk _ _ _ _ x).trans (congrArg (fun q => IndV.mk _ _ q x) (by simp)))

/-- For a normal subgroup `S`, the `S`-coinvariants of the representation induced from the trivial
subgroup of `G` are induced from the trivial subgroup of `G ⧸ S`:
`⟦⟦g ⊗ₜ x⟧⟧ ↦ ⟦g S ⊗ₜ x⟧` (`quotientToCoinvariantsIndBotIso_hom_hom_mk`). -/
def quotientToCoinvariantsIndBotIso :
    (indBot k G X).quotientToCoinvariants S ≅ indBot k (G ⧸ S) X where
  hom := ofHom
    { toLinearMap := Coinvariants.lift _ (indBotToIndBotQuotient S X).hom.toLinearMap
        fun s => LinearMap.ext fun a =>
          (hom_comm_apply (indBotToIndBotQuotient S X) (s : G) a).trans
            (res_mk'_ρ_apply_of_mem S s.property _)
      isIntertwining' := fun q => by
        induction q using QuotientGroup.induction_on with | H g => ?_
        exact Coinvariants.hom_ext (LinearMap.ext fun a =>
          hom_comm_apply (indBotToIndBotQuotient S X) g a) }
  inv := indBotQuotientToCoinvariants S X
  hom_inv_id := Rep.hom_ext <| IntertwiningMap.ext <| Coinvariants.hom_ext <|
    IndV.hom_ext _ _ fun h => LinearMap.ext fun x =>
      (congrArg (indBotQuotientToCoinvariants S X).hom
        (indBotToIndBotQuotient_hom_mk S X h x)).trans
        (indBotQuotientToCoinvariants_hom_mk S X h x)
  inv_hom_id := indBot_hom_ext fun x =>
    (congrArg _ (indBotQuotientToCoinvariants_hom_mk S X 1 x)).trans
      (indBotToIndBotQuotient_hom_mk S X 1 x)

/-- `Rep.quotientToCoinvariantsIndBotIso` on generators: `⟦⟦g ⊗ₜ x⟧⟧ ↦ ⟦g S ⊗ₜ x⟧`. -/
theorem quotientToCoinvariantsIndBotIso_hom_hom_mk (g : G) (x : X) :
    (quotientToCoinvariantsIndBotIso S X).hom.hom (Coinvariants.mk _
        (IndV.mk (⊥ : Subgroup G).subtype (Representation.trivial k (⊥ : Subgroup G) X) g x)) =
      IndV.mk (⊥ : Subgroup (G ⧸ S)).subtype
        (Representation.trivial k (⊥ : Subgroup (G ⧸ S)) X) (g : G ⧸ S) x :=
  indBotToIndBotQuotient_hom_mk S X g x

/-- The inverse of `Rep.quotientToCoinvariantsIndBotIso` on generators:
`⟦g S ⊗ₜ x⟧ ↦ ⟦⟦g ⊗ₜ x⟧⟧`. -/
theorem quotientToCoinvariantsIndBotIso_inv_hom_mk (g : G) (x : X) :
    (quotientToCoinvariantsIndBotIso S X).inv.hom
        (IndV.mk (⊥ : Subgroup (G ⧸ S)).subtype
          (Representation.trivial k (⊥ : Subgroup (G ⧸ S)) X) (g : G ⧸ S) x) =
      Coinvariants.mk _
        (IndV.mk (⊥ : Subgroup G).subtype (Representation.trivial k (⊥ : Subgroup G) X) g x) :=
  indBotQuotientToCoinvariants_hom_mk S X g x

end Rep

namespace TauCeti.groupHomology

open _root_.groupHomology

variable {k G : Type u} [CommRing k] [Group G]

/-- Taking `S`-coinvariants is additive, so it maps short complexes of representations of `G` to
short complexes of representations of `G ⧸ S`. -/
instance (S : Subgroup G) [S.Normal] : (quotientToCoinvariantsFunctor k S).Additive where
  -- Both sides act on classes of representatives by the sum of the underlying maps.
  map_add :=
    Rep.hom_ext <| IntertwiningMap.ext <| Coinvariants.hom_ext <| LinearMap.ext fun _ => rfl

/-- The `S`-coinvariants of `Ind_⊥^G X` have no homology over `G ⧸ S` in positive degrees: they
are induced from the trivial subgroup of `G ⧸ S`. -/
theorem isZero_quotientToCoinvariants_indBot_succ (S : Subgroup G) [S.Normal] (X : Type u)
    [AddCommGroup X] [Module k X] (n : ℕ) :
    IsZero (groupHomology ((indBot k G X).quotientToCoinvariants S) (n + 1)) :=
  (isZero_indBot_succ X n).of_iso
    ((functor k (G ⧸ S) (n + 1)).mapIso (quotientToCoinvariantsIndBotIso S X))

variable (k G) in
/-- Taking coinvariants preserves a short exact sequence of `G`-representations when the first
homology of its cokernel vanishes. -/
theorem shortExact_map_coinvariantsFunctor {X : ShortComplex (Rep k G)}
    (hX : X.ShortExact) (h1 : IsZero (groupHomology X.X₃ 1)) :
    (X.map (coinvariantsFunctor k G)).ShortExact := by
  have h0 : (X.map (functor k G 0)).ShortExact :=
    { exact := mapShortComplex₂_exact hX 0
      mono_f := (mapShortComplex₁_exact hX (i := 1) (j := 0) rfl).mono_g (h1.eq_of_src _ _)
      epi_g := have := hX.epi_g; epi_map_0_of_epi X.g }
  exact ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (H0Iso X.X₁) (H0Iso X.X₂) (H0Iso X.X₃)
      (map_id_comp_H0Iso_hom X.f).symm (map_id_comp_H0Iso_hom X.g).symm) h0

/-- If `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` is short exact and `H₁(S, X₃) = 0`, then taking `S`-coinvariants
preserves short exactness as a sequence of representations of `G ⧸ S`. -/
theorem shortExact_map_quotientToCoinvariantsFunctor (S : Subgroup G) [S.Normal]
    {X : ShortComplex (Rep k G)} (hX : X.ShortExact)
    (h1 : IsZero (groupHomology (res S.subtype X.X₃) 1)) :
    (X.map (quotientToCoinvariantsFunctor k S)).ShortExact := by
  have h := shortExact_map_coinvariantsFunctor k S ((Rep.shortExact_res S.subtype).2 hX) h1
  exact (CategoryTheory.ShortExact.reflects_shortExact_of_faithful
    (forget₂ (Rep k (G ⧸ S)) (ModuleCat k))) (by
      -- After forgetting the quotient action, the objects and maps of
      -- `quotientToCoinvariantsFunctor` unfold to coinvariants of the restriction;
      -- rewriting functor composition alone does not identify these fields.
      change ((X.map (resFunctor S.subtype)).map (coinvariantsFunctor k S)).ShortExact
      exact h)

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

-- Degrees `n + 1` by induction on `n`, generalizing over the representation: the downward
-- dimension shift `0 ⟶ K ⟶ Ind_⊥^G A ⟶ A ⟶ 0` identifies coinflation in degree `n + 2` for `A`
-- with coinflation in degree `n + 1` for `K`, through the connecting maps over `G` and over
-- `G ⧸ S`, which are isomorphisms because the induced module and its `S`-coinvariants are acyclic.
private theorem isIso_coinfNatTrans_app_succ (S : Subgroup G) [S.Normal] (n : ℕ) :
    ∀ A : Rep k G, (∀ q : ℕ, 0 < q → IsZero (groupHomology (res S.subtype A) q)) →
      IsIso ((coinfNatTrans k S (n + 1)).app A) := by
  induction n with
  | zero => exact fun A hA => isIso_coinfNatTrans_app_one S A (hA 1 one_pos)
  | succ n ih =>
    intro A hA
    let X := dimensionShiftDownSES A
    have hX : X.ShortExact := dimensionShiftDownSES_shortExact A
    have hY : (X.map (quotientToCoinvariantsFunctor k S)).ShortExact :=
      shortExact_map_quotientToCoinvariantsFunctor S hX (hA 1 one_pos)
    have hK : IsIso ((coinfNatTrans k S (n + 1)).app X.X₁) := ih _ fun q hq => by
      cases q with
      | zero => exact absurd hq (lt_irrefl 0)
      | succ q => exact isZero_res_dimensionShiftDown_succ S A q (hA (q + 2) (by omega))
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
  | succ n => exact isIso_coinfNatTrans_app_succ S n A hA

/-- Under the hypothesis of Spiess's edge isomorphism, a class of `Hₙ(G, A)` whose image under
coinflation in `Hₙ(G ⧸ S, A_S)` vanishes is itself zero. -/
theorem coinfNatTrans_app_hom_injective (S : Subgroup G) [S.Normal] (A : Rep k G)
    (hA : ∀ q : ℕ, 0 < q → IsZero (groupHomology (res S.subtype A) q)) (n : ℕ) :
    Function.Injective ((coinfNatTrans k S n).app A).hom :=
  have := isIso_coinfNatTrans_app_of_isZero_groupHomology_res S A hA n
  (ModuleCat.mono_iff_injective _).1 inferInstance

end TauCeti.groupHomology
