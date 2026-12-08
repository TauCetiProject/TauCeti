/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
import Mathlib.Algebra.Homology.HomologicalComplexKernels

/-!
# Relative group homology

For a subgroup `S ≤ G` and a representation `A` of `G`, the relative chains are the
quotient of Mathlib's inhomogeneous chains for `G` by the chains for `S` with restricted
coefficients. The resulting short exact sequence of complexes gives the long exact sequence
of the pair. In degree zero the inclusion is an isomorphism, so the relative chain module and
the relative homology both vanish. A homomorphism taking one subgroup into another, together
with an equivariant map of coefficients, induces maps of relative complexes and of the long
exact sequences.

Feng–Galatius–Venkatesh use the relative groups in §7.1 of
[*The Galois action on symplectic K-theory*](https://doi.org/10.1007/s00222-022-01127-8).
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits HomologicalComplex Rep

namespace TauCeti.groupHomology

open _root_.groupHomology

variable {k G : Type u} [CommRing k] [Group G] (S : Subgroup G) (A : Rep k G)

/-- Inclusion of the subgroup's inhomogeneous chains with restricted coefficients. -/
noncomputable def subgroupChainsι :
    inhomogeneousChains (res S.subtype A) ⟶ inhomogeneousChains A :=
  chainsMap S.subtype (𝟙 (res S.subtype A))

instance : Mono (subgroupChainsι S A) :=
  mono_of_mono_f _ (chainsMap_f_map_mono S.subtype _ Subtype.coe_injective)

/-- The inhomogeneous chain complex of the pair `(G, S)` with coefficients in `A`. -/
noncomputable def relativeChains : ChainComplex (ModuleCat k) ℕ :=
  cokernel (subgroupChainsι S A)

/-- The quotient map from absolute chains to relative chains. -/
noncomputable def relativeChainsπ : inhomogeneousChains A ⟶ relativeChains S A :=
  cokernel.π (subgroupChainsι S A)

instance : Epi (relativeChainsπ S A) :=
  inferInstanceAs (Epi (cokernel.π (subgroupChainsι S A)))

/-- The quotient kills every chain coming from the subgroup. -/
@[reassoc (attr := simp)]
theorem subgroupChainsι_comp_relativeChainsπ :
    subgroupChainsι S A ≫ relativeChainsπ S A = 0 :=
  cokernel.condition _

/-- Relative chains have the cokernel universal property of the inclusion of subgroup chains. -/
noncomputable def relativeChainsIsCokernel :
    IsColimit (CokernelCofork.ofπ _ (subgroupChainsι_comp_relativeChainsπ S A)) :=
  cokernelIsCokernel _

/-- The short complex defining relative chains, from subgroup chains to absolute and relative
chains. -/
noncomputable def relativeChainsShortComplex : ShortComplex (ChainComplex (ModuleCat k) ℕ) :=
  ShortComplex.mk _ _ (subgroupChainsι_comp_relativeChainsπ S A)

/-- The subgroup, absolute and relative chain complexes form a short exact sequence. -/
theorem relativeChainsShortComplex_shortExact : (relativeChainsShortComplex S A).ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel _ (relativeChainsIsCokernel S A)
  mono_f := inferInstanceAs (Mono (subgroupChainsι S A))
  epi_g := inferInstanceAs (Epi (relativeChainsπ S A))

/-- In each degree the quotient map vanishes on the image of the subgroup chains. -/
@[reassoc (attr := simp)]
theorem subgroupChainsι_f_comp_relativeChainsπ_f (n : ℕ) :
    (subgroupChainsι S A).f n ≫ (relativeChainsπ S A).f n = 0 :=
  congrArg (fun F => F.f n) (subgroupChainsι_comp_relativeChainsπ S A)

/-- The cokernel universal property also holds degree by degree. -/
noncomputable def relativeChainsIsCokernelAt (n : ℕ) :
    IsColimit (CokernelCofork.ofπ _ (subgroupChainsι_f_comp_relativeChainsπ_f S A n)) := by
  letI := eval_preservesColimit_of_hasCokernel_f (subgroupChainsι S A) n
  exact CokernelCofork.mapIsColimit _ (relativeChainsIsCokernel S A) (eval _ _ n)

instance (n : ℕ) : Epi ((relativeChainsπ S A).f n) :=
  epi_of_isColimit_cofork (relativeChainsIsCokernelAt S A n)

/-- Relative group homology in degree `n`. -/
@[expose] noncomputable def relativeHomology (n : ℕ) : ModuleCat k :=
  (relativeChains S A).homology n

/-- The map from absolute to relative homology. -/
noncomputable def toRelativeHomology (n : ℕ) : groupHomology A n ⟶ relativeHomology S A n :=
  homologyMap (relativeChainsπ S A) n

/-- The connecting map from relative homology to the subgroup's homology in the preceding
degree. -/
noncomputable def relativeHomologyδ (n : ℕ) :
    relativeHomology S A (n + 1) ⟶ groupHomology (res S.subtype A) n :=
  (relativeChainsShortComplex_shortExact S A).δ (n + 1) n rfl

/-- The six terms of the long exact sequence from subgroup homology in degree `n + 1` to
relative homology in degree `n`. -/
noncomputable def relativeHomologySequence (n : ℕ) : ComposableArrows (ModuleCat k) 5 :=
  ComposableArrows.mk₅ (map S.subtype (𝟙 (res S.subtype A)) (n + 1))
    (toRelativeHomology S A (n + 1)) (relativeHomologyδ S A n)
    (map S.subtype (𝟙 (res S.subtype A)) n) (toRelativeHomology S A n)

/-- The six-term segment of the long exact sequence of the pair is exact. -/
theorem relativeHomologySequence_exact (n : ℕ) : (relativeHomologySequence S A n).Exact :=
  HomologySequence.composableArrows₅_exact (relativeChainsShortComplex_shortExact S A)
    (n + 1) n rfl

/-- In degree zero the subgroup chains map is an isomorphism: both chain modules identify with
the original coefficient module. -/
theorem isIso_subgroupChainsι_f_zero : IsIso ((subgroupChainsι S A).f 0) := by
  have he : (subgroupChainsι S A).f 0 =
      (chainsIso₀ (res S.subtype A)).hom ≫ (chainsIso₀ A).inv := by
    rw [← cancel_mono (chainsIso₀ A).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hid : Hom.toModuleCatHom (𝟙 (res S.subtype A)) = 𝟙 (ModuleCat.of k A.V) := rfl
    simp [subgroupChainsι, hid]
  rw [he]
  infer_instance

/-- The degree-zero relative chain module is zero. -/
theorem isZero_relativeChains_X_zero : IsZero ((relativeChains S A).X 0) := by
  have := isIso_subgroupChainsι_f_zero S A
  exact CokernelCofork.IsColimit.isZero_of_epi (relativeChainsIsCokernelAt S A 0)

/-- Relative homology vanishes in degree zero for every subgroup and coefficient representation. -/
theorem isZero_relativeHomology_zero : IsZero (relativeHomology S A 0) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _ (isZero_relativeChains_X_zero S A)

section Map

variable {S A}
variable {H : Type u} [Group H] {T : Subgroup H} {B : Rep k H}
variable (f : G →* H) (hf : Set.MapsTo f S T) (φ : A ⟶ res f B)

/-- A map of group pairs and an equivariant map on coefficients induce a morphism of the
short exact sequences of chains. -/
noncomputable def relativeChainsShortComplexMap :
    relativeChainsShortComplex S A ⟶ relativeChainsShortComplex T B := by
  let fS : S →* T := (f.comp S.subtype).codRestrict T fun s => hf s.property
  let φS : res S.subtype A ⟶ res fS (res T.subtype B) := resMap S.subtype φ
  have comm : subgroupChainsι S A ≫ chainsMap f φ =
      chainsMap fS φS ≫ subgroupChainsι T B := by
    unfold subgroupChainsι
    rw [← chainsMap_comp, ← chainsMap_comp]
    have hcomp : f.comp S.subtype = T.subtype.comp fS := rfl
    apply chainsMap_congr hcomp
    ext x
    rfl
  exact
    { τ₁ := chainsMap fS φS
      τ₂ := chainsMap f φ
      τ₃ := cokernel.map (subgroupChainsι S A) (subgroupChainsι T B)
        (chainsMap fS φS) (chainsMap f φ) comm.symm
      comm₁₂ := comm.symm
      comm₂₃ := (cokernel.π_desc _ _ _).symm }

/-- The chain map on relative chains induced by a map of pairs and coefficients. -/
noncomputable def relativeChainsMap : relativeChains S A ⟶ relativeChains T B :=
  (relativeChainsShortComplexMap f hf φ).τ₃

/-- The induced map on the quotient agrees with the absolute chain map on representatives. -/
@[reassoc (attr := simp)]
theorem relativeChainsπ_comp_relativeChainsMap :
    relativeChainsπ S A ≫ relativeChainsMap f hf φ =
      chainsMap f φ ≫ relativeChainsπ T B :=
  (relativeChainsShortComplexMap f hf φ).comm₂₃.symm

/-- The map on relative group homology induced by a map of pairs and coefficients. -/
noncomputable def relativeHomologyMap (n : ℕ) : relativeHomology S A n ⟶ relativeHomology T B n :=
  homologyMap (relativeChainsMap f hf φ) n

/-- Absolute-to-relative homology commutes with maps of pairs and coefficients. -/
@[reassoc (attr := simp)]
theorem toRelativeHomology_comp_relativeHomologyMap (n : ℕ) :
    toRelativeHomology S A n ≫ relativeHomologyMap f hf φ n =
      map f φ n ≫ toRelativeHomology T B n := by
  exact (homologyMap_comp (relativeChainsπ S A) (relativeChainsMap f hf φ) n).symm.trans
    ((congrArg (fun F => homologyMap F n) (relativeChainsπ_comp_relativeChainsMap f hf φ)).trans
      (homologyMap_comp (chainsMap f φ) (relativeChainsπ T B) n))

/-- The long exact sequence of the pair is natural under maps of pairs and coefficients. -/
noncomputable def relativeHomologySequenceMap (n : ℕ) :
    relativeHomologySequence S A n ⟶ relativeHomologySequence T B n :=
  HomologySequence.mapComposableArrows₅ (relativeChainsShortComplexMap f hf φ)
    (relativeChainsShortComplex_shortExact S A) (relativeChainsShortComplex_shortExact T B)
    (n + 1) n rfl

end Map

section Functoriality

variable {S A}

/-- The identity map of pairs induces the identity on relative chains. -/
@[simp]
theorem relativeChainsMap_id :
    relativeChainsMap (MonoidHom.id G) (Set.mapsTo_id (S : Set G)) (𝟙 A) =
      𝟙 (relativeChains S A) := by
  rw [← cancel_epi (relativeChainsπ S A), relativeChainsπ_comp_relativeChainsMap,
    chainsMap_id, Category.id_comp, Category.comp_id]

/-- The identity map of pairs induces the identity on relative homology. -/
@[simp]
theorem relativeHomologyMap_id (n : ℕ) :
    relativeHomologyMap (MonoidHom.id G) (Set.mapsTo_id (S : Set G)) (𝟙 A) n =
      𝟙 (relativeHomology S A n) := by
  exact (congrArg (fun F => homologyMap F n) relativeChainsMap_id).trans (homologyMap_id _ _)

variable {H K : Type u} [Group H] [Group K] {T : Subgroup H} {U : Subgroup K}
  {B : Rep k H} {D : Rep k K}
  (f : G →* H) (hf : Set.MapsTo f S T) (φ : A ⟶ res f B)
  (g : H →* K) (hg : Set.MapsTo g T U) (ψ : B ⟶ res g D)

/-- The map on relative chains respects composition of maps of pairs and coefficients. -/
theorem relativeChainsMap_comp :
    relativeChainsMap (g.comp f) (hg.comp hf) (φ ≫ resMap f ψ) =
      relativeChainsMap f hf φ ≫ relativeChainsMap g hg ψ := by
  rw [← cancel_epi (relativeChainsπ S A), relativeChainsπ_comp_relativeChainsMap,
    relativeChainsπ_comp_relativeChainsMap_assoc, relativeChainsπ_comp_relativeChainsMap,
    chainsMap_comp, Category.assoc]

/-- The map on relative homology respects composition of maps of pairs and coefficients. -/
theorem relativeHomologyMap_comp (n : ℕ) :
    relativeHomologyMap (g.comp f) (hg.comp hf) (φ ≫ resMap f ψ) n =
      relativeHomologyMap f hf φ n ≫ relativeHomologyMap g hg ψ n :=
  (congrArg (fun F => homologyMap F n) (relativeChainsMap_comp f hf φ g hg ψ)).trans
    (homologyMap_comp (relativeChainsMap f hf φ) (relativeChainsMap g hg ψ) n)

end Functoriality

end TauCeti.groupHomology
