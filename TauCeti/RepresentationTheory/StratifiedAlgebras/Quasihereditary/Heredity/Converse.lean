/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.TraceIdeal
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Basic
public import TauCeti.RingTheory.TwoSidedIdeal.Heredity.Chain.Basic
import TauCeti.Algebra.Category.ModuleCat.Projective.IdempotentQuotient
import TauCeti.Algebra.Homology.Ext.Realization
import TauCeti.Algebra.Module.Projective.Jacobson
import TauCeti.Algebra.Module.ProjectiveCover.Decomposition
import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Criterion
import TauCeti.RingTheory.TwoSidedIdeal.Heredity.Chain.Idempotent
import TauCeti.RingTheory.TwoSidedIdeal.Heredity.Chain.Projective

/-!
# Quasihereditary orders from heredity series

Let `D` be a family of labelled projective covers over a left Noetherian ring, with an adapted
partial order on the labels. Suppose that a heredity series from zero to the whole ring consists
of trace ideals of upper sets of labels. Then the order is quasihereditary.

For a step from the trace ideal of `U` to that of `V`, the radical condition determines the
standard at each label in `V` but not in `U`: it is the largest quotient of the covering
projective killed by the lower ideal, and its nonzero endomorphisms are invertible. The layer of
a covering projective is projective over the quotient by the lower ideal, hence a finite sum of
these standards.

## References

* V. Dlab and C. M. Ringel,
  [The module theoretical approach to quasi-hereditary algebras](https://www.math.uni-bielefeld.de/~ringel/opus/good-d-r.pdf),
  §1, where the definition by standard modules is stated to be equivalent to the one by
  heredity chains.
* T. Conde, [On certain strongly quasihereditary algebras](https://doi.org/10.5287/ora-qxgmokq2b),
  Definition 1.4.9 and Remark 1.4.10, for the definition by standard modules over an Artin algebra.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits TwoSidedIdeal

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} {D : LabelledCovers.{u, v} R I} {U V : Set I}

/-- In a heredity step of trace ideals, a map between covers at labels of the larger set which
vanishes on the simple head has range in the product with the lower ideal. -/
private theorem range_le_of_isHeredityStep
    (h : IsHeredityStep (D.traceIdeal U) (D.traceIdeal V)) {j k : I} (hj : j ∈ V) (hk : k ∈ V)
    {f : D.P k ⟶ D.P j} (hf : f ≫ D.projection j = 0) :
    LinearMap.range f.hom ≤ (D.traceIdeal U).asIdeal • (⊤ : Submodule R (D.P j)) := by
  let J := (D.traceIdeal V).asIdeal
  have hrad : LinearMap.range f.hom ≤ Ring.jacobson R • (⊤ : Submodule R (D.P j)) := by
    rw [← jacobson_eq_jacobson_smul_top_of_projective]
    exact (LinearMap.range_le_ker_iff.mpr (congrArg ModuleCat.Hom.hom hf)).trans
      (D.cover j).isSuperfluous_ker.le_jacobson
  calc LinearMap.range f.hom = J • LinearMap.range f.hom := by
        conv_lhs => rw [← Submodule.map_top, ← D.traceIdeal_smul_top_P hk, Submodule.map_smul'',
          Submodule.map_top]
    _ ≤ J • (Ring.jacobson R • (J • (⊤ : Submodule R (D.P j)))) := by
        refine Submodule.smul_mono le_rfl (hrad.trans_eq ?_)
        rw [D.traceIdeal_smul_top_P hj]
    _ = (J * Ring.jacobson R * J) • (⊤ : Submodule R (D.P j)) := by
        rw [Submodule.mul_smul, Submodule.mul_smul]
    _ ≤ _ := Submodule.smul_mono h.mul_jacobson_mul_le le_rfl

section Order

variable [PartialOrder I]

/-- In a heredity step of trace ideals of upper sets, the lower ideal generates the standard
kernels at the labels of the step. -/
private theorem standardKernel_eq_of_isHeredityStep (hD : IsAdapted D) (hU : IsUpperSet U)
    (hV : IsUpperSet V) (h : IsHeredityStep (D.traceIdeal U) (D.traceIdeal V)) {j : I}
    (hj : j ∈ V) (hjU : j ∉ U) :
    standardKernel D.P j = (D.traceIdeal U).asIdeal • (⊤ : Submodule R (D.P j)) := by
  refine le_antisymm ?_ (traceIdeal_smul_top_le_standardKernel hU hjU)
  rw [← (isIso_pseudostandardComparison_iff D.P j).mp (hD.isIso_pseudostandardComparison j)]
  refine (@standardKernel_le_iff R _ I (LE.ofLT I) D.P j _).mpr fun k hk f ↦ ?_
  rw [LE.ofLT_le_iff, not_not] at hk
  refine range_le_of_isHeredityStep h hj (hV hk.le hj) ?_
  by_contra hne
  exact hk.ne' (D.distinct k j ((D.nonempty_iso_simple_iff_exists_ne_zero k _).mpr ⟨_, hne⟩))

/-- In a heredity step of trace ideals of upper sets, nonzero endomorphisms of the standards at
the labels of the step are invertible. -/
private theorem isIso_of_isHeredityStep (hU : IsUpperSet U)
    (h : IsHeredityStep (D.traceIdeal U) (D.traceIdeal V)) {j : I} (hj : j ∈ V) (hjU : j ∉ U)
    (f : standardQuotient D.P j ⟶ standardQuotient D.P j) (hf : f ≠ 0) : IsIso f := by
  rw [isIso_iff_comp_standardHead_ne_zero D j le_rfl]
  intro h₀
  obtain ⟨g, hg⟩ := Projective.factors (standardQuotientπ D.P j ≫ f) (standardQuotientπ D.P j)
  have hg₀ : g ≫ D.projection j = 0 := by
    rw [← standardQuotientπ_standardHead D j le_rfl, ← Category.assoc, hg, Category.assoc, h₀,
      comp_zero]
  apply hf
  rw [← comp_eq_zero_iff_of_epi (standardQuotientπ D.P j), ← hg]
  exact ModuleCat.hom_ext (LinearMap.range_le_ker_iff.mp
    (((range_le_of_isHeredityStep h hj hj hg₀).trans
      (traceIdeal_smul_top_le_standardKernel hU hjU)).trans (ker_standardQuotientπ D.P j).ge))

end Order

/-- A finitely generated module generated by the covers with labels in `V` has a projective cover
by a finite sum of such covers, with labels outside `U` if it is killed by the ideal of `U`. -/
private theorem exists_projectiveCover [Small.{v} R] {X : ModuleCat.{v} R} [Module.Finite R X]
    (hV : (D.traceIdeal V).asIdeal • (⊤ : Submodule R X) = ⊤)
    (hU : (D.traceIdeal U).asIdeal • (⊤ : Submodule R X) = ⊥) :
    ∃ (n : ℕ) (j : Fin n → I) (p : (⨁ fun k ↦ D.P (j k)) ⟶ X),
      (∀ k, j k ∈ V \ U) ∧ IsProjectiveCover p.hom := by
  have := D.isSemiperfectRing
  obtain ⟨P, _, _, q, hq⟩ := exists_isProjectiveCover_of_isSemiperfectRing (R := R) X
  have := hq.finite
  have := hq.projective
  have := Module.Finite.small.{v} R P
  let Q := ModuleCat.of R (Shrink.{v} P)
  let e : Q ≃ₗ[R] P := Shrink.linearEquiv R P
  have : Module.Finite R Q := Module.Finite.equiv e.symm
  have : Module.Projective R Q := Module.Projective.of_equiv e.symm
  have hqe : IsProjectiveCover (q.comp e.toLinearMap) := hq.comp_linearEquiv e
  obtain ⟨n, j, hj, ⟨a⟩⟩ := D.exists_iso_biproduct_of_projective Q (s := V \ U) fun i f hf ↦ by
    have hfe : Epi f := epi_of_ne_zero_to_simple hf
    have hle : LinearMap.ker (q.comp e.toLinearMap) ≤ LinearMap.ker f.hom :=
      hqe.ker_le_jacobson.trans (IsSemisimpleModule.jacobson_le_ker R R _ _ f.hom)
    -- The simple quotient factors through `X`.
    have hsurj : Function.Surjective f.hom := (ModuleCat.epi_iff_surjective f).mp hfe
    let g : X →ₗ[R] D.L i := ((LinearMap.ker (q.comp e.toLinearMap)).liftQ f.hom hle).comp
      ((q.comp e.toLinearMap).quotKerEquivOfSurjective hqe.surjective).symm.toLinearMap
    have hg : Function.Surjective g := fun y ↦ by
      obtain ⟨x, rfl⟩ := hsurj y
      have hx : ((q.comp e.toLinearMap).quotKerEquivOfSurjective hqe.surjective).symm
          ((q.comp e.toLinearMap) x) = Submodule.Quotient.mk x := by
        rw [LinearEquiv.symm_apply_eq]
        rfl
      exact ⟨(q.comp e.toLinearMap) x, congrArg (Submodule.liftQ _ f.hom hle) hx⟩
    have hmap (K : Ideal R) :
        (K • (⊤ : Submodule R X)).map g = K • (⊤ : Submodule R (D.L i)) := by
      rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hg]
    have := IsSimpleModule.nontrivial R (D.L i)
    constructor
    · rw [← D.traceIdeal_smul_top_L_ne_bot_iff, ← hmap, hV, Submodule.map_top,
        LinearMap.range_eq_top.mpr hg]
      exact top_ne_bot
    · rw [← D.traceIdeal_smul_top_L_ne_bot_iff, ← hmap, hU, Submodule.map_bot, not_not]
  exact ⟨n, j, a.inv ≫ ModuleCat.ofHom (q.comp e.toLinearMap), hj,
    hqe.comp_linearEquiv a.toLinearEquiv.symm⟩

/-- The trace quotient of a finite sum of covers is filtered by the standards at their labels when
the trace ideal generates the standard kernels there. -/
private theorem hasFiniteFlag_traceQuotient [LE I] {n : ℕ} {j : Fin n → I} {S : Set I}
    (hj : ∀ k, j k ∈ S)
    (hK : ∀ j ∈ S, standardKernel D.P j = (D.traceIdeal U).asIdeal • (⊤ : Submodule R (D.P j))) :
    (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P S)
      (Module.traceQuotient (fun k : U ↦ D.P k) (⨁ fun k ↦ D.P (j k))) := by
  let F := Module.traceQuotientFunctor fun k : U ↦ D.P k
  refine ObjectProperty.prop_of_iso _
    (F.mapBiproduct (fun k ↦ D.P (j k)) ≪≫ biproduct.isoCoproduct _).symm ?_
  refine ObjectProperty.prop_coproduct _ fun k ↦ (ExactStructure.abelian _).le_hasFiniteFlag _ _ ?_
  refine (standardObjects_iff _).mpr ⟨j k, hj k, ⟨LinearEquiv.toModuleIso ?_⟩⟩
  exact Submodule.quotEquivOfEq _ _ ((hK _ (hj k)).trans (D.traceIdeal_smul_top U _)).symm

/-- A module which is projective over the quotient by the lower ideal of a step, and generated by
the covers in the step, is filtered by the standards at the labels of the step. -/
private theorem hasFiniteFlag_of_projective_quotient [LE I] [Small.{v} R] {X : ModuleCat.{v} R}
    [Module.Finite R X] [Module (R ⧸ (D.traceIdeal U).asIdeal) X]
    [IsScalarTower R (R ⧸ (D.traceIdeal U).asIdeal) X]
    [Module.Projective (R ⧸ (D.traceIdeal U).asIdeal) X]
    (hK : ∀ j ∈ V \ U,
      standardKernel D.P j = (D.traceIdeal U).asIdeal • (⊤ : Submodule R (D.P j)))
    (hV : (D.traceIdeal V).asIdeal • (⊤ : Submodule R X) = ⊤)
    (hU : (D.traceIdeal U).asIdeal • (⊤ : Submodule R X) = ⊥) :
    (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P (V \ U)) X := by
  have := HasExt.standard (ModuleCat.{v} R)
  obtain ⟨n, j, p, hj, hp⟩ := exists_projectiveCover hV hU
  let P := fun k : U ↦ D.P k
  let Q := ⨁ fun k ↦ D.P (j k)
  have hX (k : U) (f : P k ⟶ X) : f = 0 := (D.supportedOn_iff _ _).mp
    (D.traceIdeal_smul_top_eq_bot_iff.mp hU) k (Set.notMem_compl_iff.mpr k.property) f
  -- The cover descends to the trace quotient, where it splits.
  let q : Module.traceQuotient P Q ⟶ X := Module.traceQuotientLift P Q X hX p
  have hq : Module.traceQuotientπ P Q ≫ q = p := Module.traceQuotientπ_lift P Q X hX p
  have hqc : Function.Surjective (q.hom.comp (Module.traceQuotientπ P Q).hom) := by
    rw [← ModuleCat.hom_comp, hq]
    exact hp.surjective
  have hqs : Function.Surjective q.hom :=
    Function.Surjective.of_comp (g := (Module.traceQuotientπ P Q).hom) hqc
  have hker : IsSuperfluous (LinearMap.ker q.hom) := by
    have h := hp.isSuperfluous_ker.map (Module.traceQuotientπ P Q).hom
    rwa [← hq, ModuleCat.hom_comp, LinearMap.ker_comp, Submodule.map_comap_eq_of_surjective
      ((ModuleCat.epi_iff_surjective _).mp inferInstance)] at h
  have hkill : (D.traceIdeal U).asIdeal •
      (⊤ : Submodule R (ModuleCat.of R (LinearMap.ker q.hom))) = ⊥ := by
    rw [D.traceIdeal_smul_top_eq_bot_iff]
    have : Mono (ModuleCat.ofHom (LinearMap.ker q.hom).subtype) :=
      ModuleCat.mono_as_hom'_subtype _
    refine (D.supportedOn Uᶜ).prop_of_mono (ModuleCat.ofHom (LinearMap.ker q.hom).subtype) ?_
    refine (D.supportedOn_iff _ _).mpr fun k hk f ↦ ?_
    exact Module.hom_traceQuotient_eq_zero P Q ⟨k, Set.notMem_compl_iff.mp hk⟩ f
  have hS := ModuleCat.shortComplex_shortExact (ModuleCat.shortComplexOfCompEqZero
    (LinearMap.ker q.hom).subtype q.hom (LinearMap.comp_ker_subtype q.hom))
      (LinearMap.exact_subtype_ker_map q.hom) (LinearMap.ker q.hom).injective_subtype hqs
  obtain ⟨t, ht⟩ := hS.extClass_eq_zero_iff_exists_section.mp
    ((projective_quotient_iff_ext_eq_zero X (D.traceIdeal_mul_self U)).mp inferInstance _ hkill _)
  have htq : q.hom ∘ₗ t.hom = LinearMap.id := congrArg ModuleCat.Hom.hom ht
  let e : X ≃ₗ[R] Module.traceQuotient P Q := LinearEquiv.ofBijective t.hom
    ⟨fun x y h ↦ by simpa [← LinearMap.comp_apply, htq] using congrArg q.hom h,
      hker.surjective_of_surjective_comp (by rw [htq]; exact Function.surjective_id)⟩
  exact ObjectProperty.prop_of_iso _ e.toModuleIso.symm (hasFiniteFlag_traceQuotient hj hK)

section Series

variable [PartialOrder I] [Small.{v} R] [IsNoetherianRing R]

/-- In a heredity step of trace ideals of upper sets, a standard flag of the reduction of a
covering projective by the larger ideal extends to one of its reduction by the smaller ideal. -/
private theorem hasFiniteFlag_quotient_of_isHeredityStep (hD : IsAdapted D) (hU : IsUpperSet U)
    (hV : IsUpperSet V) (h : IsHeredityStep (D.traceIdeal U) (D.traceIdeal V)) (i : I)
    (hi : (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P Set.univ)
      (ModuleCat.of R (D.P i ⧸ (D.traceIdeal V).asIdeal • (⊤ : Submodule R (D.P i))))) :
    (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P Set.univ)
      (ModuleCat.of R (D.P i ⧸ (D.traceIdeal U).asIdeal • (⊤ : Submodule R (D.P i)))) := by
  let N := (D.traceIdeal U).asIdeal • (⊤ : Submodule R (D.P i))
  let L := (D.traceIdeal V).asIdeal • (⊤ : Submodule R (D.P i ⧸ N))
  have hVL : (D.traceIdeal V).asIdeal • (⊤ : Submodule R L) = ⊤ := by
    apply Submodule.map_injective_of_injective L.injective_subtype
    rw [Submodule.map_smul'', Submodule.map_subtype_top, ← Submodule.mul_smul,
      D.traceIdeal_mul_self]
  have hUL : (D.traceIdeal U).asIdeal • (⊤ : Submodule R L) = ⊥ := by
    apply Submodule.map_injective_of_injective L.injective_subtype
    rw [Submodule.map_smul'', Submodule.map_bot, eq_bot_iff]
    refine (Submodule.smul_mono le_rfl le_top).trans ?_
    rw [← N.range_mkQ, ← Submodule.map_top, ← Submodule.map_smul'', N.mkQ_map_self]
  have htors : Module.IsTorsionBySet R L (D.traceIdeal U).asIdeal := fun x r ↦
    (Submodule.mem_bot R).mp (hUL ▸ Submodule.smul_mem_smul r.property Submodule.mem_top)
  let := htors.module
  have := htors.isScalarTower (S := R)
  have : Module.Projective (R ⧸ (D.traceIdeal U).asIdeal) L := h.projective_smul_top
  have hL := hasFiniteFlag_of_projective_quotient (X := ModuleCat.of R L) (V := V)
    (fun j hj ↦ standardKernel_eq_of_isHeredityStep hD hU hV h hj.1 hj.2) hVL hUL
  refine ObjectProperty.prop_X₂_of_shortExact _ L.shortExact_quotientShortComplex
    ((ExactStructure.abelian _).hasFiniteFlag_monotone
      (standardObjects_monotone D.P (Set.subset_univ _)) _ hL) ?_
  have hle : N ≤ (D.traceIdeal V).asIdeal • (⊤ : Submodule R (D.P i)) :=
    Submodule.smul_mono (TwoSidedIdeal.asIdeal_le_asIdeal.mpr h.lt.le) le_rfl
  have hL' : L = ((D.traceIdeal V).asIdeal • (⊤ : Submodule R (D.P i))).map N.mkQ := by
    rw [Submodule.map_smul'', Submodule.map_top, N.range_mkQ]
  exact ObjectProperty.prop_of_iso _ ((Submodule.quotEquivOfEq _ _ hL').trans
    (Submodule.quotientQuotientEquivQuotient _ _ hle)).symm.toModuleIso hi

omit [Small.{v} R] in
/-- **Quasiheredity from a heredity series.** Over a left Noetherian ring, an adapted partial order
is quasihereditary if a heredity series from zero to the whole ring consists of trace ideals
of upper sets of labels. -/
theorem isQuasihereditary_of_hereditySeries (hD : IsAdapted D) (s : HereditySeries R)
    (h₀ : s.head = ⊥) (h₁ : s.last = ⊤)
    (hs : ∀ K ∈ s, ∃ U, IsUpperSet U ∧ D.traceIdeal U = K) : IsQuasihereditary D := by
  choose W hW hsW using fun k : Fin (s.length + 1) ↦ hs (s k) ⟨k, rfl⟩
  have : Small.{v} R := D.small_of_traceIdeal_eq_top ((hsW (Fin.last _)).trans h₁)
  have hstep (k : Fin s.length) :
      IsHeredityStep (D.traceIdeal (W k.castSucc)) (D.traceIdeal (W k.succ)) := by
    rw [hsW, hsW]
    exact s.step k
  refine (isQuasihereditary_def D).mpr
    ⟨(isPrestandardlyStratified_iff_isAdapted_and_hasFiniteFlag D).mpr ⟨hD, fun i ↦ ?_⟩,
      (hasDivisionStandardEnds_def D).mpr fun j ↦
        ⟨fun hz ↦ (isZero_standardQuotient_iff D j).mp hz le_rfl, ?_⟩⟩
  · have hflag (k : Fin (s.length + 1)) :
        (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P Set.univ)
          (ModuleCat.of R (D.P i ⧸ (D.traceIdeal (W k)).asIdeal •
            (⊤ : Submodule R (D.P i)))) := by
      induction k using Fin.reverseInduction with
      | last =>
        refine ObjectProperty.prop_of_isZero _ (ModuleCat.isZero_iff_subsingleton.mpr ?_)
        rw [hsW, show s (Fin.last _) = ⊤ from h₁, top_asIdeal, Submodule.top_smul]
        infer_instance
      | cast k ih =>
        exact hasFiniteFlag_quotient_of_isHeredityStep hD (hW _) (hW _) (hstep k) i ih
    refine ObjectProperty.prop_of_iso _ (Submodule.quotEquivOfEqBot _ ?_).toModuleIso (hflag 0)
    rw [hsW, show s 0 = ⊥ from h₀, bot_asIdeal, Submodule.bot_smul]
  · obtain ⟨k, hk, hk'⟩ : ∃ k : Fin s.length, j ∉ W k.castSucc ∧ j ∈ W k.succ := by
      by_contra! hne
      have hnot (k : Fin (s.length + 1)) : j ∉ W k := by
        induction k using Fin.induction with
        | zero =>
          have hW₀ : W 0 = ∅ := D.traceIdeal_injective (by
            rw [hsW, D.traceIdeal_empty]
            exact h₀)
          simp [hW₀]
        | succ k ih => exact hne k ih
      have hlast : W (Fin.last _) = Set.univ := D.traceIdeal_injective (by
        rw [hsW, D.traceIdeal_univ]
        exact h₁)
      exact hnot (Fin.last _) (hlast ▸ Set.mem_univ j)
    exact isIso_of_isHeredityStep (hW _) (hstep k) hk' hk

end Series

end TauCeti.StratifiedAlgebras
