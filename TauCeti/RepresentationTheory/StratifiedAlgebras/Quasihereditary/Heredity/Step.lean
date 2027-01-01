/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.TraceIdeal
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Adapted
public import TauCeti.RingTheory.TwoSidedIdeal.Heredity.Chain.Basic
import TauCeti.Algebra.Category.ModuleCat.Projective.IdempotentQuotient
import TauCeti.Algebra.Homology.Ext.Realization
import TauCeti.Algebra.Module.ProjectiveCover.Decomposition
import TauCeti.RingTheory.TwoSidedIdeal.Heredity.Chain.Projective

/-!
# Heredity steps from a quasihereditary order

Let `D` be quasihereditary for a partial order on the labels of its covering projectives. Adjoin
a label to an upper set `U` so that the result is again an upper set. Then the trace ideals of the
two sets form a heredity step.

The layer of the regular module between the two ideals is filtered by the single standard at the
new label. This standard has no first extensions by modules killed by the lower ideal, which gives
projectivity over the quotient. The radical condition is the division property of its
endomorphisms.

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

variable {R : Type u} [Ring R] {I : Type w} {D : LabelledCovers.{u, v} R I} {U : Set I}

/-- If the standard at `i` has division endomorphisms, the product `J (rad R) J` for the trace
ideal `J` of an upper set with minimal element `i` kills this standard. -/
private theorem smul_standardQuotient_eq_zero [PartialOrder I] (hE : HasDivisionStandardEnds D)
    (hU : IsUpperSet U) {i : I} (hi : i ∉ U) {a : R}
    (ha : a ∈ (D.traceIdeal (insert i U)).asIdeal * Ring.jacobson R)
    (x : standardQuotient D.P i) : a • x = 0 := by
  let J := (D.traceIdeal (insert i U)).asIdeal
  let Z := Ring.jacobson R • (⊤ : Submodule R (standardQuotient D.P i))
  -- The radical of the standard receives no maps from the covers in the larger set.
  have hZ : J • (⊤ : Submodule R (ModuleCat.of R Z)) = ⊥ := by
    rw [D.traceIdeal_smul_top_eq_bot_iff, D.supportedOn_iff]
    intro j hj f
    let z : ModuleCat.of R Z ⟶ standardQuotient D.P i := ModuleCat.ofHom Z.subtype
    have hz : Mono z := (ModuleCat.mono_iff_injective z).mpr Z.injective_subtype
    have hzero : z ≫ standardHead D i le_rfl = 0 := by
      apply ModuleCat.hom_ext
      exact LinearMap.range_le_ker_iff.mp ((Z.range_subtype.le.trans
        (Ring.jacobson_smul_top_le R _)).trans (ker_standardHead D i le_rfl).ge)
    apply (comp_eq_zero_iff_of_mono z).mp
    rcases Set.notMem_compl_iff.mp hj with rfl | hjU
    · obtain ⟨g, hg, -⟩ := existsUnique_standardQuotientπ_comp_eq D.P j _
        (fun k hk ↦ hom_standardQuotient_eq_zero D.P j k hk) (f ≫ z)
      have h0 : g ≫ standardHead D j le_rfl = 0 := by
        apply (comp_eq_zero_iff_of_epi (standardQuotientπ D.P j)).mp
        rw [← Category.assoc, hg, Category.assoc, hzero, comp_zero]
      have hg0 : g = 0 := by
        by_contra hne
        exact (isIso_iff_comp_standardHead_ne_zero D j le_rfl g).mp
          (((hasDivisionStandardEnds_def D).mp hE j).2 g hne) h0
      rw [← hg, hg0, comp_zero]
    · exact hom_standardQuotient_eq_zero D.P i j (fun hji ↦ hi (hU hji hjU)) _
  have h := congrArg (Submodule.map Z.subtype) hZ
  rw [Submodule.map_smul'', Submodule.map_bot, Submodule.map_subtype_top, ← Submodule.mul_smul] at h
  exact (Submodule.mem_bot R).mp (h ▸ Submodule.smul_mem_smul ha Submodule.mem_top)

/-- If an ideal kills the standard at `i`, it kills every module filtered by this standard,
provided the standard has no first extensions by modules killed by a trace ideal which also
kills the standard. -/
private theorem smul_eq_zero_of_hasFiniteFlag [LE I] {i : I} {a : R} {M : ModuleCat.{v} R}
    (hi : standardKernel D.P i = (D.traceIdeal U).asIdeal • (⊤ : Submodule R (D.P i)))
    (h₀ : (D.traceIdeal U).asIdeal • (⊤ : Submodule R (standardQuotient D.P i)) = ⊥)
    (ha : ∀ x : standardQuotient D.P i, a • x = 0)
    (hM : (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P {i}) M) :
    ∀ x : M, a • x = 0 := by
  have := HasExt.standard (ModuleCat.{v} R)
  refine (hM.induction_on (motive := fun M : ModuleCat.{v} R ↦
    D.supportedOn Uᶜ M ∧ ∀ x : M, a • x = 0) (fun hZ ↦ ?_) fun {T} hT ih h₃ ↦ ?_).2
  · have := ModuleCat.isZero_iff_subsingleton.mp hZ
    exact ⟨ObjectProperty.prop_of_isZero _ hZ, fun _ ↦ Subsingleton.elim _ _⟩
  · replace hT := (ExactStructure.abelian_conflation T).mp hT
    obtain ⟨j, hj, ⟨e⟩⟩ := (standardObjects_iff _).mp h₃
    obtain rfl := Set.mem_singleton_iff.mp hj
    have h₃' : ∀ x : T.X₃, a • x = 0 := fun x ↦ by
      apply e.toLinearEquiv.injective
      rw [map_smul, map_zero, ha]
    refine ⟨(D.supportedOn Uᶜ).prop_X₂_of_shortExact hT ih.1 ((D.supportedOn Uᶜ).prop_of_iso e.symm
      (D.traceIdeal_smul_top_eq_bot_iff.mp h₀)), fun x ↦ ?_⟩
    -- The extension splits, so the action can be computed on both summands.
    obtain ⟨s, hs⟩ := hT.extClass_eq_zero_iff_exists_section.mp
      (ext_eq_zero_of_iso e (ext_standardQuotient_eq_zero_of_standardKernel_eq hi
        (D.traceIdeal_smul_top_eq_bot_iff.mpr ih.1)) hT.extClass)
    have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T).mp hT.exact
    obtain ⟨y, hy⟩ := (hex (x - s.hom (T.g.hom x))).mp (by
      have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hs) (T.g.hom x)
      exact (map_sub T.g.hom _ _).trans (sub_eq_zero.mpr this.symm))
    have hx : x = T.f.hom y + s.hom (T.g.hom x) := by
      rw [← sub_eq_iff_eq_add]
      exact hy.symm
    rw [hx, smul_add, ← map_smul, ← map_smul, ih.2, h₃', map_zero, map_zero, add_zero]

/-- Finitely generated projectives are standard-filtered when the covering projectives are. -/
private theorem hasFiniteFlag_of_projective [LE I] {M : ModuleCat.{v} R} [Module.Finite R M]
    [Projective M]
    (h : ∀ i, (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P Set.univ) (D.P i)) :
    (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P Set.univ) M := by
  obtain ⟨n, j, -, ⟨e⟩⟩ := D.exists_iso_biproduct_of_projective M (s := Set.univ)
    (fun _ _ _ ↦ trivial)
  refine ObjectProperty.prop_of_iso _ (e ≪≫ biproduct.isoCoproduct _).symm ?_
  exact ObjectProperty.prop_coproduct _ fun k ↦ h (j k)

/-- Between the trace ideals of an upper set and of the upper set with one more label, a
standard-filtered module has a layer filtered by the standard at that label. -/
private theorem hasFiniteFlag_layer [Preorder I] (h : IsAdapted D) (hU : IsUpperSet U) {i : I}
    (hV : IsUpperSet (insert i U)) {M : ModuleCat.{v} R}
    (hM : (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P Set.univ) M) :
    (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P {i})
      (ModuleCat.of R ((D.traceIdeal (insert i U)).asIdeal •
        (⊤ : Submodule R (M ⧸ (D.traceIdeal U).asIdeal • (⊤ : Submodule R M))) :
          Submodule R _)) :=
  have hs : (Set.univ \ U) ∩ insert i U ⊆ {i} := by
    intro j hj
    exact (Set.mem_insert_iff.mp hj.2).resolve_right hj.1.2
  (ExactStructure.abelian _).hasFiniteFlag_monotone (standardObjects_monotone D.P hs) _
    (h.hasFiniteFlag_traceIdeal_smul_top hV (h.hasFiniteFlag_traceIdeal_smul_top hU hM).2).1

/-- An element killing the class of the generator in the reduction of a module isomorphic to the
regular module lies in the ideal. -/
private theorem mem_of_smul_mk_eq_zero {J : Ideal R} {M : Type*} [AddCommGroup M] [Module R M]
    [J.IsTwoSided] (e : M ≃ₗ[R] R) {a : R}
    (h : a • (Submodule.Quotient.mk (e.symm 1) : M ⧸ J • (⊤ : Submodule R M)) = 0) : a ∈ J := by
  have hle : J • (⊤ : Submodule R M) ≤ Submodule.comap e.toLinearMap J :=
    Submodule.smul_le.mpr fun r hr m _ ↦ by
      rw [Submodule.mem_comap, map_smul]
      exact J.mul_mem_right _ hr
  have h' : a • e.symm 1 ∈ J • (⊤ : Submodule R M) := (Submodule.Quotient.mk_eq_zero _).mp h
  simpa using Submodule.mem_comap.mp (hle h')

/-- A module filtered by the standard at `i` is projective over the quotient by a trace ideal
generating the standard kernel at `i`. -/
private theorem projective_of_hasFiniteFlag [LE I] [Small.{v} R] {i : I}
    (hi : standardKernel D.P i = (D.traceIdeal U).asIdeal • (⊤ : Submodule R (D.P i)))
    {X : ModuleCat.{v} R}
    (hX : (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P {i}) X)
    [Module (R ⧸ (D.traceIdeal U).asIdeal) X]
    [IsScalarTower R (R ⧸ (D.traceIdeal U).asIdeal) X] :
    Module.Projective (R ⧸ (D.traceIdeal U).asIdeal) X := by
  have := HasExt.standard (ModuleCat.{v} R)
  refine (projective_quotient_iff_ext_eq_zero X (D.traceIdeal_mul_self U)).mpr fun N hN x ↦ ?_
  by_contra hx
  obtain ⟨j, hj, y, hy⟩ := exists_standardQuotient_ext_ne_zero hX hx
  obtain rfl := Set.mem_singleton_iff.mp hj
  exact hy (ext_standardQuotient_eq_zero_of_standardKernel_eq hi hN y)

/-- The radical condition between the trace ideals of an upper set and of the upper set with one
more label `i`, when the layer of a copy of the regular module is filtered by the standard at `i`
and this standard has division endomorphisms. -/
private theorem mul_jacobson_mul_le [PartialOrder I] (hE : HasDivisionStandardEnds D)
    (hU : IsUpperSet U) {i : I} (hi : i ∉ U)
    (hK : standardKernel D.P i = (D.traceIdeal U).asIdeal • (⊤ : Submodule R (D.P i)))
    {M : ModuleCat.{v} R} (e : M ≃ₗ[R] R)
    (hX : (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P {i})
      (ModuleCat.of R ((D.traceIdeal (insert i U)).asIdeal •
        (⊤ : Submodule R (M ⧸ (D.traceIdeal U).asIdeal • (⊤ : Submodule R M))) :
          Submodule R _))) :
    (D.traceIdeal (insert i U)).asIdeal * Ring.jacobson R * (D.traceIdeal (insert i U)).asIdeal ≤
      (D.traceIdeal U).asIdeal := by
  refine Ideal.mul_le.mpr fun a ha b hb ↦ ?_
  have hs : {j | j ≤ i} ⊆ Uᶜ := by
    intro j hj hjU
    exact hi (hU hj hjU)
  have h₀ : (D.traceIdeal U).asIdeal • (⊤ : Submodule R (standardQuotient D.P i)) = ⊥ :=
    D.traceIdeal_smul_top_eq_bot_iff.mpr ((D.supportedOn_le_supportedOn_iff _ _).mpr hs _
      (supportedOn_standardQuotient D i))
  have hzero := smul_eq_zero_of_hasFiniteFlag hK h₀
    (smul_standardQuotient_eq_zero hE hU hi ha) hX
  refine mem_of_smul_mk_eq_zero e ?_
  rw [mul_smul]
  exact congrArg Subtype.val (hzero ⟨_, Submodule.smul_mem_smul hb Submodule.mem_top⟩)

/-- **Heredity steps from a quasihereditary order.** Adjoining a label to an upper set, so that the
result is again an upper set, gives a heredity step between the trace ideals. -/
theorem IsQuasihereditary.isHeredityStep_traceIdeal_insert [PartialOrder I] [Small.{v} R]
    (h : IsQuasihereditary D) (hU : IsUpperSet U) {i : I} (hi : i ∉ U)
    (hV : IsUpperSet (insert i U)) :
    IsHeredityStep (D.traceIdeal U) (D.traceIdeal (insert i U)) := by
  have := D.isSemiperfectRing
  have hK := h.isAdapted.standardKernel_eq_traceIdeal_smul_top hU hi fun j hj ↦
    (Set.mem_insert_iff.mp (hV hj.le (Set.mem_insert i U))).resolve_left hj.ne'
  let M := ModuleCat.of R (Shrink.{v} R)
  let e : M ≃ₗ[R] R := Shrink.linearEquiv R R
  have : Module.Finite R M := Module.Finite.equiv e.symm
  have : Module.Projective R M := Module.Projective.of_equiv e.symm
  have hX := hasFiniteFlag_layer h.isAdapted hU hV
    (hasFiniteFlag_of_projective (M := M) fun i ↦ (ExactStructure.abelian _).hasFiniteFlag_monotone
      (standardObjects_monotone D.P (Set.subset_univ _)) _
        (((isQuasihereditary_def D).mp h).1.hasFiniteFlag_P i))
  have hX₀ := traceIdeal_smul_top_eq_bot_of_hasFiniteFlag hU
    (Set.disjoint_singleton_left.mpr hi) hX
  have htors : Module.IsTorsionBySet R ((D.traceIdeal (insert i U)).asIdeal •
      (⊤ : Submodule R (M ⧸ (D.traceIdeal U).asIdeal • (⊤ : Submodule R M))) :
        Submodule R _) (D.traceIdeal U).asIdeal := fun x r ↦
    (Submodule.mem_bot R).mp (hX₀ ▸ Submodule.smul_mem_smul r.property Submodule.mem_top)
  let := htors.module
  have := htors.isScalarTower (S := R)
  have := projective_of_hasFiniteFlag hK hX
  exact isHeredityStep_of_projective_smul_top (M := M)
    (D.traceIdeal_lt_traceIdeal_iff.mpr (Set.ssubset_insert hi)) (D.traceIdeal_mul_self _) e
    (mul_jacobson_mul_le ((isQuasihereditary_def D).mp h).2 hU hi hK e hX)

end TauCeti.StratifiedAlgebras
