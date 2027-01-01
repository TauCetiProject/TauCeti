/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveCover.TraceIdeal
public import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.Ext
import TauCeti.CategoryTheory.Filtration.FiniteFlag.Ext

/-!
# Trace ideals of upper sets and standard flags

Let `U` be an upper set of labels for an adapted preorder and let `J` be the trace ideal of the
covering projectives with labels in `U`. A finite flag of a module `M` by standards can be sorted
along `U`: the submodule `J M` is filtered by the standards of the flag with labels in `U`, and
`M ⧸ J M` by the remaining ones.

If the standard kernel at a label is the product of the trace ideal with the covering projective,
then the standard has no first extensions by modules killed by the ideal. For an adapted order
this applies to each maximal label outside `U`.

## References

* V. Dlab and C. M. Ringel,
  [The module theoretical approach to quasi-hereditary algebras](https://www.math.uni-bielefeld.de/~ringel/opus/good-d-r.pdf),
  Lemmas 1.3(b) and 1.4, for totally ordered labels over a finite-dimensional algebra.
-/

public section

open CategoryTheory CategoryTheory.Abelian

namespace TauCeti.StratifiedAlgebras

universe t u v w

variable {R : Type u} [Ring R] {I : Type w} {D : LabelledCovers.{u, v} R I} {U : Set I}

section Kernel

/-- The trace ideal of an upper set not containing a label acts on the cover at that label
with values in the standard kernel. -/
theorem traceIdeal_smul_top_le_standardKernel [Preorder I] (hU : IsUpperSet U) {i : I}
    (hi : i ∉ U) :
    (D.traceIdeal U).asIdeal • (⊤ : Submodule R (D.P i)) ≤ standardKernel D.P i :=
  D.traceIdeal_smul_top_le_iff.mpr fun j hj f ↦
    range_le_standardKernel D.P i j (fun hji ↦ hi (hU hji hj)) f

/-- For an adapted order the standard kernel at a maximal label outside an upper set is the
product of the trace ideal of that upper set with the covering projective. -/
theorem IsAdapted.standardKernel_eq_traceIdeal_smul_top [Preorder I] (h : IsAdapted D)
    (hU : IsUpperSet U) {i : I} (hi : i ∉ U) (hmax : Set.Ioi i ⊆ U) :
    standardKernel D.P i = (D.traceIdeal U).asIdeal • (⊤ : Submodule R (D.P i)) := by
  refine le_antisymm ?_ (traceIdeal_smul_top_le_standardKernel hU hi)
  rw [← (isIso_pseudostandardComparison_iff D.P i).mp (h.isIso_pseudostandardComparison i)]
  refine (@standardKernel_le_iff R _ I (LE.ofLT I) D.P i _).mpr fun j hj f ↦ ?_
  rw [LE.ofLT_le_iff, not_not] at hj
  exact D.range_le_traceIdeal_smul_top (hmax hj) f

/-- If a trace ideal generates the standard kernel, the corresponding standard has no first
extensions by modules killed by that ideal. -/
theorem ext_standardQuotient_eq_zero_of_standardKernel_eq [LE I]
    [HasExt.{t} (ModuleCat.{v} R)] {i : I}
    (hi : standardKernel D.P i = (D.traceIdeal U).asIdeal • (⊤ : Submodule R (D.P i)))
    {N : ModuleCat.{v} R} (hN : (D.traceIdeal U).asIdeal • (⊤ : Submodule R N) = ⊥)
    (x : Ext.{t} (standardQuotient D.P i) N 1) : x = 0 := by
  refine (standardKernel D.P i).shortExact_quotientShortComplex.ext_eq_zero_of_exists_f_comp_eq
    (fun f ↦ ⟨0, Limits.comp_zero.trans (Eq.symm ?_)⟩) x
  -- The kernel is fixed by the ideal, hence has no nonzero maps to `N`.
  have hK : (D.traceIdeal U).asIdeal • (⊤ : Submodule R (standardKernel D.P i)) = ⊤ := by
    apply Submodule.map_injective_of_injective (standardKernel D.P i).subtype_injective
    rw [Submodule.map_smul'', Submodule.map_subtype_top]
    conv_lhs => rw [hi, ← Submodule.mul_smul, D.traceIdeal_mul_self, ← hi]
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_zero, ← LinearMap.range_eq_bot, ← le_bot_iff, ← hN]
  refine (Submodule.map_top f.hom).ge.trans ?_
  refine (congrArg (Submodule.map f.hom) hK.symm).le.trans ?_
  rw [Submodule.map_smul'']
  exact Submodule.smul_mono le_rfl le_top

end Kernel

section Sorting

variable {P Q : ObjectProperty (ModuleCat.{v} R)} {T : ShortComplex (ModuleCat.{v} R)}

/-- Extend a submodule with a prescribed quotient when the new factor belongs to the lower class
and has no first extensions by that quotient. -/
private theorem exists_submodule_of_ext_eq_zero [HasExt.{t} (ModuleCat.{v} R)]
    [P.IsClosedUnderExtensions] [Q.IsClosedUnderIsomorphisms] (hT : T.ShortExact)
    {N : Submodule R T.X₁}
    (hN : P (ModuleCat.of R N)) (hN' : Q (ModuleCat.of R (T.X₁ ⧸ N))) (h₃ : P T.X₃)
    (hx : ∀ x : Ext.{t} T.X₃ (ModuleCat.of R (T.X₁ ⧸ N)) 1, x = 0) :
    ∃ K : Submodule R T.X₂, P (ModuleCat.of R K) ∧ Q (ModuleCat.of R (T.X₂ ⧸ K)) := by
  have hf := (ModuleCat.mono_iff_injective T.f).mp hT.mono_f
  have hg := (ModuleCat.epi_iff_surjective T.g).mp hT.epi_g
  have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T).mp hT.exact
  obtain ⟨q, hq⟩ := hT.exists_f_comp_eq_of_ext_eq_zero hx (ModuleCat.ofHom N.mkQ)
  replace hq (x : T.X₁) : q.hom (T.f.hom x) = N.mkQ x :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hq) x
  have hqs : Function.Surjective q.hom := fun y ↦ by
    obtain ⟨x, rfl⟩ := N.mkQ_surjective y
    exact ⟨T.f.hom x, hq x⟩
  refine ⟨LinearMap.ker q.hom, ?_, Q.prop_of_iso
    (q.hom.quotKerEquivOfSurjective hqs).symm.toModuleIso hN'⟩
  -- The kernel of the extended quotient map is an extension of the new factor by `N`.
  let i : N →ₗ[R] LinearMap.ker q.hom := (T.f.hom.comp N.subtype).codRestrict _ fun x ↦ by
    simp [hq]
  let r : LinearMap.ker q.hom →ₗ[R] T.X₃ := T.g.hom.comp (LinearMap.ker q.hom).subtype
  have hir : Function.Exact i r := fun y ↦ by
    constructor
    · intro hy
      obtain ⟨x, hx⟩ := (hex y).mp hy
      have hxN : x ∈ N := by
        rw [← N.ker_mkQ, LinearMap.mem_ker, ← hq]
        exact (congrArg q.hom hx).trans y.property
      exact ⟨⟨x, hxN⟩, Subtype.ext hx⟩
    · rintro ⟨x, rfl⟩
      exact (hex _).mpr ⟨x, rfl⟩
  refine P.prop_X₂_of_shortExact (ModuleCat.shortComplex_shortExact
    (ModuleCat.shortComplexOfCompEqZero i r hir.linearMap_comp_eq_zero) hir
    (fun x y h ↦ Subtype.ext (hf (congrArg Subtype.val h))) fun z ↦ ?_) hN h₃
  obtain ⟨y, rfl⟩ := hg z
  obtain ⟨x, hx⟩ := N.mkQ_surjective (q.hom y)
  have hz : T.g.hom (T.f.hom x) = 0 := (hex _).mpr ⟨x, rfl⟩
  exact ⟨⟨y - T.f.hom x, by simp [hq, ← hx]⟩,
    (map_sub T.g.hom _ _).trans (by rw [hz, sub_zero])⟩

/-- Retain a submodule when the new factor belongs to the class of the quotient. -/
private theorem exists_submodule_of_quotient [P.IsClosedUnderIsomorphisms]
    [Q.IsClosedUnderExtensions] (hT : T.ShortExact) {N : Submodule R T.X₁}
    (hN : P (ModuleCat.of R N)) (hN' : Q (ModuleCat.of R (T.X₁ ⧸ N)))
    (h₃ : Q T.X₃) :
    ∃ K : Submodule R T.X₂, P (ModuleCat.of R K) ∧ Q (ModuleCat.of R (T.X₂ ⧸ K)) := by
  have hf := (ModuleCat.mono_iff_injective T.f).mp hT.mono_f
  have hg := (ModuleCat.epi_iff_surjective T.g).mp hT.epi_g
  have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T).mp hT.exact
  let K := N.map T.f.hom
  have hK : K ≤ LinearMap.ker T.g.hom := by
    rintro _ ⟨x, -, rfl⟩
    exact (hex _).mpr ⟨x, rfl⟩
  refine ⟨K, P.prop_of_iso (N.equivMapOfInjective T.f.hom hf).toModuleIso hN, ?_⟩
  let i : (T.X₁ ⧸ N) →ₗ[R] T.X₂ ⧸ K := N.mapQ K T.f.hom (Submodule.le_comap_map _ _)
  let r : (T.X₂ ⧸ K) →ₗ[R] T.X₃ := K.liftQ T.g.hom hK
  have hir : Function.Exact i r := fun y ↦ by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    refine (hex y).trans ⟨fun ⟨x, hx⟩ ↦ ⟨Submodule.Quotient.mk x, congrArg _ hx⟩, ?_⟩
    rintro ⟨x, hx⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨z, -, hz⟩ := (Submodule.Quotient.eq _).mp hx
    exact ⟨x - z, by rw [map_sub, hz, sub_sub_cancel]⟩
  refine Q.prop_X₂_of_shortExact (ModuleCat.shortComplex_shortExact
    (ModuleCat.shortComplexOfCompEqZero i r hir.linearMap_comp_eq_zero) hir ?_ fun z ↦ ?_) hN' h₃
  · refine LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun x hx ↦ ?_)
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨z, hz, hxz⟩ := (Submodule.Quotient.mk_eq_zero K).mp (LinearMap.mem_ker.mp hx)
    exact (Submodule.Quotient.mk_eq_zero N).mpr (hf hxz ▸ hz)
  · obtain ⟨y, rfl⟩ := hg z
    exact ⟨Submodule.Quotient.mk y, rfl⟩

end Sorting

variable [Preorder I] {S : Set I} {M : ModuleCat.{v} R}

/-- Sort a standard flag along an upper set of labels, for an adapted preorder. -/
private theorem exists_submodule_hasFiniteFlag (h : IsAdapted D) (hU : IsUpperSet U)
    (hM : (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P S) M) :
    ∃ N : Submodule R M,
      (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P (S ∩ U))
        (ModuleCat.of R N) ∧
      (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P (S \ U))
        (ModuleCat.of R (M ⧸ N)) := by
  have := HasExt.standard (ModuleCat.{v} R)
  refine hM.induction_on (motive := fun M : ModuleCat.{v} R ↦ ∃ N : Submodule R M,
      (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P (S ∩ U))
        (ModuleCat.of R N) ∧
      (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P (S \ U))
        (ModuleCat.of R (M ⧸ N))) (fun hZ ↦ ?_) fun {T} hT ih h₃ ↦ ?_
  · have := ModuleCat.isZero_iff_subsingleton.mp hZ
    exact ⟨⊥, ObjectProperty.prop_of_isZero _ (ModuleCat.isZero_of_subsingleton _),
      ObjectProperty.prop_of_isZero _ (ModuleCat.isZero_of_subsingleton _)⟩
  · replace hT := (ExactStructure.abelian_conflation T).mp hT
    obtain ⟨N, hN, hN'⟩ := ih
    obtain ⟨i, hi, ⟨a⟩⟩ := (standardObjects_iff _).mp h₃
    by_cases hiU : i ∈ U
    · have hi' : standardObjects D.P (S ∩ U) T.X₃ := (standardObjects_iff _).mpr ⟨i, ⟨hi, hiU⟩, ⟨a⟩⟩
      refine exists_submodule_of_ext_eq_zero hT hN hN'
        ((ExactStructure.abelian _).le_hasFiniteFlag _ _ hi') fun x ↦ ?_
      refine ((ExactStructure.abelian _).le_hasFiniteFlag _ _ hi').ext_eq_zero hN' ?_ x
      intro X Y hX hY y
      obtain ⟨j, hj, ⟨b⟩⟩ := (standardObjects_iff _).mp hX
      obtain ⟨k, hk, ⟨c⟩⟩ := (standardObjects_iff _).mp hY
      exact (extAddEquivOfIso b c 1).map_eq_zero_iff.mp
        (h.ext_standardQuotient_eq_zero (fun hjk ↦ hk.2 (hU hjk.le hj.2)) _)
    · exact exists_submodule_of_quotient hT hN hN' ((ExactStructure.abelian _).le_hasFiniteFlag _ _
        ((standardObjects_iff _).mpr ⟨i, ⟨hi, hiU⟩, ⟨a⟩⟩))

/-- A module filtered by standards with labels in `U` is generated by the trace ideal of `U`. -/
theorem traceIdeal_smul_top_of_hasFiniteFlag
    (hM : (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P U) M) :
    (D.traceIdeal U).asIdeal • (⊤ : Submodule R M) = ⊤ := by
  refine hM.induction_on (motive := fun M : ModuleCat.{v} R ↦
    (D.traceIdeal U).asIdeal • (⊤ : Submodule R M) = ⊤) (fun hZ ↦ ?_) fun {T} hT ih h₃ ↦ ?_
  · have := ModuleCat.isZero_iff_subsingleton.mp hZ
    exact Subsingleton.elim _ _
  · replace hT := (ExactStructure.abelian_conflation T).mp hT
    have := hT.epi_g
    obtain ⟨i, hi, ⟨a⟩⟩ := (standardObjects_iff _).mp h₃
    have h₃ := D.traceIdeal_smul_top_of_epi hi (standardQuotientπ D.P i ≫ a.inv)
    have hker : LinearMap.ker T.g.hom ≤ (D.traceIdeal U).asIdeal • (⊤ : Submodule R T.X₂) := by
      rw [← hT.exact.moduleCat_range_eq_ker, ← Submodule.map_top, ← ih, Submodule.map_smul'']
      exact Submodule.smul_mono le_rfl le_top
    rw [← sup_eq_left.mpr hker, ← Submodule.comap_map_eq, Submodule.map_smul'', Submodule.map_top,
      LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective T.g).mp this), h₃,
      Submodule.comap_top]

/-- A module filtered by standards with labels outside an upper set `U` is killed by the trace
ideal of `U`. -/
theorem traceIdeal_smul_top_eq_bot_of_hasFiniteFlag (hU : IsUpperSet U) (hS : Disjoint S U)
    (hM : (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P S) M) :
    (D.traceIdeal U).asIdeal • (⊤ : Submodule R M) = ⊥ := by
  rw [D.traceIdeal_smul_top_eq_bot_iff]
  refine ExactStructure.hasFiniteFlag_le_of_isClosedUnderExtensions (fun X hX ↦ ?_) M hM
  obtain ⟨i, hi, ⟨a⟩⟩ := (standardObjects_iff _).mp hX
  refine (D.supportedOn _).prop_of_iso a.symm ((D.supportedOn_le_supportedOn_iff _ _).mpr ?_ _
    (supportedOn_standardQuotient D i))
  exact fun j hj hjU ↦ Set.disjoint_left.mp hS hi (hU hj hjU)

/-- **Sorting a standard flag.** For an adapted preorder and an upper set `U` with trace ideal
`J`, a flag of `M` by standards gives a flag of `J M` by those with labels in `U` and a flag of
`M ⧸ J M` by the others. -/
theorem IsAdapted.hasFiniteFlag_traceIdeal_smul_top (h : IsAdapted D) (hU : IsUpperSet U)
    (hM : (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P S) M) :
    (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P (S ∩ U))
        (ModuleCat.of R ((D.traceIdeal U).asIdeal • (⊤ : Submodule R M) : Submodule R M)) ∧
      (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P (S \ U))
        (ModuleCat.of R (M ⧸ (D.traceIdeal U).asIdeal • (⊤ : Submodule R M))) := by
  obtain ⟨N, hN, hN'⟩ := exists_submodule_hasFiniteFlag h hU hM
  have he : N = (D.traceIdeal U).asIdeal • (⊤ : Submodule R M) := by
    apply le_antisymm
    · have hs := traceIdeal_smul_top_of_hasFiniteFlag
        ((ExactStructure.abelian _).hasFiniteFlag_monotone
          (standardObjects_monotone D.P Set.inter_subset_right) _ hN)
      have hs' := congrArg (Submodule.map N.subtype) hs
      rw [Submodule.map_smul'', Submodule.map_subtype_top] at hs'
      exact hs'.ge.trans (Submodule.smul_mono le_rfl le_top)
    · have hq := traceIdeal_smul_top_eq_bot_of_hasFiniteFlag hU Set.disjoint_sdiff_left hN'
      rw [← N.ker_mkQ, LinearMap.le_ker_iff_map, Submodule.map_smul'', Submodule.map_top,
        N.range_mkQ]
      exact hq
  exact he ▸ ⟨hN, hN'⟩

end TauCeti.StratifiedAlgebras
