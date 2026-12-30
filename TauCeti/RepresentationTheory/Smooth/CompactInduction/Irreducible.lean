/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.Intertwining.IntertwiningSet
public import TauCeti.RepresentationTheory.Smooth.CompactInduction.Frobenius
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Irreducible.SemisimpleRestriction
import TauCeti.RepresentationTheory.Smooth.CompactInduction.Mackey
import TauCeti.RepresentationTheory.Smooth.Schur
import TauCeti.RepresentationTheory.Smooth.Semisimple

/-!
# Irreducibility of compactly induced representations

Let `G` be a topological group, `H` an open subgroup that is compact modulo the centre `Z` of `G`,
and `σ` an irreducible smooth representation of `H` over a field `k` in which the pro-order of
`H ⧸ Z ∩ H` is invertible (`TauCeti.HasUnitProOrder k (H ⧸ Z ∩ H)`). This holds for every `k` of
characteristic zero (`TauCeti.hasUnitProOrder_of_algebra`). This file proves that `c-Ind_H^G σ` is
irreducible if only the elements of `H` intertwine `σ` (`Representation.intertwiningSet`). The
converse is proved for `k` algebraically closed and uncountable, if the open subgroups of `G` have
countable index.

Suppose that only elements of `H` intertwine `σ`. The restriction of `c-Ind_H^G σ` to `H` is
semisimple, because `Z` acts on it through its action on `σ`. An `H`-map `σ → c-Ind_H^G σ` takes
values in the functions supported on `H`, so it is the identity-coset embedding up to an
endomorphism of `σ`. For a nonzero subrepresentation `Y`, evaluation at `1` is onto `σ`; by
semisimplicity it has an `H`-equivariant section `σ → Y`, which is the identity-coset embedding. So
`Y` contains the generators of `c-Ind_H^G σ`. This argument uses no Haar measure, no admissibility,
no countability, and no central character, and `k` need not be algebraically closed.

Conversely, as `H` is compact modulo the centre, Mackey theory turns a map intertwining `σ` at
`g ∉ H` into an endomorphism of `c-Ind_H^G σ` that is not a scalar. Under Schur's lemma, which holds
over an uncountable algebraically closed field if the open subgroups of `G` have countable index,
`c-Ind_H^G σ` is then not irreducible. Over `ℝ` this fails: the nontrivial character of the subgroup
of order two of a cyclic group of order four is intertwined by the whole group, but induces to an
irreducible representation.

## Main results

* `Representation.IsIrreducible.isSemisimpleRepresentation_compactInduction_comp_subtype`: the
  restriction of `c-Ind_H^G σ` to `H` is semisimple, if `H` is compact modulo the centre and the
  pro-order of `H ⧸ Z ∩ H` is invertible.
* `Representation.IsIrreducible.compactInduction_of_intertwiningSet_subset`: **the irreducibility
  criterion**, under the same hypotheses.
* `Representation.exists_intertwiningMap_compactInduction_of_mem_intertwiningSet`: the endomorphism
  of `c-Ind_H^G σ` given by an element `g` that intertwines `σ`, if `H` is compact modulo
  `H ∩ g⁻¹ H g`.
* `Representation.intertwiningSet_subset_of_surjective_algebraMap`: if all endomorphisms of
  `c-Ind_H^G σ` are scalars and `H` is compact modulo the centre, then only elements of `H`
  intertwine `σ`.
* `Representation.IsIrreducible.compactInduction_iff`: the criterion as an equivalence.
* `Representation.IsIrreducible.compactInduction_of_eq_top`: compact induction from `H = G`
  preserves irreducibility.
* `Representation.IsIrreducible.compactInduction_iff_eq_top_of_forall_apply_eq`: for an irreducible
  smooth representation of an open subgroup that extends to `G` this is the only case in which it
  does, and `Representation.IsIrreducible.compactInduction_iff_eq_top_of_isTrivial`: in particular
  for a trivial one.

If `c-Ind_H^G σ` is admissible and the compact open subgroups of `G` whose pro-order is invertible
in the coefficients form a neighbourhood basis of `1` (`TauCeti.HasCofinalUnitProOrder`), then
`c-Ind_H^G σ` is compact modulo the centre, see
`TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients.CompactInduction`.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren 335,
  Springer, 2006, §11.4, Theorem and Remark 1.
-/

public section

open TauCeti Function

namespace Representation

section Semiring

variable {A G V : Type*} [Semiring A] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommMonoid V] [Module A V] {H : Subgroup G} {σ : Representation A H V} [IsSmooth σ]

/-- Let `H` be an open subgroup and `σ` a smooth representation of `H`. If only elements of `H`
intertwine `σ`, then an `H`-map from `σ` to `c-Ind_H^G σ` is the identity-coset embedding, up to an
endomorphism of `σ`. -/
theorem IntertwiningMap.eq_compactInductionUnit_of_intertwiningSet_subset
    (hH : IsOpen (H : Set G)) (h : σ.intertwiningSet ⊆ H)
    (F : IntertwiningMap σ (σ.compactInduction.toRepresentation.comp H.subtype)) (v : V) :
    F v = compactInductionUnit hH (σ.compactInductionEvalOne (F v)) := by
  classical
  refine Subtype.ext (Subtype.ext (funext fun g ↦ ?_))
  rw [compactInductionUnit_apply_val_val, compactInductionEvalOne_apply]
  split_ifs with hg
  · simpa using mem_coindV.1 (F v).val.property ⟨g, hg⟩ 1
  · simpa only [IntertwiningMap.comp_apply, IntertwiningMap.coe_res,
      Subrepresentation.coe_subtype] using
        IntertwiningMap.apply_val_eq_zero_of_notMem_intertwiningSet
          ((σ.compactInduction.subtype.res H.subtype).comp F) (mt (@h g) hg) v

/-- **An element that intertwines `σ` gives an endomorphism of `c-Ind_H^G σ`.** Let `H` be
open and `σ` smooth, let `g` intertwine `σ`, and suppose that `H ⧸ H ∩ g⁻¹ H g` is compact. Then
some endomorphism of `c-Ind_H^G σ` sends a function supported on `H` to a function that does not
vanish at `g`. -/
theorem exists_intertwiningMap_compactInduction_of_mem_intertwiningSet (hH : IsOpen (H : Set G))
    {g : G} [CompactSpace (H ⧸ (mackeySubgroup g⁻¹ H H).subgroupOf H)]
    (hg : g ∈ σ.intertwiningSet) :
    ∃ (Φ : IntertwiningMap σ.compactInduction.toRepresentation σ.compactInduction.toRepresentation)
      (v : V), (Φ (compactInductionUnit hH v)).val.val g ≠ 0 := by
  obtain ⟨f, hf⟩ := mem_intertwiningSet_iff_exists_intertwiningMap.1 hg
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 hf
  -- By Frobenius reciprocity, `f` gives the `H`-map sending `w` to the function `q ↦ f (σ(q) w)`.
  let F : IntertwiningMap σ ((σ.mackeyRep H g⁻¹).coind
      ((mackeySubgroup g⁻¹ H H).subgroupOf H).subtype) :=
    { toFun w := ⟨fun q ↦ f (σ q w), mem_coindV.2 fun y q ↦ by
        rw [map_mul, mul_apply_eq_comp]
        exact f.isIntertwining _ _ y (σ q w)⟩
      map_add' v w := Subtype.ext (funext fun q ↦ by simp)
      map_smul' c w := Subtype.ext (funext fun q ↦ by simp)
      isIntertwining' q := LinearMap.ext fun w ↦ Subtype.ext (funext fun q' ↦ by simp) }
  let F' : IntertwiningMap σ (σ.mackeyRep H g⁻¹).compactInduction.toRepresentation :=
    F.codRestrict _ fun w ↦ by
      rw [compactInduction_eq_smoothVectors]
      exact F.apply_mem_smoothVectors (IsSmooth.mem_smoothVectors w)
  -- Extend by zero to an `H`-map into `c-Ind_H^G σ`, and then to a `G`-map.
  refine ⟨((σ.compactInductionMackeyExtend hH g⁻¹).comp F').compactInductionLift hH, v, ?_⟩
  rw [IntertwiningMap.compactInductionLift_apply_compactInductionUnit, IntertwiningMap.comp_apply,
    coe_compactInductionMackeyExtend]
  have hFv := coindMackeyExtend_apply_mul (F' v).val 1 1
  simp only [Subgroup.coe_one, one_mul, inv_inv, mul_one, map_one, one_apply_eq_self] at hFv
  rw [hFv]
  have h1 : (F' v).val.val 1 = f (σ 1 v) :=
    congrArg (fun φ ↦ φ.val 1) (IntertwiningMap.codRestrict_apply_coe F _ _ v)
  rwa [h1, map_one, one_apply_eq_self]

end Semiring

section CommSemiring

variable {A G V : Type*} [CommSemiring A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommMonoid V] [Module A V] {H : Subgroup G}
  {σ : Representation A H V} [IsSmooth σ] [CompactSpace (H ⧸ (Subgroup.center G).subgroupOf H)]

/-- **Schur's lemma for `c-Ind_H^G σ` forces the intertwining condition.** Let `H` be an open
subgroup that is compact modulo the centre of `G`, and `σ` a smooth representation of `H`. If every
endomorphism of `c-Ind_H^G σ` is a scalar, then only the elements of `H` intertwine `σ`. -/
theorem intertwiningSet_subset_of_surjective_algebraMap (hH : IsOpen (H : Set G))
    (h : Surjective (algebraMap A (IntertwiningMap σ.compactInduction.toRepresentation
      σ.compactInduction.toRepresentation))) :
    σ.intertwiningSet ⊆ H := fun g hg ↦ by
  classical
  by_contra hgH
  have := Subgroup.compactSpace_quotient_mackeySubgroup_subgroupOf (V := H) inf_le_right g⁻¹
  obtain ⟨Φ, v, hΦ⟩ := exists_intertwiningMap_compactInduction_of_mem_intertwiningSet hH hg
  obtain ⟨c, rfl⟩ := h Φ
  -- A multiple of a function supported on `H` vanishes at `g`.
  rw [SetLike.mem_coe] at hgH
  refine hΦ ?_
  rw [IntertwiningMap.algebraMap_apply]
  simp [compactInductionUnit_apply_val_val, hgH]

end CommSemiring

section Top

variable {k G V : Type*} [Field k] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommGroup V] [Module k V] {H : Subgroup G} {σ : Representation k H V}

/-- Compact induction from `H = G` preserves irreducibility of smooth representations: for smooth
`σ`, `c-Ind_G^G σ` is `σ`. -/
theorem IsIrreducible.compactInduction_of_eq_top [σ.IsIrreducible] [IsSmooth σ] (hH : H = ⊤) :
    IsIrreducible (V := σ.compactInduction.toSubmodule) σ.compactInduction.toRepresentation := by
  have ho : IsOpen (H : Set G) := by simp [hH]
  have := Equiv.isIrreducible (W := σ.compactInduction.toSubmodule)
    ((compactInductionUnit ho).ofBijective (compactInductionUnit_bijective_of_eq_top ho hH)) ‹_›
  exact .of_comp (V := σ.compactInduction.toSubmodule) H.subtype

/-- **The compact induction from an open subgroup `H` of a representation that extends to `G` is
irreducible only for `H = G`.** Here `σ` is an irreducible smooth representation of `H`, the
restriction of a representation `ρ` of `G`. For `H ≠ G`, `ρ` is a proper quotient of `c-Ind_H^G σ`.
-/
theorem IsIrreducible.compactInduction_iff_eq_top_of_forall_apply_eq [σ.IsIrreducible]
    [IsSmooth σ] (hH : IsOpen (H : Set G)) (ρ : Representation k G V) (hρ : ∀ h : H, σ h = ρ h) :
    IsIrreducible (V := σ.compactInduction.toSubmodule) σ.compactInduction.toRepresentation ↔
      H = ⊤ := by
  classical
  refine ⟨fun hX ↦ (Subgroup.eq_top_iff' H).2 fun g ↦ ?_, .compactInduction_of_eq_top⟩
  -- The quotient map is Frobenius reciprocity for the identity of `V`.
  let Φ := IntertwiningMap.compactInductionLift (ρ := ρ) (τ := σ)
    ⟨LinearMap.id, fun h ↦ LinearMap.ext fun v ↦ by simp [hρ]⟩ hH
  have hΦ (v : V) : Φ (compactInductionUnit hH v) = v :=
    IntertwiningMap.compactInductionLift_apply_compactInductionUnit _ hH v
  have := ‹σ.IsIrreducible›.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hinj : Injective Φ := (IsIrreducible.injective_or_eq_zero
    (V := σ.compactInduction.toSubmodule) Φ).resolve_right fun h0 ↦
      hv ((hΦ v).symm.trans (DFunLike.congr_fun h0 _))
  -- So `g` maps the function supported on `H` with value `v` at `1` to the one with value `ρ g v`.
  have hg : σ.compactInduction.toRepresentation g (compactInductionUnit hH v) =
      compactInductionUnit hH (ρ g v) := hinj (by rw [Φ.isIntertwining, hΦ, hΦ])
  by_contra hgH
  refine hv ((ρ.apply_bijective g).injective ?_)
  have h1 := congrArg (fun f ↦ f.val.val 1) hg
  simpa [compactInduction_apply_apply, compactInductionUnit_apply_val_val, hgH, H.one_mem, hρ]
    using h1.symm

/-- **The compact induction of a trivial irreducible representation from an open subgroup `H` is
irreducible only for `H = G`.** -/
theorem IsIrreducible.compactInduction_iff_eq_top_of_isTrivial [σ.IsIrreducible] [σ.IsTrivial]
    (hH : IsOpen (H : Set G)) :
    IsIrreducible (V := σ.compactInduction.toSubmodule) σ.compactInduction.toRepresentation ↔
      H = ⊤ :=
  IsIrreducible.compactInduction_iff_eq_top_of_forall_apply_eq hH (trivial k G V) fun h ↦ by
    rw [isTrivial_def, isTrivial_def]

end Top

section Field

variable {k G V : Type*} [Field k] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommGroup V] [Module k V] {H : Subgroup G} {σ : Representation k H V} [IsSmooth σ]
  [CompactSpace (H ⧸ (Subgroup.center G).subgroupOf H)]

omit [IsSmooth σ] in
/-- **The restriction to `H` of `c-Ind_H^G σ` is semisimple** for an irreducible representation `σ`
of a subgroup `H` that is compact modulo the centre `Z` of `G`, over a field in which the pro-order
of `H ⧸ Z ∩ H` is invertible. If `σ` is not smooth, then `c-Ind_H^G σ` is zero. -/
theorem IsIrreducible.isSemisimpleRepresentation_compactInduction_comp_subtype [σ.IsIrreducible]
    (hU : HasUnitProOrder k (H ⧸ (Subgroup.center G).subgroupOf H)) :
    IsSemisimpleRepresentation (V := σ.compactInduction.toSubmodule)
      (σ.compactInduction.toRepresentation.comp H.subtype) := by
  rcases eq_bot_or_eq_top σ.smoothVectors with h0 | h1
  · -- The values of a function in `c-Ind_H^G σ` are smooth vectors.
    have : Subsingleton σ.compactInduction.toSubmodule := subsingleton_of_forall_eq 0 fun f ↦
      Subtype.ext <| Subtype.ext <| funext fun x ↦ Subrepresentation.mem_bot.1 <|
        h0 ▸ mem_smoothVectors_iff.2 (isOpen_stabilizer_compactInduction_apply f x)
    have := (Subrepresentation.toSubmodule_injective (W := σ.compactInduction.toSubmodule)
      (ρ := σ.compactInduction.toRepresentation.comp H.subtype)).subsingleton
    exact Subsingleton.instComplementedLattice
  have := smoothVectors_eq_top_iff.1 h1
  have hC : (Subgroup.center G).subgroupOf H ≤ Subgroup.center H :=
    Subgroup.comap_center_le_center H.subtype_injective
  have : IsSemisimpleRepresentation (V := σ.compactInduction.toSubmodule)
      ((σ.compactInduction.toRepresentation.comp H.subtype).comp
        ((Subgroup.center G).subgroupOf H).subtype) := by
    refine IsIrreducible.isSemisimpleRepresentation_of_forall_asAlgebraHom_eq_zero (ρ := σ) hC _
      fun r hr ↦ LinearMap.ext fun f ↦ Subtype.ext (Subtype.ext (funext fun x ↦ ?_))
    -- A central element acts on the function `f` through its action on the values of `f`, so
    -- evaluation at `x` is equivariant.
    let ev : IntertwiningMap ((σ.compactInduction.toRepresentation.comp H.subtype).comp
        ((Subgroup.center G).subgroupOf H).subtype)
        (σ.comp ((Subgroup.center G).subgroupOf H).subtype) :=
      { toLinearMap := LinearMap.proj x ∘ₗ Submodule.subtype _ ∘ₗ Submodule.subtype _
        isIntertwining' z := LinearMap.ext fun f ↦ by
          have hz : x * ((z : H) : G) = (z : H) * x := Subgroup.mem_center_iff.1 z.property x
          simpa [hz] using mem_coindV.1 f.val.property z x }
    have h := ev.apply_asAlgebraHom r f
    rw [hr, LinearMap.zero_apply] at h
    -- `ev` is evaluation at `x` by definition.
    exact h
  exact isSemisimpleRepresentation_of_comp_subtype_of_hasUnitProOrder hU

/-- **The irreducibility criterion for compact induction.** Let `H` be an open subgroup of `G`,
compact modulo the centre `Z` of `G`, and `σ` an irreducible smooth representation of `H` over a
field in which the pro-order of `H ⧸ Z ∩ H` is invertible. If only the elements of `H` intertwine
`σ`, then `c-Ind_H^G σ` is irreducible. -/
theorem IsIrreducible.compactInduction_of_intertwiningSet_subset [σ.IsIrreducible]
    (hH : IsOpen (H : Set G)) (hU : HasUnitProOrder k (H ⧸ (Subgroup.center G).subgroupOf H))
    (h : σ.intertwiningSet ⊆ H) :
    IsIrreducible (V := σ.compactInduction.toSubmodule) σ.compactInduction.toRepresentation := by
  have := ‹σ.IsIrreducible›.nontrivial
  have : Nontrivial σ.compactInduction.toSubmodule :=
    (LeftInverse.injective (compactInductionEvalOne_compactInductionUnit hH)).nontrivial
  have := IsIrreducible.isSemisimpleRepresentation_compactInduction_comp_subtype (σ := σ) hU
  refine .of_isSemisimpleRepresentation_comp (W := σ.compactInduction.toSubmodule)
    σ.compactInductionEvalOne (compactInductionUnit hH) (fun Y hY ↦ ?_) (fun Y hY ↦ ?_)
    (IntertwiningMap.eq_compactInductionUnit_of_intertwiningSet_subset hH h)
  · refine eq_bot_of_forall_mem_coindEvalOne_eq_zero σ.compactInduction.subtype_injective
      fun f hf ↦ ?_
    simpa using hY f hf
  · refine Subrepresentation.toSubmodule_injective ?_
    rw [Subrepresentation.toSubmodule_top, eq_top_iff,
      ← span_range_compactInduction_compactInductionUnit_eq_top hH Submodule.span_univ,
      Submodule.span_le]
    rintro _ ⟨⟨g, v, -⟩, rfl⟩
    exact Y.apply_mem_toSubmodule g (hY v)

/-- **Irreducibility of a compactly induced representation.** Let `G` be a topological group whose
open subgroups have countable index, `H` an open subgroup that is compact modulo the centre `Z` of
`G`, and `σ` an irreducible smooth representation of `H` over an uncountable algebraically closed
field in which the pro-order of `H ⧸ Z ∩ H` is invertible, such as `ℂ`. Then `c-Ind_H^G σ` is
irreducible exactly when the elements of `G` that intertwine `σ` are those of `H`. -/
theorem IsIrreducible.compactInduction_iff [σ.IsIrreducible] [IsAlgClosed k] [Uncountable k]
    (hG : ∀ U : Subgroup G, IsOpen (U : Set G) → Countable (G ⧸ U)) (hH : IsOpen (H : Set G))
    (hU : HasUnitProOrder k (H ⧸ (Subgroup.center G).subgroupOf H)) :
    IsIrreducible (V := σ.compactInduction.toSubmodule) σ.compactInduction.toRepresentation ↔
      σ.intertwiningSet = H := by
  have := ‹σ.IsIrreducible›.nontrivial
  refine ⟨fun _ ↦ (intertwiningSet_subset_of_surjective_algebraMap hH
    (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isSmooth
      (V := σ.compactInduction.toSubmodule) hG).surjective).antisymm
      (coe_subset_intertwiningSet σ), fun h ↦ .compactInduction_of_intertwiningSet_subset hH hU
        h.subset⟩

end Field

end Representation
