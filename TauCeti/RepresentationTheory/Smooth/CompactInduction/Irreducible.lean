/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.Intertwining.IntertwiningSet
public import TauCeti.RepresentationTheory.Smooth.CompactInduction.Frobenius
public import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Semisimple
import TauCeti.RepresentationTheory.Smooth.CompactInduction.Mackey
import TauCeti.RepresentationTheory.Smooth.Schur
import TauCeti.RepresentationTheory.Smooth.Semisimple
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple
import TauCeti.Topology.Algebra.Group.Quotient.Basic
import TauCeti.Topology.Algebra.Group.Quotient.Compact
import TauCeti.Topology.Algebra.Group.Quotient.SubgroupOf

/-!
# Irreducibility of compactly induced representations

Let `G` be a topological group, `H` an open subgroup that is compact modulo the centre `Z` of `G`,
and `σ` an irreducible smooth representation of `H`. This file proves that `c-Ind_H^G σ` is
irreducible exactly when the elements of `G` intertwining `σ`
(`Representation.intertwiningSet`) are those of `H`. It also proves that `c-Ind_H^G σ`, for any
representation `σ` of `H`, is compact modulo the centre if it is admissible.

Suppose that only elements of `H` intertwine `σ`. The restriction of `c-Ind_H^G σ` to `H` is
semisimple, because `Z` acts on it through its action on `σ`. An `H`-map `σ → c-Ind_H^G σ` takes
values in the functions supported on `H`, so it is the identity-coset embedding up to an
endomorphism of `σ`. For a nonzero subrepresentation `Y`, evaluation at `1` is onto `σ`; by
semisimplicity it has an `H`-equivariant section `σ → Y`, which is the identity-coset embedding. So
`Y` contains the generators of `c-Ind_H^G σ`. This argument uses no Haar measure, no admissibility,
no countability, and no central character, and `k` need not be algebraically closed.

Conversely, Mackey theory turns a map intertwining `σ` at `g ∉ H` into an endomorphism of
`c-Ind_H^G σ` that is not a scalar. Under Schur's lemma, which holds over an uncountable
algebraically closed field if the open subgroups of `G` have countable index, `c-Ind_H^G σ` is then
not irreducible. Over `ℝ` this fails: the nontrivial character of the subgroup of order two of a
cyclic group of order four is intertwined by the whole group, but induces to an irreducible
representation.

For the compactness, let `K` be a small compact open subgroup and `e_K` the projector onto the
vectors fixed by `K`. By admissibility the functions in `c-Ind_H^G σ` fixed by `K` are supported in
a compact set of cosets of `H`. So `e_K (x • f)`, for a fixed `f`, vanishes for `x` outside a subset
of `G` that is compact modulo the centre, and so does `l (x • f)` for a linear form `l` fixed by
`K`. This does not need `H` to be open.

The hypothesis `TauCeti.HasUnitProOrder k (H ⧸ Z ∩ H)` holds for every `k` of characteristic zero
(`TauCeti.hasUnitProOrder_of_algebra`).

## Main results

* `Representation.IsIrreducible.isSemisimpleRepresentation_compactInduction_comp_subtype`: the
  restriction of `c-Ind_H^G σ` to `H` is semisimple.
* `Representation.IsIrreducible.compactInduction_of_intertwiningSet_subset`: **the irreducibility
  criterion**.
* `Representation.exists_intertwiningMap_compactInduction_of_mem_intertwiningSet`: the endomorphism
  of `c-Ind_H^G σ` given by an element that intertwines `σ`.
* `Representation.intertwiningSet_subset_of_surjective_algebraMap`: if all endomorphisms of
  `c-Ind_H^G σ` are scalars, then only elements of `H` intertwine `σ`.
* `Representation.IsIrreducible.compactInduction_iff`: the criterion as an equivalence.
* `Representation.IsIrreducible.compactInduction_of_eq_top`: compact induction from `H = G`
  preserves irreducibility, and
  `Representation.IsIrreducible.compactInduction_iff_eq_top_of_isTrivial`: for a trivial irreducible
  representation this is the only case in which it does.
* `Representation.hasCompactMatrixCoefficientsModCenter_compactInduction`: an admissible
  `c-Ind_H^G σ` is compact modulo the centre, and
  `Representation.HasCompactMatrixCoefficientsModCenter.of_injective_compactInduction`: so is every
  admissible representation that embeds into it.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren 335,
  Springer, 2006, §11.4, Theorem and Remarks 1–2.
-/

public section

open TauCeti Function
open scoped MonoidAlgebra

namespace Representation

section Semiring

variable {A G V : Type*} [Semiring A] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommMonoid V] [Module A V] {H : Subgroup G} {σ : Representation A H V} [IsSmooth σ]

/-- If only elements of `H` intertwine `σ`, then an `H`-map from `σ` to `c-Ind_H^G σ` is the
identity-coset embedding, up to an endomorphism of `σ`. -/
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

/-- **An element outside `H` that intertwines `σ` gives an endomorphism of `c-Ind_H^G σ`.** It
sends some function supported on `H` to a function that does not vanish at `g`. -/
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

omit [SeparatelyContinuousMul G] in
variable (H) in
/-- If `H` is compact modulo the centre of `G`, then so is it modulo `H ∩ s H s⁻¹`. -/
private theorem compactSpace_quotient_mackeySubgroup (s : G) :
    CompactSpace (H ⧸ (mackeySubgroup s H H).subgroupOf H) := by
  have hle : (Subgroup.center G).subgroupOf H ≤ (mackeySubgroup s H H).subgroupOf H := fun z hz ↦
    Subgroup.mem_subgroupOf.2 <| mem_mackeySubgroup_iff.2 ⟨z.property, by
      have hz' : s * (z : G) = z * s := Subgroup.mem_center_iff.1 hz s
      rw [mul_assoc, ← hz', inv_mul_cancel_left]
      exact z.property⟩
  exact Subgroup.compactSpace_quotient_of_le hle

/-- **Schur's lemma for `c-Ind_H^G σ` forces the intertwining condition.** If every endomorphism of
`c-Ind_H^G σ` is a scalar, then only the elements of `H` intertwine `σ`. -/
theorem intertwiningSet_subset_of_surjective_algebraMap (hH : IsOpen (H : Set G))
    (h : Surjective (algebraMap A (IntertwiningMap σ.compactInduction.toRepresentation
      σ.compactInduction.toRepresentation))) :
    σ.intertwiningSet ⊆ H := fun g hg ↦ by
  classical
  by_contra hgH
  have := compactSpace_quotient_mackeySubgroup H g⁻¹
  obtain ⟨Φ, v, hΦ⟩ := exists_intertwiningMap_compactInduction_of_mem_intertwiningSet hH hg
  obtain ⟨c, rfl⟩ := h Φ
  -- A multiple of a function supported on `H` vanishes at `g`.
  refine hΦ ?_
  rw [IntertwiningMap.algebraMap_apply]
  simp [compactInductionUnit_apply_val_val, show g ∉ H from hgH]

end CommSemiring

section Top

variable {k G V : Type*} [Field k] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommGroup V] [Module k V] {H : Subgroup G} {σ : Representation k H V}

/-- Compact induction from `H = G` preserves irreducibility: `c-Ind_G^G σ` is `σ`. -/
theorem IsIrreducible.compactInduction_of_eq_top [σ.IsIrreducible] [IsSmooth σ] (hH : H = ⊤) :
    IsIrreducible (V := σ.compactInduction.toSubmodule) σ.compactInduction.toRepresentation := by
  classical
  have ho : IsOpen (H : Set G) := by simp [hH]
  have hu : Bijective (compactInductionUnit (τ := σ) ho) := by
    refine ⟨LeftInverse.injective (compactInductionEvalOne_compactInductionUnit ho),
      fun f ↦ ⟨f.val.val 1, Subtype.ext (Subtype.ext (funext fun g ↦ ?_))⟩⟩
    have hg : g ∈ H := hH ▸ Subgroup.mem_top g
    rw [compactInductionUnit_apply_val_val, dite_eq_left hg]
    simpa using (mem_coindV.1 f.val.property ⟨g, hg⟩ 1).symm
  have := Equiv.isIrreducible (W := σ.compactInduction.toSubmodule)
    ((compactInductionUnit ho).ofBijective hu) ‹_›
  exact .of_comp (V := σ.compactInduction.toSubmodule) H.subtype

/-- **The compact induction of a trivial irreducible representation is irreducible only for
`H = G`.** For `H ≠ G`, a trivial representation of `G` is a proper quotient of it. -/
theorem IsIrreducible.compactInduction_iff_eq_top_of_isTrivial [σ.IsIrreducible] [σ.IsTrivial]
    (hH : IsOpen (H : Set G)) :
    IsIrreducible (V := σ.compactInduction.toSubmodule) σ.compactInduction.toRepresentation ↔
      H = ⊤ := by
  classical
  have hσ (h : H) (v : V) : σ h v = v := by simp [IsTrivial.out (ρ := σ) h]
  have : IsSmooth σ := ⟨fun v ↦ by
    rw [show σ.stabilizer v = ⊤ from eq_top_iff.2 fun h _ ↦ mem_stabilizer.2 (hσ h v)]
    exact isOpen_univ⟩
  refine ⟨fun hX ↦ (Subgroup.eq_top_iff' H).2 fun g ↦ ?_, .compactInduction_of_eq_top⟩
  -- The quotient map is Frobenius reciprocity for the identity of `V`.
  let Φ := IntertwiningMap.compactInductionLift (ρ := trivial k G V) (τ := σ)
    ⟨LinearMap.id, fun h ↦ LinearMap.ext fun v ↦ by simp [hσ]⟩ hH
  have hΦ (v : V) : Φ (compactInductionUnit hH v) = v :=
    IntertwiningMap.compactInductionLift_apply_compactInductionUnit _ hH v
  have := ‹σ.IsIrreducible›.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hinj : Injective Φ := (IsIrreducible.injective_or_eq_zero
    (V := σ.compactInduction.toSubmodule) Φ).resolve_right fun h0 ↦
      hv ((hΦ v).symm.trans (DFunLike.congr_fun h0 _))
  -- So `g` fixes the function supported on `H` with constant value `v`.
  have hg : σ.compactInduction.toRepresentation g (compactInductionUnit hH v) =
      compactInductionUnit hH v := hinj (by rw [Φ.isIntertwining]; simp)
  by_contra hgH
  refine hv ?_
  have h1 := congrArg (fun f ↦ f.val.val 1) hg
  simpa [compactInduction_apply_apply, compactInductionUnit_apply_val_val, hgH, hσ,
    H.one_mem] using h1.symm

end Top

section Field

variable {k G V : Type*} [Field k] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommGroup V] [Module k V] {H : Subgroup G} {σ : Representation k H V} [IsSmooth σ]
  [CompactSpace (H ⧸ (Subgroup.center G).subgroupOf H)]

omit [IsSmooth σ] in
/-- **The restriction to `H` of `c-Ind_H^G σ` is semisimple** for an irreducible representation `σ`
of a subgroup `H` that is compact modulo the centre of `G`. If `σ` is not smooth, then
`c-Ind_H^G σ` is zero. -/
theorem IsIrreducible.isSemisimpleRepresentation_compactInduction_comp_subtype [σ.IsIrreducible]
    (hU : HasUnitProOrder k (H ⧸ (Subgroup.center G).subgroupOf H)) :
    IsSemisimpleRepresentation (V := σ.compactInduction.toSubmodule)
      (σ.compactInduction.toRepresentation.comp H.subtype) := by
  rcases eq_bot_or_eq_top σ.smoothVectors with h0 | h1
  · -- The values of a function in `c-Ind_H^G σ` are smooth vectors.
    have : Subsingleton σ.compactInduction.toSubmodule := subsingleton_of_forall_eq 0 fun f ↦
      Subtype.ext <| Subtype.ext <| funext fun x ↦ Subrepresentation.mem_bot.1 <|
        h0 ▸ mem_smoothVectors_iff.2 (isOpen_stabilizer_compactInduction_apply f x)
    have (Y : Subrepresentation (W := σ.compactInduction.toSubmodule)
        (σ.compactInduction.toRepresentation.comp H.subtype)) : Y = ⊤ :=
      Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _)
    exact ⟨fun Y ↦ ⟨⊥, this Y ▸ isCompl_top_bot⟩⟩
  have : IsSmooth σ := ⟨fun v ↦ mem_smoothVectors_iff.1 (h1 ▸ Subrepresentation.mem_top)⟩
  have hC : (Subgroup.center G).subgroupOf H ≤ Subgroup.center H := fun z hz ↦
    Subgroup.mem_center_iff.2 fun h ↦ Subtype.ext (Subgroup.mem_center_iff.1 hz h)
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
    exact (ev.apply_asAlgebraHom r f).trans (by rw [hr, LinearMap.zero_apply]; rfl)
  exact isSemisimpleRepresentation_of_comp_subtype_of_hasUnitProOrder hU

omit [TopologicalSpace G] [SeparatelyContinuousMul G] [IsSmooth σ]
  [CompactSpace (H ⧸ (Subgroup.center G).subgroupOf H)] in
/-- The formal part of the irreducibility criterion. Let `π` be a representation of `G` that is
semisimple over `H`, with `H`-maps `u : σ → π` and `e : π → σ` such that `π` is generated by the
image of `u`, no nonzero subrepresentation lies in the kernel of `e`, and every `H`-map `σ → π`
is `u` up to an endomorphism of `σ`, given by `e`. If `σ` is irreducible, then so is `π`. -/
private theorem isIrreducible_of_forall_eq_apply_apply [σ.IsIrreducible] {W : Type*}
    [AddCommGroup W] [Module k W] [Nontrivial W] {π : Representation k G W}
    [IsSemisimpleRepresentation (π.comp H.subtype)] (e : IntertwiningMap (π.comp H.subtype) σ)
    (u : IntertwiningMap σ (π.comp H.subtype)) (he : ∀ w, (∀ g, e (π g w) = 0) → w = 0)
    (hu : Submodule.span k (Set.range fun p : G × (Set.univ : Set V) ↦ π p.1 (u p.2)) = ⊤)
    (h : ∀ (F : IntertwiningMap σ (π.comp H.subtype)) (v : V), F v = u (e (F v))) :
    π.IsIrreducible := by
  refine ⟨fun Y ↦ or_iff_not_imp_left.2 fun hY ↦ ?_⟩
  -- The restriction of `e` to `Y` is onto `σ`, and splits over `H`.
  let i : IntertwiningMap (Y.toRepresentation.comp H.subtype) (π.comp H.subtype) :=
    Y.subtype.res H.subtype
  have hi (y : Y.toSubmodule) : i y = y := by
    rw [IntertwiningMap.coe_res, Subrepresentation.coe_subtype]
  have h0 : e.comp i ≠ 0 := fun h0 ↦ hY <| eq_bot_iff.2 fun y hy ↦
    Subrepresentation.mem_bot.2 <| he y fun g ↦ by
      simpa [hi] using DFunLike.congr_fun h0 ⟨_, Y.apply_mem_toSubmodule g hy⟩
  have hsurj := (IsIrreducible.surjective_or_eq_zero (e.comp i)).resolve_right h0
  have : IsSemisimpleRepresentation (Y.toRepresentation.comp H.subtype) :=
    i.isSemisimpleRepresentation_of_injective fun y y' hy ↦ Subtype.ext (by rwa [hi, hi] at hy)
  obtain ⟨s, hs⟩ := (e.comp i).exists_comp_eq_id_of_surjective hsurj
  -- The section is `u`, so `Y` contains the generators of `π`.
  have hsv (v : V) : (s v).val = u v := by
    have h1 := h (i.comp s) v
    have h2 : e (i (s v)) = v := DFunLike.congr_fun hs v
    rwa [IntertwiningMap.comp_apply, h2, hi] at h1
  refine Subrepresentation.toSubmodule_injective ?_
  rw [Subrepresentation.toSubmodule_top, eq_top_iff, ← hu, Submodule.span_le]
  rintro _ ⟨⟨g, v, -⟩, rfl⟩
  exact Y.apply_mem_toSubmodule g (hsv v ▸ (s v).property)

/-- **The irreducibility criterion for compact induction.** Let `H` be an open subgroup of `G`,
compact modulo the centre of `G`, and `σ` an irreducible smooth representation of `H`. If only the
elements of `H` intertwine `σ`, then `c-Ind_H^G σ` is irreducible. -/
theorem IsIrreducible.compactInduction_of_intertwiningSet_subset [σ.IsIrreducible]
    (hH : IsOpen (H : Set G)) (hU : HasUnitProOrder k (H ⧸ (Subgroup.center G).subgroupOf H))
    (h : σ.intertwiningSet ⊆ H) :
    IsIrreducible (V := σ.compactInduction.toSubmodule) σ.compactInduction.toRepresentation := by
  have := ‹σ.IsIrreducible›.nontrivial
  have : Nontrivial σ.compactInduction.toSubmodule :=
    (LeftInverse.injective (compactInductionEvalOne_compactInductionUnit hH)).nontrivial
  have := IsIrreducible.isSemisimpleRepresentation_compactInduction_comp_subtype (σ := σ) hU
  refine isIrreducible_of_forall_eq_apply_apply (W := σ.compactInduction.toSubmodule)
    σ.compactInductionEvalOne (compactInductionUnit hH) (fun f hf ↦ ?_)
    (span_range_compactInduction_compactInductionUnit_eq_top hH Submodule.span_univ)
    (IntertwiningMap.eq_compactInductionUnit_of_intertwiningSet_subset hH h)
  refine Subtype.ext (Subtype.ext (funext fun g ↦ ?_))
  simpa [compactInduction_apply_apply] using hf g

/-- **Irreducibility of a compactly induced representation.** Let `G` be a topological group whose
open subgroups have countable index, `H` an open subgroup that is compact modulo the centre of `G`,
and `σ` an irreducible smooth representation of `H` over an uncountable algebraically closed field,
such as `ℂ`. Then `c-Ind_H^G σ` is irreducible exactly when the elements of `G` that intertwine `σ`
are those of `H`. -/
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

section Compact

variable {A G V W : Type*} [CommRing A] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W] {H : Subgroup G}
  {σ : Representation A H V} {π : Representation A G W}
  [CompactSpace (H ⧸ (Subgroup.center G).subgroupOf H)]

/-- The preimage in `G` of a compact subset of `G ⧸ H` is relatively compact modulo the centre, if
`H` is compact modulo the centre. -/
private theorem exists_isCompact_forall_mk_mem [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G]
    {S : Set (G ⧸ H)} (hS : IsCompact S) :
    ∃ C : Set (G ⧸ Subgroup.center G), IsCompact C ∧ ∀ g : G, (g : G ⧸ H) ∈ S → ↑g ∈ C := by
  have hH : IsCompact ((QuotientGroup.mk : G → G ⧸ Subgroup.center G) '' H) := by
    convert isCompact_range (Subgroup.continuous_quotientSubgroupOfToQuotient (Subgroup.center G) H)
    rw [← QuotientGroup.mk_surjective.range_comp,
      Subgroup.quotientSubgroupOfToQuotient_comp_mk, Set.range_comp, Subtype.range_coe]
  obtain ⟨L, hL, hSL⟩ := QuotientGroup.exists_isCompact_subset_image_mk hS
  refine ⟨_, (hL.image QuotientGroup.continuous_mk).mul hH, fun g hg ↦ ?_⟩
  obtain ⟨x, hx, hxg⟩ := hSL hg
  exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨_, QuotientGroup.eq.1 hxg, rfl⟩, by simp [← QuotientGroup.mk_mul]⟩

omit [CompactSpace (H ⧸ (Subgroup.center G).subgroupOf H)] in
/-- The images in `c-Ind_H^G σ` of the vectors of an admissible representation fixed by a compact
open subgroup are supported in one compact set of cosets. -/
private theorem exists_isCompact_forall_mem_invariants [IsAdmissible π]
    (j : IntertwiningMap π σ.compactInduction.toRepresentation) (K : OpenSubgroup G)
    (hK : IsCompact (K : Set G)) :
    ∃ S : Set (G ⧸ H), IsCompact S ∧ ∀ w ∈ invariants (π.comp (K : Subgroup G).subtype), ∀ g : G,
      (j w).val.val g ≠ 0 → ((g⁻¹ : G) : G ⧸ H) ∈ S := by
  obtain ⟨s, hs⟩ := Module.Finite.iff_fg.1 (IsAdmissible.finite_invariants (ρ := π) K hK)
  refine ⟨⋃ w ∈ s, coindSupport (j w).val,
    s.isCompact_biUnion fun w _ ↦ (mem_compactInduction_iff.1 (j w).property).2,
    fun w hw g ↦ not_imp_comm.1 fun hg ↦ ?_⟩
  refine LinearMap.eqOn_span (f := LinearMap.proj g ∘ₗ Submodule.subtype _ ∘ₗ
    Submodule.subtype _ ∘ₗ j.toLinearMap) (g := 0) (fun w hw ↦ ?_) (hs.symm ▸ hw)
  by_contra h
  exact hg (Set.mem_biUnion hw (coindSupport_mk_inv_mem_iff.2 h))

/-- **An admissible representation that embeds into a compactly induced one is compact modulo the
centre.** Let `H` be a subgroup of `G`, compact modulo the centre of `G`, and `π` an admissible
representation of `G` with an injective intertwining map to `c-Ind_H^G σ`. Then the matrix
coefficients of `π` are supported in sets that are relatively compact modulo the centre of `G`. The
compact open subgroups of `G` of pro-order invertible in the coefficients are assumed to form a
neighbourhood basis of `1`. -/
theorem HasCompactMatrixCoefficientsModCenter.of_injective_compactInduction [IsAdmissible π]
    (hG : HasCofinalUnitProOrder A G) (j : IntertwiningMap π σ.compactInduction.toRepresentation)
    (hj : Injective j) : HasCompactMatrixCoefficientsModCenter π where
  isCompact_closure_image_support_matrixCoefficient {l} hl f := by
    have := hG.isTopologicalGroup
    have := hG.locallyCompactSpace
    -- Let `K` be a compact open subgroup that fixes `l`. Then `l` does not see averages over `K`.
    obtain ⟨K, hKc, hK, hKl⟩ := hG.exists_openSubgroup_subset
      ((mem_smoothVectors_iff.1 hl).mem_nhds (Subgroup.one_mem _))
    have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
    let πK := π.comp (K : Subgroup G).subtype
    have hl' (w : W) : l (smoothAverage πK hK w) = l w :=
      map_smoothAverage_of_forall_apply_eq πK hK l fun k ↦ by
        have hk := LinearMap.congr_fun (mem_stabilizer.1 (hKl (inv_mem k.property))) w
        rwa [dual_apply, Module.Dual.transpose_apply, inv_inv] at hk
    obtain ⟨S, hS, hSK⟩ := exists_isCompact_forall_mem_invariants j K hKc
    obtain ⟨C, hC, hSC⟩ := exists_isCompact_forall_mk_mem hS
    obtain ⟨D, hD, hfD⟩ := exists_isCompact_forall_mk_mem
      (mem_compactInduction_iff.1 (j f).property).2
    refine (((hKc.image QuotientGroup.continuous_mk).mul hC).mul hD.inv).closure_of_subset ?_
    rintro _ ⟨x, hx, rfl⟩
    -- If the coefficient does not vanish at `x`, the average of `π(x) f` does not vanish at some
    -- `g`, and `j f` does not vanish at `g k x` for some `k` in `K`.
    have h0 : j (smoothAverage πK hK (π x f)) ≠ 0 := fun h0 ↦ hx <| by
      rw [matrixCoefficient_apply, ← hl', hj (h0.trans (map_zero j).symm), map_zero]
    obtain ⟨g, hg⟩ : ∃ g, (j (smoothAverage πK hK (π x f))).val.val g ≠ 0 := by
      by_contra! h
      exact h0 (Subtype.ext (Subtype.ext (funext h)))
    obtain ⟨k, hk⟩ : ∃ k : K, (j f).val.val (g * k * x) ≠ 0 := by
      by_contra! h
      let ev : W →ₗ[A] V :=
        LinearMap.proj g ∘ₗ Submodule.subtype _ ∘ₗ Submodule.subtype _ ∘ₗ j.toLinearMap
      have hev (k : K) : ev (πK k (π x f)) = 0 := by
        have : ev (πK k (π x f)) = (j (π k (π x f))).val.val g := rfl
        rw [this, j.isIntertwining, j.isIntertwining, compactInduction_apply_apply,
          compactInduction_apply_apply, h k]
      have hev1 : ev (π x f) = 0 := by simpa using hev 1
      exact hg ((map_smoothAverage_of_forall_apply_eq πK hK ev fun k ↦
        (hev k).trans hev1.symm).trans hev1)
    refine ⟨_, ⟨_, ⟨_, K.inv_mem k.property, rfl⟩, _,
      hSC _ (hSK _ (smoothAverage_apply_mem_invariants πK hK _) g hg), rfl⟩, _,
      Set.inv_mem_inv.2 (hfD _ (coindSupport_mk_inv_mem_iff.2 hk)), ?_⟩
    simp only [← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv]
    congr 1
    group

/-- **An admissible compactly induced representation is compact modulo the centre.** The case
`π = c-Ind_H^G σ` of
`Representation.HasCompactMatrixCoefficientsModCenter.of_injective_compactInduction`. -/
theorem hasCompactMatrixCoefficientsModCenter_compactInduction
    [IsAdmissible (V := σ.compactInduction.toSubmodule) σ.compactInduction.toRepresentation]
    (hG : HasCofinalUnitProOrder A G) :
    HasCompactMatrixCoefficientsModCenter (V := σ.compactInduction.toSubmodule)
      σ.compactInduction.toRepresentation :=
  .of_injective_compactInduction (W := σ.compactInduction.toSubmodule) hG
    (IntertwiningMap.id _) injective_id

end Compact

end Representation
