/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.RepresentationTheory.Crystal.Basis.Basic
import Mathlib.RingTheory.Localization.Finiteness
import TauCeti.Algebra.DirectSum.RestrictScalars
import TauCeti.Algebra.Module.GradedModule.Basis
import TauCeti.Algebra.Module.GradedModule.Nakayama.Basic
import TauCeti.Algebra.Module.GradedModule.Quotient
import TauCeti.Algebra.Module.Submodule.RestrictScalars
import TauCeti.LinearAlgebra.Basis.IdealSpan
import TauCeti.LinearAlgebra.Submodule.Independent
import TauCeti.Order.CompactlyGenerated
import TauCeti.RingTheory.Finiteness.Projective

/-!
# Crystal bases as bases of the lattice and of the vector space

Let `O` be a local ring with maximal ideal `𝔪` and fraction field `K`, and let `(L, B)` be a crystal
basis of a `K`-vector space `V` with respect to subspaces `P_μ`. The members of `B` are linearly
independent over `K` (`TauCeti.IsCrystalBasis.linearIndependent`). If the `P_μ` are independent and
finite-dimensional, then `B` is a basis of `L` over `O` and of `V` over `K`, and its members in
`P_μ` form a basis of `P_μ`. No finiteness of `V` is needed, and `O` need not be Noetherian.

The spanning statement is Nakayama's lemma in each weight. The intersection `L ∩ P_μ` is a direct
summand of the free module `L`, hence projective, and it spans a finite-dimensional space, so it is
finitely generated.

## Main results

The `P_μ` are independent in all of these. In the first three items one `P_μ` is finite-dimensional,
and in the others all of them are.

* `TauCeti.IsCrystalBasis.fg_inf`: the weight piece `L ∩ P_μ` is finitely generated.
* `TauCeti.IsCrystalBasis.inf_le_span_of_le_span_sup`: if the span of a set of homogeneous elements
  contains `L ∩ P_μ` modulo `𝔪 L`, then it contains `L ∩ P_μ`.
* `TauCeti.IsCrystalBasis.span_inter_eq`, `TauCeti.IsCrystalBasis.ncard_inter_eq_finrank`: the
  members of `B` in `P_μ` span it, and their number is its dimension.
* `TauCeti.IsCrystalBasis.span_eq_of_le_span_sup`: homogeneous elements of `L` that generate `L`
  modulo `𝔪 L` generate `L`.
* `TauCeti.IsCrystalBasis.span_eq`, `TauCeti.IsCrystalBasis.basis`: `B` generates `L` over `O`, and
  it is a basis of `V` over `K`.
* `TauCeti.IsCrystalBasis.mem_iff_forall_basis_repr_mem`,
  `TauCeti.IsCrystalBasis.mem_smul_iff_forall_basis_repr_mem`: `L` and `𝔪 L` consist of the vectors
  with coordinates in `O` and in `𝔪`.
* `TauCeti.IsCrystalBasis.exists_basis_repr_eq_single_add`: the coordinates of a vector congruent to
  a member of `B` modulo `𝔪 L`.
* `TauCeti.IsCrystalBasis.wt_eq_of_basis_repr_ne_zero`: a vector of `P_ν` involves only members of
  `B` of weight `ν`.

## References

* M. Kashiwara, *On crystal bases*, in: Representations of groups (Banff, 1994), CMS Conf. Proc. 16,
  1995, §4.
-/

public section

open _root_.Module IsLocalRing

namespace TauCeti.IsCrystalBasis

variable {κ X K O V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [CommRing O] [IsLocalRing O] [Algebra O K] [Module O V] [IsScalarTower O K V]
  {F E : κ → End K V} {P : X → Submodule K V} {L : Submodule O V} {B : Set V}

/-! ### Weight decompositions -/

/-- The `P_μ` span `V`. -/
theorem iSup_eq_top (h : IsCrystalBasis F E P L B) : ⨆ μ, P μ = ⊤ := by
  rw [← top_le_iff, ← h.span_eq_top, Submodule.span_le]
  have hle : ⨆ μ, L ⊓ (P μ).restrictScalars O ≤ (⨆ μ, P μ).restrictScalars O :=
    iSup_le fun μ => inf_le_right.trans <|
      (Submodule.restrictScalars_le O).mpr (_root_.le_iSup P μ)
  exact fun x hx => (Submodule.restrictScalars_mem O _ _).mp (hle (h.le_iSup hx))

/-- If the `P_μ` are independent, then `V` is their internal direct sum. -/
theorem isInternal [DecidableEq X] (h : IsCrystalBasis F E P L B) (hP : iSupIndep P) :
    DirectSum.IsInternal P :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hP h.iSup_eq_top

/-- If the `P_μ` are independent, then `L` is the internal direct sum of its intersections with the
`P_μ`. -/
theorem isInternal_comap [DecidableEq X] (h : IsCrystalBasis F E P L B) (hP : iSupIndep P) :
    DirectSum.IsInternal fun μ => ((P μ).restrictScalars O).comap L.subtype := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    ((Submodule.iSupIndep_restrictScalars_iff O).mpr hP).comap_subtype ?_
  rw [← top_le_iff, ← Submodule.map_le_map_iff_of_injective L.injective_subtype,
    Submodule.map_subtype_top, Submodule.map_iSup]
  simpa only [Submodule.map_comap_subtype] using h.le_iSup

/-- If the `P_μ` are independent and `P_μ` is finite-dimensional, then `L ∩ P_μ` is finitely
generated. -/
theorem fg_inf (h : IsCrystalBasis F E P L B) (hP : iSupIndep P) (μ : X)
    [FiniteDimensional K (P μ)] : (L ⊓ (P μ).restrictScalars O).FG := by
  classical
  have := h.isFractionRing
  have := h.free
  -- `L ∩ P_μ` is a direct summand of a free module, and it spans a subspace of `P_μ`.
  have hproj : Module.Projective O (((P μ).restrictScalars O).comap L.subtype) :=
    (Module.Projective.directSum_iff (M := fun μ => ((P μ).restrictScalars O).comap L.subtype)).mp
      (.of_equiv (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) (h.isInternal_comap hP)).symm)
      μ
  let e := Submodule.equivSubtypeMap L (((P μ).restrictScalars O).comap L.subtype)
  rw [← Submodule.map_comap_subtype]
  have : Module.Projective O ((((P μ).restrictScalars O).comap L.subtype).map L.subtype) :=
    .of_equiv e
  refine Module.Finite.iff_fg.mp
    (Submodule.finite_of_projective_of_fg_span (K := K) _ (nonZeroDivisors O) ?_)
  refine (Submodule.fg_iff_finiteDimensional _).mpr
    (Submodule.finiteDimensional_of_le (S₂ := P μ) (Submodule.span_le.mpr ?_))
  rw [Submodule.map_comap_subtype]
  exact fun x hx => (Submodule.restrictScalars_mem O _ _).mp hx.right

/-- **Nakayama's lemma for crystal lattices, in one weight.** Let the `P_μ` be independent.
Let `A` be a set of members of the `P_ν`, and let `P_μ` be finite-dimensional. If the `O`-span of
`A` together with `𝔪 L` contains `L ∩ P_μ`, then the `O`-span of `A` contains `L ∩ P_μ`. -/
theorem inf_le_span_of_le_span_sup (h : IsCrystalBasis F E P L B) (hP : iSupIndep P) {A : Set V}
    (hAP : ∀ a ∈ A, ∃ μ, a ∈ P μ) (μ : X) [FiniteDimensional K (P μ)]
    (hle : L ⊓ (P μ).restrictScalars O ≤ Submodule.span O A ⊔ maximalIdeal O • L) :
    L ⊓ (P μ).restrictScalars O ≤ Submodule.span O A := by
  classical
  obtain ⟨G, hG⟩ : ∃ G : InternalGrading O V X, G.piece = fun μ => (P μ).restrictScalars O :=
    ⟨⟨_, DirectSum.IsInternal.restrictScalars (R := O) P (h.isInternal hP)⟩, rfl⟩
  -- `L` is homogeneous, as it is the span of its intersections with the `P_μ`.
  have hL : Submodule.span O (⋃ μ, (L ⊓ (P μ).restrictScalars O : Set V)) = L := by
    simpa only [Submodule.iSup_eq_span, Submodule.coe_inf] using
      le_antisymm (iSup_le fun μ => inf_le_left) h.le_iSup
  have hLG := G.isHomogeneous_span (⋃ μ, (L ⊓ (P μ).restrictScalars O : Set V)) fun x hx =>
    (Set.mem_iUnion.mp hx).imp fun μ hμ => by simpa [hG] using hμ.right
  rw [hL] at hLG
  have hAG := G.isHomogeneous_span (R := O) A fun a ha => by simpa [hG] using hAP a ha
  have hle' := Submodule.IsHomogeneous.inf_piece_le_of_le_sup_smul (i := μ) hAG hLG
    (by simpa only [hG] using h.fg_inf hP μ) (ringJacobson_eq_maximalIdeal O).ge
    (by simpa only [hG] using hle)
  simpa only [hG] using hle'

/-- **Nakayama's lemma for crystal lattices.** If the `P_μ` are independent and finite-dimensional,
then a set of members of the `P_μ` that generates `L` modulo `𝔪 L` generates `L`. -/
theorem span_eq_of_le_span_sup (h : IsCrystalBasis F E P L B) (hP : iSupIndep P)
    [∀ μ, FiniteDimensional K (P μ)] {A : Set V} (hA : A ⊆ L) (hAP : ∀ a ∈ A, ∃ μ, a ∈ P μ)
    (hle : L ≤ Submodule.span O A ⊔ maximalIdeal O • L) : Submodule.span O A = L :=
  le_antisymm (Submodule.span_le.mpr hA)
    (h.le_iSup.trans <| iSup_le fun μ =>
      h.inf_le_span_of_le_span_sup hP hAP μ (inf_le_left.trans hle))

/-- If the `P_μ` are independent and `P_μ` is finite-dimensional, then the members of `B` in `P_μ`
span `P_μ` over `K`. -/
theorem span_inter_eq (h : IsCrystalBasis F E P L B) (hP : iSupIndep P) (μ : X)
    [FiniteDimensional K (P μ)] : Submodule.span K (B ∩ P μ) = P μ := by
  have := h.isFractionRing
  -- The span of `B` contains `P_μ`, since every vector has a nonzero multiple in `L`.
  have hle : P μ ≤ Submodule.span K B := fun x hx => by
    obtain ⟨t, ht⟩ := multiple_mem_span_of_mem_localization_span (nonZeroDivisors O) K (L : Set V) x
      (h.span_eq_top ▸ Submodule.mem_top)
    rw [Submodule.span_eq, Submonoid.smul_def] at ht
    have htB := Submodule.span_subset_span O K B (h.inf_le_span_of_le_span_sup hP
      h.exists_mem μ (inf_le_left.trans h.le_span_sup) ⟨ht, ((P μ).restrictScalars O).smul_mem _
        ((Submodule.restrictScalars_mem O _ _).mpr hx)⟩)
    rw [← algebraMap_smul K (t : O) x] at htB
    exact (Submodule.smul_mem_iff _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      t.property)).mp htB
  -- Independence of the `P_ν` cuts out the members in `P_μ`.
  have hB : Submodule.span K B = ⨆ ν, Submodule.span K (B ∩ P ν) := by
    rw [← Submodule.span_iUnion, ← Set.inter_iUnion, Set.inter_eq_left.mpr]
    exact fun b hb => Set.mem_iUnion.mpr (h.exists_mem b hb)
  have hcut := hP.iSup₂_inf_iSup_eq_iSup₂ (B := fun ν => Submodule.span K (B ∩ P ν))
    (fun ν => Submodule.span_le.mpr Set.inter_subset_right) (· = μ)
  rwa [iSup_iSup_eq_left, iSup_iSup_eq_left, ← hB, inf_eq_left.mpr hle, eq_comm] at hcut

/-- **The character of a crystal basis**: if the `P_μ` are independent and `P_μ` is
finite-dimensional, then the number of members of `B` in `P_μ` is the dimension of `P_μ`. -/
theorem ncard_inter_eq_finrank (h : IsCrystalBasis F E P L B) (hP : iSupIndep P) (μ : X)
    [FiniteDimensional K (P μ)] : (B ∩ P μ).ncard = finrank K (P μ) := by
  have hB : LinearIndepOn K id B := by simpa using h.linearIndependent.linearIndepOn_id
  rw [← finrank_span_set_eq_ncard (hB.mono Set.inter_subset_left), h.span_inter_eq hP μ]

/-! ### The basis of `V` -/

/-- If the `P_μ` are independent and finite-dimensional, then `B` generates `L` over `O`. -/
theorem span_eq (h : IsCrystalBasis F E P L B) (hP : iSupIndep P)
    [∀ μ, FiniteDimensional K (P μ)] : Submodule.span O B = L :=
  h.span_eq_of_le_span_sup hP h.subset h.exists_mem h.le_span_sup

/-- A crystal basis as a `K`-basis of `V`, when the `P_μ` are independent and finite-dimensional. -/
noncomputable def basis (h : IsCrystalBasis F E P L B) (hP : iSupIndep P)
    [∀ μ, FiniteDimensional K (P μ)] : Basis B K V :=
  .mk h.linearIndependent <| by
    rw [Subtype.range_coe, ← h.span_eq_top, Submodule.span_le, ← h.span_eq hP]
    exact Submodule.span_subset_span O K B

@[simp]
theorem basis_apply (h : IsCrystalBasis F E P L B) (hP : iSupIndep P)
    [∀ μ, FiniteDimensional K (P μ)] (b : B) : h.basis hP b = b :=
  Basis.mk_apply _ _ b

/-- The coordinates of a member of a crystal basis. -/
@[simp]
theorem basis_repr_self (h : IsCrystalBasis F E P L B) (hP : iSupIndep P)
    [∀ μ, FiniteDimensional K (P μ)] (b : B) :
    (h.basis hP).repr (b : V) = Finsupp.single b 1 := by
  rw [← h.basis_apply hP b, Basis.repr_self]

/-- The `O`-span of `TauCeti.IsCrystalBasis.basis` is `L`. -/
@[simp low]
theorem span_range_basis (h : IsCrystalBasis F E P L B) (hP : iSupIndep P)
    [∀ μ, FiniteDimensional K (P μ)] : Submodule.span O (Set.range (h.basis hP)) = L := by
  rw [show ⇑(h.basis hP) = ((↑) : B → V) from funext (h.basis_apply hP), Subtype.range_coe,
    h.span_eq hP]

/-- A vector lies in `L` if and only if its coordinates with respect to the crystal basis lie in
`O`. -/
theorem mem_iff_forall_basis_repr_mem (h : IsCrystalBasis F E P L B) (hP : iSupIndep P)
    [∀ μ, FiniteDimensional K (P μ)] {x : V} :
    x ∈ L ↔ ∀ b, (h.basis hP).repr x b ∈ Set.range (algebraMap O K) := by
  have := h.isFractionRing
  have := h.isDomain
  rw [← (h.basis hP).mem_span_iff_repr_mem O, h.span_range_basis hP]

/-- A vector lies in `𝔪 L` if and only if its coordinates with respect to the crystal basis lie in
`𝔪`. -/
theorem mem_smul_iff_forall_basis_repr_mem (h : IsCrystalBasis F E P L B) (hP : iSupIndep P)
    [∀ μ, FiniteDimensional K (P μ)] {x : V} : x ∈ maximalIdeal O • L ↔
      ∀ b, (h.basis hP).repr x b ∈ algebraMap O K '' maximalIdeal O := by
  have := h.isFractionRing
  have := h.isDomain
  simpa only [h.span_range_basis hP] using
    (h.basis hP).mem_smul_span_iff_repr_mem (maximalIdeal O) x

/-- If `x` is congruent to the member `c` of `B` modulo `𝔪 L`, then the coordinates of `x` are those
of `c` modulo `𝔪`. -/
theorem exists_basis_repr_eq_single_add (h : IsCrystalBasis F E P L B) (hP : iSupIndep P)
    [∀ μ, FiniteDimensional K (P μ)] {x : V} {c : B}
    (hx : x - c ∈ maximalIdeal O • L) (b : B) : ∃ a ∈ maximalIdeal O,
      (h.basis hP).repr x b = Finsupp.single c (1 : K) b + algebraMap O K a := by
  obtain ⟨a, ha, hxa⟩ := (h.mem_smul_iff_forall_basis_repr_mem hP).mp hx b
  refine ⟨a, ha, ?_⟩
  rw [hxa, map_sub, sub_apply, basis_repr_self, add_sub_cancel]

/-- A member of `P_ν` has nonzero coordinates only at members of `B` of weight `ν`. -/
theorem wt_eq_of_basis_repr_ne_zero (h : IsCrystalBasis F E P L B) (hP : iSupIndep P)
    [∀ μ, FiniteDimensional K (P μ)] {wt : B → X} (hwt : ∀ b : B, (b : V) ∈ P (wt b)) {ν : X}
    {x : V} (hx : x ∈ P ν) {b : B} (hb : (h.basis hP).repr x b ≠ 0) : wt b = ν := by
  classical
  let _ : DirectSum.Decomposition P := (h.isInternal hP).chooseDecomposition
  by_contra hne
  have hz := (h.basis hP).repr_decompose_apply_of_mem
    (fun b => (h.basis_apply hP b).symm ▸ hwt b) x b
  rw [DirectSum.decompose_of_mem_ne _ hx (Ne.symm hne)] at hz
  exact hb (by simpa using hz.symm)

end TauCeti.IsCrystalBasis
