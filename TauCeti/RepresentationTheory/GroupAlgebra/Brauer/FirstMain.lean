/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Induction
public import TauCeti.RepresentationTheory.GroupAlgebra.Brauer.Trace

/-!
# Brauer's first main theorem

Let `k` be a field of characteristic `p`, `G` a finite group and `D` a subgroup. Block induction
`b ↦ b^G` sends each block of `k[N_G(D)]` with defect group `D` that has a central character `φ`,
`φ(e_b) = 1` (automatic over an algebraically closed field), to a block of `k[G]` with defect
group `D`, and it is injective on these blocks. Over an algebraically closed field this gives
Brauer's first main theorem: `B ↦ Br_D(e_B)` is a bijection from the blocks of `k[G]` with defect
group `D` onto the blocks of `k[N_G(D)]` with defect group `D`, inverse to block induction.
More generally, for `N_G(D) ≤ H ≤ G`, block induction is a bijection from the blocks of `k[H]` with
defect group `D` onto the blocks of `k[G]` with defect group `D`.

Both halves rest on one comparison, for a block `b` of `k[H]` with defect group `D` and
`N_G(D) ≤ H`. Write `e_b = Tr_D^H(a)` and `w = Tr_D^G(a) ∈ Z(k[G])`: the Brauer projections of
both traces are that of `Tr_D^{N_G(D)}(a)`, so the coefficients of `w` and `e_b` on `C_G(D)` agree,
and every block `b'` of `k[H]` with defect group `D` has `λ_{b'}(w_H) = λ_{b'}(e_b)`. With
`b' = b` this gives `λ_B(w) = λ_b(e_b) = 1` for `B = b^G`, so `e_B` is a multiple of `w`, a trace
from `D`. If also `b'^G = B`, it gives `λ_{b'}(e_b) = λ_B(w) = 1`, so `b' = b`. For
`H = N_G(D)`, surjectivity, and the identification of the inverse with `Br_D`, come from Brauer's
formula `Br_D(e_B) = ∑_{b^G = B} e_b`. For general `H`, surjectivity comes from the case
`H = N_G(D)`: the Brauer correspondent `c` of `B` induces a block `b = c^H` with `b^G = B`, whose
defect groups contain `D` and lie in those of `B`.

## Main results

* `TauCeti.IsInducedBlock.isDefectGroup_of_normalizer_le`: if `N_G(D) ≤ H`, `b` is a block of
  `k[H]` with defect group `D` and `b^G = B`, then `D` is a defect group of `B`;
  `TauCeti.IsInducedBlock.isDefectGroup_of_normalizer` is the case `H = N_G(D)`.
* `TauCeti.IsBlockIdempotent.exists_isInducedBlock_isDefectGroup_of_normalizer_le`: such a `b`
  with a central character induces a block, which has defect group `D`.
* `TauCeti.IsInducedBlock.eq_of_isDefectGroup_of_normalizer_le`: block induction is injective on
  blocks of `k[H]` with defect group `D`.
* `TauCeti.IsBlockIdempotent.exists_isInducedBlock_brauerCorrespondent_eq`: over an algebraically
  closed field, for a block `B` with defect group `D`, `Br_D(e_B)` is the block idempotent of a
  block of `k[N_G(D)]` with defect group `D` inducing `B`;
  `TauCeti.IsBlockIdempotent.isInducedBlock_iff_brauerCorrespondent_eq` characterizes it.
* `TauCeti.brauerCorrespondence`: Brauer's first main theorem, the bijection `B ↦ Br_D(e_B)`,
  with `TauCeti.coe_brauerCorrespondence_apply`, `TauCeti.brauerCorrespondence_apply_eq_iff`,
  `TauCeti.brauerCorrespondence_apply_eq_iff_brauerCorrespondent_mul_ne_zero` and
  `TauCeti.brauerCorrespondence_symm_apply_eq_iff`.
* `TauCeti.blockInductionEquiv`: over an algebraically closed field, for `N_G(D) ≤ H ≤ G`, block
  induction is a bijection between the blocks of `k[H]` and of `k[G]` with defect group `D`
  (Sambale, Theorem 1.12, p. 16), with `TauCeti.blockInductionEquiv_apply_eq_iff` and
  `TauCeti.blockInductionEquiv_refl`;
  `TauCeti.IsBlockIdempotent.exists_isInducedBlock_isDefectGroup_subgroupOf` is its surjectivity.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Theorem 12.6.4, p. 250.
* A. Martínez, *Modular representation theory of finite groups*, Theorem 4.10, p. 27.
* B. Sambale, *Blocks of Finite Groups and Their Invariants*, Lecture Notes in Mathematics 2127,
  Theorem 1.12, p. 16.
-/

public section

namespace TauCeti

open MonoidAlgebra

section FirstMain

variable {k G : Type*} [Field k] [Group G] [Finite G] {p : ℕ} [Fact p.Prime] [CharP k p]
  {D : Subgroup G}

/-- **A trace from `D` that block characters cannot tell from `e_b`.** Let `k` be a field of
characteristic `p`, `N_G(D) ≤ H ≤ G` and `b` a block of `k[H]` with defect group `D`. There are
`a ∈ k[G]^D` and a central `w = Tr_D^G(a) ∈ Z(k[G])` such that every character `φ` with
`φ(e_{b'}) = 1` for a block `b'` of `k[H]` with defect group `D` satisfies `φ(w_H) = φ(e_b)`. -/
private theorem IsBlockIdempotent.exists_relTrace_apply_centerComapDomain_of_normalizer_le
    {H : Subgroup G} (hNH : Subgroup.normalizer (D : Set G) ≤ H)
    {b : Subalgebra.center k (MonoidAlgebra k H)} (hb : IsBlockIdempotent b)
    (hD : IsDefectGroup k p (b : MonoidAlgebra k H) (D.subgroupOf H)) :
    ∃ (a : conjInvariants k D) (w : Subalgebra.center k (MonoidAlgebra k G)),
      (w : MonoidAlgebra k G) = relTrace k D ⊤ a ∧
      ∀ {b' : Subalgebra.center k (MonoidAlgebra k H)}, IsBlockIdempotent b' →
        ∀ {φ : Subalgebra.center k (MonoidAlgebra k H) →ₐ[k] k}, φ b' = 1 →
          IsDefectGroup k p (b' : MonoidAlgebra k H) (D.subgroupOf H) →
          φ (centerComapDomain H.subtype H.subtype_injective w) = φ b := by
  classical
  have hDH : D ≤ H := Subgroup.le_normalizer.trans hNH
  have hDp : IsPGroup p D := hD.isPGroup.of_equiv (Subgroup.subgroupOfEquivOfLe hDH)
  -- `e_b = Tr_{D ∩ H}^H(a)` in `k[H]`; let `w = Tr_D^G(a)` in `k[G]`, a central element.
  obtain ⟨a, ha⟩ := ((hb.isDefectGroup_iff_minimal (p := p)).1 hD).prop
  let a' : conjInvariants k D := ⟨mapDomainRingHom k H.subtype a,
    mapDomainRingHom_subtype_mem_conjInvariants hDH a.property⟩
  let w : Subalgebra.center k (MonoidAlgebra k G) :=
    ⟨relTrace k D ⊤ a', conjInvariants_top (R := k) (G := G) ▸ (relTrace k D ⊤ a').property⟩
  have hw_coe : (w : MonoidAlgebra k G) = relTrace k D ⊤ a' := rfl
  -- `Br_D(w) = Br_D(e_b)`: both traces, from `D` to `G` and from `D` to `H`, have the Brauer
  -- projection of the trace from `D` to `N_G(D) = H ∩ N_G(D)`.
  have hBr : brauerProjection D (w : MonoidAlgebra k G) =
      brauerProjection D (mapDomainRingHom k H.subtype (b : MonoidAlgebra k H)) := by
    rw [hw_coe, ← ha, mapDomainRingHom_subtype_relTrace_top hDH,
      brauerProjection_relTrace_top_eq_normalizer hDp a',
      brauerProjection_relTrace_eq_inf_normalizer hDp hDH,
      coe_relTrace_of_eq (inf_eq_right.2 hNH)]
  refine ⟨a', w, hw_coe, fun {b'} hb' {φ} hφ hD' => ?_⟩
  -- A character of a block with defect group `D` only sees the coefficients on `C_H(D)`.
  rw [← sub_eq_zero, ← map_sub]
  refine hb'.apply_eq_zero_of_brauerProjection_eq_zero hφ hD' ?_
  rw [brauerProjection_eq_zero_iff]
  intro c hc
  have hc' : (c : G) ∈ Subgroup.centralizer (D : Set G) := by
    have := Subgroup.map_centralizer_le_centralizer_image _ H.subtype ⟨c, hc, rfl⟩
    rwa [← Subgroup.coe_map, Subgroup.map_subgroupOf_eq_of_le hDH] at this
  have := congrArg (fun y ↦ y.coeff ⟨c, hc'⟩) hBr
  simp only [coeff_brauerProjection] at this
  simp [coe_centerComapDomain, coeff_comapDomainLinearMap, this]

/-- **Block induction from a subgroup containing the normalizer keeps the defect group**, a step
of Brauer's first main theorem (Webb, Theorem 12.6.4, p. 250; Martínez, Theorem 4.10, p. 27). Let
`k` be a field of characteristic `p`, `D` a subgroup of `G`, `N_G(D) ≤ H ≤ G` and `b` a block of
`k[H]` with defect group `D`. If `b^G = B`, then `D` is a defect group of `B`. -/
theorem IsInducedBlock.isDefectGroup_of_normalizer_le {H : Subgroup G}
    (hNH : Subgroup.normalizer (D : Set G) ≤ H) {b : Subalgebra.center k (MonoidAlgebra k H)}
    {B : Subalgebra.center k (MonoidAlgebra k G)}
    (h : IsInducedBlock k H.subtype H.subtype_injective b B)
    (hD : IsDefectGroup k p (b : MonoidAlgebra k H) (D.subgroupOf H)) :
    IsDefectGroup k p (B : MonoidAlgebra k G) D := by
  classical
  have hDH : D ≤ H := Subgroup.le_normalizer.trans hNH
  have hb := h.isBlockIdempotent_left
  have hB := h.isBlockIdempotent_right
  obtain ⟨φ, ψ, hφ, hψ, hrel⟩ := h.exists_algHom
  obtain ⟨a', w, hw_coe, hw⟩ := hb.exists_relTrace_apply_centerComapDomain_of_normalizer_le hNH hD
  -- So `λ_B(w) = λ_b(w_H) = λ_b(e_b) = 1`.
  have hψw : ψ w = 1 := by rw [hrel, hw hb hφ hD, hφ]
  -- `e_B` is a multiple of `w` in the local ring `Z(k[G]) e_B`, so lies in `Tr_D^G(k[G]^D)`.
  obtain ⟨z, hz⟩ := hB.exists_mul_mul_eq_of_apply_ne_zero hψ (hψw ▸ one_ne_zero)
  have hmem : (⟨B, center_le_conjInvariants ⊤ B.property⟩ : conjInvariants k (⊤ : Subgroup G)) ∈
      relTraceIdeal k (le_top : D ≤ ⊤) := by
    let ι := Subalgebra.inclusion (center_le_conjInvariants (R := k) (G := G) ⊤)
    have hι (c : Subalgebra.center k (MonoidAlgebra k G)) :
        ι c = ⟨c, center_le_conjInvariants ⊤ c.property⟩ :=
      Subtype.ext (Subalgebra.coe_inclusion _ c)
    have hw' : ι w = relTrace k D ⊤ a' := Subtype.ext (by rw [Subalgebra.coe_inclusion, hw_coe])
    rw [← hι, ← hz, mul_assoc, map_mul, hw']
    exact Ideal.mul_mem_right _ _ (relTrace_mem_relTraceIdeal le_top a')
  -- A defect group of `e_B` contains `D` (block induction) and lies in a conjugate of `D`, so is
  -- `D` itself.
  obtain ⟨E, hE, hDE⟩ := h.exists_isDefectGroup_le hD
  rw [Subgroup.map_subgroupOf_eq_of_le hDH] at hDE
  rwa [eq_of_le_of_mem_relTraceIdeal hmem hE.isPGroup hE.brauerProjection_ne_zero hDE] at hE

/-- **Block induction from a subgroup containing the normalizer is injective on blocks with
defect group `D`**, a step of Brauer's first main theorem (Webb, Theorem 12.6.4, p. 250; Martínez,
Theorem 4.10, p. 27). Let `k` be a field of characteristic `p`, `N_G(D) ≤ H ≤ G` and `b`, `b'`
blocks of `k[H]` with defect group `D`. If `b^G = b'^G`, then `b = b'`. -/
theorem IsInducedBlock.eq_of_isDefectGroup_of_normalizer_le {H : Subgroup G}
    (hNH : Subgroup.normalizer (D : Set G) ≤ H) {b b' : Subalgebra.center k (MonoidAlgebra k H)}
    {B : Subalgebra.center k (MonoidAlgebra k G)}
    (h : IsInducedBlock k H.subtype H.subtype_injective b B)
    (h' : IsInducedBlock k H.subtype H.subtype_injective b' B)
    (hD : IsDefectGroup k p (b : MonoidAlgebra k H) (D.subgroupOf H))
    (hD' : IsDefectGroup k p (b' : MonoidAlgebra k H) (D.subgroupOf H)) :
    b = b' := by
  have hb := h.isBlockIdempotent_left
  have hb' := h'.isBlockIdempotent_left
  obtain ⟨φ, ψ, hφ, hψ, hrel⟩ := h.exists_algHom
  obtain ⟨φ', -, hφ', -, -⟩ := h'.exists_algHom
  obtain ⟨-, w, -, hw⟩ := hb.exists_relTrace_apply_centerComapDomain_of_normalizer_le hNH hD
  refine hb.eq_of_apply_eq_one φ' hb' ?_ hφ'
  rw [← hw hb' hφ' hD', ← h'.apply_eq hφ' hψ, hrel, hw hb hφ hD, hφ]

/-- **Blocks with defect group `D` of a subgroup containing the normalizer induce blocks with
defect group `D`.** Let `k` be a field of characteristic `p`, `N_G(D) ≤ H ≤ G` and `b` a block of
`k[H]` with defect group `D` and a character `φ : Z(k[H]) → k`, `φ(e_b) = 1` (automatic over an
algebraically closed field). Then `b^G` is defined, and `D` is a defect group of `b^G`. -/
theorem IsBlockIdempotent.exists_isInducedBlock_isDefectGroup_of_normalizer_le {H : Subgroup G}
    (hNH : Subgroup.normalizer (D : Set G) ≤ H) {b : Subalgebra.center k (MonoidAlgebra k H)}
    (hb : IsBlockIdempotent b) {φ : Subalgebra.center k (MonoidAlgebra k H) →ₐ[k] k}
    (hφ : φ b = 1) (hD : IsDefectGroup k p (b : MonoidAlgebra k H) (D.subgroupOf H)) :
    ∃ B, IsInducedBlock k H.subtype H.subtype_injective b B ∧
      IsDefectGroup k p (B : MonoidAlgebra k G) D := by
  have hC : Subgroup.centralizer
      (((D.subgroupOf H).map H.subtype : Subgroup G) : Set G) ≤ H.subtype.range := by
    rw [Subgroup.map_subgroupOf_eq_of_le (Subgroup.le_normalizer.trans hNH),
      Subgroup.range_subtype]
    exact (Subgroup.centralizer_le_normalizer _).trans hNH
  obtain ⟨B, hB⟩ := hb.exists_isInducedBlock hφ hD hC
  exact ⟨B, hB, hB.isDefectGroup_of_normalizer_le hNH hD⟩

/-- **Block induction from the normalizer keeps the defect group**, a step of Brauer's first main
theorem (Webb, Theorem 12.6.4, p. 250; Martínez, Theorem 4.10, p. 27). Let `k` be a field of
characteristic `p`, `D` a subgroup of `G` and `b` a block of `k[N_G(D)]` with defect group `D`.
If `b^G = B`, then `D` is a defect group of `B`. -/
theorem IsInducedBlock.isDefectGroup_of_normalizer
    {b : Subalgebra.center k (MonoidAlgebra k (Subgroup.normalizer (D : Set G)))}
    {B : Subalgebra.center k (MonoidAlgebra k G)}
    (h : IsInducedBlock k (Subgroup.normalizer (D : Set G)).subtype
      (Subgroup.normalizer (D : Set G)).subtype_injective b B)
    (hD : IsDefectGroup k p (b : MonoidAlgebra k (Subgroup.normalizer (D : Set G)))
      (D.subgroupOf (Subgroup.normalizer (D : Set G)))) :
    IsDefectGroup k p (B : MonoidAlgebra k G) D :=
  h.isDefectGroup_of_normalizer_le le_rfl hD

/-- **Block induction from the normalizer is injective on blocks with defect group `D`**, a step
of Brauer's first main theorem (Webb, Theorem 12.6.4, p. 250; Martínez, Theorem 4.10, p. 27). Let
`k` be a field of characteristic `p` and `b`, `b'` blocks of `k[N_G(D)]` with defect group `D`. If
`b^G = b'^G`, then `b = b'`. -/
theorem IsInducedBlock.eq_of_isDefectGroup_normalizer
    {b b' : Subalgebra.center k (MonoidAlgebra k (Subgroup.normalizer (D : Set G)))}
    {B : Subalgebra.center k (MonoidAlgebra k G)}
    (h : IsInducedBlock k (Subgroup.normalizer (D : Set G)).subtype
      (Subgroup.normalizer (D : Set G)).subtype_injective b B)
    (h' : IsInducedBlock k (Subgroup.normalizer (D : Set G)).subtype
      (Subgroup.normalizer (D : Set G)).subtype_injective b' B)
    (hD : IsDefectGroup k p (b : MonoidAlgebra k (Subgroup.normalizer (D : Set G)))
      (D.subgroupOf (Subgroup.normalizer (D : Set G))))
    (hD' : IsDefectGroup k p (b' : MonoidAlgebra k (Subgroup.normalizer (D : Set G)))
      (D.subgroupOf (Subgroup.normalizer (D : Set G)))) :
    b = b' :=
  h.eq_of_isDefectGroup_of_normalizer_le le_rfl h' hD hD'

/-- **Blocks of the normalizer with defect group `D` induce blocks with defect group `D`.** Let
`k` be a field of characteristic `p` and `b` a block of `k[N_G(D)]` with defect group `D` and a
character `φ : Z(k[N_G(D)]) → k`, `φ(e_b) = 1` (automatic over an algebraically closed field).
Then `b^G` is defined, and `D` is a defect group of `b^G`. -/
theorem IsBlockIdempotent.exists_isInducedBlock_isDefectGroup_of_normalizer
    {b : Subalgebra.center k (MonoidAlgebra k (Subgroup.normalizer (D : Set G)))}
    (hb : IsBlockIdempotent b)
    {φ : Subalgebra.center k (MonoidAlgebra k (Subgroup.normalizer (D : Set G))) →ₐ[k] k}
    (hφ : φ b = 1)
    (hD : IsDefectGroup k p (b : MonoidAlgebra k (Subgroup.normalizer (D : Set G)))
      (D.subgroupOf (Subgroup.normalizer (D : Set G)))) :
    ∃ B, IsInducedBlock k (Subgroup.normalizer (D : Set G)).subtype
      (Subgroup.normalizer (D : Set G)).subtype_injective b B ∧
      IsDefectGroup k p (B : MonoidAlgebra k G) D :=
  hb.exists_isInducedBlock_isDefectGroup_of_normalizer_le le_rfl hφ hD

/-- **The Brauer correspondent is a block with defect group `D`** (Webb, Theorem 12.6.4, p. 250;
Martínez, Theorem 4.10, p. 27). Over an algebraically closed field `k` of characteristic `p`, let
`B` be a block of `k[G]` with defect group `D`. Then `Br_D(e_B)` is the block idempotent `e_b` of
a block `b` of `k[N_G(D)]` with defect group `D` and `b^G = B`. Such a `b` is unique
(`TauCeti.IsBlockIdempotent.isInducedBlock_iff_brauerCorrespondent_eq`). -/
theorem IsBlockIdempotent.exists_isInducedBlock_brauerCorrespondent_eq [IsAlgClosed k]
    {B : Subalgebra.center k (MonoidAlgebra k G)} (hB : IsBlockIdempotent B)
    (hD : IsDefectGroup k p (B : MonoidAlgebra k G) D) :
    ∃ b : Subalgebra.center k (MonoidAlgebra k (Subgroup.normalizer (D : Set G))),
      IsInducedBlock k (Subgroup.normalizer (D : Set G)).subtype
        (Subgroup.normalizer (D : Set G)).subtype_injective b B ∧
      IsDefectGroup k p (b : MonoidAlgebra k (Subgroup.normalizer (D : Set G)))
        (D.subgroupOf (Subgroup.normalizer (D : Set G))) ∧
      brauerCorrespondent (Subgroup.centralizer_le_normalizer (D : Set G)) (B : MonoidAlgebra k G) =
        b := by
  classical
  obtain ⟨n, e, he, hbl⟩ :=
    exists_completeOrthogonalIdempotents_isBlockIdempotent k (Subgroup.normalizer (D : Set G))
  have hsum := hB.brauerCorrespondent_eq_sum hD.isPGroup he hbl
    fun i ↦ ⟨(hbl i).centralCharacter, (hbl i).centralCharacter_self⟩
  have hDb (i : Fin n) (hi : IsInducedBlock k (Subgroup.normalizer (D : Set G)).subtype
      (Subgroup.normalizer (D : Set G)).subtype_injective (e i) B) :=
    hi.isDefectGroup_subgroupOf Subgroup.le_normalizer le_rfl hD
  -- The sum is nonzero, so some `e_i` induces `B`.
  obtain ⟨i, hi⟩ : ∃ i, IsInducedBlock k (Subgroup.normalizer (D : Set G)).subtype
      (Subgroup.normalizer (D : Set G)).subtype_injective (e i) B := by
    by_contra h
    rw [not_exists] at h
    refine hD.brauerCorrespondent_ne_zero (Subgroup.centralizer_le_normalizer (D : Set G)) ?_
    rw [hsum]
    exact Finset.sum_eq_zero fun j hj ↦ absurd (Finset.mem_filter.1 hj).2 (h j)
  refine ⟨e i, hi, hDb i hi, ?_⟩
  -- Every other term induces `B` too, so equals `e_i`, against orthogonality.
  rw [hsum, Finset.sum_eq_single_of_mem i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)]
  intro j hj hji
  have hj' := (Finset.mem_filter.1 hj).2
  have heq := hj'.eq_of_isDefectGroup_normalizer hi (hDb j hj') (hDb i hi)
  have h0 : e j * e i = 0 := he.ortho hji
  rw [heq, (hbl i).isIdempotentElem.eq] at h0
  exact absurd h0 (hbl i).ne_zero

/-- **The Brauer correspondent is the induced block.** Over an algebraically closed field `k` of
characteristic `p`, for a block `B` of `k[G]` with defect group `D` and a block `b` of
`k[N_G(D)]` with defect group `D`, `b^G = B` exactly when `Br_D(e_B) = e_b`. -/
theorem IsBlockIdempotent.isInducedBlock_iff_brauerCorrespondent_eq [IsAlgClosed k]
    {B : Subalgebra.center k (MonoidAlgebra k G)} (hB : IsBlockIdempotent B)
    (hD : IsDefectGroup k p (B : MonoidAlgebra k G) D)
    {b : Subalgebra.center k (MonoidAlgebra k (Subgroup.normalizer (D : Set G)))}
    (hDb : IsDefectGroup k p (b : MonoidAlgebra k (Subgroup.normalizer (D : Set G)))
      (D.subgroupOf (Subgroup.normalizer (D : Set G)))) :
    IsInducedBlock k (Subgroup.normalizer (D : Set G)).subtype
        (Subgroup.normalizer (D : Set G)).subtype_injective b B ↔
      brauerCorrespondent (Subgroup.centralizer_le_normalizer (D : Set G)) (B : MonoidAlgebra k G) =
        b := by
  obtain ⟨b₀, h₀, hD₀, hbr⟩ := hB.exists_isInducedBlock_brauerCorrespondent_eq hD
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [hbr, h₀.eq_of_isDefectGroup_normalizer h hD₀ hDb]
  · rwa [← Subtype.ext (hbr.symm.trans h)]

section Correspondence

variable [IsAlgClosed k]

/-- The block of `k[N_G(D)]` whose idempotent is `Br_D(e_B)`, chosen from
`IsBlockIdempotent.exists_isInducedBlock_brauerCorrespondent_eq`. -/
private noncomputable def correspondentBlock {B : Subalgebra.center k (MonoidAlgebra k G)}
    (hB : IsBlockIdempotent B) (hD : IsDefectGroup k p (B : MonoidAlgebra k G) D) :
    Subalgebra.center k (MonoidAlgebra k (Subgroup.normalizer (D : Set G))) :=
  (hB.exists_isInducedBlock_brauerCorrespondent_eq hD).choose

private theorem isInducedBlock_correspondentBlock {B : Subalgebra.center k (MonoidAlgebra k G)}
    (hB : IsBlockIdempotent B) (hD : IsDefectGroup k p (B : MonoidAlgebra k G) D) :
    IsInducedBlock k (Subgroup.normalizer (D : Set G)).subtype
      (Subgroup.normalizer (D : Set G)).subtype_injective (correspondentBlock hB hD) B :=
  (hB.exists_isInducedBlock_brauerCorrespondent_eq hD).choose_spec.1

private theorem isDefectGroup_correspondentBlock {B : Subalgebra.center k (MonoidAlgebra k G)}
    (hB : IsBlockIdempotent B) (hD : IsDefectGroup k p (B : MonoidAlgebra k G) D) :
    IsDefectGroup k p ((correspondentBlock hB hD : Subalgebra.center k
        (MonoidAlgebra k (Subgroup.normalizer (D : Set G)))) :
        MonoidAlgebra k (Subgroup.normalizer (D : Set G)))
      (D.subgroupOf (Subgroup.normalizer (D : Set G))) :=
  (hB.exists_isInducedBlock_brauerCorrespondent_eq hD).choose_spec.2.1

private theorem coe_correspondentBlock {B : Subalgebra.center k (MonoidAlgebra k G)}
    (hB : IsBlockIdempotent B) (hD : IsDefectGroup k p (B : MonoidAlgebra k G) D) :
    ((correspondentBlock hB hD : Subalgebra.center k
        (MonoidAlgebra k (Subgroup.normalizer (D : Set G)))) :
        MonoidAlgebra k (Subgroup.normalizer (D : Set G))) =
      brauerCorrespondent (Subgroup.centralizer_le_normalizer (D : Set G))
        (B : MonoidAlgebra k G) :=
  (hB.exists_isInducedBlock_brauerCorrespondent_eq hD).choose_spec.2.2.symm

/-- The block `b^G` of `k[G]` induced by a block `b` of `k[N_G(D)]` with defect group `D`, chosen
from `IsBlockIdempotent.exists_isInducedBlock_isDefectGroup_of_normalizer`. -/
private noncomputable def inducedBlock
    {b : Subalgebra.center k (MonoidAlgebra k (Subgroup.normalizer (D : Set G)))}
    (hb : IsBlockIdempotent b)
    (hD : IsDefectGroup k p (b : MonoidAlgebra k (Subgroup.normalizer (D : Set G)))
      (D.subgroupOf (Subgroup.normalizer (D : Set G)))) :
    Subalgebra.center k (MonoidAlgebra k G) :=
  (hb.exists_isInducedBlock_isDefectGroup_of_normalizer hb.centralCharacter_self hD).choose

private theorem isInducedBlock_inducedBlock
    {b : Subalgebra.center k (MonoidAlgebra k (Subgroup.normalizer (D : Set G)))}
    (hb : IsBlockIdempotent b)
    (hD : IsDefectGroup k p (b : MonoidAlgebra k (Subgroup.normalizer (D : Set G)))
      (D.subgroupOf (Subgroup.normalizer (D : Set G)))) :
    IsInducedBlock k (Subgroup.normalizer (D : Set G)).subtype
      (Subgroup.normalizer (D : Set G)).subtype_injective b (inducedBlock hb hD) :=
  (hb.exists_isInducedBlock_isDefectGroup_of_normalizer hb.centralCharacter_self hD).choose_spec.1

private theorem isDefectGroup_inducedBlock
    {b : Subalgebra.center k (MonoidAlgebra k (Subgroup.normalizer (D : Set G)))}
    (hb : IsBlockIdempotent b)
    (hD : IsDefectGroup k p (b : MonoidAlgebra k (Subgroup.normalizer (D : Set G)))
      (D.subgroupOf (Subgroup.normalizer (D : Set G)))) :
    IsDefectGroup k p ((inducedBlock hb hD : Subalgebra.center k (MonoidAlgebra k G)) :
      MonoidAlgebra k G) D :=
  (hb.exists_isInducedBlock_isDefectGroup_of_normalizer hb.centralCharacter_self hD).choose_spec.2

variable (k p D) in
/-- **Brauer's first main theorem**, the Brauer correspondence (Webb, Theorem 12.6.4, p. 250;
Martínez, Theorem 4.10, p. 27). Over an algebraically closed field `k` of characteristic `p`,
`B ↦ Br_D(e_B)` is a bijection from the blocks of `k[G]` with defect group `D` onto the blocks of
`k[N_G(D)]` with defect group `D`. Its inverse is block induction `b ↦ b^G`. -/
noncomputable def brauerCorrespondence :
    {B : Subalgebra.center k (MonoidAlgebra k G) //
        IsBlockIdempotent B ∧ IsDefectGroup k p (B : MonoidAlgebra k G) D} ≃
      {b : Subalgebra.center k (MonoidAlgebra k (Subgroup.normalizer (D : Set G))) //
        IsBlockIdempotent b ∧ IsDefectGroup k p (b : MonoidAlgebra k (Subgroup.normalizer
          (D : Set G))) (D.subgroupOf (Subgroup.normalizer (D : Set G)))} where
  toFun B := ⟨correspondentBlock B.property.1 B.property.2,
    (isInducedBlock_correspondentBlock B.property.1 B.property.2).isBlockIdempotent_left,
    isDefectGroup_correspondentBlock B.property.1 B.property.2⟩
  invFun b := ⟨inducedBlock b.property.1 b.property.2,
    (isInducedBlock_inducedBlock b.property.1 b.property.2).isBlockIdempotent_right,
    isDefectGroup_inducedBlock b.property.1 b.property.2⟩
  left_inv B := by
    have h := isInducedBlock_correspondentBlock B.property.1 B.property.2
    exact Subtype.ext <| (isInducedBlock_inducedBlock h.isBlockIdempotent_left
      (isDefectGroup_correspondentBlock _ _)).unique h
  right_inv b := by
    have h := isInducedBlock_inducedBlock b.property.1 b.property.2
    have hB := isDefectGroup_inducedBlock b.property.1 b.property.2
    exact Subtype.ext <| (isInducedBlock_correspondentBlock h.isBlockIdempotent_right
      hB).eq_of_isDefectGroup_normalizer h (isDefectGroup_correspondentBlock _ _) b.property.2

/-- `brauerCorrespondence` sends a block `B` with defect group `D` to its Brauer correspondent:
`e_b = Br_D(e_B)`. -/
@[simp]
theorem coe_brauerCorrespondence_apply
    (B : {B : Subalgebra.center k (MonoidAlgebra k G) //
        IsBlockIdempotent B ∧ IsDefectGroup k p (B : MonoidAlgebra k G) D}) :
    ((brauerCorrespondence k p D B : Subalgebra.center k
        (MonoidAlgebra k (Subgroup.normalizer (D : Set G)))) :
        MonoidAlgebra k (Subgroup.normalizer (D : Set G))) =
      brauerCorrespondent (Subgroup.centralizer_le_normalizer (D : Set G))
        (B : MonoidAlgebra k G) :=
  coe_correspondentBlock B.property.1 B.property.2

/-- The Brauer correspondent `brauerCorrespondence k p D B` of `B` induces `B`. -/
@[simp]
theorem isInducedBlock_brauerCorrespondence_apply
    (B : {B : Subalgebra.center k (MonoidAlgebra k G) //
        IsBlockIdempotent B ∧ IsDefectGroup k p (B : MonoidAlgebra k G) D}) :
    IsInducedBlock k (Subgroup.normalizer (D : Set G)).subtype
      (Subgroup.normalizer (D : Set G)).subtype_injective (brauerCorrespondence k p D B) B :=
  isInducedBlock_correspondentBlock B.property.1 B.property.2

/-- The inverse of `brauerCorrespondence` is block induction:
`(brauerCorrespondence k p D).symm b = b^G`. -/
@[simp]
theorem isInducedBlock_brauerCorrespondence_symm_apply
    (b : {b : Subalgebra.center k (MonoidAlgebra k (Subgroup.normalizer (D : Set G))) //
        IsBlockIdempotent b ∧ IsDefectGroup k p (b : MonoidAlgebra k (Subgroup.normalizer
          (D : Set G))) (D.subgroupOf (Subgroup.normalizer (D : Set G)))}) :
    IsInducedBlock k (Subgroup.normalizer (D : Set G)).subtype
      (Subgroup.normalizer (D : Set G)).subtype_injective b ((brauerCorrespondence k p D).symm b) :=
  isInducedBlock_inducedBlock b.property.1 b.property.2

/-- The Brauer correspondent of `B` is the block `b` with defect group `D` such that `b^G = B`. -/
theorem brauerCorrespondence_apply_eq_iff
    {B : {B : Subalgebra.center k (MonoidAlgebra k G) //
        IsBlockIdempotent B ∧ IsDefectGroup k p (B : MonoidAlgebra k G) D}}
    {b : {b : Subalgebra.center k (MonoidAlgebra k (Subgroup.normalizer (D : Set G))) //
        IsBlockIdempotent b ∧ IsDefectGroup k p (b : MonoidAlgebra k (Subgroup.normalizer
          (D : Set G))) (D.subgroupOf (Subgroup.normalizer (D : Set G)))}} :
    brauerCorrespondence k p D B = b ↔
      IsInducedBlock k (Subgroup.normalizer (D : Set G)).subtype
        (Subgroup.normalizer (D : Set G)).subtype_injective b B := by
  refine ⟨fun h ↦ h ▸ isInducedBlock_brauerCorrespondence_apply B, fun h ↦ ?_⟩
  refine Subtype.ext <| (isInducedBlock_brauerCorrespondence_apply B).eq_of_isDefectGroup_normalizer
    h (brauerCorrespondence k p D B).property.2 b.property.2

/-- Block induction `b ↦ b^G` inverts the Brauer correspondence:
`(brauerCorrespondence k p D).symm b = B` exactly when `b^G = B`. -/
theorem brauerCorrespondence_symm_apply_eq_iff
    {B : {B : Subalgebra.center k (MonoidAlgebra k G) //
        IsBlockIdempotent B ∧ IsDefectGroup k p (B : MonoidAlgebra k G) D}}
    {b : {b : Subalgebra.center k (MonoidAlgebra k (Subgroup.normalizer (D : Set G))) //
        IsBlockIdempotent b ∧ IsDefectGroup k p (b : MonoidAlgebra k (Subgroup.normalizer
          (D : Set G))) (D.subgroupOf (Subgroup.normalizer (D : Set G)))}} :
    (brauerCorrespondence k p D).symm b = B ↔
      IsInducedBlock k (Subgroup.normalizer (D : Set G)).subtype
        (Subgroup.normalizer (D : Set G)).subtype_injective b B := by
  rw [Equiv.symm_apply_eq, eq_comm, brauerCorrespondence_apply_eq_iff]

/-- The Brauer correspondent of `B` is the block `b` with defect group `D` such that
`Br_D(e_B) e_b ≠ 0`. -/
theorem brauerCorrespondence_apply_eq_iff_brauerCorrespondent_mul_ne_zero
    {B : {B : Subalgebra.center k (MonoidAlgebra k G) //
        IsBlockIdempotent B ∧ IsDefectGroup k p (B : MonoidAlgebra k G) D}}
    {b : {b : Subalgebra.center k (MonoidAlgebra k (Subgroup.normalizer (D : Set G))) //
        IsBlockIdempotent b ∧ IsDefectGroup k p (b : MonoidAlgebra k (Subgroup.normalizer
          (D : Set G))) (D.subgroupOf (Subgroup.normalizer (D : Set G)))}} :
    brauerCorrespondence k p D B = b ↔
      brauerCorrespondent (Subgroup.centralizer_le_normalizer (D : Set G))
          (B : MonoidAlgebra k G) * (b : MonoidAlgebra k (Subgroup.normalizer (D : Set G))) ≠
        0 := by
  rw [← coe_brauerCorrespondence_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ Subtype.ext <| (brauerCorrespondence k p D B).property.1
    |>.eq_of_commute_of_mul_ne_zero b.property.1 (Commute.all _ _) fun h0 ↦ h ?_⟩
  · rw [h, ← Subalgebra.coe_mul, b.property.1.isIdempotentElem.eq]
    exact_mod_cast b.property.1.ne_zero
  · rw [← Subalgebra.coe_mul, h0, ZeroMemClass.coe_zero]

end Correspondence

section Intermediate

open scoped Pointwise

variable [IsAlgClosed k] {H : Subgroup G}

/-- **Every block with defect group `D` is induced from a subgroup containing the normalizer**
(Sambale, Theorem 1.12, p. 16). Over an algebraically closed field `k` of characteristic `p`, let
`N_G(D) ≤ H ≤ G` and `B` a block of `k[G]` with defect group `D`. Then `B = b^G` for a block `b`
of `k[H]` with defect group `D`. -/
theorem IsBlockIdempotent.exists_isInducedBlock_isDefectGroup_subgroupOf
    (hNH : Subgroup.normalizer (D : Set G) ≤ H) {B : Subalgebra.center k (MonoidAlgebra k G)}
    (hB : IsBlockIdempotent B) (hD : IsDefectGroup k p (B : MonoidAlgebra k G) D) :
    ∃ b : Subalgebra.center k (MonoidAlgebra k H),
      IsInducedBlock k H.subtype H.subtype_injective b B ∧
      IsDefectGroup k p (b : MonoidAlgebra k H) (D.subgroupOf H) := by
  have hDH : D ≤ H := Subgroup.le_normalizer.trans hNH
  -- The Brauer correspondent `c` of `B`, a block of `k[N_G(D)]` with defect group `D`, `c^G = B`.
  obtain ⟨c, hc, hDc, -⟩ := hB.exists_isInducedBlock_brauerCorrespondent_eq hD
  -- `c` induces a block `b` of `k[H]` along `N_G(D) ≤ H`, and `b^G = B` in stages.
  have hC : Subgroup.centralizer (((D.subgroupOf (Subgroup.normalizer (D : Set G))).map
      (Subgroup.inclusion hNH) : Subgroup H) : Set H) ≤ (Subgroup.inclusion hNH).range := by
    intro x hx
    refine ⟨⟨x, Subgroup.centralizer_le_normalizer (D : Set G)
      (Subgroup.mem_centralizer_iff.2 ?_)⟩, rfl⟩
    intro d hd
    exact congrArg Subtype.val <| Subgroup.mem_centralizer_iff.1 hx ⟨d, hDH hd⟩
      ⟨⟨d, Subgroup.le_normalizer hd⟩, Subgroup.mem_subgroupOf.2 hd, rfl⟩
  have hcb := hc.isBlockIdempotent_left
  obtain ⟨b, hb⟩ := hcb.exists_isInducedBlock (hf := Subgroup.inclusion_injective hNH)
    hcb.centralCharacter_self hDc hC
  have hbB : IsInducedBlock k H.subtype H.subtype_injective b B := hb.of_comp hc
  refine ⟨b, hbB, ?_⟩
  -- A defect group `E'` of `b` contains `D` and maps into a defect group `E` of `B`, a conjugate
  -- of `D`; so `E'` is `D`.
  obtain ⟨E', hE', hDE'⟩ := hb.exists_isDefectGroup_le hDc
  obtain ⟨E, hE, hE'E⟩ := hbB.exists_isDefectGroup_le hE'
  obtain ⟨g, rfl⟩ := hB.isDefectGroup_conj hD hE
  have hDE' : D ≤ E'.map H.subtype := fun d hd ↦
    ⟨⟨d, hDH hd⟩, hDE' ⟨⟨d, Subgroup.le_normalizer hd⟩, Subgroup.mem_subgroupOf.2 hd, rfl⟩, rfl⟩
  have hDE : D = MulAut.conj g • D := Subgroup.eq_of_le_of_card_ge (hDE'.trans hE'E)
    (Nat.card_congr (Subgroup.equivSMul (MulAut.conj g) D).toEquiv.symm).le
  have hmap : E'.map H.subtype = D := le_antisymm (hE'E.trans hDE.symm.le) hDE'
  rwa [← hmap, Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective H.subtype_injective]

/-- The block `b^G` of `k[G]` induced by a block `b` of `k[H]` with defect group `D`, for
`N_G(D) ≤ H`, chosen from `IsBlockIdempotent.exists_isInducedBlock_isDefectGroup_of_normalizer_le`.
-/
private noncomputable def inducedBlockOfLE (hNH : Subgroup.normalizer (D : Set G) ≤ H)
    {b : Subalgebra.center k (MonoidAlgebra k H)} (hb : IsBlockIdempotent b)
    (hD : IsDefectGroup k p (b : MonoidAlgebra k H) (D.subgroupOf H)) :
    Subalgebra.center k (MonoidAlgebra k G) :=
  (hb.exists_isInducedBlock_isDefectGroup_of_normalizer_le hNH hb.centralCharacter_self hD).choose

private theorem isInducedBlock_inducedBlockOfLE (hNH : Subgroup.normalizer (D : Set G) ≤ H)
    {b : Subalgebra.center k (MonoidAlgebra k H)} (hb : IsBlockIdempotent b)
    (hD : IsDefectGroup k p (b : MonoidAlgebra k H) (D.subgroupOf H)) :
    IsInducedBlock k H.subtype H.subtype_injective b (inducedBlockOfLE hNH hb hD) :=
  (hb.exists_isInducedBlock_isDefectGroup_of_normalizer_le hNH hb.centralCharacter_self
    hD).choose_spec.1

private theorem isDefectGroup_inducedBlockOfLE (hNH : Subgroup.normalizer (D : Set G) ≤ H)
    {b : Subalgebra.center k (MonoidAlgebra k H)} (hb : IsBlockIdempotent b)
    (hD : IsDefectGroup k p (b : MonoidAlgebra k H) (D.subgroupOf H)) :
    IsDefectGroup k p ((inducedBlockOfLE hNH hb hD : Subalgebra.center k (MonoidAlgebra k G)) :
      MonoidAlgebra k G) D :=
  (hb.exists_isInducedBlock_isDefectGroup_of_normalizer_le hNH hb.centralCharacter_self
    hD).choose_spec.2

variable (k p) in
/-- **Block induction from a subgroup containing the normalizer** (Sambale, Theorem 1.12, p. 16).
Over an algebraically closed field `k` of characteristic `p`, for a subgroup `D` and
`N_G(D) ≤ H ≤ G`, block induction `b ↦ b^G` is a bijection from the blocks of `k[H]` with defect
group `D` onto the blocks of `k[G]` with defect group `D`. For `H = N_G(D)` it is the inverse of
the Brauer correspondence (`TauCeti.blockInductionEquiv_refl`). -/
noncomputable def blockInductionEquiv (hNH : Subgroup.normalizer (D : Set G) ≤ H) :
    {b : Subalgebra.center k (MonoidAlgebra k H) //
        IsBlockIdempotent b ∧ IsDefectGroup k p (b : MonoidAlgebra k H) (D.subgroupOf H)} ≃
      {B : Subalgebra.center k (MonoidAlgebra k G) //
        IsBlockIdempotent B ∧ IsDefectGroup k p (B : MonoidAlgebra k G) D} :=
  Equiv.ofBijective
    (fun b ↦ ⟨inducedBlockOfLE hNH b.property.1 b.property.2,
      (isInducedBlock_inducedBlockOfLE hNH b.property.1 b.property.2).isBlockIdempotent_right,
      isDefectGroup_inducedBlockOfLE hNH b.property.1 b.property.2⟩)
    ⟨fun b b' h ↦ by
      have h' := isInducedBlock_inducedBlockOfLE hNH b'.property.1 b'.property.2
      have h : inducedBlockOfLE hNH b.property.1 b.property.2 =
          inducedBlockOfLE hNH b'.property.1 b'.property.2 := congrArg Subtype.val h
      rw [← h] at h'
      exact Subtype.ext <| (isInducedBlock_inducedBlockOfLE hNH b.property.1
        b.property.2).eq_of_isDefectGroup_of_normalizer_le hNH h' b.property.2 b'.property.2,
      fun B ↦ by
        obtain ⟨b, hb, hD⟩ :=
          B.property.1.exists_isInducedBlock_isDefectGroup_subgroupOf hNH B.property.2
        exact ⟨⟨b, hb.isBlockIdempotent_left, hD⟩, Subtype.ext <|
          (isInducedBlock_inducedBlockOfLE hNH hb.isBlockIdempotent_left hD).unique hb⟩⟩

/-- `blockInductionEquiv` is block induction: `b^G = blockInductionEquiv k p hNH b`. -/
@[simp]
theorem isInducedBlock_blockInductionEquiv_apply (hNH : Subgroup.normalizer (D : Set G) ≤ H)
    (b : {b : Subalgebra.center k (MonoidAlgebra k H) //
        IsBlockIdempotent b ∧ IsDefectGroup k p (b : MonoidAlgebra k H) (D.subgroupOf H)}) :
    IsInducedBlock k H.subtype H.subtype_injective b (blockInductionEquiv k p hNH b) :=
  isInducedBlock_inducedBlockOfLE hNH b.property.1 b.property.2

/-- `blockInductionEquiv k p hNH b = B` exactly when `b^G = B`. -/
theorem blockInductionEquiv_apply_eq_iff (hNH : Subgroup.normalizer (D : Set G) ≤ H)
    {b : {b : Subalgebra.center k (MonoidAlgebra k H) //
        IsBlockIdempotent b ∧ IsDefectGroup k p (b : MonoidAlgebra k H) (D.subgroupOf H)}}
    {B : {B : Subalgebra.center k (MonoidAlgebra k G) //
        IsBlockIdempotent B ∧ IsDefectGroup k p (B : MonoidAlgebra k G) D}} :
    blockInductionEquiv k p hNH b = B ↔ IsInducedBlock k H.subtype H.subtype_injective b B :=
  ⟨fun h ↦ h ▸ isInducedBlock_blockInductionEquiv_apply hNH b,
    fun h ↦ Subtype.ext <| (isInducedBlock_blockInductionEquiv_apply hNH b).unique h⟩

/-- `(blockInductionEquiv k p hNH).symm B = b` exactly when `b^G = B`. -/
theorem blockInductionEquiv_symm_apply_eq_iff (hNH : Subgroup.normalizer (D : Set G) ≤ H)
    {b : {b : Subalgebra.center k (MonoidAlgebra k H) //
        IsBlockIdempotent b ∧ IsDefectGroup k p (b : MonoidAlgebra k H) (D.subgroupOf H)}}
    {B : {B : Subalgebra.center k (MonoidAlgebra k G) //
        IsBlockIdempotent B ∧ IsDefectGroup k p (B : MonoidAlgebra k G) D}} :
    (blockInductionEquiv k p hNH).symm B = b ↔
      IsInducedBlock k H.subtype H.subtype_injective b B := by
  rw [Equiv.symm_apply_eq, eq_comm, blockInductionEquiv_apply_eq_iff]

/-- For `H = N_G(D)`, block induction inverts the Brauer correspondence. -/
theorem blockInductionEquiv_refl :
    blockInductionEquiv k p (le_refl (Subgroup.normalizer (D : Set G))) =
      (brauerCorrespondence k p D).symm :=
  Equiv.ext fun b ↦ (blockInductionEquiv_apply_eq_iff _).2
    (isInducedBlock_brauerCorrespondence_symm_apply b)

end Intermediate

end FirstMain

end TauCeti
