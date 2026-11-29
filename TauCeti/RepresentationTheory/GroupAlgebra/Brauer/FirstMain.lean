/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Induction
public import TauCeti.RepresentationTheory.GroupAlgebra.Brauer.Trace

/-!
# Induced blocks from the normalizer of a defect group

A step of Brauer's first main theorem (ModularCharactersAndBlocks §7.1, `brauer_first_main`): for
a field `k` of characteristic `p` and a subgroup `D` of a finite group `G`, block induction
`b ↦ b^G` sends the blocks of `k[N_G(D)]` with defect group `D` to blocks of `k[G]` with defect
group `D`.

## Main results

* `TauCeti.mapDomainRingHom_subtype_relTrace_top`: for `D ≤ N ≤ G`, pushing the trace
  `Tr_{D ∩ N}^N(a)` of `R[N]` forward to `R[G]` gives the trace `Tr_D^N` computed in `R[G]`.
* `TauCeti.IsInducedBlock.isDefectGroup_of_normalizer`: if `b` is a block of `k[N_G(D)]` with
  defect group `D` and `b^G = B`, then `D` is a defect group of `B`.
* `TauCeti.IsBlockIdempotent.exists_isInducedBlock_isDefectGroup_of_normalizer`: such a `b` with a
  central character induces a block, which has defect group `D`.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Theorem 12.6.4, p. 250.
* A. Martínez, *Modular representation theory of finite groups*, Theorem 4.10, p. 27.
-/

public section

namespace TauCeti

open MonoidAlgebra

section Transport

variable {R G : Type*} [CommSemiring R] [Group G] {N : Subgroup G}

/-- Pushing forward along `N ≤ G` intertwines conjugation by `n ∈ N`. -/
theorem mapDomainRingHom_subtype_conjRepresentation (n : N) (x : MonoidAlgebra R N) :
    mapDomainRingHom R N.subtype (conjRepresentation R N n x) =
      conjRepresentation R G (n : G) (mapDomainRingHom R N.subtype x) := by
  rw [conjRepresentation_apply_eq_mul, conjRepresentation_apply_eq_mul, map_mul, map_mul]
  simp

/-- Pushing forward along `N ≤ G` carries `R[N]^{D ∩ N}` into `R[G]^D` for `D ≤ N`. -/
theorem mapDomainRingHom_subtype_mem_conjInvariants {D : Subgroup G} (hDN : D ≤ N)
    {x : MonoidAlgebra R N} (hx : x ∈ conjInvariants R (D.subgroupOf N)) :
    mapDomainRingHom R N.subtype x ∈ conjInvariants R D := by
  rw [mem_conjInvariants_iff] at hx ⊢
  intro g hg
  have := mapDomainRingHom_subtype_conjRepresentation (R := R) ⟨g, hDN hg⟩ x
  rw [hx _ (Subgroup.mem_subgroupOf.2 hg)] at this
  exact this.symm

/-- **Pushing a trace forward along `N ≤ G`.** For `D ≤ N`, the image in `R[G]` of the trace
`Tr_{D ∩ N}^N(a)` computed in `R[N]` is the trace `Tr_D^N` of the image of `a`, computed in
`R[G]`. -/
theorem mapDomainRingHom_subtype_relTrace_top [Finite N] {D : Subgroup G} (hDN : D ≤ N)
    (a : conjInvariants R (D.subgroupOf N)) :
    mapDomainRingHom R N.subtype (relTrace R (D.subgroupOf N) ⊤ a : MonoidAlgebra R N) =
      (relTrace R D N ⟨mapDomainRingHom R N.subtype a,
        mapDomainRingHom_subtype_mem_conjInvariants hDN a.property⟩ : MonoidAlgebra R G) := by
  classical
  have := Fintype.ofFinite (N ⧸ D.subgroupOf N)
  rw [relTrace_apply_eq_sum_of_bijective (fun q : N ⧸ D.subgroupOf N ↦ q.out)
      ⟨fun q r h ↦ by simpa using h, fun q ↦ ⟨q, by simp⟩⟩,
    relTrace_apply_eq_sum_of_bijective
      (fun q : N ⧸ D.subgroupOf N ↦ (⟨q.out, Subgroup.mem_top _⟩ : (⊤ : Subgroup N))) ?_, map_sum]
  · exact Finset.sum_congr rfl fun q _ ↦
      mapDomainRingHom_subtype_conjRepresentation q.out (a : MonoidAlgebra R N)
  refine ⟨fun q r h ↦ ?_, fun x ↦ ?_⟩
  · rw [← q.out_eq', ← r.out_eq', QuotientGroup.eq]
    simpa [QuotientGroup.eq, Subgroup.mem_subgroupOf] using h
  · induction x using QuotientGroup.induction_on with
    | H y =>
      refine ⟨QuotientGroup.mk (y : N), ?_⟩
      rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
      exact QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk (s := D.subgroupOf N)
        (y : N)))

end Transport

section FirstMain

variable {k G : Type*} [Field k] [Group G] [Finite G] {p : ℕ} [Fact p.Prime] [CharP k p]
  {D : Subgroup G}

/-- **Block induction from the normalizer keeps the defect group**, a step of Brauer's first main
theorem (Webb, Theorem 12.6.4, p. 250; Martínez, Theorem 4.10, p. 27). Let `k` be a field of
characteristic `p`, `D` a subgroup of `G` and `b` a block of `k[N_G(D)]` with defect group `D`.
If `b^G = B`, then `D` is a defect group of `B`.

Write `e_b = Tr_D^{N_G(D)}(a)` and let `w = Tr_D^G(a) ∈ Z(k[G])`. The coefficients of `w` and `e_b`
on `C_G(D)` agree (`TauCeti.brauerProjection_relTrace_top_eq_normalizer`), so
`λ_B(w) = λ_b(w_{N_G(D)}) = λ_b(e_b) = 1`, `e_B` is a multiple of `w` in the local ring
`Z(k[G]) e_B`, and `e_B ∈ Tr_D^G(k[G]^D)`. A defect group of `B` contains `D`
(`TauCeti.IsInducedBlock.exists_isDefectGroup_le`) and lies in a conjugate of `D`. -/
theorem IsInducedBlock.isDefectGroup_of_normalizer
    {b : Subalgebra.center k (MonoidAlgebra k (Subgroup.normalizer (D : Set G)))}
    {B : Subalgebra.center k (MonoidAlgebra k G)}
    (h : IsInducedBlock k (Subgroup.normalizer (D : Set G)).subtype
      (Subgroup.normalizer (D : Set G)).subtype_injective b B)
    (hD : IsDefectGroup k p (b : MonoidAlgebra k (Subgroup.normalizer (D : Set G)))
      (D.subgroupOf (Subgroup.normalizer (D : Set G)))) :
    IsDefectGroup k p (B : MonoidAlgebra k G) D := by
  classical
  have hDN : D ≤ Subgroup.normalizer (D : Set G) := Subgroup.le_normalizer
  have hDp : IsPGroup p D := hD.isPGroup.of_equiv (Subgroup.subgroupOfEquivOfLe hDN)
  have hb := h.isBlockIdempotent_left
  have hB := h.isBlockIdempotent_right
  obtain ⟨φ, ψ, hφ, hψ, hrel⟩ := h.exists_algHom
  -- `e_b = Tr_{D ∩ N}^N(a)` in `k[N]`; let `w = Tr_D^G(a)` in `k[G]`, a central element.
  obtain ⟨a, ha⟩ := ((hb.isDefectGroup_iff_minimal (p := p)).1 hD).prop
  let a' : conjInvariants k D := ⟨mapDomainRingHom k (Subgroup.normalizer (D : Set G)).subtype a,
    mapDomainRingHom_subtype_mem_conjInvariants hDN a.property⟩
  let w : Subalgebra.center k (MonoidAlgebra k G) :=
    ⟨relTrace k D ⊤ a', conjInvariants_top (R := k) (G := G) ▸ (relTrace k D ⊤ a').property⟩
  -- `Br_D(w) = Br_D(e_b)`, by the comparison of traces from `D` to `G` and to `N_G(D)`.
  have hBr : brauerProjection D (w : MonoidAlgebra k G) =
      brauerProjection D (mapDomainRingHom k (Subgroup.normalizer (D : Set G)).subtype
        (b : MonoidAlgebra k (Subgroup.normalizer (D : Set G)))) := by
    rw [← ha, mapDomainRingHom_subtype_relTrace_top hDN]
    exact brauerProjection_relTrace_top_eq_normalizer hDp a'
  -- So `λ_B(w) = λ_b(w_N) = λ_b(e_b) = 1`.
  have hψw : ψ w = 1 := by
    rw [hrel, ← hφ, ← sub_eq_zero, ← map_sub]
    refine hb.apply_eq_zero_of_brauerProjection_eq_zero hφ hD ?_
    rw [brauerProjection_eq_zero_iff]
    intro c hc
    have hc' : (c : G) ∈ Subgroup.centralizer (D : Set G) := by
      rw [Subgroup.mem_centralizer_iff] at hc ⊢
      intro g hg
      exact congrArg Subtype.val (hc ⟨g, hDN hg⟩ (Subgroup.mem_subgroupOf.2 hg))
    have := congrArg (fun y ↦ y.coeff ⟨c, hc'⟩) hBr
    simp only [coeff_brauerProjection] at this
    simp [coe_centerComapDomain, coeff_comapDomainLinearMap, this]
  -- `e_B` is a multiple of `w`, so lies in `Tr_D^G(k[G]^D)`.
  obtain ⟨z, hz⟩ := hB.exists_mul_mul_eq_of_apply_ne_zero hψ (hψw ▸ one_ne_zero)
  have hmem : (⟨B, center_le_conjInvariants ⊤ B.property⟩ : conjInvariants k (⊤ : Subgroup G)) ∈
      relTraceIdeal k (le_top : D ≤ ⊤) := by
    let ι := Subalgebra.inclusion (center_le_conjInvariants (R := k) (G := G) ⊤)
    have hι (c : Subalgebra.center k (MonoidAlgebra k G)) :
        ι c = ⟨c, center_le_conjInvariants ⊤ c.property⟩ :=
      Subtype.ext (Subalgebra.coe_inclusion _ c)
    have hw : ι w = relTrace k D ⊤ a' := by
      rw [hι]
    rw [← hι, ← hz, mul_assoc, map_mul, hw]
    exact Ideal.mul_mem_right _ _ (relTrace_mem_relTraceIdeal le_top a')
  -- A defect group of `e_B` contains `D` (block induction) and is no larger.
  obtain ⟨E, hE, hDE⟩ := h.exists_isDefectGroup_le hD
  rw [Subgroup.map_subgroupOf_eq_of_le hDN] at hDE
  rwa [eq_of_le_of_mem_relTraceIdeal hmem hE.isPGroup hE.brauerProjection_ne_zero hDE] at hE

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
      IsDefectGroup k p (B : MonoidAlgebra k G) D := by
  have hC : Subgroup.centralizer
      (((D.subgroupOf (Subgroup.normalizer (D : Set G))).map
        (Subgroup.normalizer (D : Set G)).subtype : Subgroup G) : Set G) ≤
      (Subgroup.normalizer (D : Set G)).subtype.range := by
    rw [Subgroup.map_subgroupOf_eq_of_le Subgroup.le_normalizer, Subgroup.range_subtype]
    exact Subgroup.centralizer_le_normalizer _
  obtain ⟨B, hB⟩ := hb.exists_isInducedBlock hφ hD hC
  exact ⟨B, hB, hB.isDefectGroup_of_normalizer hD⟩

end FirstMain

end TauCeti
