/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Induction
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Principal
import TauCeti.RepresentationTheory.GroupAlgebra.Brauer.Kernel
import TauCeti.RepresentationTheory.GroupAlgebra.Brauer.NormalPSubgroup
import TauCeti.RepresentationTheory.GroupAlgebra.Brauer.Pair.Principal

/-!
# Brauer's third main theorem

Let `k` be a field of characteristic `p` and `G` a finite group. Brauer's third main theorem says
that block induction matches principal blocks with principal blocks: if `b` is a block of `k[H]`
with defect group `D` and `C_G(D) ≤ H`, then `b^G` is the principal block of `k[G]` exactly when `b`
is the principal block of `k[H]` (`TauCeti.IsInducedBlock.eq_principalBlockIdempotent_iff`). The
**local form** concerns a `p`-subgroup `P` with `P C_G(P) ≤ H ≤ N_G(P)`: then
`Br_P(e_{B₀(G)}) = e_{B₀(H)}` (`TauCeti.centerBrauerCorrespondent_principalBlockIdempotent`), so a
block `b` of `k[H]` satisfies `Br_P(e_{B₀(G)}) e_b ≠ 0` exactly when it is principal
(`TauCeti.IsBlockIdempotent.centerBrauerCorrespondent_principalBlockIdempotent_mul_ne_zero_iff`).

Both rest on `Br_P(e_{B₀(G)}) = e_{B₀(C_G(P))}`
(`TauCeti.brauerProjection_principalBlockIdempotent`), the description of the Brauer pairs of the
principal block. For the theorem on induced blocks, let `φ` be the central character of a block `b`
with `b^G = B₀(G)`. Then `φ((e_{B₀(G)})_H e_b) = 1`, and `φ` only sees the Brauer projection at `D`,
which is `e_{B₀(C_G(D))} Br_D(e_b)`. If `b` were not principal, `Br_D(e_b)` would be a central
idempotent of augmentation `0`, and this product would vanish.

No splitting hypothesis on `k` is needed: it only serves to know that `b^G` exists, as in
`TauCeti.IsBlockIdempotent.exists_isInducedBlock_of_scalarSchur`. If `C_G(D) ≤ H` for some
`p`-subgroup `D` of `H`, the principal block of `k[H]` induces over every `k`, since its central
character, the augmentation, is defined over `k`
(`TauCeti.isInducedBlock_principalBlockIdempotent`).

## Main results

* `TauCeti.isInducedBlock_principalBlockIdempotent`: if `C_G(D) ≤ H` for a `p`-subgroup `D` of `H`,
  then `B₀(H)^G = B₀(G)`.
* `TauCeti.isInducedBlock_principalBlockIdempotent_iff`,
  `TauCeti.IsInducedBlock.eq_principalBlockIdempotent_iff`: Brauer's third main theorem.
* `TauCeti.centerBrauerCorrespondent_principalBlockIdempotent`,
  `TauCeti.IsBlockIdempotent.centerBrauerCorrespondent_principalBlockIdempotent_mul_ne_zero_iff`:
  its local form.

## References

* B. Sambale, *Blocks of Finite Groups and Their Invariants*, Lecture Notes in Mathematics 2127,
  Theorem 1.15, p. 17.
* J. M. Martínez, *Modular representation theory of finite groups*, Corollary 5.9, p. 35.
-/

public section

namespace TauCeti

open MonoidAlgebra

/-! ### Induced blocks -/

section Induced

variable {k G H : Type*} [Field k] [Group G] [Group H] [Finite G] [Finite H] {p : ℕ}
  [Fact p.Prime] [CharP k p] {f : H →* G} {hf : Function.Injective f} {D : Subgroup H}

/-- **The principal block induces the principal block.** Let `f : H →* G` be injective, for instance
the inclusion of a subgroup, and `k` a field of characteristic `p`. If `C_G(f(D)) ≤ f(H)` for some
`p`-subgroup `D` of `H`, then `B₀(H)^G = B₀(G)`. -/
theorem isInducedBlock_principalBlockIdempotent (hD : IsPGroup p D)
    (hC : Subgroup.centralizer ((D.map f : Subgroup G) : Set G) ≤ f.range) :
    IsInducedBlock k f hf (principalBlockIdempotent k H) (principalBlockIdempotent k G) := by
  refine .of_apply_eq (isBlockIdempotent_principalBlockIdempotent k H)
    (isBlockIdempotent_principalBlockIdempotent k G)
    (centerAugmentation_principalBlockIdempotent k H)
    (centerAugmentation_principalBlockIdempotent k G) fun z => ?_
  -- `z` and `z_H` have the same augmentation, since they have the same Brauer projection at `f(D)`.
  have hzH := center_le_conjInvariants D (centerComapDomain f hf z).property
  rw [centerAugmentation_apply, centerAugmentation_apply,
    ← augmentation_brauerProjection (hD.map f) (center_le_conjInvariants _ z.property),
    ← brauerProjection_mapDomainRingHom_comapDomainLinearMap f hf hC, ← coe_centerComapDomain,
    augmentation_brauerProjection (hD.map f) (mapDomainRingHom_mem_conjInvariants_map f hzH),
    ← RingHom.comp_apply, augmentation_comp_mapDomainRingHom]

/-- **Brauer's third main theorem** (Sambale, Theorem 1.15, p. 17; Martínez, Corollary 5.9, p. 35).
Let `f : H →* G` be injective, for instance the inclusion of a subgroup, `k` a field of
characteristic `p` and `b ∈ Z(k[H])`, for instance a block, with a defect group `D` such that
`C_G(f(D)) ≤ f(H)`. Then `b` is a block inducing the principal block of `k[G]` exactly when `b` is
the principal block of `k[H]`. -/
theorem isInducedBlock_principalBlockIdempotent_iff {b : Subalgebra.center k (MonoidAlgebra k H)}
    (hD : IsDefectGroup k p (b : MonoidAlgebra k H) D)
    (hC : Subgroup.centralizer ((D.map f : Subgroup G) : Set G) ≤ f.range) :
    IsInducedBlock k f hf b (principalBlockIdempotent k G) ↔ b = principalBlockIdempotent k H := by
  refine ⟨fun h => ?_, fun h => h ▸ isInducedBlock_principalBlockIdempotent hD.isPGroup hC⟩
  by_contra hne
  have hb := h.isBlockIdempotent_left
  obtain ⟨φ, ψ, hφ, hψ, hrel⟩ := h.exists_algHom
  set e := centerComapDomain f hf (principalBlockIdempotent k G)
  have hDp := hD.isPGroup.map f
  -- It is enough that `Br_D((e_{B₀(G)})_H e_b) = 0`, since `φ((e_{B₀(G)})_H e_b) = 1`.
  suffices h0 : brauerProjection D ((e * b : Subalgebra.center k (MonoidAlgebra k H)) :
      MonoidAlgebra k H) = 0 by
    have := hb.apply_eq_zero_of_brauerProjection_eq_zero hφ hD h0
    rw [map_mul, hφ, mul_one, ← hrel, hψ] at this
    exact one_ne_zero this
  -- Read in `k[C_G(f(D))]`, this product is `e_{B₀(C_G(f(D)))} y` with `y = Br_{f(D)}(e_b)`.
  have hinv (K : Subgroup H) (x : Subalgebra.center k (MonoidAlgebra k H)) :
      mapDomainRingHom k f (x : MonoidAlgebra k H) ∈ conjInvariants k (K.map f) :=
    mapDomainRingHom_mem_conjInvariants_map f (center_le_conjInvariants K x.property)
  rw [← brauerProjection_map_mapDomainRingHom_eq_zero_iff hf, Subalgebra.coe_mul, map_mul,
    brauerProjection_mul hDp (hinv D e) (hinv D b), coe_centerComapDomain,
    brauerProjection_mapDomainRingHom_comapDomainLinearMap f hf hC,
    brauerProjection_principalBlockIdempotent hDp]
  -- `y` is a central idempotent of augmentation `0`, as `b` is not principal.
  set y := brauerProjection (D.map f) (mapDomainRingHom k f (b : MonoidAlgebra k H))
  have hy : IsIdempotentElem y :=
    isIdempotentElem_brauerProjection hDp (hinv D b) (hb.isIdempotentElem_val.map _)
  have hyc : y ∈ Subalgebra.center k (MonoidAlgebra k _) :=
    brauerProjection_mem_center (conjInvariants_anti (hC.trans f.range_eq_map.le) (hinv ⊤ b))
  have hyε : augmentation k _ y = 0 := by
    rw [augmentation_brauerProjection hDp (hinv D b), ← RingHom.comp_apply,
      augmentation_comp_mapDomainRingHom, ← centerAugmentation_apply,
      hb.centerAugmentation_eq_zero hne]
  exact congrArg Subtype.val <|
    (principalBlockIdempotent_mul_eq_zero_iff (f := ⟨y, hyc⟩) (Subtype.ext hy)).2
      ((centerAugmentation_apply _).trans hyε)

/-- **Brauer's third main theorem for the induced block** (Sambale, Theorem 1.15, p. 17; Martínez,
Corollary 5.9, p. 35). Let `f : H →* G` be injective, for instance the inclusion of a subgroup, `k`
a field of characteristic `p`, `b` a block of `k[H]` with a defect group `D` such that
`C_G(f(D)) ≤ f(H)`, and `b^G = B`. Then `B` is the principal block of `k[G]` exactly when `b` is the
principal block of `k[H]`. -/
theorem IsInducedBlock.eq_principalBlockIdempotent_iff
    {b : Subalgebra.center k (MonoidAlgebra k H)} {B : Subalgebra.center k (MonoidAlgebra k G)}
    (h : IsInducedBlock k f hf b B) (hD : IsDefectGroup k p (b : MonoidAlgebra k H) D)
    (hC : Subgroup.centralizer ((D.map f : Subgroup G) : Set G) ≤ f.range) :
    B = principalBlockIdempotent k G ↔ b = principalBlockIdempotent k H := by
  rw [← isInducedBlock_principalBlockIdempotent_iff (hf := hf) hD hC]
  exact ⟨fun hB => hB ▸ h, h.unique⟩

end Induced

/-! ### The local form -/

section Local

variable {k G : Type*} [Field k] [Group G] [Finite G] {p : ℕ} [Fact p.Prime] [CharP k p]
  {P H : Subgroup G}

/-- **The Brauer correspondent of the principal block is the principal block.** For a `p`-subgroup
`P` of a finite group `G` with `P C_G(P) ≤ H ≤ N_G(P)` and a field `k` of characteristic `p`,
`Br_P(e_{B₀(G)}) = e_{B₀(H)}` in `k[H]`. -/
theorem centerBrauerCorrespondent_principalBlockIdempotent (hP : IsPGroup p P) (hPH : P ≤ H)
    (hCH : Subgroup.centralizer (P : Set G) ≤ H) (hHN : H ≤ Subgroup.normalizer (P : Set G)) :
    centerBrauerCorrespondent hCH hHN (principalBlockIdempotent k G) =
      principalBlockIdempotent k H := by
  set z := centerBrauerCorrespondent hCH hHN (principalBlockIdempotent k G)
  set e := principalBlockIdempotent k H
  set b₀ := principalBlockIdempotent k (Subgroup.centralizer (P : Set G))
  set ι := mapDomainRingHom k (Subgroup.inclusion hCH)
  have he := isBlockIdempotent_principalBlockIdempotent k H
  have hz : (z : MonoidAlgebra k H) = ι b₀ := by
    rw [coe_centerBrauerCorrespondent, brauerCorrespondent_apply,
      brauerProjection_principalBlockIdempotent hP]
  have hinv {K : Subgroup G} (hK : K ≤ H) :
      mapDomainRingHom k H.subtype (e : MonoidAlgebra k H) ∈ conjInvariants k K :=
    mapDomainRingHom_subtype_mem_conjInvariants hK (center_le_conjInvariants _ e.property)
  let y : Subalgebra.center k (MonoidAlgebra k (Subgroup.centralizer (P : Set G))) :=
    ⟨brauerProjection P (mapDomainRingHom k H.subtype (e : MonoidAlgebra k H)),
      brauerProjection_mem_center (hinv hCH)⟩
  -- `e_{B₀(H)}` is supported on `C_G(P)`, as `P` is a normal `p`-subgroup of `H`.
  have hey : (e : MonoidAlgebra k H) = ι y := by
    have hPN : (P.subgroupOf H).Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hPH).2 hHN
    have hPp : IsPGroup p (P.subgroupOf H) := hP.comap_of_injective _ H.subtype_injective
    rw [← brauerCorrespondent_apply, brauerCorrespondent_mapDomainRingHom_subtype hCH]
    refine fun h hh => coeff_eq_zero_of_notMem_centralizer_of_isPGroup hPp e.property
      he.isIdempotentElem_val fun hc => hh <| Subgroup.mem_centralizer_iff.2 fun g hg => ?_
    exact congrArg Subtype.val (Subgroup.mem_centralizer_iff.1 hc ⟨g, hPH hg⟩ hg)
  -- The central idempotents `z = Br_P(e_{B₀(G)})`, `e = e_{B₀(H)}` and `y` have augmentation `1`,
  -- so `b₀ y = b₀`, which gives `z e = z`, and `e z = e`.
  have hy : IsIdempotentElem y := Subtype.ext <|
    isIdempotentElem_brauerProjection hP (hinv hPH) (he.isIdempotentElem_val.map _)
  have hyε : centerAugmentation k _ y ≠ 0 := by
    rw [centerAugmentation_apply, augmentation_brauerProjection hP (hinv hPH),
      ← RingHom.comp_apply, augmentation_comp_mapDomainRingHom,
      augmentation_principalBlockIdempotent]
    exact one_ne_zero
  have hzε : centerAugmentation k H z ≠ 0 := by
    rw [centerAugmentation_apply, hz, ← RingHom.comp_apply, augmentation_comp_mapDomainRingHom,
      augmentation_principalBlockIdempotent]
    exact one_ne_zero
  have hze : z * e = z := Subtype.ext <| by
    rw [Subalgebra.coe_mul, hz, hey, ← map_mul, ← Subalgebra.coe_mul,
      (principalBlockIdempotent_mul_eq_left_iff hy).2 hyε]
  rw [← hze, mul_comm, (principalBlockIdempotent_mul_eq_left_iff
    (isIdempotentElem_centerBrauerCorrespondent hCH hHN hP
      (isBlockIdempotent_principalBlockIdempotent k G).isIdempotentElem)).2 hzε]

/-- **The local form of Brauer's third main theorem.** For a `p`-subgroup `P` of a finite group `G`
with `P C_G(P) ≤ H ≤ N_G(P)` and a field `k` of characteristic `p`, a block `b` of `k[H]` satisfies
`Br_P(e_{B₀(G)}) e_b ≠ 0` exactly when `b` is the principal block of `k[H]`. -/
theorem IsBlockIdempotent.centerBrauerCorrespondent_principalBlockIdempotent_mul_ne_zero_iff
    (hP : IsPGroup p P) (hPH : P ≤ H) (hCH : Subgroup.centralizer (P : Set G) ≤ H)
    (hHN : H ≤ Subgroup.normalizer (P : Set G)) {b : Subalgebra.center k (MonoidAlgebra k H)}
    (hb : IsBlockIdempotent b) :
    centerBrauerCorrespondent hCH hHN (principalBlockIdempotent k G) * b ≠ 0 ↔
      b = principalBlockIdempotent k H := by
  rw [centerBrauerCorrespondent_principalBlockIdempotent hP hPH hCH hHN]
  have he := isBlockIdempotent_principalBlockIdempotent k H
  refine ⟨fun h => (he.eq_of_commute_of_mul_ne_zero hb (Commute.all _ _) h).symm, ?_⟩
  rintro rfl
  rw [he.isIdempotentElem.eq]
  exact he.ne_zero

end Local

end TauCeti
