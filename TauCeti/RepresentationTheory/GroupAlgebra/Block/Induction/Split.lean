/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Induction.ScalarExtension

/-!
# Block induction over a splitting field

Over a field `k` that splits `H` (every simple finite-dimensional representation has a
one-dimensional endomorphism space) every block of `k[H]` has a central character
(`TauCeti.IsBlockIdempotent.exists_algHom_apply_eq_one_of_scalarSchur`), so the results of
`TauCeti.IsInducedBlock` stated for blocks with central characters, as over an algebraically closed
field, hold over `k`. In particular block induction is unchanged by scalar extension along a
field homomorphism `f : k →+* k'`, and the induced pairs of blocks of `k'[H]` and `k'[G]` are the
images of those over `k`.

## Main results

* `TauCeti.IsBlockIdempotent.exists_isInducedBlock_of_scalarSchur`,
  `TauCeti.IsBlockIdempotent.centerBrauerCorrespondent_eq_sum_of_scalarSchur`: over a field
  splitting `H`, `b^G` is defined when `C_G(D_b) ≤ H`, and Brauer's formula
  `Br_P(e_B) = ∑_{b^G = B} e_b` holds for `P C_G(P) ≤ H ≤ N_G(P)`.
* `TauCeti.isInducedBlock_centerMapRingHom_iff_of_scalarSchur`: over a field splitting `H`, block
  induction is unchanged by scalar extension.
* `TauCeti.isInducedBlock_iff_exists_centerMapRingHom_of_scalarSchur`: over a field splitting `H`,
  block induction over `k'` is the image of block induction over `k`.

## References

* B. Sambale, *Blocks of Finite Groups and Their Invariants*, Lecture Notes in Mathematics 2127,
  Proposition 1.11, p. 16.
* A. Martínez, *Modular representation theory of finite groups*, Theorem 4.5 and Corollary 4.6,
  p. 26.
-/

public section

open CategoryTheory

namespace TauCeti

section DefectGroup

variable {k G H : Type*} [Field k] [Group G] [Group H] [Finite G] {p : ℕ} [Fact p.Prime]
  [CharP k p]

/-- **Existence of the induced block over a splitting field** (Sambale, Proposition 1.11, p. 16,
over an algebraically closed field). Let `k` be a field of characteristic `p` splitting `H`, and
`ι : H →* G` injective. A block `b` of `k[H]` with a defect group `D` such that
`C_G(ι(D)) ≤ ι(H)` induces a block `b^G` of `k[G]`. -/
theorem IsBlockIdempotent.exists_isInducedBlock_of_scalarSchur {ι : H →* G}
    {hι : Function.Injective ι}
    (hkH : ∀ V : FDRep k H, Simple V → Module.finrank k (V ⟶ V) = 1)
    {b : Subalgebra.center k (MonoidAlgebra k H)} (hb : IsBlockIdempotent b) {D : Subgroup H}
    (hD : IsDefectGroup k p (b : MonoidAlgebra k H) D)
    (hC : Subgroup.centralizer ((D.map ι : Subgroup G) : Set G) ≤ ι.range) :
    ∃ B, IsInducedBlock k ι hι b B := by
  have : Finite H := Finite.of_injective ι hι
  obtain ⟨φ, hφ⟩ := hb.exists_algHom_apply_eq_one_of_scalarSchur hkH
  exact hb.exists_isInducedBlock hφ hD hC

/-- **Brauer's formula for `Br_P(e_B)` over a splitting field** (Martínez, Theorem 4.5 and
Corollary 4.6, p. 26, over the algebraic closure of `𝔽_p`). Let `P` be a `p`-subgroup of `G`,
`P C_G(P) ≤ H ≤ N_G(P)`, and `k` a field of characteristic `p` splitting `H`. For a block
idempotent `e_B` of `k[G]` and a complete family `(e_i)` of block idempotents of `k[H]`,
`Br_P(e_B) = ∑_{e_i^G = B} e_i`. -/
theorem IsBlockIdempotent.centerBrauerCorrespondent_eq_sum_of_scalarSchur {P H : Subgroup G}
    (hkH : ∀ V : FDRep k H, Simple V → Module.finrank k (V ⟶ V) = 1) (hP : IsPGroup p P)
    (hPH : P ≤ H) (hCH : Subgroup.centralizer (P : Set G) ≤ H)
    (hHN : H ≤ Subgroup.normalizer (P : Set G)) {B : Subalgebra.center k (MonoidAlgebra k G)}
    (hB : IsBlockIdempotent B) {ι : Type*} [Fintype ι]
    {e : ι → Subalgebra.center k (MonoidAlgebra k H)} (he : CompleteOrthogonalIdempotents e)
    (hbl : ∀ i, IsBlockIdempotent (e i))
    [DecidablePred fun i => IsInducedBlock k H.subtype H.subtype_injective (e i) B] :
    centerBrauerCorrespondent hCH hHN B =
      ∑ i with IsInducedBlock k H.subtype H.subtype_injective (e i) B, e i :=
  hB.centerBrauerCorrespondent_eq_sum hP hPH hCH hHN he hbl fun i =>
    (hbl i).exists_algHom_apply_eq_one_of_scalarSchur hkH

end DefectGroup

section ScalarExtension

variable {k k' G H : Type*} [Field k] [Field k'] [Group G] [Group H] [Finite G]

variable {ι : H →* G} {hι : Function.Injective ι}

/-- **Block induction over a splitting field is unchanged by scalar extension.** Let `k` split `H`
(every simple finite-dimensional representation has a one-dimensional endomorphism space) and
`f : k →+* k'` a homomorphism of fields. For a block `e_b` of `k[H]` and `B` in `Z(k[G])`,
`b^G = B` over `k` exactly when `(f_* b)^G = f_* B` over `k'`. -/
theorem isInducedBlock_centerMapRingHom_iff_of_scalarSchur
    (hkH : ∀ V : FDRep k H, Simple V → Module.finrank k (V ⟶ V) = 1) (f : k →+* k')
    {b : Subalgebra.center k (MonoidAlgebra k H)} {B : Subalgebra.center k (MonoidAlgebra k G)}
    (hb : IsBlockIdempotent b) :
    IsInducedBlock k' ι hι (MonoidAlgebra.centerMapRingHom H f b)
        (MonoidAlgebra.centerMapRingHom G f B) ↔
      IsInducedBlock k ι hι b B := by
  have : Finite H := Finite.of_injective ι hι
  obtain ⟨φ, hφ⟩ := hb.exists_algHom_apply_eq_one_of_scalarSchur hkH
  exact isInducedBlock_centerMapRingHom_iff f hb hφ

/-- **Block induction over an extension of a splitting field comes from `k`.** Let `k` split `H`
and `f : k →+* k'` a homomorphism of fields. Blocks `e_{b'}` of `k'[H]` and `e_{B'}` of `k'[G]`
satisfy `b'^G = B'` exactly when they are the images of blocks `e_b` of `k[H]` and `e_B` of `k[G]`
with `b^G = B`. -/
theorem isInducedBlock_iff_exists_centerMapRingHom_of_scalarSchur
    (hkH : ∀ V : FDRep k H, Simple V → Module.finrank k (V ⟶ V) = 1) (f : k →+* k')
    {b' : Subalgebra.center k' (MonoidAlgebra k' H)}
    {B' : Subalgebra.center k' (MonoidAlgebra k' G)} :
    IsInducedBlock k' ι hι b' B' ↔
      ∃ b B, IsInducedBlock k ι hι b B ∧ MonoidAlgebra.centerMapRingHom H f b = b' ∧
        MonoidAlgebra.centerMapRingHom G f B = B' := by
  have : Finite H := Finite.of_injective ι hι
  refine ⟨fun h' => ?_, ?_⟩
  · obtain ⟨b, hb, rfl⟩ :=
      exists_isBlockIdempotent_centerMapRingHom_eq_of_scalarSchur hkH f h'.isBlockIdempotent_left
    obtain ⟨φ, hφ⟩ := hb.exists_algHom_apply_eq_one_of_scalarSchur hkH
    obtain ⟨B, h, rfl⟩ := h'.exists_isInducedBlock_centerMapRingHom_eq f hb hφ
    exact ⟨b, B, h, rfl, rfl⟩
  · rintro ⟨b, B, h, rfl, rfl⟩
    exact h.centerMapRingHom f

end ScalarExtension

end TauCeti
