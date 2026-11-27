/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.ClassSum.CenterMap
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.CentralCharacter.Split
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Induction

/-!
# Block induction under scalar extension

Let `f : k →+* k'` be a homomorphism of fields, `G` a finite group and `ι : H →* G` injective. Block
induction `b^G = B` (`TauCeti.IsInducedBlock`) is the same over `k` and over `k'`: if `b^G = B`
over `k`, then the images satisfy `(f_* b)^G = f_* B` over `k'`, and conversely when `b` and `B`
have central characters over `k`. The central characters over `k'` extend those over `k`
(`TauCeti.existsUnique_algHom_centerMapRingHom`), restriction of coefficients `z ↦ z_H` commutes
with `f_*` (`TauCeti.centerComapDomain_centerMapRingHom`), and the images of the class sums span
`Z(k'[G])` over `k'`, so the defining relation over `k'` reduces to the one over `k`.

Over a field `k` that splits `G` and `H` (every simple finite-dimensional representation has a
one-dimensional endomorphism space) every block has a central character
(`TauCeti.IsBlockIdempotent.exists_algHom_apply_eq_one_of_scalarSchur`), so the results of
`TauCeti.IsInducedBlock` over an algebraically closed field hold over `k`, and the blocks of
`k'[G]` and `k'[H]` are the images of those over `k`, with the same block induction.

## Main results

* `TauCeti.IsInducedBlock.centerMapRingHom`: `b^G = B` over `k` gives `(f_* b)^G = f_* B` over
  `k'`.
* `TauCeti.isInducedBlock_centerMapRingHom_iff`: the converse, for blocks with central characters.
* `TauCeti.isInducedBlock_centerMapRingHom_iff_of_scalarSchur`: over a field splitting `G` and
  `H`, block induction is unchanged by scalar extension.
* `TauCeti.isInducedBlock_iff_exists_centerMapRingHom_of_scalarSchur`: over a field splitting `G`
  and `H`, block induction over `k'` is the image of block induction over `k`.
* `TauCeti.IsBlockIdempotent.exists_isInducedBlock_of_scalarSchur`,
  `TauCeti.IsBlockIdempotent.centerBrauerCorrespondent_eq_sum_of_scalarSchur`: over a field
  splitting `H`, `b^G` is defined when `C_G(D_b) ≤ H`, and Brauer's formula
  `Br_P(e_B) = ∑_{b^G = B} e_b` holds for `P C_G(P) ≤ H ≤ N_G(P)`.

## References

* B. Sambale, *Blocks of Finite Groups and Their Invariants*, Lecture Notes in Mathematics 2127,
  Definition 1.10 and Proposition 1.11, p. 16.
* A. Martínez, *Modular representation theory of finite groups*, Theorem 4.5 and Corollary 4.6,
  p. 26.
-/

public section

open CategoryTheory

namespace TauCeti

open _root_.MonoidAlgebra

section Restriction

variable {R S G H : Type*} [CommSemiring R] [CommSemiring S] [Group G] [Group H]

/-- Restriction of coefficients `z ↦ z_H` commutes with applying a ring homomorphism to the
coefficients. -/
theorem comapDomainLinearMap_mapRingHom (f : R →+* S) (ι : H →* G) (hι : Function.Injective ι)
    (x : MonoidAlgebra R G) :
    comapDomainLinearMap ι hι (mapRingHom G f x) =
      mapRingHom H f (comapDomainLinearMap ι hι x) := by
  ext h
  simp [coeff_mapRingHom]

/-- Restriction of coefficients on centres commutes with scalar extension: `(f_* z)_H = f_*(z_H)`
for `z ∈ Z(R[G])`. -/
theorem centerComapDomain_centerMapRingHom (f : R →+* S) (ι : H →* G)
    (hι : Function.Injective ι) (z : Subalgebra.center R (MonoidAlgebra R G)) :
    centerComapDomain ι hι (centerMapRingHom G f z) =
      centerMapRingHom H f (centerComapDomain ι hι z) :=
  Subtype.ext (by simp [comapDomainLinearMap_mapRingHom])

end Restriction

section ScalarExtension

variable {k k' G H : Type*} [Field k] [Field k'] [Group G] [Group H] [Finite G]

/-- The images of the central elements of `R[G]` span the centre of `S[G]` over `S`: they contain
the class sums. -/
theorem span_range_centerMapRingHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    Submodule.span S (Set.range (centerMapRingHom G f)) = ⊤ := by
  classical
  have := Fintype.ofFinite G
  rw [eq_top_iff, ← (classSumBasis (k := S) (G := G)).span_eq, Submodule.span_le]
  rintro _ ⟨C, rfl⟩
  exact Submodule.subset_span
    ⟨classSumCenter C, by rw [classSumBasis_apply, centerMapRingHom_classSumCenter]⟩

variable {ι : H →* G} {hι : Function.Injective ι}

/-- **Block induction survives scalar extension.** For a homomorphism of fields `f : k →+* k'`, if
`b^G = B` over `k`, then the images satisfy `(f_* b)^G = f_* B` over `k'`. -/
theorem IsInducedBlock.centerMapRingHom (f : k →+* k')
    {b : Subalgebra.center k (MonoidAlgebra k H)} {B : Subalgebra.center k (MonoidAlgebra k G)}
    (h : IsInducedBlock k ι hι b B) :
    IsInducedBlock k' ι hι (MonoidAlgebra.centerMapRingHom H f b)
      (MonoidAlgebra.centerMapRingHom G f B) := by
  have : Finite H := Finite.of_injective ι hι
  obtain ⟨φ, ψ, hφ, hψ, hrel⟩ := h.exists_algHom
  obtain ⟨φ', hφ', -⟩ := existsUnique_algHom_centerMapRingHom (G := H) f φ
  obtain ⟨ψ', hψ', -⟩ := existsUnique_algHom_centerMapRingHom (G := G) f ψ
  refine IsInducedBlock.of_apply_eq (h.isBlockIdempotent_left.centerMapRingHom f hφ)
    (h.isBlockIdempotent_right.centerMapRingHom f hψ) (φ := φ') (ψ := ψ')
    (by rw [hφ', hφ, map_one]) (by rw [hψ', hψ, map_one]) fun z => ?_
  -- Both sides are `k'`-linear in `z` and agree on the images of `Z(k[G])`, which span.
  have hext := LinearMap.ext_on (span_range_centerMapRingHom (G := G) f)
    (f := ψ'.toLinearMap) (g := φ'.toLinearMap ∘ₗ centerComapDomain ι hι) (by
      rintro _ ⟨w, rfl⟩
      simp [hψ', hrel, centerComapDomain_centerMapRingHom, hφ'])
  exact LinearMap.congr_fun hext z

/-- **Block induction descends along scalar extension.** For a homomorphism of fields
`f : k →+* k'` and blocks `e_b` of `k[H]` and `e_B` of `k[G]` with central characters over `k`,
`b^G = B` over `k` exactly when `(f_* b)^G = f_* B` over `k'`. -/
theorem isInducedBlock_centerMapRingHom_iff (f : k →+* k')
    {b : Subalgebra.center k (MonoidAlgebra k H)} {B : Subalgebra.center k (MonoidAlgebra k G)}
    (hb : IsBlockIdempotent b) (hB : IsBlockIdempotent B)
    {φ : Subalgebra.center k (MonoidAlgebra k H) →ₐ[k] k}
    {ψ : Subalgebra.center k (MonoidAlgebra k G) →ₐ[k] k} (hφ : φ b = 1) (hψ : ψ B = 1) :
    IsInducedBlock k' ι hι (MonoidAlgebra.centerMapRingHom H f b)
        (MonoidAlgebra.centerMapRingHom G f B) ↔
      IsInducedBlock k ι hι b B := by
  refine ⟨fun h' => IsInducedBlock.of_apply_eq hb hB hφ hψ fun z => f.injective ?_,
    fun h => h.centerMapRingHom f⟩
  have : Finite H := Finite.of_injective ι hι
  obtain ⟨φ', hφ', -⟩ := existsUnique_algHom_centerMapRingHom (G := H) f φ
  obtain ⟨ψ', hψ', -⟩ := existsUnique_algHom_centerMapRingHom (G := G) f ψ
  have := h'.apply_eq (φ := φ') (ψ := ψ') (by rw [hφ', hφ, map_one]) (by rw [hψ', hψ, map_one])
    (MonoidAlgebra.centerMapRingHom G f z)
  rwa [hψ', centerComapDomain_centerMapRingHom, hφ'] at this

/-- **Block induction over a splitting field is unchanged by scalar extension.** Let `k` split `G`
and `H` (every simple finite-dimensional representation has a one-dimensional endomorphism
space) and `f : k →+* k'` a homomorphism of fields. For blocks `e_b` of `k[H]` and `e_B` of
`k[G]`, `b^G = B` over `k` exactly when `(f_* b)^G = f_* B` over `k'`. -/
theorem isInducedBlock_centerMapRingHom_iff_of_scalarSchur
    (hkG : ∀ V : FDRep k G, Simple V → Module.finrank k (V ⟶ V) = 1)
    (hkH : ∀ V : FDRep k H, Simple V → Module.finrank k (V ⟶ V) = 1) (f : k →+* k')
    {b : Subalgebra.center k (MonoidAlgebra k H)} {B : Subalgebra.center k (MonoidAlgebra k G)}
    (hb : IsBlockIdempotent b) (hB : IsBlockIdempotent B) :
    IsInducedBlock k' ι hι (MonoidAlgebra.centerMapRingHom H f b)
        (MonoidAlgebra.centerMapRingHom G f B) ↔
      IsInducedBlock k ι hι b B := by
  have : Finite H := Finite.of_injective ι hι
  obtain ⟨φ, hφ⟩ := hb.exists_algHom_apply_eq_one_of_scalarSchur hkH
  obtain ⟨ψ, hψ⟩ := hB.exists_algHom_apply_eq_one_of_scalarSchur hkG
  exact isInducedBlock_centerMapRingHom_iff f hb hB hφ hψ

/-- **Block induction over an extension of a splitting field comes from `k`.** Let `k` split `G`
and `H` and `f : k →+* k'` a homomorphism of fields. Blocks `e_{b'}` of `k'[H]` and `e_{B'}` of
`k'[G]` satisfy `b'^G = B'` exactly when they are the images of blocks `e_b` of `k[H]` and `e_B` of
`k[G]` with `b^G = B`. -/
theorem isInducedBlock_iff_exists_centerMapRingHom_of_scalarSchur
    (hkG : ∀ V : FDRep k G, Simple V → Module.finrank k (V ⟶ V) = 1)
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
    obtain ⟨B, hB, rfl⟩ :=
      exists_isBlockIdempotent_centerMapRingHom_eq_of_scalarSchur hkG f h'.isBlockIdempotent_right
    exact ⟨b, B, (isInducedBlock_centerMapRingHom_iff_of_scalarSchur hkG hkH f hb hB).1 h', rfl,
      rfl⟩
  · rintro ⟨b, B, h, rfl, rfl⟩
    exact h.centerMapRingHom f

end ScalarExtension

section Split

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

end Split

end TauCeti
