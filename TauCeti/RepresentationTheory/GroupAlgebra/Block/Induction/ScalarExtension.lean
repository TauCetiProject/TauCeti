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
over `k`, then the images satisfy `(f_* b)^G = f_* B` over `k'`, and conversely when `b` has a
central character over `k`. The central characters over `k'` extend those over `k`
(`TauCeti.existsUnique_algHom_centerMapRingHom`), restriction of coefficients `z ↦ z_H` commutes
with `f_*` (`TauCeti.centerComapDomain_centerMapRingHom`), and the images of the class sums span
`Z(k'[G])` over `k'`, so the defining relation over `k'` reduces to the one over `k`. Conversely,
if `(f_* b)^G = B'` over `k'`, then `z ↦ λ_b(z_H)` is multiplicative after applying the injective
`f`, so it is the central character of a block `e_B` of `k[G]` with `b^G = B` and `f_* B = B'`.

Over a field `k` that splits `H` (every simple finite-dimensional representation has a
one-dimensional endomorphism space) every block of `k[H]` has a central character
(`TauCeti.IsBlockIdempotent.exists_algHom_apply_eq_one_of_scalarSchur`), so the results of
`TauCeti.IsInducedBlock` over an algebraically closed field hold over `k`, and the induced pairs of
blocks of `k'[H]` and `k'[G]` are the images of those over `k`.

## Main results

* `TauCeti.IsInducedBlock.centerMapRingHom`: `b^G = B` over `k` gives `(f_* b)^G = f_* B` over
  `k'`.
* `TauCeti.IsInducedBlock.exists_isInducedBlock_centerMapRingHom_eq`: if `b` has a central
  character over `k`, every `(f_* b)^G` over `k'` is the image of `b^G` over `k`.
* `TauCeti.isInducedBlock_centerMapRingHom_iff`: the converse of the first, for blocks `b` with
  central characters.
* `TauCeti.isInducedBlock_centerMapRingHom_iff_of_scalarSchur`: over a field splitting `H`, block
  induction is unchanged by scalar extension.
* `TauCeti.isInducedBlock_iff_exists_centerMapRingHom_of_scalarSchur`: over a field splitting `H`,
  block induction over `k'` is the image of block induction over `k`.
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

/-- Restriction of coefficients on centres commutes with scalar extension: `(f_* z)_H = f_*(z_H)`
for `z ∈ Z(R[G])`. -/
@[simp]
theorem centerComapDomain_centerMapRingHom (f : R →+* S) (ι : H →* G)
    (hι : Function.Injective ι) (z : Subalgebra.center R (MonoidAlgebra R G)) :
    centerComapDomain ι hι (centerMapRingHom G f z) =
      centerMapRingHom H f (centerComapDomain ι hι z) :=
  Subtype.ext (by simp)

end Restriction

section ScalarExtension

variable {k k' G H : Type*} [Field k] [Field k'] [Group G] [Group H] [Finite G]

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
      simp [hψ', hrel, hφ'])
  exact LinearMap.congr_fun hext z

/-- **Block induction descends along scalar extension.** Let `f : k →+* k'` be a homomorphism of
fields and `e_b` a block idempotent of `k[H]` with a central character `φ` over `k`. If
`(f_* b)^G = B'` over `k'`, then `B'` is the image `f_* B` of a block `e_B` of `k[G]` with
`b^G = B` over `k`. -/
theorem IsInducedBlock.exists_isInducedBlock_centerMapRingHom_eq (f : k →+* k')
    {b : Subalgebra.center k (MonoidAlgebra k H)} (hb : IsBlockIdempotent b)
    {φ : Subalgebra.center k (MonoidAlgebra k H) →ₐ[k] k} (hφ : φ b = 1)
    {B' : Subalgebra.center k' (MonoidAlgebra k' G)}
    (h' : IsInducedBlock k' ι hι (MonoidAlgebra.centerMapRingHom H f b) B') :
    ∃ B, IsInducedBlock k ι hι b B ∧ MonoidAlgebra.centerMapRingHom G f B = B' := by
  have : Finite H := Finite.of_injective ι hι
  obtain ⟨φ', ψ', hφ', -, hrel⟩ := h'.exists_algHom
  have key (z : Subalgebra.center k (MonoidAlgebra k G)) :
      f (φ (centerComapDomain ι hι z)) = ψ' (MonoidAlgebra.centerMapRingHom G f z) := by
    rw [hrel, centerComapDomain_centerMapRingHom, hb.apply_centerMapRingHom f hφ hφ']
  -- `z ↦ φ(z_H)` is multiplicative over `k'` after applying the injective `f`, so over `k`.
  let ψ : Subalgebra.center k (MonoidAlgebra k G) →ₐ[k] k :=
    AlgHom.ofLinearMap (φ.toLinearMap ∘ₗ centerComapDomain ι hι) (by simp) fun z w =>
      f.injective (by simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, key])
  obtain ⟨B, ⟨hB, hψ⟩, -⟩ := existsUnique_isBlockIdempotent_apply_eq_one ψ
  have h := IsInducedBlock.of_apply_eq hb hB hφ hψ fun _ => rfl
  exact ⟨B, h, (h.centerMapRingHom f).unique h'⟩

/-- **Block induction is unchanged by scalar extension.** For a homomorphism of fields
`f : k →+* k'`, a block idempotent `e_b` of `k[H]` with a central character over `k`, and `B` in
`Z(k[G])`, `b^G = B` over `k` exactly when `(f_* b)^G = f_* B` over `k'`. -/
theorem isInducedBlock_centerMapRingHom_iff (f : k →+* k')
    {b : Subalgebra.center k (MonoidAlgebra k H)} {B : Subalgebra.center k (MonoidAlgebra k G)}
    (hb : IsBlockIdempotent b) {φ : Subalgebra.center k (MonoidAlgebra k H) →ₐ[k] k}
    (hφ : φ b = 1) :
    IsInducedBlock k' ι hι (MonoidAlgebra.centerMapRingHom H f b)
        (MonoidAlgebra.centerMapRingHom G f B) ↔
      IsInducedBlock k ι hι b B := by
  refine ⟨fun h' => ?_, fun h => h.centerMapRingHom f⟩
  obtain ⟨B₀, h₀, hB₀⟩ := h'.exists_isInducedBlock_centerMapRingHom_eq f hb hφ
  -- `f_*` is injective since `f` is.
  have : B₀ = B := Subtype.ext <| MonoidAlgebra.ext <| Finsupp.ext fun g => f.injective <| by
    simpa using congr(($hB₀ : MonoidAlgebra k' G).coeff g)
  rwa [this] at h₀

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
