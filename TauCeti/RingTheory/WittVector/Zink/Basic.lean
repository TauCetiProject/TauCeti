/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ideal.Decaying
public import TauCeti.RingTheory.WittVector.ResidueSection
import TauCeti.Algebra.CharP.RingHom
import TauCeti.RingTheory.WittVector.MapEquiv

/-!
# Zink's coefficient ring

Let `k` be a perfect ring of characteristic `p`, and let `π : R →+* k` be a surjection along whose
kernel `𝔞` the ring `R` is complete; the main example is a complete local ring with perfect
residue field `k`. Zink's coefficient ring `W^(R)` (Zink writes `W` with a hat) is the subring of
`W(R)` which is the sum of a canonical copy of `W(k)` and of Zink's ideal `W^(𝔞)` of the Witt
vectors with coordinates in `𝔞` tending to zero `𝔞`-adically (`WittVector.decayingIdeal`). It is the
coefficient ring of Dieudonné displays over `R`.

The canonical copy of `W(k)` is the image of the section `s : W(k) →+* W(R)` of the reduction
`W(π) : W(R) → W(k)` constructed in `TauCeti.RingTheory.WittVector.ResidueSection`
(`RingHom.residueSection π hπ`). No ring section `k → R` is needed.

Since `W^(𝔞)` is an ideal of `W(R)` and `s` is a ring homomorphism, the Witt vectors `x` with
`x - s (W(π) x) ∈ W^(𝔞)` form a subring `RingHom.zinkRing π hπ`, stable under the Frobenius
(`RingHom.frobenius_mem_zinkRing`, `RingHom.zinkRingFrobenius`). Its elements are exactly the sums
`s y + z` with `z ∈ W^(𝔞)` (`RingHom.mem_zinkRing_iff_exists`). The reduction `W^(R) → W(k)`
(`RingHom.zinkRingReduction`) is surjective with kernel `W^(𝔞)`, the section `s` corestricts to a
ring homomorphism `W(k) → W^(R)` splitting it (`RingHom.zinkRingSection`), and
`x ↦ (W(π) x, x - s (W(π) x))` is the canonical additive splitting `W^(R) ≃ W(k) × W^(𝔞)`
(`RingHom.zinkRingAddEquiv`).

Zink's ring is stable under `x ↦ V (a x)` as soon as it contains `V a`
(`RingHom.verschiebung_mul_mem_zinkRing`), since `V (a F w) = V a * w` and the Frobenius of `W(k)`
is bijective; so it is stable under the Verschiebung as soon as it contains `V 1`. For odd `p` it
does (`RingHom.verschiebung_mem_zinkRing`), because `p - V 1 ∈ W^(𝔞)`
(`WittVector.natCast_sub_verschiebung_one_mem_decayingIdeal`). It also does for every `p` when `R`
has characteristic `p` (`RingHom.verschiebung_mem_zinkRing_of_charP`), because then
`V 1 = V (F 1) = p`. For `p = 2` it fails in general, for instance for `R = ℤ₂`: the coordinates of
`2 - V 1` over `ℤ₂` all have `2`-adic valuation one. Lau's modified Verschiebung, which preserves
Zink's ring for every `p`, is in `TauCeti.RingTheory.WittVector.Zink.Verschiebung`.

A ring homomorphism `f : R → R'` lying over a ring homomorphism `k → k'` of the residue rings maps
Zink's ring into Zink's ring (`RingHom.map_mem_zinkRing`), and for `R = k` Zink's ring is all of
`W(k)` (`RingHom.zinkRing_eq_top`).

## Main definitions

* `RingHom.zinkRing π hπ`: Zink's coefficient ring `W^(R)`, a subring of `W(R)`.
* `RingHom.zinkRingReduction π hπ`: the reduction `W^(R) →+* W(k)`.
* `RingHom.zinkRingSection π hπ`: the canonical lift `W(k) →+* W^(R)`, a section of the reduction.
* `RingHom.zinkRingFrobenius π hπ`: the Frobenius endomorphism of `W^(R)`.
* `RingHom.zinkRingAddEquiv π hπ`: the additive splitting `W^(R) ≃+ W(k) × W^(𝔞)`.

## Main results

* `RingHom.mem_zinkRing_iff_exists`: `W^(R) = s(W(k)) + W^(𝔞)`.
* `RingHom.frobenius_mem_zinkRing`: `W^(R)` is stable under the Frobenius.
* `RingHom.verschiebung_mem_zinkRing`, `RingHom.verschiebung_mem_zinkRing_of_charP`: `W^(R)` is
  stable under the Verschiebung when `p` is odd, and when `R` has characteristic `p`.
* `RingHom.map_mem_zinkRing`: functoriality of `W^(R)` in `R` and `k`.
* `RingHom.zinkRingReduction_surjective`, `RingHom.zinkRingReduction_eq_zero_iff`: the reduction
  `W^(R) → W(k)` is surjective with kernel `W^(𝔞)`.
* `RingHom.zinkRingReduction_comp_zinkRingSection`: `zinkRingSection` splits the reduction.
* `RingHom.zinkRingFrobenius_zinkRingSection`, `RingHom.zinkRingReduction_comp_zinkRingFrobenius`:
  the canonical lift and the reduction commute with the Frobenius.

## References

* T. Zink, *A Dieudonné theory for p-divisible groups*, in: Class Field Theory – Its Centenary and
  Prospect, Adv. Stud. Pure Math. 30 (2001), §2: the construction of `W^(R)`, and Lemma 2, its
  stability under the Frobenius and the Verschiebung.
* T. Zink, *The display of a formal p-divisible group*, Astérisque 278 (2002), §1.
* E. Lau, *Relations between Dieudonné displays and crystalline Dieudonné theory*, Algebra Number
  Theory 8 (2014), §1B.
-/

public section

noncomputable section

namespace RingHom

open WittVector

variable {p : ℕ} [Fact p.Prime] {k R : Type*} [CommRing k] [CharP k p] [PerfectRing k p]
  [CommRing R] (π : R →+* k) (hπ : Function.Surjective π) [IsAdicComplete (ker π) R]

local notation "𝕎" => WittVector p

/-! ### Zink's ring -/

/-- **Zink's coefficient ring** `W^(R)`: the subring of `W(R)` of the Witt vectors `x` whose
difference `x - s (W(π) x)` with the canonical lift of their reduction lies in Zink's ideal
`W^(𝔞)` of Witt vectors with coordinates in `𝔞 = ker π` tending to zero `𝔞`-adically. Its elements
are the sums `s y + z` with `y ∈ W(k)` and `z ∈ W^(𝔞)` (`mem_zinkRing_iff_exists`). -/
def zinkRing : Subring (𝕎 R) :=
  let q := Ideal.Quotient.mk (decayingIdeal p (ker π))
  (q.eqLocus (q.comp ((residueSection π hπ).comp (map π)))).copy
    {x | x - residueSection π hπ (map π x) ∈ decayingIdeal p (ker π)}
    (Set.ext fun _ ↦ Ideal.Quotient.eq.symm)

variable {π hπ}

/-- A Witt vector lies in Zink's ring exactly when it differs from the canonical lift of its
reduction by an element of `W^(𝔞)`. -/
theorem mem_zinkRing_iff {x : 𝕎 R} :
    x ∈ zinkRing π hπ ↔ x - residueSection π hπ (map π x) ∈ decayingIdeal p (ker π) :=
  Iff.rfl

variable (π hπ) in
/-- The canonical lift `s y` of `y ∈ W(k)` lies in Zink's ring. -/
@[simp]
theorem residueSection_mem_zinkRing (y : 𝕎 k) : residueSection π hπ y ∈ zinkRing π hπ := by
  simp [mem_zinkRing_iff]

/-- Zink's ideal `W^(𝔞)` is contained in Zink's ring. -/
theorem mem_zinkRing_of_mem_decayingIdeal {x : 𝕎 R} (hx : x ∈ decayingIdeal p (ker π)) :
    x ∈ zinkRing π hπ := by
  rwa [mem_zinkRing_iff, map_eq_zero_of_mem_decayingIdeal π hx, map_zero, sub_zero]

/-- **`W^(R) = s(W(k)) + W^(𝔞)`**: the elements of Zink's ring are the sums `s y + z` of a
canonical lift and an element of Zink's ideal. -/
theorem mem_zinkRing_iff_exists {x : 𝕎 R} :
    x ∈ zinkRing π hπ ↔
      ∃ y, ∃ z ∈ decayingIdeal p (ker π), residueSection π hπ y + z = x := by
  refine ⟨fun hx ↦ ⟨map π x, _, mem_zinkRing_iff.1 hx, add_sub_cancel _ _⟩, ?_⟩
  rintro ⟨y, z, hz, rfl⟩
  exact add_mem (residueSection_mem_zinkRing π hπ y) (mem_zinkRing_of_mem_decayingIdeal hz)

/-- A Witt vector of Zink's ring that reduces to zero in `W(k)` lies in Zink's ideal `W^(𝔞)`. -/
theorem mem_decayingIdeal_of_mem_zinkRing {x : 𝕎 R} (hx : x ∈ zinkRing π hπ) (h : map π x = 0) :
    x ∈ decayingIdeal p (ker π) := by
  simpa [mem_zinkRing_iff, h] using hx

/-- Zink's ring is stable under the Witt vector Frobenius. -/
theorem frobenius_mem_zinkRing {x : 𝕎 R} (hx : x ∈ zinkRing π hπ) :
    frobenius x ∈ zinkRing π hπ := by
  rw [mem_zinkRing_iff, WittVector.map_frobenius, ← frobenius_residueSection, ← map_sub]
  exact frobenius_mem_decayingIdeal (mem_zinkRing_iff.1 hx)

variable (π hπ) in
/-- For odd `p`, the Verschiebung `V 1` lies in Zink's ring: it differs from `p` by an element of
`W^(𝔞)`. For `p = 2` this fails in general, for instance over `ℤ₂`, which is why Lau modifies
the Verschiebung of Zink's ring at `p = 2`. -/
theorem verschiebung_one_mem_zinkRing (hp2 : p ≠ 2) : verschiebung 1 ∈ zinkRing π hπ := by
  have h := mem_zinkRing_of_mem_decayingIdeal (hπ := hπ)
    (natCast_sub_verschiebung_one_mem_decayingIdeal hp2 (π.natCast_mem_ker p))
  simpa using sub_mem (natCast_mem (zinkRing π hπ) p) h

variable (π hπ) in
/-- For `R` of characteristic `p`, the Verschiebung `V 1 = V (F 1) = p` lies in Zink's ring. -/
theorem verschiebung_one_mem_zinkRing_of_charP [CharP R p] :
    verschiebung 1 ∈ zinkRing π hπ := by
  have h : verschiebung (1 : 𝕎 R) = p := by simpa using verschiebung_frobenius (1 : 𝕎 R)
  exact h ▸ natCast_mem _ p

/-- If `V a` lies in Zink's ring, then so does `V (a x)` for every `x` in Zink's ring. On
`s(W(k))` this is `V (a s (F y)) = V (a F (s y)) = V a * s y`, and `V` preserves `W^(𝔞)`, which is
an ideal of `W(R)`. -/
theorem verschiebung_mul_mem_zinkRing {a x : 𝕎 R} (hV : verschiebung a ∈ zinkRing π hπ)
    (hx : x ∈ zinkRing π hπ) : verschiebung (a * x) ∈ zinkRing π hπ := by
  obtain ⟨y, z, hz, rfl⟩ := mem_zinkRing_iff_exists.1 hx
  rw [mul_add, map_add]
  refine add_mem ?_ (mem_zinkRing_of_mem_decayingIdeal
    (verschiebung_mem_decayingIdeal_iff.2 (Ideal.mul_mem_left _ a hz)))
  obtain ⟨y, rfl⟩ := (frobenius_bijective p k).surjective y
  rw [← frobenius_residueSection, verschiebung_mul_frobenius]
  exact mul_mem hV (residueSection_mem_zinkRing π hπ y)

/-- For odd `p`, Zink's ring is stable under the Verschiebung. -/
theorem verschiebung_mem_zinkRing (hp2 : p ≠ 2) {x : 𝕎 R} (hx : x ∈ zinkRing π hπ) :
    verschiebung x ∈ zinkRing π hπ := by
  simpa using verschiebung_mul_mem_zinkRing (verschiebung_one_mem_zinkRing π hπ hp2) hx

/-- For `R` of characteristic `p`, including `p = 2`, Zink's ring is stable under the
Verschiebung. -/
theorem verschiebung_mem_zinkRing_of_charP [CharP R p] {x : 𝕎 R} (hx : x ∈ zinkRing π hπ) :
    verschiebung x ∈ zinkRing π hπ := by
  simpa using verschiebung_mul_mem_zinkRing (verschiebung_one_mem_zinkRing_of_charP π hπ) hx

/-- Zink's ring is functorial in `R` and `k`: for a commutative square `π' ∘ f = g ∘ π` with
`f : R →+* R'` and `g : k →+* k'`, the map `W(f)` carries Zink's ring of `R` into Zink's ring
of `R'`. -/
theorem map_mem_zinkRing {R' k' : Type*} [CommRing R'] [CommRing k'] [CharP k' p]
    [PerfectRing k' p] {x : 𝕎 R} {π' : R' →+* k'} (hπ' : Function.Surjective π')
    [IsAdicComplete (ker π') R'] {f : R →+* R'} {g : k →+* k'} (hf : π'.comp f = g.comp π)
    (hx : x ∈ zinkRing π hπ) : map f x ∈ zinkRing π' hπ' := by
  have hmap : map π' (map f x) = map g (map π x) := by
    rw [← comp_apply (map π'), ← WittVector.map_comp, hf, WittVector.map_comp,
      comp_apply]
  rw [mem_zinkRing_iff, hmap, ← map_residueSection_of_comp_eq (hπ := hπ) hπ' hf, ← map_sub]
  refine map_mem_decayingIdeal f ?_ (mem_zinkRing_iff.1 hx)
  rw [comap_ker, hf, ← comap_ker]
  exact Ideal.ker_le_comap π

variable (π hπ) in
/-- For an injective `π`, that is for `R = k`, Zink's ring is all of `W(k)`. -/
theorem zinkRing_eq_top (hinj : Function.Injective π) : zinkRing π hπ = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ mem_zinkRing_iff.2 ?_
  have : x - residueSection π hπ (map π x) = 0 :=
    map_injective π hinj (by rw [map_sub, map_residueSection, sub_self, map_zero])
  rw [this]
  exact zero_mem _

/-! ### The reduction to `W(k)` and the additive splitting -/

variable (π hπ) in
/-- The reduction `W^(R) →+* W(k)` of Zink's ring, the restriction of `W(π)`. It is surjective
(`zinkRingReduction_surjective`) with kernel `W^(𝔞)` (`zinkRingReduction_eq_zero_iff`). -/
def zinkRingReduction : zinkRing π hπ →+* 𝕎 k :=
  (map π).domRestrict (zinkRing π hπ)

@[simp]
theorem zinkRingReduction_apply (x : zinkRing π hπ) : zinkRingReduction π hπ x = map π x :=
  domRestrict_apply _ _

variable (π hπ) in
/-- The canonical lift `W(k) →+* W^(R)` into Zink's ring, the corestriction of
`residueSection π hπ`. It is a section of the reduction `W^(R) → W(k)`
(`zinkRingReduction_comp_zinkRingSection`). -/
def zinkRingSection : 𝕎 k →+* zinkRing π hπ :=
  (residueSection π hπ).codRestrict (zinkRing π hπ) (residueSection_mem_zinkRing π hπ)

@[simp]
theorem coe_zinkRingSection (y : 𝕎 k) :
    (zinkRingSection π hπ y : 𝕎 R) = residueSection π hπ y :=
  codRestrict_apply _ _ _ _

variable (π hπ) in
/-- `zinkRingSection π hπ` is a section of the reduction `W^(R) → W(k)`. -/
@[simp]
theorem zinkRingReduction_comp_zinkRingSection :
    (zinkRingReduction π hπ).comp (zinkRingSection π hπ) = .id (𝕎 k) :=
  ext fun y ↦ by simp

variable (π hπ) in
/-- The reduction `W^(R) → W(k)` is surjective, split by `zinkRingSection π hπ`. -/
theorem zinkRingReduction_surjective : Function.Surjective (zinkRingReduction π hπ) :=
  fun y ↦ ⟨zinkRingSection π hπ y, by simp⟩

/-- The kernel of the reduction `W^(R) → W(k)` is Zink's ideal `W^(𝔞)`. -/
theorem zinkRingReduction_eq_zero_iff {x : zinkRing π hπ} :
    zinkRingReduction π hπ x = 0 ↔ (x : 𝕎 R) ∈ decayingIdeal p (ker π) :=
  ⟨mem_decayingIdeal_of_mem_zinkRing x.property, map_eq_zero_of_mem_decayingIdeal π⟩

variable (π hπ) in
/-- The Frobenius of Zink's ring, the restriction of the Witt vector Frobenius of `W(R)`. -/
def zinkRingFrobenius : zinkRing π hπ →+* zinkRing π hπ :=
  frobenius.restrict (zinkRing π hπ) (zinkRing π hπ) fun _ hx ↦ frobenius_mem_zinkRing hx

@[simp]
theorem coe_zinkRingFrobenius (x : zinkRing π hπ) :
    (zinkRingFrobenius π hπ x : 𝕎 R) = frobenius (x : 𝕎 R) :=
  coe_restrict_apply _ _ _ _ _

/-- The canonical lift `W(k) → W^(R)` commutes with the Frobenius. -/
@[simp]
theorem zinkRingFrobenius_zinkRingSection (y : 𝕎 k) :
    zinkRingFrobenius π hπ (zinkRingSection π hπ y) = zinkRingSection π hπ (frobenius y) :=
  Subtype.ext (by simp)

variable (π hπ) in
/-- The reduction `W^(R) → W(k)` commutes with the Frobenius. -/
@[simp]
theorem zinkRingReduction_comp_zinkRingFrobenius :
    (zinkRingReduction π hπ).comp (zinkRingFrobenius π hπ) =
      frobenius.comp (zinkRingReduction π hπ) :=
  ext fun x ↦ by simp

variable (π hπ) in
/-- **The canonical additive splitting** `W^(R) ≃ W(k) × W^(𝔞)`, sending `x` to its reduction
`W(π) x` and to its difference `x - s (W(π) x)` with the canonical lift of that reduction. The
inverse sends `(y, z)` to `s y + z` (`zinkRingAddEquiv_symm_apply`). -/
def zinkRingAddEquiv : zinkRing π hπ ≃+ 𝕎 k × decayingIdeal p (ker π) where
  toFun x :=
    (map π x, ⟨x - residueSection π hπ (map π x), mem_zinkRing_iff.1 x.property⟩)
  invFun yz :=
    zinkRingSection π hπ yz.1 + ⟨yz.2, mem_zinkRing_of_mem_decayingIdeal yz.2.property⟩
  left_inv x := Subtype.ext (by simp)
  right_inv yz := by
    have hz := map_eq_zero_of_mem_decayingIdeal π yz.2.property
    refine Prod.ext ?_ (Subtype.ext ?_) <;> simp [hz]
  map_add' x y := by
    refine Prod.ext (map_add _ _ _) (Subtype.ext ?_)
    simp only [Prod.snd_add, Submodule.coe_add, Subring.coe_add, map_add]
    ring

@[simp]
theorem zinkRingAddEquiv_apply_fst (x : zinkRing π hπ) :
    (zinkRingAddEquiv π hπ x).1 = map π x :=
  (rfl)

@[simp]
theorem zinkRingAddEquiv_apply_snd (x : zinkRing π hπ) :
    ((zinkRingAddEquiv π hπ x).2 : 𝕎 R) = x - residueSection π hπ (map π x) :=
  (rfl)

@[simp]
theorem zinkRingAddEquiv_symm_apply (yz : 𝕎 k × decayingIdeal p (ker π)) :
    ((zinkRingAddEquiv π hπ).symm yz : 𝕎 R) = residueSection π hπ yz.1 + yz.2 :=
  (rfl)

end RingHom
