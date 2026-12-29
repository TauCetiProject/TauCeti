/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ideal.Decaying
public import TauCeti.RingTheory.WittVector.Zink.Section
import TauCeti.RingTheory.WittVector.Frobenius.Basic

/-!
# Zink's coefficient ring `W^(R)`

Let `k` be a perfect ring of characteristic `p`, and let `π : R →+* k` be surjective with `R`
complete for the `ker π`-adic topology, for instance a complete local ring with perfect residue
field `k`. Zink's coefficient ring `W^(R) ⊆ W(R)` (Zink writes `W` with a hat;
`TauCeti.WittVector.zinkRing hπ`) consists of the Witt vectors `x` such that `x - s(W(π) x)` lies
in Zink's ideal `W^(ker π)` of Witt vectors whose coordinates lie in `ker π` and tend to zero
(`WittVector.decayingIdeal`), where `s : W(k) →+* W(R)` is the canonical section of `W(π)`
(`TauCeti.WittVector.residueSection`). In other words `W^(R) = s(W(k)) ⊕ W^(ker π)`
(`TauCeti.WittVector.zinkRingEquivProd`). It is the coefficient ring of Dieudonné displays over
`R`.

It is a subring because `s` is a ring homomorphism and `W^(ker π)` is an ideal of `W(R)`. The
reduction `W^(R) → W(k)` (`TauCeti.WittVector.zinkRingReduction`) is surjective with kernel
`W^(ker π)`, and `W^(R)` is stable under the Witt vector Frobenius
(`TauCeti.WittVector.frobenius_mem_zinkRing`), since `s` commutes with it. For `R = k` one has
`W^(k) = W(k)` (`TauCeti.WittVector.zinkRing_eq_top_of_injective`). In general `W^(R)` is a proper
subring: over `k[ε] ⧸ (ε ^ 2)` the Witt vector all of whose coordinates are `ε` lies in the kernel
`W((ε))` of `W(π)` but not in `W^((ε))` (`WittVector.mem_decayingIdeal_iff_of_isNilpotent`), so
it is not in `W^(R)` (`TauCeti.WittVector.map_eq_zero_iff_mem_decayingIdeal`). The construction is
natural for maps of such rings over `k` (`TauCeti.WittVector.map_mem_zinkRing`).

## Main definitions

* `TauCeti.WittVector.zinkRing hπ`: Zink's ring `W^(R)`, a subring of `W(R)`.
* `TauCeti.WittVector.zinkRingReduction hπ`: the reduction `W^(R) →+* W(k)`.
* `TauCeti.WittVector.zinkRingEquivProd hπ`: the canonical additive splitting
  `W^(R) ≃+ W(k) × W^(ker π)`.

## Main results

* `TauCeti.WittVector.mem_zinkRing_iff_exists`: `x ∈ W^(R)` exactly when `x = s y + d` with
  `d ∈ W^(ker π)`.
* `TauCeti.WittVector.zinkRingReduction_surjective`, `TauCeti.WittVector.mem_ker_zinkRingReduction`:
  the reduction to `W(k)` is surjective with kernel `W^(ker π)`.
* `TauCeti.WittVector.frobenius_mem_zinkRing`: `W^(R)` is stable under Frobenius.
* `TauCeti.WittVector.zinkRing_eq_top_of_injective`: `W^(k) = W(k)`.
* `TauCeti.WittVector.map_mem_zinkRing`: functoriality in `R`.

## References

* T. Zink, *The display of a formal p-divisible group*, Astérisque 278 (2002), §1.
* E. Lau, *Relations between Dieudonné displays and crystalline Dieudonné theory*, Algebra Number
  Theory 8 (2014), §1B.
-/

public section

noncomputable section

namespace TauCeti.WittVector

open _root_.WittVector

variable {p : ℕ} [hp : Fact p.Prime] {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p]
  {R : Type*} [CommRing R] {π : R →+* k} (hπ : Function.Surjective π)
  [IsAdicComplete (RingHom.ker π) R]

local notation "𝕎" => _root_.WittVector p

/-- **Zink's coefficient ring** `W^(R)`: the Witt vectors `x` over `R` such that `x - s(W(π) x)`
lies in Zink's ideal `W^(ker π)` of Witt vectors with coordinates in `ker π` tending to zero, where
`s` is the canonical section of `W(π)`. -/
def zinkRing : Subring (𝕎 R) where
  carrier := {x | x - residueSection hπ (map π x) ∈ decayingIdeal p (RingHom.ker π)}
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, map_mul] at hx hy ⊢
    have : x * y - residueSection hπ (map π x) * residueSection hπ (map π y) =
        (x - residueSection hπ (map π x)) * y +
          residueSection hπ (map π x) * (y - residueSection hπ (map π y)) := by ring
    rw [this]
    exact add_mem (Ideal.mul_mem_right _ _ hx) (Ideal.mul_mem_left _ _ hy)
  one_mem' := by simp
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, map_add] at hx hy ⊢
    convert add_mem hx hy using 1
    ring
  zero_mem' := by simp
  neg_mem' {x} hx := by
    simp only [Set.mem_ofPred_eq, map_neg] at hx ⊢
    convert neg_mem hx using 1
    ring

variable {hπ}
variable {x : WittVector p R}

theorem mem_zinkRing_iff :
    x ∈ zinkRing hπ ↔ x - residueSection hπ (map π x) ∈ decayingIdeal p (RingHom.ker π) :=
  Iff.rfl

omit [CharP k p] [PerfectRing k p] [IsAdicComplete (RingHom.ker π) R] in
/-- Witt vectors in `W^(ker π) ⊆ W(ker π)` are killed by `W(π)`. -/
private theorem map_eq_zero_of_mem_decayingIdeal (hx : x ∈ decayingIdeal p (RingHom.ker π)) :
    map π x = 0 := by
  rw [← RingHom.mem_ker, ker_map]
  exact decayingIdeal_le_ideal hx

/-- Zink's ideal `W^(ker π)` is contained in Zink's ring. -/
theorem mem_zinkRing_of_mem_decayingIdeal (hx : x ∈ decayingIdeal p (RingHom.ker π)) :
    x ∈ zinkRing hπ := by
  rwa [mem_zinkRing_iff, map_eq_zero_of_mem_decayingIdeal hx, map_zero, sub_zero]

variable (hπ) in
/-- The canonical section of `W(π)` takes values in Zink's ring. -/
theorem residueSection_mem_zinkRing (y : 𝕎 k) : residueSection hπ y ∈ zinkRing hπ := by
  simp [mem_zinkRing_iff]

/-- **The splitting `W^(R) = s(W(k)) ⊕ W^(ker π)`.** A Witt vector lies in Zink's ring exactly
when it is `s y + d` for some `y ∈ W(k)` and `d ∈ W^(ker π)`. -/
theorem mem_zinkRing_iff_exists :
    x ∈ zinkRing hπ ↔
      ∃ y : 𝕎 k, ∃ d ∈ decayingIdeal p (RingHom.ker π), residueSection hπ y + d = x := by
  refine ⟨fun hx ↦ ⟨map π x, _, hx, add_sub_cancel _ _⟩, ?_⟩
  rintro ⟨y, d, hd, rfl⟩
  exact add_mem (residueSection_mem_zinkRing hπ y) (mem_zinkRing_of_mem_decayingIdeal hd)

/-- An element of Zink's ring lies in `W^(ker π)` exactly when its reduction to `W(k)` vanishes. -/
theorem map_eq_zero_iff_mem_decayingIdeal (hx : x ∈ zinkRing hπ) :
    map π x = 0 ↔ x ∈ decayingIdeal p (RingHom.ker π) := by
  refine ⟨fun h ↦ ?_, map_eq_zero_of_mem_decayingIdeal⟩
  simpa [h] using mem_zinkRing_iff.1 hx

/-- Zink's ring is stable under the Witt vector Frobenius. -/
theorem frobenius_mem_zinkRing (hx : x ∈ zinkRing hπ) : frobenius x ∈ zinkRing hπ := by
  rw [mem_zinkRing_iff, map_frobenius, residueSection_frobenius, ← map_sub]
  exact frobenius_mem_decayingIdeal (mem_zinkRing_iff.1 hx)

variable (hπ) in
/-- If `π` is injective, so that `R` is the perfect ring `k` itself, then Zink's ring is all of
`W(R)`. -/
theorem zinkRing_eq_top_of_injective (hinj : Function.Injective π) : zinkRing hπ = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  have hx : residueSection hπ (map π x) = x :=
    map_injective π hinj (map_residueSection hπ (map π x))
  simp [mem_zinkRing_iff, hx]

/-- **Functoriality of Zink's ring.** If `f : R →+* R'` is compatible with surjections
`π : R →+* k` and `π' : R' →+* k` along which `R` and `R'` are complete, then `W(f)` carries
`W^(R)` into `W^(R')`. -/
theorem map_mem_zinkRing {R' : Type*} [CommRing R'] {π' : R' →+* k}
    {hπ' : Function.Surjective π'} [IsAdicComplete (RingHom.ker π') R'] {f : R →+* R'}
    (hf : π'.comp f = π) (hx : x ∈ zinkRing hπ) : map f x ∈ zinkRing hπ' := by
  have hmap : map π' (map f x) = map π x := by
    ext n
    rw [map_coeff, map_coeff, map_coeff, ← RingHom.comp_apply, hf]
  rw [mem_zinkRing_iff, hmap, ← map_residueSection_of_comp_eq hπ hπ' hf, ← map_sub]
  refine map_mem_decayingIdeal f (fun a ha ↦ ?_) (mem_zinkRing_iff.1 hx)
  rw [Ideal.mem_comap, RingHom.mem_ker, ← RingHom.comp_apply, hf, ← RingHom.mem_ker]
  exact ha

/-! ### The reduction to `W(k)` and the splitting -/

variable (hπ) in
/-- The reduction `W^(R) →+* W(k)`, the restriction of `W(π)`. -/
def zinkRingReduction : zinkRing hπ →+* 𝕎 k :=
  (map π).comp (zinkRing hπ).subtype

@[simp]
theorem zinkRingReduction_apply (x : zinkRing hπ) : zinkRingReduction hπ x = map π x :=
  (rfl)

variable (hπ) in
/-- The reduction `W^(R) → W(k)` is surjective. -/
theorem zinkRingReduction_surjective : Function.Surjective (zinkRingReduction hπ) :=
  fun y ↦ ⟨⟨residueSection hπ y, residueSection_mem_zinkRing hπ y⟩, map_residueSection hπ y⟩

/-- The kernel of the reduction `W^(R) → W(k)` is Zink's ideal `W^(ker π)`. -/
theorem mem_ker_zinkRingReduction {x : zinkRing hπ} :
    x ∈ RingHom.ker (zinkRingReduction hπ) ↔ (x : 𝕎 R) ∈ decayingIdeal p (RingHom.ker π) := by
  rw [RingHom.mem_ker, zinkRingReduction_apply, map_eq_zero_iff_mem_decayingIdeal x.property]

variable (hπ) in
/-- **The canonical splitting** `W^(R) ≃+ W(k) × W^(ker π)`, `x ↦ (W(π) x, x - s(W(π) x))`, with
inverse `(y, d) ↦ s y + d`. -/
def zinkRingEquivProd : zinkRing hπ ≃+ 𝕎 k × decayingIdeal p (RingHom.ker π) where
  toFun x := (map π x, ⟨x - residueSection hπ (map π x), x.property⟩)
  invFun yd := ⟨residueSection hπ yd.1 + yd.2,
    mem_zinkRing_iff_exists.2 ⟨yd.1, yd.2, yd.2.property, rfl⟩⟩
  left_inv x := Subtype.ext (add_sub_cancel _ _)
  right_inv yd := by
    obtain ⟨y, d, hd⟩ := yd
    ext : 1
    · simp [map_eq_zero_of_mem_decayingIdeal hd]
    · ext : 1
      simp [map_eq_zero_of_mem_decayingIdeal hd]
  map_add' x y := by
    ext : 1
    · simp
    · ext : 1
      simp only [Subring.coe_add, map_add, Prod.snd_add, Submodule.coe_add]
      abel

@[simp]
theorem zinkRingEquivProd_apply_fst (x : zinkRing hπ) :
    (zinkRingEquivProd hπ x).1 = map π x :=
  (rfl)

@[simp]
theorem coe_zinkRingEquivProd_apply_snd (x : zinkRing hπ) :
    ((zinkRingEquivProd hπ x).2 : 𝕎 R) = x - residueSection hπ (map π x) :=
  (rfl)

@[simp]
theorem coe_zinkRingEquivProd_symm_apply (yd : 𝕎 k × decayingIdeal p (RingHom.ker π)) :
    ((zinkRingEquivProd hπ).symm yd : 𝕎 R) = residueSection hπ yd.1 + yd.2 :=
  (rfl)

end TauCeti.WittVector
