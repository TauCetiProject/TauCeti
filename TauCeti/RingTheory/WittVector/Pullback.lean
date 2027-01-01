/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.WittVector.Basic
public import TauCeti.RingTheory.LocalRing.Pullback
public import TauCeti.RingTheory.Localization.Away.Basic
import TauCeti.RingTheory.WittVector.Truncated.Basic
import TauCeti.RingTheory.WittVector.Units

/-!
# Witt vectors of pullbacks

Witt vectors are computed coordinatewise, so they commute with pullbacks: for ring homomorphisms
`f : R →+* T` and `g : S →+* T`, the Witt vectors of the two projections of the pullback
`R ×_T S` (`RingHom.pullback`) give a ring isomorphism
`W(R ×_T S) ≃+* W(R) ×_{W(T)} W(S)`, under which the `n`-th Witt coordinate of a Witt vector of
pairs is the pair of `n`-th Witt coordinates.

## Main definitions

* `WittVector.pullbackEquiv`:
  `WittVector p (f.pullback g) ≃+* (WittVector.map f).pullback (WittVector.map g)`.

## Main results

* `WittVector.coe_pullbackEquiv`, `WittVector.coe_coeff_pullbackEquiv_symm`: the isomorphism and
  its inverse in terms of the projections and of Witt coordinates.
* `WittVector.exists_awayNatCastMap_sub_mem_range`: for perfect rings, elements of `W(R)[1/p]` and
  `W(S)[1/p]` that agree modulo `W(T)` come, modulo integral elements, from `W(R₀)[1/p]` for the
  pullback `R₀` of `R` and `S` over `T`.
-/

public section

namespace WittVector

variable (p : ℕ) [Fact p.Prime] {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  (f : R →+* T) (g : S →+* T)

/-- **Witt vectors commute with pullbacks**: `W(R ×_T S) ≃+* W(R) ×_{W(T)} W(S)`, by the Witt
vectors of the two projections; Witt coordinates are taken componentwise. -/
noncomputable def pullbackEquiv :
    WittVector p (f.pullback g) ≃+* (map (p := p) f).pullback (map g) :=
  RingEquiv.ofBijective
    (((map (f.pullbackFst g)).prod (map (f.pullbackSnd g))).codRestrict _ fun w ↦ by
      refine RingHom.mem_pullback.mpr (ext fun n ↦ ?_)
      simp only [RingHom.prod_apply, map_coeff]
      exact RingHom.mem_pullback.mp (w.coeff n).property) <| by
    refine ⟨fun x y hxy ↦ ext fun n ↦ Subtype.ext (Prod.ext ?_ ?_), fun y ↦ ?_⟩
    · simpa [map_coeff] using congr((($hxy : WittVector p R × WittVector p S).1).coeff n)
    · simpa [map_coeff] using congr((($hxy : WittVector p R × WittVector p S).2).coeff n)
    · have hy := RingHom.mem_pullback.mp y.property
      refine ⟨mk p fun n ↦ ⟨((y : WittVector p R × WittVector p S).1.coeff n,
        (y : WittVector p R × WittVector p S).2.coeff n), ?_⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
      · simpa [map_coeff] using congr(($hy).coeff n)
      all_goals exact ext fun n ↦ by simp [map_coeff]

variable {p f g}

/-- The image of `w` under `WittVector.pullbackEquiv` is the pair of its images under the Witt
vectors of the two projections. -/
@[simp]
theorem coe_pullbackEquiv (w : WittVector p (f.pullback g)) :
    (pullbackEquiv p f g w : WittVector p R × WittVector p S) =
      (map (f.pullbackFst g) w, map (f.pullbackSnd g) w) :=
  (rfl)

/-- The Witt coordinates of `(pullbackEquiv p f g).symm y` are the pairs of Witt coordinates of the
two components of `y`. -/
@[simp]
theorem coe_coeff_pullbackEquiv_symm (y : (map (p := p) f).pullback (map g)) (n : ℕ) :
    (((pullbackEquiv p f g).symm y).coeff n : R × S) =
      ((y : WittVector p R × WittVector p S).1.coeff n,
        (y : WittVector p R × WittVector p S).2.coeff n) := by
  obtain ⟨w, rfl⟩ := (pullbackEquiv p f g).surjective y
  simp [map_coeff]

/-- Let `R₀` be the pullback of two maps `φ : R → T` and `ψ : S → T` of perfect rings of
characteristic `p`; for fields, this is the intersection of `R` and `S` in `T`. If `x ∈ W(R)[1/p]`
and `y ∈ W(S)[1/p]` agree in `W(T)[1/p]` modulo `W(T)`, then they agree modulo integral elements
with a common `z ∈ W(R₀)[1/p]`. -/
theorem exists_awayNatCastMap_sub_mem_range {R₀ : Type*} [CommRing R₀] [CharP R p] [PerfectRing R p]
    [CharP S p] [PerfectRing S p] [CharP T p] [PerfectRing T p] {α : R₀ →+* R} {β : R₀ →+* S}
    {φ : R →+* T} {ψ : S →+* T} (h : ∀ a b, φ a = ψ b → ∃ c, α c = a ∧ β c = b)
    {x : Localization.Away (p : WittVector p R)} {y : Localization.Away (p : WittVector p S)}
    (hxy : Localization.awayNatCastMap p (map φ) x -
        Localization.awayNatCastMap p (map ψ) y ∈
      Set.range (algebraMap (WittVector p T) (Localization.Away (p : WittVector p T)))) :
    ∃ z : Localization.Away (p : WittVector p R₀),
      Localization.awayNatCastMap p (map α) z - x ∈
        Set.range (algebraMap (WittVector p R) (Localization.Away (p : WittVector p R))) ∧
      Localization.awayNatCastMap p (map β) z - y ∈
        Set.range (algebraMap (WittVector p S) (Localization.Away (p : WittVector p S))) := by
  -- Write `x = a / p ^ n` and `y = b / p ^ n` with a common denominator.
  obtain ⟨N, hN⟩ := IsLocalization.Away.exists_forall_ge_eq_mul_invSelf_pow (p : WittVector p R) x
  obtain ⟨N', hN'⟩ := IsLocalization.Away.exists_forall_ge_eq_mul_invSelf_pow (p : WittVector p S) y
  obtain ⟨a, rfl⟩ := hN _ (Nat.le_add_right N N')
  obtain ⟨b, rfl⟩ := hN' _ (Nat.le_add_left N' N)
  generalize N + N' = n at hxy ⊢
  simp only [map_mul, map_pow, Localization.awayNatCastMap_algebraMap,
    Localization.awayNatCastMap_invSelf, ← sub_mul, ← map_sub] at hxy ⊢
  simp only [IsLocalization.Away.algebraMap_mul_invSelf_pow_mem_range_iff,
    ← Ideal.mem_span_singleton, ← ker_truncate, RingHom.sub_mem_ker_iff,
    ← TruncatedWittVector.map_wittVector_truncate] at hxy
  choose c hc hc' using fun i ↦ h ((truncate n a).coeff i)
    ((truncate n b).coeff i) (by
      rw [← TruncatedWittVector.map_coeff, hxy, TruncatedWittVector.map_coeff])
  refine ⟨algebraMap _ _ (TruncatedWittVector.mk p c).out *
    IsLocalization.Away.invSelf (p : WittVector p R₀) ^ n, ?_, ?_⟩ <;>
  · simp only [map_mul, map_pow, Localization.awayNatCastMap_algebraMap,
      Localization.awayNatCastMap_invSelf, ← sub_mul, ← map_sub]
    simp only [IsLocalization.Away.algebraMap_mul_invSelf_pow_mem_range_iff,
      ← Ideal.mem_span_singleton, ← ker_truncate, RingHom.sub_mem_ker_iff,
      ← TruncatedWittVector.map_wittVector_truncate]
    ext i
    simp [hc, hc']

end WittVector
