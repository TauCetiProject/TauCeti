/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.Log.Basic

/-!
# The sum of two `δ_log`-structures on a `δ`-ring

Two prelog structures `α : M →* A` and `β : N →* A` on the same ring have a sum
`α.coprod β : M × N →* A`, `(m, n) ↦ α m * β n`. If `A` is a `δ`-ring and both carry
`δ_log`-structures, so does their sum, with
`δ_log (m, n) = δ_log m + δ_log n + p * δ_log m * δ_log n`. In particular, the correction factors
`1 + p * δ_log` multiply (`TauCeti.DeltaLogStructure.correction_coprod`).

It is the pushout of `(A, M)` and `(A, N)` over `A` with the trivial prelog structure: for `L`
commutative, morphisms of `δ_log`-rings `(A, M × N) → (B, L)` are pairs of morphisms
`(A, M) → (B, L)` and `(A, N) → (B, L)` with the same ring homomorphism.

## Main definitions

* `TauCeti.DeltaLogStructure.coprod`: the `δ_log`-structure on `α.coprod β`.
* `TauCeti.DeltaLogStructure.Hom.coprodInl`, `TauCeti.DeltaLogStructure.Hom.coprodInr`: the
  canonical morphisms from the two summands.
* `TauCeti.DeltaLogStructure.Hom.coprodLift`: the morphism out of the sum attached to two morphisms
  with the same ring homomorphism.

## Main results

* `TauCeti.DeltaLogStructure.eq_coprod`: `D.coprod E` is the only `δ_log`-structure on
  `α.coprod β` restricting to `D` and `E`.
* `TauCeti.DeltaLogStructure.Hom.coprod_ext`: morphisms out of the sum agreeing on both summands
  are equal.

## References

* T. Koshikawa, *Logarithmic prismatic cohomology I*, arXiv:2007.14037v3, §2, Notation 2.7 and
  Lemma 2.11.
-/

public section

namespace TauCeti

open DeltaRing

namespace DeltaLogStructure

variable {p : ℕ} {A M N : Type*} [CommRing A] [DeltaRing p A] [Monoid M] [Monoid N]
  {α : M →* A} {β : N →* A}

/-- The sum of two `δ_log`-structures on a `δ`-ring `A`: the prelog structure
`(m, n) ↦ α m * β n` on `M × N` with `δ_log (m, n) = δ_log m + δ_log n + p * δ_log m * δ_log n`. -/
def coprod (D : DeltaLogStructure p α) (E : DeltaLogStructure p β) :
    DeltaLogStructure p (α.coprod β) where
  deltaLog x := D.deltaLog x.1 + E.deltaLog x.2 + p * D.deltaLog x.1 * E.deltaLog x.2
  deltaLog_one := by simp
  pow_mul_deltaLog x := by
    rw [MonoidHom.coprod_apply, delta_mul, ← D.pow_mul_deltaLog, ← E.pow_mul_deltaLog]
    ring
  deltaLog_mul x y := by
    rw [Prod.fst_mul, Prod.snd_mul, D.deltaLog_mul, E.deltaLog_mul]
    ring

variable (D : DeltaLogStructure p α) (E : DeltaLogStructure p β)

@[simp]
theorem deltaLog_coprod (x : M × N) :
    (D.coprod E).deltaLog x =
      D.deltaLog x.1 + E.deltaLog x.2 + p * D.deltaLog x.1 * E.deltaLog x.2 :=
  (rfl)

/-- The correction factor `1 + p * δ_log` of the sum is the product of the correction factors. -/
theorem correction_coprod : (D.coprod E).correction = D.correction.coprod E.correction := by
  ext x
  simp only [correction_apply, deltaLog_coprod, MonoidHom.coprod_apply]
  ring

/-- A `δ_log`-structure on `α.coprod β` is determined by its values on `M` and `N`: it is
`D.coprod E` if these are given by `D` and `E`. -/
theorem eq_coprod {F : DeltaLogStructure p (α.coprod β)}
    (hD : ∀ m, F.deltaLog (m, 1) = D.deltaLog m) (hE : ∀ n, F.deltaLog (1, n) = E.deltaLog n) :
    F = D.coprod E := by
  ext ⟨m, n⟩
  rw [← Prod.fst_mul_snd (m, n), F.deltaLog_mul, hD, hE]
  simp

namespace Hom

variable {B L : Type*} [CommRing B] [DeltaRing p B]

/-- The canonical morphism of `δ_log`-rings `(A, M) → (A, M × N)`. -/
def coprodInl : Hom D (D.coprod E) where
  ringHom := RingHom.id A
  monoidHom := MonoidHom.inl M N
  map_delta _ := by simp
  apply_monoidHom m := by simp
  deltaLog_monoidHom m := by simp

@[simp]
theorem coprodInl_ringHom : (coprodInl D E).ringHom = RingHom.id A :=
  (rfl)

@[simp]
theorem coprodInl_monoidHom : (coprodInl D E).monoidHom = MonoidHom.inl M N :=
  (rfl)

/-- The canonical morphism of `δ_log`-rings `(A, N) → (A, M × N)`. -/
def coprodInr : Hom E (D.coprod E) where
  ringHom := RingHom.id A
  monoidHom := MonoidHom.inr M N
  map_delta _ := by simp
  apply_monoidHom n := by simp
  deltaLog_monoidHom n := by simp

@[simp]
theorem coprodInr_ringHom : (coprodInr D E).ringHom = RingHom.id A :=
  (rfl)

@[simp]
theorem coprodInr_monoidHom : (coprodInr D E).monoidHom = MonoidHom.inr M N :=
  (rfl)

variable {D E}

/-- Two morphisms of `δ_log`-rings out of `(A, M × N)` that agree on `(A, M)` and on `(A, N)` are
equal. -/
theorem coprod_ext [Monoid L] {γ : L →* B} {F : DeltaLogStructure p γ} {f g : Hom (D.coprod E) F}
    (hl : f.comp (coprodInl D E) = g.comp (coprodInl D E))
    (hr : f.comp (coprodInr D E) = g.comp (coprodInr D E)) : f = g := by
  refine Hom.ext (by simpa using congrArg ringHom hl) (MonoidHom.ext fun ⟨m, n⟩ ↦ ?_)
  have hm := DFunLike.congr_fun (congrArg monoidHom hl) m
  have hn := DFunLike.congr_fun (congrArg monoidHom hr) n
  simp only [comp_monoidHom, coprodInl_monoidHom, coprodInr_monoidHom, MonoidHom.comp_apply,
    MonoidHom.inl_apply, MonoidHom.inr_apply] at hm hn
  rw [← Prod.fst_mul_snd (m, n), map_mul, map_mul, hm, hn]

variable [CommMonoid L] {γ : L →* B} {F : DeltaLogStructure p γ}

/-- The morphism of `δ_log`-rings `(A, M × N) → (B, L)` attached to morphisms `(A, M) → (B, L)` and
`(A, N) → (B, L)` with the same ring homomorphism. -/
def coprodLift (f : Hom D F) (g : Hom E F) (h : f.ringHom = g.ringHom) : Hom (D.coprod E) F where
  ringHom := f.ringHom
  monoidHom := f.monoidHom.coprod g.monoidHom
  map_delta := f.map_delta
  apply_monoidHom x := by simp [h]
  deltaLog_monoidHom x := by simp [F.deltaLog_mul, h]

variable (f : Hom D F) (g : Hom E F) (h : f.ringHom = g.ringHom)

@[simp]
theorem coprodLift_ringHom : (coprodLift f g h).ringHom = f.ringHom :=
  (rfl)

@[simp]
theorem coprodLift_monoidHom :
    (coprodLift f g h).monoidHom = f.monoidHom.coprod g.monoidHom :=
  (rfl)

/-- The morphism attached to `f` and `g` restricts to `f` on `(A, M)`. -/
@[simp]
theorem coprodLift_comp_coprodInl : (coprodLift f g h).comp (coprodInl D E) = f :=
  Hom.ext (by simp) (by simp)

/-- The morphism attached to `f` and `g` restricts to `g` on `(A, N)`. -/
@[simp]
theorem coprodLift_comp_coprodInr : (coprodLift f g h).comp (coprodInr D E) = g :=
  Hom.ext (by simp [h]) (by simp)

end Hom

end DeltaLogStructure

end TauCeti
