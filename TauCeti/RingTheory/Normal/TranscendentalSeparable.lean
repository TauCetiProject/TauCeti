/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.TranscendentalSeparable
public import TauCeti.RingTheory.Normal.GeometricallyNormal
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.Flat.Basic
import TauCeti.RingTheory.Localization.Normal
import TauCeti.RingTheory.Normal.DirectLimit
import TauCeti.RingTheory.Normal.SeparablyGenerated

/-!
# Normality under separable field extensions

Let `K / k` be a separable field extension in the sense of `Algebra.IsTranscendentalSeparable`
(every finitely generated subextension is separably generated), not necessarily algebraic or
finitely generated. This file proves:

* `TauCeti.forall_isDomain_and_isIntegrallyClosed_tensorProduct_of_isTranscendentalSeparable`:
  for a `k`-algebra `B` that is a normal ring (every localization at a prime is an integrally
  closed domain), so is `K ⊗[k] B`;
* `TauCeti.isGeometricallyNormal_of_isTranscendentalSeparable`: `K` is geometrically normal over
  `k`.

The ring `K ⊗[k] B` is the directed union of the subrings `L ⊗[k] B` over the finitely generated
subextensions `L` of `K / k` (injective, as every `k`-module is flat). Each `L ⊗[k] B` is normal
by the finitely generated case
`TauCeti.forall_isDomain_and_isIntegrallyClosed_tensorProduct_of_isSeparablyGenerated`, and a
directed colimit of normal rings is normal
(`TauCeti.forall_isDomain_and_isIntegrallyClosed_of_directed`).

This is *isNormal_tensorProduct_of_isTranscendentalSeparable* and
*isGeometricallyNormal_of_isTranscendentalSeparable* of NashBlowups §0.6.

## References

* The Stacks project, Lemma 10.165.4 (tag 0C30) and Lemma 10.165.5 (tag 06DF).
-/

public section

open scoped TensorProduct

namespace TauCeti

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The finitely generated subextensions of `K / k` form a directed order. -/
private instance isDirectedOrder_fg :
    IsDirectedOrder {L : IntermediateField k K // L.FG} :=
  ⟨fun L M ↦ ⟨⟨L.val ⊔ M.val, IntermediateField.fg_sup L.property M.property⟩,
    le_sup_left (a := L.val), le_sup_right (a := L.val)⟩⟩

variable (B : Type*) [CommRing B] [Algebra k B]

/-- The transition maps `L ⊗[k] B → M ⊗[k] B` for `L ≤ M`. -/
private noncomputable def fgTransition (L M : {L : IntermediateField k K // L.FG}) (h : L ≤ M) :
    L.val ⊗[k] B →+* M.val ⊗[k] B :=
  (Algebra.TensorProduct.map (IntermediateField.inclusion h) (AlgHom.id k B)).toRingHom

/-- The maps `L ⊗[k] B → K ⊗[k] B`. -/
private noncomputable def fgToTop (L : {L : IntermediateField k K // L.FG}) :
    L.val ⊗[k] B →+* K ⊗[k] B :=
  (Algebra.TensorProduct.map L.val.val (AlgHom.id k B)).toRingHom

private instance directedSystem_fgTransition :
    DirectedSystem (fun L : {L : IntermediateField k K // L.FG} ↦ L.val ⊗[k] B)
      fun L M h ↦ fgTransition B L M h where
  map_self L x := by
    induction x using TensorProduct.inductionOn with
    | tmul a b => rfl
    | add x y hx hy => rw [map_add, hx, hy]
  map_map L M N hLM hMN x := by
    induction x using TensorProduct.inductionOn with
    | tmul a b => rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

private theorem fgToTop_fgTransition (L M : {L : IntermediateField k K // L.FG}) (h : L ≤ M)
    (x : L.val ⊗[k] B) : fgToTop B M (fgTransition B L M h x) = fgToTop B L x := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

private theorem fgToTop_injective (L : {L : IntermediateField k K // L.FG}) :
    Function.Injective (fgToTop B L) :=
  Module.Flat.rTensor_preserves_injective_linearMap (M := B) L.val.val.toLinearMap
    Subtype.val_injective

private theorem exists_fgToTop_eq (x : K ⊗[k] B) :
    ∃ (L : {L : IntermediateField k K // L.FG}) (y : L.val ⊗[k] B), fgToTop B L y = x := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    refine ⟨⟨IntermediateField.adjoin k {a}, IntermediateField.fg_adjoin_of_finite
      (Set.finite_singleton a)⟩, ⟨a, IntermediateField.mem_adjoin_simple_self k a⟩ ⊗ₜ b, rfl⟩
  | add x y hx hy =>
    obtain ⟨L, x', rfl⟩ := hx
    obtain ⟨M, y', rfl⟩ := hy
    obtain ⟨N, hLN, hMN⟩ := exists_ge_ge L M
    exact ⟨N, fgTransition B L N hLN x' + fgTransition B M N hMN y', by
      rw [map_add, fgToTop_fgTransition, fgToTop_fgTransition]⟩

variable {B}

/-- **Base change along a separable field extension preserves normality**: if `K / k` is
separable (`Algebra.IsTranscendentalSeparable`, not necessarily algebraic or finitely generated)
and every localization at a prime of the `k`-algebra `B` is an integrally closed domain, then so
is every localization at a prime of `K ⊗[k] B`. Stacks, Lemma 10.165.5 (06DF) for `A = K`. -/
theorem forall_isDomain_and_isIntegrallyClosed_tensorProduct_of_isTranscendentalSeparable
    [Algebra.IsTranscendentalSeparable k K]
    (hB : ∀ (p : Ideal B) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p))
    (q : Ideal (K ⊗[k] B)) [q.IsPrime] :
    IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q) := by
  refine forall_isDomain_and_isIntegrallyClosed_of_directed
    (G := fun L : {L : IntermediateField k K // L.FG} ↦ L.val ⊗[k] B)
    (fun L M h ↦ fgTransition B L M h) (fgToTop B) (fgToTop_fgTransition B) (exists_fgToTop_eq B)
    (fun L y hy ↦ ⟨L, le_rfl, by
      rw [(fgToTop_injective B L) (hy.trans (map_zero _).symm), map_zero]⟩)
    (fun L p _ ↦ ?_) q
  have : Algebra.EssFiniteType k L.val := IntermediateField.essFiniteType_iff.2 L.property
  have : Algebra.IsSeparablyGenerated k L.val :=
    Algebra.IsTranscendentalSeparable.forall_isSeparablyGenerated L.val this
  exact forall_isDomain_and_isIntegrallyClosed_tensorProduct_of_isSeparablyGenerated hB p

/-- Every localization of a field at a prime is an integrally closed domain. -/
private theorem forall_isDomain_and_isIntegrallyClosed_of_field (F : Type*) [Field F]
    (p : Ideal F) [p.IsPrime] :
    IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p) :=
  ⟨IsLocalization.isDomain_localization p.primeCompl_le_nonZeroDivisors,
    isIntegrallyClosed_of_isLocalization (R := F) (S := Localization.AtPrime p) p.primeCompl
      p.primeCompl_le_nonZeroDivisors⟩

/-- **A separable field extension is geometrically normal**: if `K / k` is separable
(`Algebra.IsTranscendentalSeparable`), then `F ⊗[k] K` is normal for every field extension
`F / k`. Stacks, Lemma 10.165.4 (0C30). -/
theorem isGeometricallyNormal_of_isTranscendentalSeparable
    [Algebra.IsTranscendentalSeparable k K] : Algebra.IsGeometricallyNormal k K where
  forall_isDomain_and_isIntegrallyClosed F _ _ P _ :=
    (Algebra.TensorProduct.comm k K F).toRingEquiv.forall_isDomain_and_isIntegrallyClosed
      (fun _ _ ↦ forall_isDomain_and_isIntegrallyClosed_tensorProduct_of_isTranscendentalSeparable
        (forall_isDomain_and_isIntegrallyClosed_of_field F) _) P

end TauCeti
