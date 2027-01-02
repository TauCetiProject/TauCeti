/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.CompletedTensorProduct
public import TauCeti.RingTheory.DeltaRing.Completion
public import TauCeti.RingTheory.DeltaRing.TensorProduct.Basic

/-!
# Completed tensor products of `δ`-rings

Let `A → B` and `A → C` be `δ`-maps and let `J` be an ideal of `A` whose extension to `B ⊗[A] C`
contains `p`. The completed tensor product `J.CompletedTensorProduct B C` carries the `δ`-structure
of the completion (`TauCeti.DeltaRing.adicCompletion`) of the pushout `B ⊗[A] C` of `δ`-rings. A
pair of `δ`-maps out of `B` and `C` that agree on `A` and carry `J` into the ideal of a complete
`δ`-ring extends to a `δ`-map out of the completed tensor product. When `J` is finitely generated
the extension is unique, so the completed tensor product is the pushout among complete `δ`-rings.

## Main results

* `TauCeti.DeltaRing.exists_isDeltaMap_completedTensorProduct`: existence, for an arbitrary `J`.
* `TauCeti.DeltaRing.existsUnique_isDeltaMap_completedTensorProduct`: existence and uniqueness, for
  a finitely generated `J`.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Remark 2.7 and Lemma 2.17.
-/

public section

open scoped TensorProduct
open Algebra.TensorProduct

namespace TauCeti.DeltaRing

variable {p : ℕ} [Fact p.Prime] {A B C E : Type*} [CommRing A] [CommRing B] [CommRing C]
  [CommRing E] [DeltaRing p A] [DeltaRing p B] [DeltaRing p C] [DeltaRing p E] [Algebra A B]
  [Algebra A C] {J : Ideal A} {L : Ideal E} [IsAdicComplete L E] {a : B →+* E} {b : C →+* E}

/-- Two `δ`-maps out of `B` and `C` that agree on `A` and carry `J` into the ideal `L` of an
`L`-adically complete `δ`-ring extend to a `δ`-map out of the `J`-adically completed tensor
product. The ideal `J` need not be finitely generated. -/
theorem exists_isDeltaMap_completedTensorProduct
    (hf : IsDeltaMap p (algebraMap A B)) (hg : IsDeltaMap p (algebraMap A C))
    (hp : (p : B ⊗[A] C) ∈ J.map (algebraMap A (B ⊗[A] C)))
    (ha : IsDeltaMap p a) (hb : IsDeltaMap p b)
    (hab : a.comp (algebraMap A B) = b.comp (algebraMap A C))
    (hle : J.map (a.comp (algebraMap A B)) ≤ L) :
    letI := tensorProduct p hf hg
    letI := DeltaRing.adicCompletion hp
    let φ := algebraMap (B ⊗[A] C) (J.CompletedTensorProduct B C)
    ∃ q : J.CompletedTensorProduct B C →+* E, IsDeltaMap p q ∧
      q.comp (φ.comp includeLeftRingHom) = a ∧ q.comp (φ.comp includeRight.toRingHom) = b := by
  let := tensorProduct p hf hg
  let := DeltaRing.adicCompletion hp
  obtain ⟨k, ⟨hk, hka, hkb⟩, -⟩ := existsUnique_isDeltaMap_tensorProduct hf hg ha hb hab
  have hK : (J.map (algebraMap A (B ⊗[A] C))).map k ≤ L := by
    have h : k.comp (algebraMap A (B ⊗[A] C)) = a.comp (algebraMap A B) := by
      rw [← hka, RingHom.comp_assoc, algebraMap_def]
    rwa [Ideal.map_map, h]
  refine ⟨AdicCompletion.liftOfComplete k hK, isDeltaMap_liftOfComplete hp hk hK,
    RingHom.ext fun x ↦ ?_, RingHom.ext fun x ↦ ?_⟩
  · simpa only [RingHom.comp_apply, AdicCompletion.liftOfComplete_algebraMap] using
      RingHom.congr_fun hka x
  · simpa only [RingHom.comp_apply, AdicCompletion.liftOfComplete_algebraMap] using
      RingHom.congr_fun hkb x

/-- **Universal property of the completed tensor product of `δ`-rings.** For a finitely generated
ideal `J`, the extension of `exists_isDeltaMap_completedTensorProduct` is unique. Finite generation
makes a ring homomorphism out of the completion continuous. -/
theorem existsUnique_isDeltaMap_completedTensorProduct (hJ : J.FG)
    (hf : IsDeltaMap p (algebraMap A B)) (hg : IsDeltaMap p (algebraMap A C))
    (hp : (p : B ⊗[A] C) ∈ J.map (algebraMap A (B ⊗[A] C)))
    (ha : IsDeltaMap p a) (hb : IsDeltaMap p b)
    (hab : a.comp (algebraMap A B) = b.comp (algebraMap A C))
    (hle : J.map (a.comp (algebraMap A B)) ≤ L) :
    letI := tensorProduct p hf hg
    letI := DeltaRing.adicCompletion hp
    let φ := algebraMap (B ⊗[A] C) (J.CompletedTensorProduct B C)
    ∃! q : J.CompletedTensorProduct B C →+* E, IsDeltaMap p q ∧
      q.comp (φ.comp includeLeftRingHom) = a ∧ q.comp (φ.comp includeRight.toRingHom) = b := by
  let := tensorProduct p hf hg
  let := DeltaRing.adicCompletion hp
  obtain ⟨q, hq, hqa, hqb⟩ :=
    exists_isDeltaMap_completedTensorProduct hf hg hp ha hb hab hle
  refine ⟨q, ⟨hq, hqa, hqb⟩, fun r ⟨_, hra, hrb⟩ ↦ ?_⟩
  -- A map out of the completion that restricts to `a` on `B` carries the extension of `J` into `L`.
  have hcont {s : J.CompletedTensorProduct B C →+* E} (hs : s.comp
      ((algebraMap (B ⊗[A] C) (J.CompletedTensorProduct B C)).comp includeLeftRingHom) = a) :
      (J.map (algebraMap A (B ⊗[A] C))).map
        (algebraMap (B ⊗[A] C) (J.CompletedTensorProduct B C)) ≤ L.comap s := by
    have h : (s.comp (algebraMap (B ⊗[A] C) (J.CompletedTensorProduct B C))).comp
        (algebraMap A (B ⊗[A] C)) = a.comp (algebraMap A B) := 
      RingHom.ext fun x ↦ by
        simpa only [RingHom.comp_apply, includeLeftRingHom_apply, algebraMap_apply] using
          RingHom.congr_fun hs (algebraMap A B x)
    rwa [← Ideal.map_le_iff_le_comap, Ideal.map_map, Ideal.map_map, h]
  refine AdicCompletion.ringHom_ext (hJ.map _) (hcont hra) (hcont hqa) ?_
  refine Algebra.TensorProduct.ringHom_ext (RingHom.ext fun x ↦ ?_) (RingHom.ext fun x ↦ ?_)
  · simpa only [RingHom.comp_apply] using RingHom.congr_fun (hra.trans hqa.symm) x
  · simpa only [RingHom.comp_apply] using RingHom.congr_fun (hrb.trans hqb.symm) x

end TauCeti.DeltaRing
