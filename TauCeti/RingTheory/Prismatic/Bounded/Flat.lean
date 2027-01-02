/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.RingTheory.Prismatic.Prism
import Mathlib.RingTheory.AdicCompletion.LocalRing
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Quotient
import TauCeti.RingTheory.AdicCompletion.Flat.Torsion
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.Prismatic.Bounded.Basic
import TauCeti.RingTheory.Prismatic.Rigidity

/-!
# Bounded prisms from flatness at finite levels

Let `(A, I)` be a bounded prism and `B` an `A`-algebra that is flat modulo every power of `(p, I)`.
This condition only involves ordinary flatness of the reductions, and `B` need not be flat over `A`.
If `(B, I B)` is a prism, then it is bounded. If `B` is replaced by its `(p, I)`-adic completion,
then the extension of `I` defines a bounded prism, provided the completion has a compatible
`δ`-structure: the completion has no `I`-torsion.

## Main results

* `TauCeti.Prism.isBounded_of_flat_quotient`: a prism over a bounded prism is bounded if it is flat
  modulo every power of `(p, I)`.
* `TauCeti.Prism.IsBounded.exists_prism_adicCompletion`: the completion of an algebra that is flat
  modulo every power of `(p, I)` is a bounded prism.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Lemma 3.7.
-/

public section

open scoped TensorProduct

namespace TauCeti.Prism

open DeltaRing

variable {p : ℕ} [Fact p.Prime]

/-- A prism over a bounded prism `(A, I)` is bounded if it is flat modulo every
power of `(p, I)`. Only the underlying ring map and equality of the extended ideals
are needed. -/
theorem isBounded_of_flat_quotient {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [DeltaRing p A] [DeltaRing p B] {P : Prism p A} {Q : Prism p B}
    (hp : P.IsBounded) (hI : P.ideal.map (algebraMap A B) = Q.ideal)
    (hflat : ∀ n : ℕ, Module.Flat (A ⧸ P.idealOfDefinition ^ n)
      ((A ⧸ P.idealOfDefinition ^ n) ⊗[A] B)) :
    Q.IsBounded := by
  obtain ⟨k, hk⟩ := P.isBounded_iff_exists_forall_pow_mul_mem.mp hp
  refine Q.isBounded_iff_exists_forall_pow_mul_mem.mpr ⟨k, ?_⟩
  have hc := Q.isDerivedComplete.quotient_of_fg Q.isDerivedComplete Q.fg_ideal
  have ht := Ideal.bounded_torsion_of_flat_quotient hk hflat (by
    rw [hI, map_natCast]
    exact hc.of_le le_sup_left)
  rw [hI, map_natCast] at ht
  exact ht

/-- Let `(B, J)` be a bounded prism and `T` a `B`-algebra that is flat modulo every power of
`(p, J)`. A `δ`-structure on the `(p, J)`-adic completion of `T` for which the map from `B` is a
`δ`-map makes this completion, with the extension of `J`, a bounded prism. It is orientable if
`(B, J)` is. -/
theorem IsBounded.exists_prism_adicCompletion {B T : Type*} [CommRing B] [CommRing T] [Algebra B T]
    [DeltaRing p B] {Q : Prism p B} (hb : Q.IsBounded)
    (hflat : ∀ n : ℕ, Module.Flat (B ⧸ Q.idealOfDefinition ^ n)
      ((B ⧸ Q.idealOfDefinition ^ n) ⊗[B] T))
    {K : Ideal T} (hK : Q.idealOfDefinition.map (algebraMap B T) = K)
    [DeltaRing p (AdicCompletion K T)]
    (hδ : IsDeltaMap p (algebraMap B (AdicCompletion K T))) :
    ∃ U : Prism p (AdicCompletion K T), U.IsBounded ∧ (Q.IsOrientable → U.IsOrientable) ∧
      U.ideal = Q.ideal.map (algebraMap B (AdicCompletion K T)) := by
  subst K
  obtain ⟨k, hk⟩ := Q.isBounded_iff_exists_forall_pow_mul_mem.mp hb
  let D := AdicCompletion (Q.idealOfDefinition.map (algebraMap B T)) T
  have hfg : Q.idealOfDefinition.FG := (Submodule.fg_span_singleton _).sup Q.fg_ideal
  have hc := AdicCompletion.isAdicComplete_self _ (hfg.map (algebraMap B T))
  have he : Q.idealOfDefinition.map (algebraMap B D) =
      Ideal.span {(p : D)} ⊔ Q.ideal.map (algebraMap B D) :=
    (Ideal.map_sup _ _ _).trans (by rw [Ideal.map_span_natCast])
  rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq B T D, he] at hc
  let U := Q.baseChange hδ .of_isAdicComplete
    (AdicCompletion.eq_zero_of_forall_mem_mul_eq_zero_of_flat_quotient hk hflat)
  have hI : U.ideal = Q.ideal.map (algebraMap B D) := Q.baseChange_ideal _ _ _
  refine ⟨U, isBounded_of_flat_quotient hb hI.symm fun n ↦ ?_, fun ho ↦ ?_, hI⟩
  · have := hflat n
    exact .of_linearEquiv (AdicCompletion.quotientTensorEquiv hfg ⟨n, le_rfl⟩).toLinearEquiv
  · have := Q.isOrientable_iff.mp ho
    rw [U.isOrientable_iff, hI]
    infer_instance

end TauCeti.Prism
