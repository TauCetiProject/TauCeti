/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.RingTheory.Prismatic.Orientation
import Mathlib.RingTheory.AdicCompletion.LocalRing
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Quotient
import TauCeti.RingTheory.AdicCompletion.Flat.Reduction
import TauCeti.RingTheory.AdicCompletion.Regular.Flat
import TauCeti.RingTheory.Prismatic.Bounded.Basic

/-!
# Bounded prisms from flatness at finite levels

Let `(A, I)` be a bounded prism and `B` an `A`-algebra that is flat modulo every power of `(p, I)`.
This condition only involves ordinary flatness of the reductions, and `B` need not be flat over `A`.
If `(B, I B)` is a prism, then it is bounded. If `I` is principal and `B` is replaced by its
`(p, I)`-adic completion, then the extension of `I` defines a bounded prism, provided the completion
has a compatible `δ`-structure: a generator of `I` stays regular on the completion.

## Main results

* `TauCeti.Prism.isBounded_of_flat_quotient`: a prism over a bounded prism is bounded if it is flat
  modulo every power of `(p, I)`.
* `TauCeti.Prism.IsBounded.exists_prism_adicCompletion`: the completion of an algebra that is flat
  modulo every power of `(p, I)` is an orientable bounded prism.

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

/-- Let `(B, J)` be an orientable bounded prism and `T` a `B`-algebra that is flat modulo every
power of `(p, J)`. A `δ`-structure on the `(p, J)`-adic completion of `T` for which the map from `B`
is a `δ`-map makes this completion, with the extension of `J`, an orientable bounded prism. -/
theorem IsBounded.exists_prism_adicCompletion {B T : Type*} [CommRing B] [CommRing T] [Algebra B T]
    [DeltaRing p B] {Q : Prism p B} (hb : Q.IsBounded) (ho : Q.IsOrientable)
    (hflat : ∀ n : ℕ, Module.Flat (B ⧸ Q.idealOfDefinition ^ n)
      ((B ⧸ Q.idealOfDefinition ^ n) ⊗[B] T))
    {K : Ideal T} (hK : Q.idealOfDefinition.map (algebraMap B T) = K)
    [DeltaRing p (AdicCompletion K T)]
    (hδ : IsDeltaMap p (algebraMap B (AdicCompletion K T))) :
    ∃ U : Prism p (AdicCompletion K T), U.IsBounded ∧ U.IsOrientable ∧
      U.ideal = Q.ideal.map (algebraMap B (AdicCompletion K T)) := by
  obtain ⟨d⟩ := ho.nonempty_orientation
  obtain ⟨k, hk⟩ := Q.isBounded_iff_exists_forall_pow_mul_mem.mp hb
  unfold idealOfDefinition at hflat hK
  rw [d.ideal_eq] at hk hflat hK
  simp only [Ideal.mem_span_singleton] at hk
  subst K
  let L := Ideal.span {(p : B)} ⊔ Ideal.span {d.gen}
  let D := AdicCompletion (L.map (algebraMap B T)) T
  have hfg : L.FG := (Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _)
  have hc := AdicCompletion.isAdicComplete_self _ (hfg.map (algebraMap B T))
  rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq B T D] at hc
  have he : L.map (algebraMap B D) = Ideal.span {(p : D)} ⊔
      Ideal.span {algebraMap B D d.gen} := by
    simp only [L, Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast]
  rw [he] at hc
  have hr := d.isRegular.algebraMap_adicCompletion_of_flat_quotient hk hflat
  let U := ofIsDistinguished hr (d.isDistinguished.map hδ) .of_isAdicComplete
  have hI : U.ideal = Q.ideal.map (algebraMap B D) := by
    unfold U
    rw [ofIsDistinguished_ideal, d.ideal_eq, Ideal.map_span, Set.image_singleton]
  refine ⟨U, isBounded_of_flat_quotient hb hI.symm ?_,
    (Orientation.ofIsDistinguished _ _ _).isOrientable, hI⟩
  unfold idealOfDefinition
  rw [d.ideal_eq]
  exact fun n ↦ Ideal.FG.flat_quotient_of_flat_quotient hfg (hflat n)

end TauCeti.Prism
