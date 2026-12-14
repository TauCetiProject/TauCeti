/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.Combinatorics.SimpleGraph.IntervalGraph
public import TauCeti.RingTheory.KrullDimension.Connectedness
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.RingTheory.Ideal.MinimalPrime.Basic
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.Spectrum.Prime.Basic

/-!
# Connecting minimal primes through prescribed points

Two components of a spectrum are joined when their intersection meets a specified set of
points. For finitely many components, connectedness of this graph can be tested on the same
partitions that define the connectedness dimension. A lower bound on that dimension therefore
suffices if every sufficiently large irreducible closed subset contains a prescribed point.

This is the component argument of Newton and Thorne, *Symmetric power functoriality for
Hilbert modular forms*, §3, Propositions 3.10 and 3.14. In the special fibre of a deformation
ring the points are dimension-one generic primes. Only finitely many are needed to retain
all edges, so a single base change can be sought at which a local theorem applies at each
of them. The last result propagates containment of an ideal (the extended Hecke kernel)
from one component using such a local theorem.
-/

public section

open PrimeSpectrum

namespace TauCeti.minimalPrimes

variable {R : Type*} [CommSemiring R] {W W' : Set (PrimeSpectrum R)}

/-- The graph on minimal primes joining distinct components that meet at a point of `W`. -/
def witnessGraph (W : Set (PrimeSpectrum R)) : SimpleGraph (minimalPrimes R) :=
  SimpleGraph.intersectionGraph fun P : minimalPrimes R ↦ {x : W | P.val ≤ x.val.asIdeal}

@[simp]
theorem witnessGraph_adj {P Q : minimalPrimes R} :
    (witnessGraph W).Adj P Q ↔ P ≠ Q ∧ ∃ x ∈ W, P.val ⊔ Q.val ≤ x.asIdeal := by
  rw [witnessGraph, SimpleGraph.intersectionGraph_adj]
  simp only [Set.Nonempty, Set.mem_inter_iff, Set.mem_ofPred_eq, Subtype.exists, sup_le_iff,
    exists_prop]

/-- Enlarging the set of witnesses can only add edges. -/
theorem witnessGraph_mono (h : W ⊆ W') : witnessGraph W ≤ witnessGraph W' := by
  intro P Q hPQ
  obtain ⟨hne, x, hx, hle⟩ := witnessGraph_adj.mp hPQ
  exact witnessGraph_adj.mpr ⟨hne, x, h hx, hle⟩

/-- With finitely many components, a finite subset of the witnesses retains every edge. -/
theorem exists_finite_witnessGraph_eq (hM : (minimalPrimes R).Finite)
    (W : Set (PrimeSpectrum R)) :
    ∃ S ⊆ W, S.Finite ∧ witnessGraph S = witnessGraph W := by
  let := hM.to_subtype
  have hw (e : (witnessGraph W).Dart) : ∃ x ∈ W, e.fst.val ⊔ e.snd.val ≤ x.asIdeal :=
    (witnessGraph_adj.mp e.adj).2
  choose f hf hle using hw
  have hs : Set.range f ⊆ W := Set.range_subset_iff.mpr hf
  refine ⟨_, hs, Set.finite_range f, le_antisymm (witnessGraph_mono hs) ?_⟩
  intro P Q hPQ
  let e : (witnessGraph W).Dart := ⟨(P, Q), hPQ⟩
  exact witnessGraph_adj.mpr ⟨e.fst_ne_snd, f e, Set.mem_range_self e, hle e⟩

/-- For a nonempty finite family of components, the graph is connected precisely when the
unions on the two sides of each nontrivial partition meet at some point of `W`. -/
theorem witnessGraph_connected_iff [Nontrivial R] (hM : (minimalPrimes R).Finite) :
    (witnessGraph W).Connected ↔ ∀ C ⊆ minimalPrimes R, C.Nonempty →
      (minimalPrimes R \ C).Nonempty →
        ∃ x ∈ W, sInf C ⊔ sInf (minimalPrimes R \ C) ≤ x.asIdeal := by
  constructor
  · rintro h C hC ⟨P, hP⟩ ⟨Q, hQ, hQC⟩
    by_contra hn
    have step {A B : minimalPrimes R} (hab : (witnessGraph W).Adj A B)
        (ha : A.val ∈ C) : B.val ∈ C := by
      by_contra hb
      obtain ⟨-, x, hx, hle⟩ := witnessGraph_adj.mp hab
      have hb' : B.val ∈ minimalPrimes R \ C := ⟨B.property, hb⟩
      exact hn ⟨x, hx, (sup_le_sup (sInf_le ha) (sInf_le hb')).trans hle⟩
    have he := (h ⟨P, hC hP⟩ ⟨Q, hQ⟩).apply_eq_apply
      (f := fun A ↦ A.val ∈ C) (fun _ _ hab ↦ propext ⟨step hab, step hab.symm⟩)
    exact hQC (he.mp hP)
  · intro h
    obtain ⟨P⟩ := Ideal.nonempty_minimalPrimes (R := R) bot_ne_top
    refine (witnessGraph W).connected_iff_exists_forall_reachable.mpr ⟨P, fun Q ↦ ?_⟩
    by_contra hn
    let C := Subtype.val '' {A | (witnessGraph W).Reachable P A}
    have hC : C ⊆ minimalPrimes R := by rintro _ ⟨A, -, rfl⟩; exact A.property
    have hQ : Q.val ∉ C := by
      rintro ⟨A, ha, he⟩
      exact hn (Subtype.ext he ▸ ha)
    obtain ⟨x, hx, hle⟩ := h C hC ⟨P.val, P, SimpleGraph.Reachable.rfl, rfl⟩
      ⟨Q.val, Q.property, hQ⟩
    obtain ⟨_, ⟨A, ha, rfl⟩, hA⟩ :=
      (mem_zeroLocus_sInf_iff_of_finite (hM.subset hC) x).mp
        ((mem_zeroLocus x _).mpr (SetLike.coe_subset_coe.mpr (le_sup_left.trans hle)))
    obtain ⟨B, ⟨hb, hbc⟩, hB⟩ :=
      (mem_zeroLocus_sInf_iff_of_finite (hM.subset Set.sdiff_subset) x).mp
        ((mem_zeroLocus x _).mpr (SetLike.coe_subset_coe.mpr (le_sup_right.trans hle)))
    have hadj : (witnessGraph W).Adj A ⟨B, hb⟩ := by
      refine witnessGraph_adj.mpr ⟨?_, x, hx, sup_le hA hB⟩
      exact fun he ↦ hbc ⟨A, ha, congrArg Subtype.val he⟩
    exact hbc ⟨_, SimpleGraph.Reachable.trans ha hadj.reachable, rfl⟩

/-- If `R` has finitely many minimal primes and every irreducible closed subset of dimension
at least `d` meets `W`, a connectedness dimension of at least `d` connects the components
through `W`. The points of `W` themselves may have much smaller dimension. -/
theorem witnessGraph_connected_of_le_ringConnectednessDim
    {R : Type*} [CommRing R] {W : Set (PrimeSpectrum R)}
    (hM : (minimalPrimes R).Finite) {d : ℕ} (hd : (d : WithBot ℕ∞) ≤ ringConnectednessDim R)
    (hw : ∀ p : PrimeSpectrum R, (d : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ p.asIdeal) →
      ∃ x ∈ W, p ≤ x) : (witnessGraph W).Connected := by
  have : Nontrivial R := zero_le_ringKrullDim_iff_nontrivial.mp
    ((Nat.cast_nonneg d).trans (hd.trans ringConnectednessDim_le_ringKrullDim))
  refine (witnessGraph_connected_iff hM).mpr fun C hC h₁ h₂ ↦ ?_
  obtain ⟨p, hp, hdim⟩ := exists_le_and_le_ringKrullDim_quotient
    (hd.trans (ringConnectednessDim_le_ringKrullDim_quotient hC h₁ h₂))
  obtain ⟨x, hx, hpx⟩ := hw p hdim
  exact ⟨x, hx, hp.trans ((asIdeal_le_asIdeal p x).mpr hpx)⟩

/-- Suppose every component through a witness in `V(J)` lies in `V(J)`.
If one component lies in `V(J)` and the graph is connected, then the whole spectrum lies
in `V(J)`. This requires no finiteness assumption once connectedness is known. -/
theorem le_nilradical_of_witnessGraph_connected (hc : (witnessGraph W).Connected)
    {J : Ideal R} (hseed : ∃ P ∈ minimalPrimes R, J ≤ P)
    (hgen : ∀ x ∈ W, J ≤ x.asIdeal → ∀ P ∈ minimalPrimes R, P ≤ x.asIdeal → J ≤ P) :
    J ≤ nilradical R := by
  obtain ⟨P, hp, hP⟩ := hseed
  have step {A B : minimalPrimes R} (hab : (witnessGraph W).Adj A B)
      (ha : J ≤ A.val) : J ≤ B.val := by
    obtain ⟨-, x, hx, hle⟩ := witnessGraph_adj.mp hab
    exact hgen x hx (ha.trans (le_sup_left.trans hle)) B.val B.property
      (le_sup_right.trans hle)
  refine Ideal.le_nilradical_iff_forall_mem_minimalPrimes_le.mpr fun Q hQ ↦ ?_
  have he := (hc ⟨P, hp⟩ ⟨Q, hQ⟩).apply_eq_apply
    (f := fun A ↦ J ≤ A.val) (fun _ _ hab ↦ propext ⟨step hab, step hab.symm⟩)
  exact he.mp hP

end TauCeti.minimalPrimes
