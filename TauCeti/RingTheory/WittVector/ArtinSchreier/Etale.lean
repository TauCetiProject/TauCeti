/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Truncated.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import TauCeti.RingTheory.Etale.ArtinSchreier
import TauCeti.RingTheory.WittVector.Truncated.Verschiebung

/-!
# Artin–Schreier–Witt equations in the last coordinate

For a finite family of right hand sides in the kernel of Witt truncation from length
`m + 1` to `m`, we solve `φᵃ(e) - e = d` in the same kernel after one faithfully flat
finite étale extension. Iterated Verschiebung reduces the problem to simultaneous
Artin–Schreier equations over the coefficient ring.
-/

public section

universe u

namespace TruncatedWittVector

variable {p a m : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] [CharP R p]

/-- Solve a finite family of additive Frobenius equations in the last Witt coordinate
over a common faithfully flat finite étale cover. The solutions vanish under truncation,
just like the right hand sides. -/
theorem exists_etale_map_iterateFrobenius_sub_self_eq_of_truncate_eq_zero
    {ι : Type*} [Finite ι] (ha : a ≠ 0) (d : ι → TruncatedWittVector p (m + 1) R)
    (hd : ∀ i, truncate (Nat.le_add_right m 1) (d i) = 0) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S) (_ : Module.FaithfullyFlat R S)
      (_ : Module.Finite R S) (_ : Algebra.Etale R S) (_ : CharP S p),
      ∃ e : ι → TruncatedWittVector p (m + 1) S, ∀ i,
        truncate (Nat.le_add_right m 1) (e i) = 0 ∧
        map (m + 1) (iterateFrobenius S p a) (e i) - e i =
          map (m + 1) (algebraMap R S) (d i) := by
  -- Write the length as 1 + m to use the kernel formula for iterated Verschiebung.
  -- The truncation bound depends on this length, so transport it along with the family.
  generalize_proofs h at hd ⊢
  revert h d
  rw [Nat.add_comm m 1]
  intro d h hd
  have hV (i : ι) : d i ∈ Set.range (iterateVerschiebung 1 m) := by
    rw [← ker_truncate_eq_range_iterateVerschiebung, SetLike.mem_coe, RingHom.mem_ker]
    exact hd i
  simp only [Set.mem_range] at hV
  choose b hb using hV
  obtain ⟨S, _, _, _, _, _, x, hx⟩ :=
    TauCeti.exists_faithfullyFlat_finite_etale_forall_pow_sub_self_eq
      (q := p ^ a) (by simp [ha]) (fun i ↦ oneEquiv p R (b i))
  have : CharP S p := charP_of_injective_algebraMap' R p
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, fun i ↦ iterateVerschiebung 1 m ((oneEquiv p S).symm (x i)), fun i ↦ ⟨?_, ?_⟩⟩
  · rw [← RingHom.mem_ker, ← SetLike.mem_coe, ker_truncate_eq_range_iterateVerschiebung]
    exact ⟨_, rfl⟩
  · rw [← hb i, map_iterateVerschiebung, map_iterateVerschiebung, ← map_sub]
    apply congrArg (iterateVerschiebung 1 m)
    apply (oneEquiv p S).injective
    rw [map_sub]
    simpa [oneEquiv_apply, iterateFrobenius_def] using hx i

end TruncatedWittVector
