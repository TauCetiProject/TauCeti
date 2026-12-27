/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Basic
public import TauCeti.RingTheory.Perfectoid.UniformTilt.Plus
import TauCeti.RingTheory.Perfectoid.PseudoUniformizerRoots.Existence
import TauCeti.RingTheory.Perfectoid.UniformTilt.Gauge
import TauCeti.RingTheory.Perfectoid.UniformTilt.Quotient

/-!
# Sharps in a perfectoid Tate ring

Let `B` be a perfectoid Tate ring with tilt `B♭` and sharp map `x ↦ x♯ = x⁽⁰⁾`. The sharps are not
closed under addition, but there are enough of them: one of them is a pseudouniformiser dividing
`p`, and they generate `B` topologically, since every element of `B°` is a sharp modulo that
pseudouniformiser.

## Main results

* `TauCeti.Perfectoid.uniformTilt.exists_plusSharp_dvd`: there is `π ∈ B♭°` such that `π♯` is a
  pseudouniformiser of `B` dividing `p` in `B°`.
* `TauCeti.Perfectoid.uniformTilt.eq_top_of_forall_coeff_zero_mem`: a closed subring of `B`
  containing all sharps is `B`.

## References

* P. Scholze, *Étale cohomology of diamonds*, Lemma 3.10 and its proof.
* P. Scholze, *Perfectoid spaces*, Lemma 3.4 and Theorem 6.3.
-/

public section

open TauCeti.Huber Topology

namespace TauCeti.Perfectoid.uniformTilt

variable {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
  [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B] [IsUniform B]
  [Fact (IsTopologicallyNilpotent (p : B))] [IsPerfectoidTateRing p B]

variable (p B) in
/-- A perfectoid Tate ring has a pseudouniformiser which divides `p` in the ring of power-bounded
elements and is the sharp of an element of the integral tilt. -/
theorem exists_plusSharp_dvd :
    ∃ π : plusSubring p (isRingOfIntegralElements_powerBoundedSubring B),
      plusSharp p (isRingOfIntegralElements_powerBoundedSubring B) π ∣ p ∧
        IsPseudoUniformizer (coeff p B 0 π) := by
  obtain ⟨ϖ⟩ := PseudoUniformizerRoots.nonempty (p := p) (R := B)
  refine ⟨⟨ϖ.toTilt, mem_plusSubring_iff.mpr fun n ↦ ?_⟩, ?_, ?_⟩
  · rw [PseudoUniformizerRoots.coeff_toTilt]
    simpa using (ϖ.rootPB n).property
  · refine dvd_trans (dvd_of_eq (Subtype.ext ?_))
      ((dvd_pow_self (ϖ.rootPB 0) (Fact.out : p.Prime).ne_zero).trans (ϖ.rootPB_pow_dvd 0))
    simp
  · rw [PseudoUniformizerRoots.coeff_toTilt]
    exact ϖ.isPseudoUniformizer_root_zero

/-- A closed subring of a perfectoid Tate ring which contains all sharps is the whole ring. -/
theorem eq_top_of_forall_coeff_zero_mem {E : Subring B} (hE : IsClosed (E : Set B))
    (hsharp : ∀ y : uniformTilt p B, coeff p B 0 y ∈ E) : E = ⊤ := by
  obtain ⟨π, hπ, hπu⟩ := exists_plusSharp_dvd p B
  -- `E` contains the power-bounded elements, by successive approximation
  have happrox (n : ℕ) (d : powerBoundedSubring B) :
      ∃ e ∈ E, ∃ d' : powerBoundedSubring B, (d : B) - coeff p B 0 π ^ n * d' = e := by
    induction n with
    | zero => exact ⟨0, zero_mem _, d, by simp⟩
    | succ n ih =>
      obtain ⟨e, he, d', hd'⟩ := ih
      obtain ⟨y, hy⟩ := sharpQuot_surjective
        (Ideal.span {plusSharp p (isRingOfIntegralElements_powerBoundedSubring B) π})
        (Ideal.mem_span_singleton.mpr hπ) (Ideal.Quotient.mk _ d')
      rw [sharpQuot_apply, eq_comm, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hy
      obtain ⟨d'', hd''⟩ := hy
      have h3 : (d' : B) - coeff p B 0 y = coeff p B 0 π * d'' := by
        simpa using congrArg Subtype.val hd''
      refine ⟨e + coeff p B 0 π ^ n * coeff p B 0 y,
        add_mem he (mul_mem (pow_mem (hsharp _) _) (hsharp _)), d'', ?_⟩
      linear_combination hd' + coeff p B 0 π ^ n * h3
  have hpb (d : powerBoundedSubring B) : (d : B) ∈ E := by
    choose e he d' hd' using fun n ↦ happrox n d
    have hlim : Filter.Tendsto (fun n ↦ (d : B) - coeff p B 0 π ^ n * d' n)
        Filter.atTop (𝓝 (d - 0)) :=
      tendsto_const_nhds.sub ((IsUniform.isBounded_powerBoundedSubring (A := B)).tendsto_mul
        hπu.isTopologicallyNilpotent (.of_forall fun n ↦ (d' n).property))
    rw [sub_zero] at hlim
    exact hE.mem_of_tendsto hlim
      (.of_forall fun n ↦ hd' n ▸ he n)
  refine eq_top_iff.mpr fun d _ ↦ ?_
  obtain ⟨n, hn⟩ := (isBounded_singleton d).exists_pow_mul_subset hπu.isTopologicallyNilpotent
    ((isOpen_powerBoundedSubring B).mem_nhds (zero_mem _))
  obtain ⟨ρ, hρ⟩ := (isUnit_iff_coeff_zero.mpr hπu.isUnit).exists_left_inv
  have h4 : coeff p B 0 ρ * coeff p B 0 π = 1 := by
    rw [← map_mul, hρ, map_one]
  have h5 := mul_mem (pow_mem (hsharp ρ) n) (hpb ⟨_, hn (Set.mul_mem_mul rfl rfl)⟩)
  rwa [← mul_assoc, ← mul_pow, h4, one_pow, one_mul] at h5

end TauCeti.Perfectoid.uniformTilt
