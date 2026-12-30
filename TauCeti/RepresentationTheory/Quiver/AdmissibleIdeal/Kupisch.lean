/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Length
public import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Radical.Vertex
public import TauCeti.RepresentationTheory.Quiver.SpecialBiserial.Nakayama
import TauCeti.Combinatorics.Quiver.Star
import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Vertex
import TauCeti.RingTheory.Idempotents.Corner.Local
import TauCeti.RingTheory.Idempotents.Projective
import TauCeti.RingTheory.Uniserial.Radical

/-!
# Kupisch series of left serial bound quiver algebras

Let `A = kQ/I` be a bound quiver algebra over a field. Write `c i` for the composition
length of the left projective `A eᵢ`.
If `A` is left serial, each path from `i` generates the radical power of `A eᵢ` indexed
by its length. Thus the paths of length `c i` from `i`, whenever they exist, recover
the ideal of relations. The argument works componentwise and needs no restriction
on the incoming arrows. The proof of generation follows the prefix argument of
`TauCeti.PathAlgebra.arrowIdeal_pow_eq_span_ofPath` with a different bound at each source.

For the classical Kupisch inequality see R. Farnsteiner, *Nakayama algebras:
Kupisch series and Morita type* (2006), p. 3, following Theorem 4. We combine
`TauCeti.IsAdmissibleIdeal.isLeftSerial_iff` with
`Submodule.jacobson_pow_smul_eq_bot_iff_length_le`.
-/

public section

namespace TauCeti

open PathAlgebra

universe u v w

variable {k : Type w} {Q : Type u} [Quiver.{v} Q] [Finite Q]

/-- The vertex-indexed Kupisch series, the composition lengths of the left vertex
projectives. An infinite length is recorded as zero. -/
noncomputable def PathAlgebra.kupischSeries [Ring k] (I : Ideal (pathAlgebra k Q))
    [I.IsTwoSided] (i : Q) : ℕ :=
  (Module.length (pathAlgebra k Q ⧸ I)
    (Ideal.span {Ideal.Quotient.mk I (vertexIdempotent k i)})).toNat

/-- Compute a Kupisch entry from the corresponding principal left ideal. -/
theorem PathAlgebra.kupischSeries_def [Ring k] (I : Ideal (pathAlgebra k Q))
    [I.IsTwoSided] (i : Q) :
    kupischSeries I i = (Module.length (pathAlgebra k Q ⧸ I)
      (Ideal.span {Ideal.Quotient.mk I (vertexIdempotent k i)})).toNat := by
  rw [kupischSeries]

/-- For an Artinian quotient the natural number entry recovers the full module length. -/
theorem PathAlgebra.natCast_kupischSeries [Ring k] (I : Ideal (pathAlgebra k Q))
    [I.IsTwoSided] [IsArtinianRing (pathAlgebra k Q ⧸ I)] (i : Q) :
    (kupischSeries I i : ℕ∞) = Module.length (pathAlgebra k Q ⧸ I)
      (Ideal.span {Ideal.Quotient.mk I (vertexIdempotent k i)}) := by
  rw [kupischSeries_def, ENat.natCast_toNat Module.length_ne_top]

namespace IsAdmissibleIdeal

variable [Field k] {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]

/-- The length at `i` is the first power of the radical that kills the vertex projective. -/
theorem jacobson_pow_smul_span_vertexIdempotent_eq_bot_iff (hI : IsAdmissibleIdeal I)
    (h : IsLeftSerial (pathAlgebra k Q ⧸ I)) (i : Q) (n : ℕ) :
    Ring.jacobson (pathAlgebra k Q ⧸ I) ^ n •
        Ideal.span {Ideal.Quotient.mk I (vertexIdempotent k i)} = ⊥ ↔
      kupischSeries I i ≤ n := by
  have hout := hI.isLeftSerial_iff.mp h
  have := hI.finiteDimensional_quotient
  have := IsArtinianRing.of_finite k (pathAlgebra k Q ⧸ I)
  have he := IsIdempotentElem.map (vertexIdempotent_mul_self (k := k) i) (Ideal.Quotient.mk I)
  have := (hI.isLocalRing_corner_mk_vertexIdempotent_iff i).mpr inferInstance
  have := he.isLocalRing_end_of_isLocalRing_corner
  have := he.projective_span_singleton
  have := h.total (P := ↥(Ideal.span {Ideal.Quotient.mk I (vertexIdempotent k i)}))
    isIndecomposableModule_of_isLocalRing_end
  rw [Submodule.jacobson_pow_smul_eq_bot_iff_length_le, ← natCast_kupischSeries,
    ENat.natCast_le_natCast]

/-- A path is a relation exactly when its length reaches the projective length at its source. -/
@[simp]
theorem ofPath_mem_iff_kupischSeries_le_length (hI : IsAdmissibleIdeal I)
    (h : IsLeftSerial (pathAlgebra k Q ⧸ I)) {i j : Q} (p : _root_.Quiver.Path i j) :
    (ofPath ⟨i, j, p⟩ : pathAlgebra k Q) ∈ I ↔ kupischSeries I i ≤ p.length := by
  rw [← hI.jacobson_pow_smul_span_vertexIdempotent_eq_bot_iff h,
    hI.jacobson_pow_smul_span_vertexIdempotent_eq_span_ofPath
      (IsSemisimpleRing.jacobson_eq_bot k) (hI.isLeftSerial_iff.mp h) p,
    Ideal.span_singleton_eq_bot, Ideal.Quotient.eq_zero_iff_mem]

/-- **Kupisch inequality** along a path. In particular along an arrow the projective
length can decrease by at most one. -/
theorem kupischSeries_le_add_length (hI : IsAdmissibleIdeal I)
    (h : IsLeftSerial (pathAlgebra k Q ⧸ I)) {i j : Q} (p : _root_.Quiver.Path i j) :
    kupischSeries I i ≤ kupischSeries I j + p.length := by
  have hj := (hI.jacobson_pow_smul_span_vertexIdempotent_eq_bot_iff h j _).mpr le_rfl
  rw [← hI.jacobson_pow_smul_span_vertexIdempotent_eq_bot_iff h,
    Ideal.IsTwoSided.pow_add, Submodule.mul_smul,
    hI.jacobson_pow_smul_span_vertexIdempotent_eq_span_ofPath
      (IsSemisimpleRing.jacobson_eq_bot k) (hI.isLeftSerial_iff.mp h) p]
  rw [← map_mulRight_ofPath_span_vertexIdempotent, ← Submodule.map_smul'', hj,
    Submodule.map_bot]

/-- The projective length counts precisely the lengths attained by surviving paths
starting at this vertex, including the trivial path. -/
theorem exists_path_notMem_iff_lt_kupischSeries (hI : IsAdmissibleIdeal I)
    (h : IsLeftSerial (pathAlgebra k Q ⧸ I)) (i : Q) (n : ℕ) :
    (∃ (j : Q) (p : _root_.Quiver.Path i j), p.length = n ∧
      (ofPath ⟨i, j, p⟩ : pathAlgebra k Q) ∉ I) ↔ n < kupischSeries I i := by
  constructor
  · rintro ⟨j, p, rfl, hp⟩
    exact lt_of_not_ge (mt (hI.ofPath_mem_iff_kupischSeries_le_length h p).mpr hp)
  · intro hn
    suffices ∃ (j : Q) (p : _root_.Quiver.Path i j), p.length = n by
      obtain ⟨j, p, rfl⟩ := this
      exact ⟨j, p, rfl, (mt (hI.ofPath_mem_iff_kupischSeries_le_length h p).mp hn.not_ge)⟩
    induction n generalizing i with
    | zero => exact ⟨i, .nil, rfl⟩
    | succ n ih =>
      have hex : Nonempty (Σ j : Q, i ⟶ j) := by
        by_contra! he
        have hle : kupischSeries I i ≤ 1 := by
          rw [← hI.jacobson_pow_smul_span_vertexIdempotent_eq_bot_iff h, Submodule.pow_one,
            hI.jacobson_smul_span_vertexIdempotent (IsSemisimpleRing.jacobson_eq_bot k),
            iSup_of_empty]
        omega
      obtain ⟨j, a⟩ := hex
      have := hI.kupischSeries_le_add_length h a.toPath
      rw [Quiver.Path.length_toPath] at this
      obtain ⟨l, p, hp⟩ := ih j (by omega)
      exact ⟨l, a.toPath.comp p, by simp [hp, Nat.add_comm]⟩

/-- The relations are generated by the paths whose length equals the Kupisch entry
at their source. A vertex with no path of that length contributes no generator. -/
theorem eq_span_ofPath_kupischSeries (hI : IsAdmissibleIdeal I)
    (h : IsLeftSerial (pathAlgebra k Q ⧸ I)) :
    I = (TwoSidedIdeal.span ((ofPath : Quiver.TotalPath Q → pathAlgebra k Q) ''
      {p | p.2.2.length = kupischSeries I p.1})).asIdeal := by
  refine le_antisymm ?_ ?_
  · intro x hx
    apply TwoSidedIdeal.mem_asIdeal.mpr
    apply mem_span_ofPath_iff.mpr
    rintro ⟨i, j, p⟩ hp
    have hm := (hI.isMonomialIdeal_of_isLeftSerial h).mem_iff.mp hx ⟨i, j, p⟩
      (Finsupp.mem_support_iff.mp hp)
    have hle := (hI.ofPath_mem_iff_kupischSeries_le_length h p).mp hm
    obtain ⟨l, q, r, rfl, hq⟩ := p.exists_eq_comp_of_le_length hle
    exact Quiver.TotalPath.mem_pathsContaining_iff.mpr ⟨⟨i, l, q⟩, hq, .nil, r, by simp⟩
  · apply le_trans (TwoSidedIdeal.asIdeal.monotone (TwoSidedIdeal.span_le.mpr ?_))
      (Ideal.asIdeal_toTwoSided I).le
    rintro _ ⟨⟨i, j, p⟩, hp, rfl⟩
    exact Ideal.mem_toTwoSided.mpr ((hI.ofPath_mem_iff_kupischSeries_le_length h p).mpr
      (le_of_eq hp.symm))

end IsAdmissibleIdeal

end TauCeti
