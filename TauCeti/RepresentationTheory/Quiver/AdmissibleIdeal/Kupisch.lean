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
on the incoming arrows. The proof uses `Ideal.eq_span_ofPath_of_length` with the
projective length as the bound at each source.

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
noncomputable def _root_.Ideal.kupischSeries [Ring k] (I : Ideal (pathAlgebra k Q))
    [I.IsTwoSided] (i : Q) : ℕ :=
  (Module.length (pathAlgebra k Q ⧸ I)
    (Ideal.span {Ideal.Quotient.mk I (vertexIdempotent k i)})).toNat

/-- Compute a Kupisch entry from the corresponding principal left ideal. -/
theorem _root_.Ideal.kupischSeries_def [Ring k] (I : Ideal (pathAlgebra k Q))
    [I.IsTwoSided] (i : Q) :
    I.kupischSeries i = (Module.length (pathAlgebra k Q ⧸ I)
      (Ideal.span {Ideal.Quotient.mk I (vertexIdempotent k i)})).toNat := by
  rw [Ideal.kupischSeries]

/-- If the vertex projective has finite length, its Kupisch entry recovers that length. -/
theorem _root_.Ideal.natCast_kupischSeries [Ring k] (I : Ideal (pathAlgebra k Q))
    [I.IsTwoSided] (i : Q)
    (hi : IsFiniteLength (pathAlgebra k Q ⧸ I)
      (Ideal.span {Ideal.Quotient.mk I (vertexIdempotent k i)})) :
    (I.kupischSeries i : ℕ∞) = Module.length (pathAlgebra k Q ⧸ I)
      (Ideal.span {Ideal.Quotient.mk I (vertexIdempotent k i)}) := by
  rw [I.kupischSeries_def, ENat.natCast_toNat (Module.length_ne_top_iff.mpr hi)]

namespace IsAdmissibleIdeal

variable [Field k] {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]

/-- The length at `i` is the first power of the radical that kills the vertex projective. -/
@[simp]
theorem jacobson_pow_mul_span_vertexIdempotent_eq_bot_iff (hI : IsAdmissibleIdeal I)
    (h : IsLeftSerial (pathAlgebra k Q ⧸ I)) (i : Q) (n : ℕ) :
    Ring.jacobson (pathAlgebra k Q ⧸ I) ^ n *
        Ideal.span {Ideal.Quotient.mk I (vertexIdempotent k i)} = ⊥ ↔
      I.kupischSeries i ≤ n := by
  have hout := hI.isLeftSerial_iff.mp h
  have := hI.finiteDimensional_quotient
  have := IsArtinianRing.of_finite k (pathAlgebra k Q ⧸ I)
  have he := IsIdempotentElem.map (vertexIdempotent_mul_self (k := k) i) (Ideal.Quotient.mk I)
  have := (hI.isLocalRing_corner_mk_vertexIdempotent_iff i).mpr inferInstance
  have := he.isLocalRing_end_of_isLocalRing_corner
  have := he.projective_span_singleton
  have := h.total (P := ↥(Ideal.span {Ideal.Quotient.mk I (vertexIdempotent k i)}))
    isIndecomposableModule_of_isLocalRing_end
  have hi : IsFiniteLength (pathAlgebra k Q ⧸ I)
      (Ideal.span {Ideal.Quotient.mk I (vertexIdempotent k i)}) :=
    isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
  rw [← Ideal.smul_eq_mul, Submodule.jacobson_pow_smul_eq_bot_iff_length_le,
    ← I.natCast_kupischSeries i hi, ENat.natCast_le_natCast]

/-- A path is a relation exactly when its length reaches the projective length at its source. -/
@[simp]
theorem ofPath_mem_iff_kupischSeries_le_length (hI : IsAdmissibleIdeal I)
    (h : IsLeftSerial (pathAlgebra k Q ⧸ I)) {i j : Q} (p : _root_.Quiver.Path i j) :
    (ofPath ⟨i, j, p⟩ : pathAlgebra k Q) ∈ I ↔ I.kupischSeries i ≤ p.length := by
  rw [← hI.jacobson_pow_mul_span_vertexIdempotent_eq_bot_iff h, ← Ideal.smul_eq_mul,
    hI.jacobson_pow_smul_span_vertexIdempotent_eq_span_ofPath
      (IsSemisimpleRing.jacobson_eq_bot k) (hI.isLeftSerial_iff.mp h) p,
    Ideal.span_singleton_eq_bot, Ideal.Quotient.eq_zero_iff_mem]

/-- **Kupisch inequality** along a path. In particular along an arrow the projective
length can decrease by at most one. -/
theorem kupischSeries_le_add_length (hI : IsAdmissibleIdeal I)
    (h : IsLeftSerial (pathAlgebra k Q ⧸ I)) {i j : Q} (p : _root_.Quiver.Path i j) :
    I.kupischSeries i ≤ I.kupischSeries j + p.length := by
  have hj := (hI.jacobson_pow_mul_span_vertexIdempotent_eq_bot_iff h j _).mpr le_rfl
  rw [← Ideal.smul_eq_mul] at hj
  rw [← hI.jacobson_pow_mul_span_vertexIdempotent_eq_bot_iff h, ← Ideal.smul_eq_mul,
    Ideal.IsTwoSided.pow_add, Submodule.mul_smul,
    hI.jacobson_pow_smul_span_vertexIdempotent_eq_span_ofPath
      (IsSemisimpleRing.jacobson_eq_bot k) (hI.isLeftSerial_iff.mp h) p]
  rw [← I.map_mulRight_ofPath_span_vertexIdempotent, ← Submodule.map_smul'', hj,
    Submodule.map_bot]

/-- The projective length counts precisely the lengths attained by surviving paths
starting at this vertex, including the trivial path. -/
theorem exists_path_notMem_iff_lt_kupischSeries (hI : IsAdmissibleIdeal I)
    (h : IsLeftSerial (pathAlgebra k Q ⧸ I)) (i : Q) (n : ℕ) :
    (∃ (j : Q) (p : _root_.Quiver.Path i j), p.length = n ∧
      (ofPath ⟨i, j, p⟩ : pathAlgebra k Q) ∉ I) ↔ n < I.kupischSeries i := by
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
        have hle : I.kupischSeries i ≤ 1 := by
          rw [← hI.jacobson_pow_mul_span_vertexIdempotent_eq_bot_iff h,
            ← Ideal.smul_eq_mul, Submodule.pow_one,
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
      {p | p.2.2.length = I.kupischSeries p.1})).asIdeal := by
  apply I.eq_span_ofPath_of_length I.kupischSeries
  · rintro x hx ⟨i, j, p⟩ hp
    exact (hI.ofPath_mem_iff_kupischSeries_le_length h p).mp
      ((hI.isMonomialIdeal_of_isLeftSerial h).mem_iff.mp hx ⟨i, j, p⟩ hp)
  · rintro ⟨i, j, p⟩ hp
    exact (hI.ofPath_mem_iff_kupischSeries_le_length h p).mpr (le_of_eq hp.symm)

end IsAdmissibleIdeal

end TauCeti
