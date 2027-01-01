/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Length
public import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Kupisch.Ideal
public import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Radical.Vertex
public import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Vertex
public import TauCeti.RepresentationTheory.Quiver.SpecialBiserial.Nakayama
import TauCeti.Algebra.Module.Projective.Local
import TauCeti.Combinatorics.Quiver.Star
import TauCeti.RingTheory.Idempotents.Projective
import TauCeti.RingTheory.Uniserial.Radical

/-!
# Kupisch series of left serial bound quiver algebras

Let `A = kQ/I` be a bound quiver algebra over a field. Write `c i` for the composition
length of the left projective `A eᵢ`. A zero entry records infinite length, since a
vertex idempotent survives any admissible quotient. A vertex has length one precisely when it has
no outgoing arrow, even if other vertex projectives have infinite length.
For left serial algebras all these lengths are finite and positive.
If `A` is left serial, each path from `i` generates the radical power of `A eᵢ` indexed
by its length. Thus the paths of length `c i` from `i`, whenever they exist, recover
the ideal of relations. The argument works componentwise and needs no restriction
on the incoming arrows. The proof uses `Ideal.eq_span_ofPath_of_length` with the
projective length as the bound at each source.

Conversely, let at most one arrow leave each vertex of `Q`. Every permitted Kupisch series `c`
is the series of projective lengths of exactly one admissible ideal, namely
`TauCeti.kupischIdeal k c` (`TauCeti.IsKupischSeries.existsUnique_kupischSeries_eq`). By
`TauCeti.IsAdmissibleIdeal.isNakayama_iff` the quotient is a Nakayama algebra if moreover at
most one arrow enters each vertex.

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

/-- A zero entry means that the vertex vanishes in the quotient or that the corresponding
projective has infinite length. -/
theorem _root_.Ideal.kupischSeries_eq_zero_iff [Ring k] (I : Ideal (pathAlgebra k Q))
    [I.IsTwoSided] (i : Q) :
    I.kupischSeries i = 0 ↔ vertexIdempotent k i ∈ I ∨
      ¬ IsFiniteLength (pathAlgebra k Q ⧸ I)
        (Ideal.span {Ideal.Quotient.mk I (vertexIdempotent k i)}) := by
  rw [I.kupischSeries_def, ENat.toNat_eq_zero, Module.length_eq_zero_iff,
    Submodule.subsingleton_iff_eq_bot, Ideal.span_singleton_eq_bot, Ideal.Quotient.eq_zero_iff_mem,
    ← Module.length_ne_top_iff, not_ne_iff]

namespace IsAdmissibleIdeal

/-- In an admissible quotient over a nontrivial commutative ring a zero Kupisch entry
characterizes infinite length of the vertex projective. -/
theorem kupischSeries_eq_zero_iff [CommRing k] [Nontrivial k]
    {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided] (hI : IsAdmissibleIdeal I) (i : Q) :
    I.kupischSeries i = 0 ↔ ¬ IsFiniteLength (pathAlgebra k Q ⧸ I)
      (Ideal.span {Ideal.Quotient.mk I (vertexIdempotent k i)}) := by
  rw [I.kupischSeries_eq_zero_iff, or_iff_right (hI.vertexIdempotent_notMem i)]

variable [Field k] {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]

/-- The Kupisch entry is one precisely at the sinks of the quiver. No seriality or
finiteness assumption on the arrows is needed. -/
@[simp]
theorem kupischSeries_eq_one_iff (hI : IsAdmissibleIdeal I) (i : Q) :
    I.kupischSeries i = 1 ↔ IsEmpty (Σ j : Q, i ⟶ j) := by
  have : IsSemilocalRing (pathAlgebra k Q ⧸ I) :=
    ⟨hI.quotientJacobsonAlgEquiv.toRingEquiv.symm.isSemisimpleRing⟩
  let P := Ideal.span {Ideal.Quotient.mk I (vertexIdempotent k i)}
  have he := IsIdempotentElem.map (vertexIdempotent_mul_self (k := k) i) (Ideal.Quotient.mk I)
  have := he.projective_span_singleton
  have := hI.isLocalRing_end_span_vertexIdempotent i
  have : Module.Finite (pathAlgebra k Q ⧸ I) P :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton _)
  have hs : IsSimpleModule (pathAlgebra k Q ⧸ I) P ↔
      Module.jacobson (pathAlgebra k Q ⧸ I) P = ⊥ := by
    refine ⟨fun _ ↦ IsSimpleModule.jacobson_eq_bot _ _, fun h ↦ ?_⟩
    rw [isSimpleModule_iff, isSimpleOrder_iff_isCoatom_bot, ← h]
    exact Module.Projective.isCoatom_jacobson_of_isLocalRing_end
  rw [I.kupischSeries_def, ENat.toNat_eq_iff_eq_natCast, Nat.cast_one, Module.length_eq_one_iff,
    hs, ← (Submodule.map_injective_of_injective P.subtype_injective).eq_iff, Submodule.map_bot,
    Submodule.map_subtype_jacobson_eq_jacobson_smul,
    hI.jacobson_smul_span_vertexIdempotent (IsSemisimpleRing.jacobson_eq_bot k), iSup_eq_bot]
  constructor
  · intro ht
    refine ⟨fun a ↦ hI.ofArrow_notMem a.2 ?_⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mp (Ideal.span_singleton_eq_bot.mp (ht a))
  · intro h a
    exact isEmptyElim a

/-- For a left serial bound quiver algebra the Kupisch entry is the actual projective
length, since the outgoing arrow condition gives finite dimensionality. -/
theorem natCast_kupischSeries (hI : IsAdmissibleIdeal I)
    (h : IsLeftSerial (pathAlgebra k Q ⧸ I)) (i : Q) :
    (I.kupischSeries i : ℕ∞) = Module.length (pathAlgebra k Q ⧸ I)
      (Ideal.span {Ideal.Quotient.mk I (vertexIdempotent k i)}) := by
  have hout := hI.isLeftSerial_iff.mp h
  have := hI.finiteDimensional_quotient
  have := IsArtinianRing.of_finite k (pathAlgebra k Q ⧸ I)
  exact I.natCast_kupischSeries i
    (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩)

/-- The length at `i` is the first power of the radical that kills the vertex projective. -/
@[simp]
theorem jacobson_pow_mul_span_vertexIdempotent_eq_bot_iff (hI : IsAdmissibleIdeal I)
    (h : IsLeftSerial (pathAlgebra k Q ⧸ I)) (i : Q) (n : ℕ) :
    Ring.jacobson (pathAlgebra k Q ⧸ I) ^ n *
        Ideal.span {Ideal.Quotient.mk I (vertexIdempotent k i)} = ⊥ ↔
      I.kupischSeries i ≤ n := by
  have : IsSemilocalRing (pathAlgebra k Q ⧸ I) :=
    ⟨hI.quotientJacobsonAlgEquiv.toRingEquiv.symm.isSemisimpleRing⟩
  have he := IsIdempotentElem.map (vertexIdempotent_mul_self (k := k) i) (Ideal.Quotient.mk I)
  have := hI.isLocalRing_end_span_vertexIdempotent i
  have := he.projective_span_singleton
  have := h.total (P := ↥(Ideal.span {Ideal.Quotient.mk I (vertexIdempotent k i)}))
    isIndecomposableModule_of_isLocalRing_end
  rw [← Ideal.smul_eq_mul, Submodule.jacobson_pow_smul_eq_bot_iff_length_le,
    ← hI.natCast_kupischSeries h i, ENat.natCast_le_natCast]

/-- A path is a relation exactly when its length reaches the projective length at its source. -/
@[simp]
theorem ofPath_mem_iff_kupischSeries_le_length (hI : IsAdmissibleIdeal I)
    (h : IsLeftSerial (pathAlgebra k Q ⧸ I)) {i j : Q} (p : _root_.Quiver.Path i j) :
    (ofPath ⟨i, j, p⟩ : pathAlgebra k Q) ∈ I ↔ I.kupischSeries i ≤ p.length := by
  rw [← hI.jacobson_pow_mul_span_vertexIdempotent_eq_bot_iff h, ← Ideal.smul_eq_mul,
    hI.jacobson_pow_smul_span_vertexIdempotent_eq_span_ofPath
      (IsSemisimpleRing.jacobson_eq_bot k) (hI.isLeftSerial_iff.mp h) p,
    Ideal.span_singleton_eq_bot, Ideal.Quotient.eq_zero_iff_mem]

/-- Every Kupisch entry is positive because the trivial path survives. -/
@[simp]
theorem kupischSeries_pos (hI : IsAdmissibleIdeal I)
    (h : IsLeftSerial (pathAlgebra k Q ⧸ I)) (i : Q) : 0 < I.kupischSeries i := by
  have hi := hI.vertexIdempotent_notMem i
  rw [vertexIdempotent_eq_ofPath, hI.ofPath_mem_iff_kupischSeries_le_length h] at hi
  exact lt_of_not_ge hi

/-- In a left serial bound quiver algebra no entry takes the value reserved for
infinite length. -/
@[simp]
theorem kupischSeries_ne_zero (hI : IsAdmissibleIdeal I)
    (h : IsLeftSerial (pathAlgebra k Q ⧸ I)) (i : Q) : I.kupischSeries i ≠ 0 :=
  (hI.kupischSeries_pos h i).ne'

/-- The projective at a vertex has length at least two exactly when an arrow leaves it. -/
@[simp]
theorem one_lt_kupischSeries_iff (hI : IsAdmissibleIdeal I)
    (h : IsLeftSerial (pathAlgebra k Q ⧸ I)) (i : Q) :
    1 < I.kupischSeries i ↔ Nonempty (Σ j : Q, i ⟶ j) := by
  rw [← not_isEmpty_iff, ← hI.kupischSeries_eq_one_iff]
  have := hI.kupischSeries_pos h i
  omega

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

/-- The projective lengths of a left serial bound quiver algebra form a permitted Kupisch
series. -/
theorem isKupischSeries (hI : IsAdmissibleIdeal I)
    (h : IsLeftSerial (pathAlgebra k Q ⧸ I)) : IsKupischSeries I.kupischSeries where
  pos := hI.kupischSeries_pos h
  eq_one_iff := hI.kupischSeries_eq_one_iff
  le_add_one _ _ a := by simpa using hI.kupischSeries_le_add_length h a.toPath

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
    obtain ⟨j, p, rfl⟩ := (hI.isKupischSeries h).exists_path_length_eq hn
    exact ⟨j, p, rfl, (mt (hI.ofPath_mem_iff_kupischSeries_le_length h p).mp hn.not_ge)⟩

/-- The relations are generated by the paths whose length equals the Kupisch entry
at their source. A vertex with no path of that length contributes no generator. -/
theorem eq_kupischIdeal_kupischSeries (hI : IsAdmissibleIdeal I)
    (h : IsLeftSerial (pathAlgebra k Q ⧸ I)) : I = kupischIdeal k I.kupischSeries := by
  rw [kupischIdeal_def]
  apply I.eq_span_ofPath_of_length I.kupischSeries
  · rintro x hx ⟨i, j, p⟩ hp
    exact (hI.ofPath_mem_iff_kupischSeries_le_length h p).mp
      ((hI.isMonomialIdeal_of_isLeftSerial h).mem_iff.mp hx ⟨i, j, p⟩ hp)
  · rintro ⟨i, j, p⟩ hp
    exact (hI.ofPath_mem_iff_kupischSeries_le_length h p).mpr (le_of_eq hp.symm)

end IsAdmissibleIdeal

namespace IsKupischSeries

variable [Field k] {c : Q → ℕ}

/-- **A permitted Kupisch series is realized.** If at most one arrow leaves each vertex, the
vertex projectives of the algebra defined by `c` have the prescribed lengths. -/
theorem kupischSeries_kupischIdeal (hc : IsKupischSeries c)
    (hout : ∀ i : Q, Subsingleton (Σ j : Q, i ⟶ j)) : (kupischIdeal k c).kupischSeries = c := by
  have hI := hc.isAdmissibleIdeal_kupischIdeal (k := k)
  have h := hI.isLeftSerial_iff.mpr hout
  funext i
  -- Both numbers count the lengths of the surviving paths starting at `i`.
  refine eq_of_forall_lt_iff fun n ↦ ?_
  rw [← hI.exists_path_notMem_iff_lt_kupischSeries h i n]
  constructor
  · rintro ⟨j, p, rfl, hp⟩
    exact lt_of_not_ge (mt ofPath_mem_kupischIdeal hp)
  · intro hn
    obtain ⟨j, p, rfl⟩ := hc.exists_path_length_eq hn
    exact ⟨j, p, rfl, mt (ofPath_mem_kupischIdeal_iff hc.le_add_one p).mp hn.not_ge⟩

variable (k) in
/-- **Left serial algebras on a fixed quiver are given by their Kupisch series.** If at most one
arrow leaves each vertex, exactly one admissible ideal has a given permitted series as its
series of projective lengths. -/
theorem existsUnique_kupischSeries_eq (hc : IsKupischSeries c)
    (hout : ∀ i : Q, Subsingleton (Σ j : Q, i ⟶ j)) :
    ∃! I : TwoSidedIdeal (pathAlgebra k Q),
      IsAdmissibleIdeal I.asIdeal ∧ I.asIdeal.kupischSeries = c := by
  have key (J : Ideal (pathAlgebra k Q)) [J.IsTwoSided] (hJ : J = kupischIdeal k c) :
      IsAdmissibleIdeal J ∧ J.kupischSeries = c := by
    subst hJ
    exact ⟨hc.isAdmissibleIdeal_kupischIdeal, hc.kupischSeries_kupischIdeal hout⟩
  refine ⟨(kupischIdeal k c).toTwoSided, key _ (Ideal.asIdeal_toTwoSided _), ?_⟩
  · rintro I ⟨hI, rfl⟩
    apply TwoSidedIdeal.asIdeal_inj.mp
    rw [Ideal.asIdeal_toTwoSided]
    exact hI.eq_kupischIdeal_kupischSeries (hI.isLeftSerial_iff.mpr hout)

end IsKupischSeries

end TauCeti
