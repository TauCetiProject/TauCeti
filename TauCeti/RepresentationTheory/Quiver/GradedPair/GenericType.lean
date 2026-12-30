/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.GradedPair.GenericLocus
public import TauCeti.RepresentationTheory.Quiver.GradedPair.IntervalType

/-!
# The generic commuting type and multisegment duality

For a raising or lowering pair `P`, the commuting opposite operators `L` in the centralizer
`P.centralizer` have interval types `(P.oppositePair L).pairType`. Since an interval type is
determined by the path ranks, all simultaneous maximizers of the path ranks share one interval
type, the *generic type* `P.genericType`. The *generic locus* `P.genericLocus` of opposite
operators of that type is exactly the maximal-rank locus, so it is a nonempty open dense subset
of the centralizer for the polynomial Zariski topology, and the generic type is the only interval
type taken throughout a nonempty open set of opposite operators.

The generic type is invariant under graded isomorphism, translated by shifts of the grading and
unchanged by transposition; the generic loci are transported along the corresponding linear
equivalences of centralizers. Zelevinsky's *dual* of a multisegment `m` is the generic type of
the standard raising pair of `m`. Every raising or lowering pair `P` then has generic type
`P.pairType.dual`, and duality preserves grade dimensions and commutes with translation.

## Main definitions

* `TauCeti.GradedPair.genericType`: the interval type of a generic commuting opposite operator.
* `TauCeti.GradedPair.genericLocus`: the commuting opposite operators of the generic type.
* `TauCeti.GradedPair.centralizerTransposeEquiv`: transposition, as a linear equivalence from the
  centralizer of a pair to the centralizer of its transpose.
* `TauCeti.Multisegment.dual`: the dual multisegment.

## Main results

* `TauCeti.GradedPair.genericLocus_eq_rankMaximalLocus`, `TauCeti.GradedPair.isOpen_genericLocus`,
  `TauCeti.GradedPair.dense_genericLocus`: the generic locus is the maximal-rank locus, hence
  open and dense.
* `TauCeti.GradedPair.eq_genericType_of_isOpen`: an interval type taken throughout a nonempty
  open set of commuting opposite operators is the generic type.
* `TauCeti.GradedPair.Isomorphic.genericType_eq`, `TauCeti.GradedPair.genericType_shift`,
  `TauCeti.GradedPair.genericType_transpose`: invariance and translation of the generic type.
* `TauCeti.GradedPair.genericType_eq_dual_pairType`: the generic type of any pair is the dual of
  its interval type.
* `TauCeti.Multisegment.degreeDimension_dual`, `TauCeti.Multisegment.dual_shift`: duality
  preserves grade dimensions and commutes with translation.

## References

* A. Zelevinsky, *Multisegment duality, canonical bases and total positivity*, Doc. Math. Extra
  Vol. ICM 1998, III, 409–417, §2.
* H. Atobe, S. Kondo, S. Yasuda, *Local newforms for the general linear groups over a
  non-archimedean local field*, Forum of Mathematics, Pi 10 (2022), e24, §3.1.
-/

public noncomputable section

open Module Topology

namespace TauCeti

namespace GradedPair

variable {S T : GradedCoordSpace} {d d' : StepDirection}

/-! ### The generic type and the generic locus -/

/-- The generic type of a pair: the interval type of a commuting opposite operator which
maximizes all path ranks. It does not depend on the chosen maximizer, by
`TauCeti.GradedPair.pairType_oppositePair_eq_genericType_iff`. -/
def genericType (P : GradedPair S d) : Multisegment :=
  (P.oppositePair P.rankMaximalLocus_nonempty.some).pairType

/-- A commuting opposite operator has the generic type exactly when it maximizes all path
ranks. -/
theorem pairType_oppositePair_eq_genericType_iff {P : GradedPair S d} {L : P.centralizer} :
    (P.oppositePair L).pairType = P.genericType ↔ L ∈ P.rankMaximalLocus := by
  rw [genericType, pairType_eq_iff_pathRank_eq, mem_rankMaximalLocus_iff_pathRank_eq,
    ← (P.mem_rankMaximalLocus_iff_pathRank_eq _).1 P.rankMaximalLocus_nonempty.some_mem,
    funext_iff]
  exact forall_congr' fun _ ↦ funext_iff.symm

/-- The generic locus of a pair: the commuting opposite operators of the generic type. -/
def genericLocus (P : GradedPair S d) : Set P.centralizer :=
  {L | (P.oppositePair L).pairType = P.genericType}

theorem mem_genericLocus_iff {P : GradedPair S d} {L : P.centralizer} :
    L ∈ P.genericLocus ↔ (P.oppositePair L).pairType = P.genericType :=
  Iff.rfl

/-- The generic locus is the locus of simultaneous maximizers of all path ranks. -/
theorem genericLocus_eq_rankMaximalLocus (P : GradedPair S d) :
    P.genericLocus = P.rankMaximalLocus :=
  Set.ext fun _ ↦ pairType_oppositePair_eq_genericType_iff

/-- The generic locus is polynomial Zariski open in the centralizer. -/
theorem isOpen_genericLocus (P : GradedPair S d) :
    IsOpen[modulePolynomialTopology ℂ P.centralizer] P.genericLocus := by
  rw [genericLocus_eq_rankMaximalLocus]
  exact P.isOpen_rankMaximalLocus

/-- The generic locus is polynomial Zariski dense in the centralizer. -/
theorem dense_genericLocus (P : GradedPair S d) :
    @Dense P.centralizer (modulePolynomialTopology ℂ P.centralizer) P.genericLocus := by
  rw [genericLocus_eq_rankMaximalLocus]
  exact P.dense_rankMaximalLocus

/-- Some commuting opposite operator has the generic type, including when the centralizer is
zero. -/
theorem genericLocus_nonempty (P : GradedPair S d) : P.genericLocus.Nonempty := by
  rw [genericLocus_eq_rankMaximalLocus]
  exact P.rankMaximalLocus_nonempty

/-- The generic path ranks are the containment counts of the generic type. -/
theorem genericPathRank_eq_containCount (P : GradedPair S d) (a : ℤ) (k : ℕ) :
    P.genericPathRank a k = P.genericType.containCount a (a - k * d.step) := by
  obtain ⟨L, hL⟩ := P.genericLocus_nonempty
  rw [← (P.mem_rankMaximalLocus_iff_pathRank_eq L).1 (P.genericLocus_eq_rankMaximalLocus ▸ hL),
    pathRank_eq_containCount, mem_genericLocus_iff.1 hL, StepDirection.step_reverse, mul_neg,
    sub_eq_add_neg]

/-- The generic type has the grade dimensions of the underlying graded space. -/
@[simp]
theorem degreeDimension_genericType (P : GradedPair S d) (a : ℤ) :
    P.genericType.degreeDimension a = finrank ℂ (S.grade a) := by
  obtain ⟨L, hL⟩ := P.genericLocus_nonempty
  rw [← mem_genericLocus_iff.1 hL, degreeDimension_pairType]

/-- **Uniqueness of the generic type.** An interval type taken by every commuting opposite
operator in a nonempty polynomial Zariski open subset of the centralizer is the generic type. -/
theorem eq_genericType_of_isOpen {P : GradedPair S d} {U : Set P.centralizer}
    (hU : IsOpen[modulePolynomialTopology ℂ P.centralizer] U) (hne : U.Nonempty)
    {m : Multisegment} (hm : ∀ L ∈ U, (P.oppositePair L).pairType = m) :
    m = P.genericType := by
  let := modulePolynomialTopology ℂ P.centralizer
  obtain ⟨L, hLU, hL⟩ := P.dense_genericLocus.inter_open_nonempty U hU hne
  exact (hm L hLU).symm.trans hL

/-! ### Transport along linear equivalences of centralizers -/

/-- If a linear equivalence of centralizers changes the interval types of opposite operators by
a function `f`, then it changes the generic type by `f`. -/
theorem genericType_eq_of_linearEquiv {P : GradedPair S d} {Q : GradedPair T d'}
    (φ : P.centralizer ≃ₗ[ℂ] Q.centralizer) {f : Multisegment → Multisegment}
    (h : ∀ L, (Q.oppositePair (φ L)).pairType = f (P.oppositePair L).pairType) :
    Q.genericType = f P.genericType := by
  let := modulePolynomialTopology ℂ P.centralizer
  let := modulePolynomialTopology ℂ Q.centralizer
  obtain ⟨L, hL⟩ := P.genericLocus_nonempty
  refine (eq_genericType_of_isOpen
    (φ.isHomeomorph_modulePolynomialTopology.isOpenMap _ P.isOpen_genericLocus)
    ⟨φ L, L, hL, rfl⟩ ?_).symm
  rintro _ ⟨L', hL', rfl⟩
  rw [h, mem_genericLocus_iff.1 hL']

/-- If a linear equivalence of centralizers changes the interval types of opposite operators by
an injective function, then it maps the generic locus onto the generic locus. -/
theorem apply_mem_genericLocus_iff_of_linearEquiv {P : GradedPair S d} {Q : GradedPair T d'}
    (φ : P.centralizer ≃ₗ[ℂ] Q.centralizer) {f : Multisegment → Multisegment}
    (hf : Function.Injective f)
    (h : ∀ L, (Q.oppositePair (φ L)).pairType = f (P.oppositePair L).pairType)
    (L : P.centralizer) : φ L ∈ Q.genericLocus ↔ L ∈ P.genericLocus := by
  rw [mem_genericLocus_iff, mem_genericLocus_iff, h, genericType_eq_of_linearEquiv φ h,
    hf.eq_iff]

end GradedPair

/-! ### Graded conjugation -/

namespace GradedPairEquiv

variable {S T : GradedCoordSpace} {d : StepDirection} {P : GradedPair S d} {Q : GradedPair T d}

/-- Conjugation by a graded equivalence keeps the interval type of every opposite operator. -/
@[simp]
theorem pairType_oppositePair_centralizerEquiv (e : GradedPairEquiv P Q) (L : P.centralizer) :
    (Q.oppositePair (e.centralizerEquiv L)).pairType = (P.oppositePair L).pairType :=
  (e.oppositePair L).isomorphic.pairType_eq.symm

/-- Graded-equivalent pairs have the same generic type. -/
theorem genericType_eq (e : GradedPairEquiv P Q) : P.genericType = Q.genericType :=
  (GradedPair.genericType_eq_of_linearEquiv (f := id) e.centralizerEquiv
    e.pairType_oppositePair_centralizerEquiv).symm

/-- Conjugation by a graded equivalence maps the generic locus onto the generic locus. -/
@[simp]
theorem centralizerEquiv_mem_genericLocus_iff (e : GradedPairEquiv P Q) (L : P.centralizer) :
    e.centralizerEquiv L ∈ Q.genericLocus ↔ L ∈ P.genericLocus :=
  GradedPair.apply_mem_genericLocus_iff_of_linearEquiv (f := id) e.centralizerEquiv
    Function.injective_id e.pairType_oppositePair_centralizerEquiv L

end GradedPairEquiv

namespace GradedPair

variable {S T : GradedCoordSpace} {d : StepDirection}

/-- Isomorphic pairs have the same generic type. -/
theorem Isomorphic.genericType_eq {P : GradedPair S d} {Q : GradedPair T d}
    (h : P.Isomorphic Q) : P.genericType = Q.genericType :=
  h.nonempty.elim GradedPairEquiv.genericType_eq

/-! ### Shifts -/

/-- Shifting the grading by `c` translates the generic type by `c`. -/
@[simp]
theorem genericType_shift (P : GradedPair S d) (c : ℤ) :
    (P.shift c).genericType = P.genericType.shift c :=
  genericType_eq_of_linearEquiv (f := (Multisegment.shift · c)) (P.centralizerShiftEquiv c)
    fun L ↦ by rw [oppositePair_centralizerShiftEquiv, pairType_shift]

/-- The same opposite operator is generic for a pair and for its shift. -/
@[simp]
theorem centralizerShiftEquiv_mem_genericLocus_iff (P : GradedPair S d) (c : ℤ)
    (L : P.centralizer) :
    P.centralizerShiftEquiv c L ∈ (P.shift c).genericLocus ↔ L ∈ P.genericLocus :=
  apply_mem_genericLocus_iff_of_linearEquiv (P.centralizerShiftEquiv c)
    (Multisegment.shift_injective c)
    (fun L ↦ by rw [oppositePair_centralizerShiftEquiv, pairType_shift]) L

/-! ### Transposition -/

open GradedCoordSpace in
/-- An endomorphism commutes with a pair in its opposite degree exactly when its transpose
commutes with the transposed pair in the opposite degree. -/
theorem transposeEquiv_mem_centralizer_transpose_iff {P : GradedPair S d}
    {L : Module.End ℂ S.Carrier} :
    transposeEquiv S S L ∈ P.transpose.centralizer ↔ L ∈ P.centralizer := by
  simp only [mem_centralizer_iff, operator_transpose, isHomogeneous_transposeEquiv_iff,
    commute_transposeEquiv_iff, StepDirection.step_reverse, neg_neg]

open GradedCoordSpace in
/-- Transposition, as a linear equivalence from the centralizer of a pair to the centralizer of
the transposed pair. -/
def centralizerTransposeEquiv (P : GradedPair S d) :
    P.centralizer ≃ₗ[ℂ] P.transpose.centralizer where
  toFun L := ⟨transposeEquiv S S L, transposeEquiv_mem_centralizer_transpose_iff.2 L.property⟩
  invFun L := ⟨transposeEquiv S S L, transposeEquiv_mem_centralizer_transpose_iff.1 <| by
    simpa only [transposeEquiv_transposeEquiv] using L.property⟩
  map_add' L L' := Subtype.ext (map_add _ _ _)
  map_smul' c L := Subtype.ext (map_smul _ _ _)
  left_inv L := Subtype.ext (transposeEquiv_transposeEquiv S S _)
  right_inv L := Subtype.ext (transposeEquiv_transposeEquiv S S _)

@[simp]
theorem coe_centralizerTransposeEquiv_apply (P : GradedPair S d) (L : P.centralizer) :
    (P.centralizerTransposeEquiv L : Module.End ℂ S.Carrier) =
      GradedCoordSpace.transposeEquiv S S L :=
  (rfl)

@[simp]
theorem coe_centralizerTransposeEquiv_symm_apply (P : GradedPair S d)
    (L : P.transpose.centralizer) :
    (P.centralizerTransposeEquiv.symm L : Module.End ℂ S.Carrier) =
      GradedCoordSpace.transposeEquiv S S L :=
  (rfl)

/-- The opposite pair of a transposed operator is the transpose of the opposite pair. -/
@[simp]
theorem oppositePair_centralizerTransposeEquiv (P : GradedPair S d) (L : P.centralizer) :
    P.transpose.oppositePair (P.centralizerTransposeEquiv L) = (P.oppositePair L).transpose :=
  GradedPair.ext (by simp)

/-- Transposition does not change the generic type. -/
@[simp]
theorem genericType_transpose (P : GradedPair S d) : P.transpose.genericType = P.genericType :=
  genericType_eq_of_linearEquiv (f := id) P.centralizerTransposeEquiv fun L ↦ by
    rw [oppositePair_centralizerTransposeEquiv, pairType_transpose, id]

/-- An opposite operator is generic exactly when its transpose is generic for the transposed
pair. -/
@[simp]
theorem centralizerTransposeEquiv_mem_genericLocus_iff (P : GradedPair S d) (L : P.centralizer) :
    P.centralizerTransposeEquiv L ∈ P.transpose.genericLocus ↔ L ∈ P.genericLocus :=
  apply_mem_genericLocus_iff_of_linearEquiv (f := id) P.centralizerTransposeEquiv
    Function.injective_id (fun L ↦ by
      rw [oppositePair_centralizerTransposeEquiv, pairType_transpose, id]) L

end GradedPair

/-! ### Multisegment duality -/

namespace Multisegment

/-- **Multisegment duality.** The dual of `m` is the generic interval type of the lowering
operators commuting with the standard raising operator of `m`. -/
def dual (m : Multisegment) : Multisegment :=
  (m.standardPair .up).genericType

/-- Reversing the direction of a standard pair does not change its generic type. -/
theorem genericType_standardPair_reverse (m : Multisegment) (d : StepDirection) :
    (m.standardPair d.reverse).genericType = (m.standardPair d).genericType := by
  rw [← transpose_standardPair, GradedPair.genericType_transpose]

/-- The generic type of a standard pair, in either direction, is the dual of its
multisegment. -/
@[simp]
theorem genericType_standardPair (m : Multisegment) (d : StepDirection) :
    (m.standardPair d).genericType = m.dual := by
  cases d
  · rfl
  · have h := genericType_standardPair_reverse m .up
    rwa [StepDirection.reverse_up] at h

/-- The generic rank of the `k`-th power of the lowering operators commuting with the standard
raising operator of `m`, from degree `a` to degree `a - k`, counts the intervals of the dual
containing `[a - k, a]`. -/
theorem genericPathRank_standardPair_up (m : Multisegment) (a : ℤ) (k : ℕ) :
    (m.standardPair .up).genericPathRank a k = m.dual.containCount (a - k) a := by
  rw [GradedPair.genericPathRank_eq_containCount, genericType_standardPair, StepDirection.step_up,
    mul_one, containCount_comm]

/-- Duality preserves every grade dimension. -/
@[simp]
theorem degreeDimension_dual (m : Multisegment) (a : ℤ) :
    m.dual.degreeDimension a = m.degreeDimension a := by
  rw [dual, GradedPair.degreeDimension_genericType, finrank_grade_standardSpace]

/-- Duality preserves total length. -/
@[simp]
theorem totalLength_dual (m : Multisegment) : m.dual.totalLength = m.totalLength := by
  have hF : ∀ s ∈ m.dual, ∀ a ∈ s, a ∈ m.supportDegrees := fun s hs a ha ↦
    mem_supportDegrees_iff_degreeDimension_pos.2 <|
      degreeDimension_dual m a ▸ (degreeDimension_pos_iff _ a).2 ⟨s, hs, ha⟩
  rw [← sum_degreeDimension_eq_totalLength _ hF, ← sum_supportDegrees_degreeDimension]
  exact Finset.sum_congr rfl fun a _ ↦ degreeDimension_dual m a

/-- The empty multisegment is its own dual. -/
@[simp]
theorem dual_zero : dual 0 = 0 := by
  rw [← totalLength_eq_zero_iff, totalLength_dual, totalLength_zero]

/-- Duality commutes with every integer translation. -/
@[simp]
theorem dual_shift (m : Multisegment) (c : ℤ) : (m.shift c).dual = m.dual.shift c := by
  have h : ((m.standardPair .up).shift c).Isomorphic ((m.shift c).standardPair .up) :=
    GradedPair.isomorphic_standardPair_iff.2 (by simp)
  rw [dual, dual, ← h.genericType_eq, GradedPair.genericType_shift]

end Multisegment

namespace GradedPair

variable {S : GradedCoordSpace} {d : StepDirection}

/-- The generic type of any raising or lowering pair is the dual of its interval type. -/
theorem genericType_eq_dual_pairType (P : GradedPair S d) :
    P.genericType = P.pairType.dual := by
  rw [P.isomorphic_standardPair_pairType.genericType_eq, Multisegment.genericType_standardPair]

end GradedPair

end TauCeti
