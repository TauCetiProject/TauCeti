/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.ExtendedAffine
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.RelativePosition

/-!
# Iwahori chains of lattices and their relative position

Let `B` be a commutative ring, `K` a `B`-algebra with `B → K` injective, `ξ ∈ B` an element that
becomes a unit in `K`, and `ι` a finite linear order. The *standard chain* consists of the lattices
`L i ⊆ K^ι`, `i : ι`, of the integral vectors whose coordinates after the `i`-th are divisible by
`ξ`. It increases with `i`, its last member is `B^ι`, and all its members contain `ξ B^ι`. If `B` is
local with maximal ideal `(ξ)`, the elements of `GL_ι(K)` which fix all `L i` form the Iwahori
subgroup `I ⊆ GL_ι(B)` of the matrices that are upper triangular modulo `ξ`. So the translates
`g L` of the standard chain correspond to the cosets `g I`: they are the points of the affine flag
variety of `GL_ι`.

For an element `w = (a, σ)` of the Iwahori–Weyl group `ℤ^ι ⋊ S_ι` with lift `m_w` to a monomial
matrix, two chains `Λ` and `Λ'` are in *relative position* `w` when there is `g ∈ GL_ι(K)` with
`Λ = g L` and `Λ' = g m_w L`. For `Λ = g L` and `Λ' = g' L` this says that `g⁻¹ g' ∈ I m_w I`. Then
`Λ i` and `Λ' j` are in relative position `chainPosition w i j`, with entries
`[j < σ⁻¹ k] - a k - [i < k]` for `k : ι`. Here `[P]` is `1` if `P` holds and `0` otherwise.

Over a discrete valuation ring with uniformizer `ξ`, two translates of the standard chain are in
exactly one relative position, and it is determined by the relative positions of the pairs of
members. Existence is the Iwahori–Bruhat decomposition. For uniqueness, the sums of the squares of
the entries of `chainPosition w i j` and of their successors determine `w`.

## Main definitions

* `TauCeti.ProjectiveLattice.standardChain`: the standard chain `L`.
* `TauCeti.ProjectiveLattice.IsStandardChain`: the translates of the standard chain.
* `TauCeti.ProjectiveLattice.chainPosition`: the relative position of `L i` and `m_w L j`.
* `TauCeti.ProjectiveLattice.HasChainPosition`: the relative position of two chains.

## Main results

* `TauCeti.ProjectiveLattice.eq_of_forall_chainPosition_eq_comp`: `w` is determined by the vectors
  `chainPosition w i j` up to permutation of their entries.
* `TauCeti.ProjectiveLattice.forall_smul_standardChain_eq_iff`: the stabilizer of the standard chain
  is the Iwahori subgroup.
* `TauCeti.ProjectiveLattice.hasChainPosition_smul_standardChain_iff`: the double coset form of the
  relative position.
* `TauCeti.ProjectiveLattice.IsStandardChain.exists_hasChainPosition` and
  `TauCeti.ProjectiveLattice.HasChainPosition.unique`: existence and uniqueness of the relative
  position over a discrete valuation ring.
* `TauCeti.ProjectiveLattice.IsStandardChain.hasChainPosition_iff_forall_hasRelativePosition`: the
  relative position of two chains in terms of the relative positions of their members.

## References

* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings
  of p-adic Chevalley groups*, Publ. Math. IHÉS 25 (1965), §2.
* U. Görtz, *On the flatness of models of certain Shimura varieties of PEL-type*, Math. Ann. 321
  (2001), for lattice chains and the affine flag variety of `GL_n`.
-/

public section

open Matrix DoubleCoset Equiv IsLocalRing TauCeti.GeneralLinear

namespace TauCeti.ProjectiveLattice

variable {B K : Type*} [CommRing B] [CommRing K] [Algebra B K] [FaithfulSMul B K]
  {ι : Type*} [Fintype ι] {ξ : B}

/-- The lift of `(a, σ)` to a monomial matrix over `K` permutes the exponents of a diagonal lattice
by `σ` and subtracts `a` from them. -/
theorem iwahoriWeylLift_smul_diagonal [DecidableEq ι]
    (w : PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι) (a : ι → ℤ)
    (hξ : IsUnit (algebraMap B K ξ)) :
    iwahoriWeylLift hξ.unit w • diagonal a hξ =
      diagonal (fun k ↦ a (w.right⁻¹ k) - (w.left k).toAdd) hξ := by
  rw [iwahoriWeylLift_apply, mul_smul, permutationGL_smul_diagonal, diagGL_smul_diagonal]
  congr 1
  ext k
  simp [neg_add_eq_sub]

/-! ### The standard chain -/

variable [LinearOrder ι] {hξ : IsUnit (algebraMap B K ξ)}
  {w w' : PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι}

/-- The **standard chain** of lattices in `K^ι`: its `i`-th member consists of the integral
vectors whose coordinates after the `i`-th are divisible by `ξ`. -/
noncomputable def standardChain (hξ : IsUnit (algebraMap B K ξ)) (i : ι) :
    ProjectiveLattice B K (ι → K) :=
  diagonal (fun k ↦ if i < k then 1 else 0) hξ

/-- Unfolds `TauCeti.ProjectiveLattice.standardChain`. -/
theorem standardChain_def (hξ : IsUnit (algebraMap B K ξ)) (i : ι) :
    standardChain hξ i = diagonal (fun k ↦ if i < k then 1 else 0) hξ :=
  (rfl)

/-- The last member of the standard chain is the standard lattice. -/
theorem standardChain_of_isMax {i : ι} (hi : IsMax i) :
    standardChain hξ i = standard B K ι := by
  rw [standardChain_def, ← diagonal_zero hξ]
  exact congrArg (diagonal · hξ) (funext fun k ↦ ite_eq_right hi.not_lt)

/-- The standard chain is increasing. -/
theorem standardChain_mono (hξ : IsUnit (algebraMap B K ξ)) :
    Monotone (standardChain (ι := ι) hξ) := fun i j hij ↦
  diagonal_antitone hξ fun k ↦ by
    dsimp only
    split_ifs with h h'
    exacts [le_rfl, absurd (hij.trans_lt h) h', zero_le_one, le_rfl]

/-- The standard chain is periodic: all its members contain `ξ` times any other. -/
theorem scalar_smul_standardChain_le (i j : ι) :
    GeneralLinearGroup.scalar ι hξ.unit • standardChain hξ i ≤ standardChain hξ j := by
  have h := diagGL_smul_diagonal (fun _ ↦ 1) (fun k ↦ if i < k then 1 else 0) hξ
  rw [zpow_one, diagGL_const] at h
  rw [standardChain_def, standardChain_def, h]
  refine diagonal_antitone hξ fun k ↦ ?_
  rw [Pi.add_apply]
  split_ifs <;> simp

/-- The chain `Λ` is a translate of the standard chain by an element of `GL_ι(K)`. When `B` is local
with maximal ideal `(ξ)`, these chains are the points of the affine flag variety `GL_ι(K) ⧸ I`. -/
def IsStandardChain (hξ : IsUnit (algebraMap B K ξ)) (Λ : ι → ProjectiveLattice B K (ι → K)) :
    Prop :=
  ∃ g : GL ι K, ∀ i, g • standardChain hξ i = Λ i

/-- Unfolds `TauCeti.ProjectiveLattice.IsStandardChain`. -/
theorem isStandardChain_iff {Λ : ι → ProjectiveLattice B K (ι → K)} :
    IsStandardChain hξ Λ ↔ ∃ g : GL ι K, ∀ i, g • standardChain hξ i = Λ i :=
  Iff.rfl

/-! ### Relative positions of the members of the chains -/

/-- The relative position of the `i`-th member of the standard chain and the `j`-th member of its
translate by the lift of `w = (a, σ)`. -/
def chainPosition (w : PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι) (i j k : ι) : ℤ :=
  (if j < w.right⁻¹ k then 1 else 0) - (w.left k).toAdd - if i < k then 1 else 0

omit [Fintype ι] in
theorem chainPosition_apply (w : PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι)
    (i j k : ι) :
    chainPosition w i j k =
      (if j < w.right⁻¹ k then 1 else 0) - (w.left k).toAdd - if i < k then 1 else 0 :=
  (rfl)

omit [Fintype ι] in
/-- For the last index of the chain, which belongs to the standard lattice, the relative position is
the one of `B^ι` and its translate by the lift of `w = (a, σ)`, with entries `-a k`. -/
theorem chainPosition_of_isMax (w : PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι) {i : ι}
    (hi : IsMax i) : chainPosition w i i = fun k ↦ -(w.left k).toAdd := by
  ext k
  simp [chainPosition_apply, hi.not_lt]

/-- The value of `chainPosition w i j` at `σ l` for `l ≤ j`, where `w = (a, σ)`. For `j < l` that
value is larger by `1`. -/
private def lowerEntry (w : PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι) (i l : ι) : ℤ :=
  -(w.left (w.right l)).toAdd - if i < w.right l then 1 else 0

private theorem sum_chainPosition_add_sq
    (w : PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι) (i j : ι) (c : ℤ) :
    ∑ k, (chainPosition w i j k + c) ^ 2 =
      ∑ l, (lowerEntry w i l + 1 + c) ^ 2 - ∑ l with l ≤ j, (2 * (lowerEntry w i l + c) + 1) := by
  rw [← Equiv.sum_comp w.right, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [chainPosition_apply, Perm.inv_def, Equiv.symm_apply_apply]
  by_cases hl : l ≤ j
  · simp only [lowerEntry, hl, hl.not_gt, ite_true, ite_false]
    ring
  · simp only [lowerEntry, hl, not_le.mp hl, ite_true, ite_false]
    ring

omit [Fintype ι] in
private theorem lowerEntry_eq_of_forall_chainPosition_eq_comp [Finite ι]
    (h : ∀ i j, ∃ τ : Perm ι, chainPosition w i j = chainPosition w' i j ∘ τ) (i l : ι) :
    lowerEntry w i l = lowerEntry w' i l := by
  have := Fintype.ofFinite ι
  -- The multisets of entries determine the sums on the left.
  have hsum (i j : ι) (c : ℤ) :
      ∑ k, (chainPosition w i j k + c) ^ 2 = ∑ k, (chainPosition w' i j k + c) ^ 2 := by
    obtain ⟨τ, hτ⟩ := h i j
    simpa [hτ] using Equiv.sum_comp τ fun k ↦ (chainPosition w' i j k + c) ^ 2
  have hle (j : ι) : ∑ l with l ≤ j, (2 * lowerEntry w i l + 1) =
      ∑ l with l ≤ j, (2 * lowerEntry w' i l + 1) := by
    -- For the largest index `m`, no `l` satisfies `m < l`.
    have : Nonempty ι := ⟨i⟩
    obtain ⟨m, hm⟩ : ∃ m : ι, ∀ l, l ≤ m := Finite.exists_max id
    have htop (w : PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι) :
        ∑ l, (lowerEntry w i l + 1) ^ 2 = ∑ k, (chainPosition w i m k + 1) ^ 2 := by
      rw [sum_chainPosition_add_sq, Finset.filter_true_of_mem fun l _ ↦ hm l,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    have hj := hsum i j 0
    rw [sum_chainPosition_add_sq, sum_chainPosition_add_sq] at hj
    simp only [add_zero] at hj
    rw [htop, htop, hsum i m 1] at hj
    exact sub_right_injective hj
  induction l using WellFoundedLT.induction with | ind l ih
  have hl := hle l
  have hins : (Finset.univ.filter (· ≤ l)) = insert l (Finset.univ.filter (· < l)) := by
    ext; simp [le_iff_eq_or_lt]
  rw [hins, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_congr rfl fun k hk ↦ by rw [ih k (Finset.mem_filter.mp hk).2]] at hl
  linarith

omit [Fintype ι] in
/-- An element `w` of the Iwahori–Weyl group is determined by the relative positions
`chainPosition w i j`, each up to permutation. -/
theorem eq_of_forall_chainPosition_eq_comp [Finite ι]
    (h : ∀ i j, ∃ τ : Perm ι, chainPosition w i j = chainPosition w' i j ∘ τ) : w = w' := by
  have hd := lowerEntry_eq_of_forall_chainPosition_eq_comp h
  -- At `i = max (σ l) (σ' l)` both indicators vanish.
  have ha (l : ι) : w.left (w.right l) = w'.left (w'.right l) := by
    simpa [lowerEntry] using hd (max (w.right l) (w'.right l)) l
  have hσ : w.right = w'.right := Equiv.ext fun l ↦ by
    have h₁ := hd (w.right l) l
    have h₂ := hd (w'.right l) l
    simp only [lowerEntry, ha, lt_irrefl, ite_false] at h₁ h₂
    refine le_antisymm (not_lt.mp fun hlt ↦ ?_) (not_lt.mp fun hlt ↦ ?_)
    · rw [ite_eq_left hlt] at h₂
      omega
    · rw [ite_eq_left hlt] at h₁
      omega
  refine SemidirectProduct.ext (funext fun k ↦ ?_) hσ
  obtain ⟨l, rfl⟩ := w.right.surjective k
  rw [ha, hσ]

/-! ### Relative position of two chains -/

section HasChainPosition

variable {Λ Λ' : ι → ProjectiveLattice B K (ι → K)}

/-- Translating a chain by `g ∈ GL_ι(K)` does not change whether it is a translate of the standard
chain. -/
@[simp]
theorem isStandardChain_smul_iff (g : GL ι K) :
    IsStandardChain hξ (fun i ↦ g • Λ i) ↔ IsStandardChain hξ Λ := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨g⁻¹ * x, fun i ↦ by rw [mul_smul, hx, inv_smul_smul]⟩
  · rintro ⟨x, hx⟩
    exact ⟨g * x, fun i ↦ by rw [mul_smul, hx]⟩

/-- **The relative position of two chains.** The chains `Λ` and `Λ'` are in relative position `w`,
for `w` in the Iwahori–Weyl group, when a single `g ∈ GL_ι(K)` carries the standard chain to `Λ` and
its translate by the lift `m_w` of `w` to `Λ'`. -/
def HasChainPosition (hξ : IsUnit (algebraMap B K ξ))
    (w : PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι)
    (Λ Λ' : ι → ProjectiveLattice B K (ι → K)) : Prop :=
  ∃ g : GL ι K, (∀ i, g • standardChain hξ i = Λ i) ∧
    ∀ j, g • iwahoriWeylLift hξ.unit w • standardChain hξ j = Λ' j

/-- Unfolds `TauCeti.ProjectiveLattice.HasChainPosition`. -/
theorem hasChainPosition_iff : HasChainPosition hξ w Λ Λ' ↔
    ∃ g : GL ι K, (∀ i, g • standardChain hξ i = Λ i) ∧
      ∀ j, g • iwahoriWeylLift hξ.unit w • standardChain hξ j = Λ' j :=
  Iff.rfl

/-- Translating both chains by `g ∈ GL_ι(K)` does not change their relative position. -/
@[simp]
theorem hasChainPosition_smul_iff (g : GL ι K) :
    HasChainPosition hξ w (fun i ↦ g • Λ i) (fun i ↦ g • Λ' i) ↔ HasChainPosition hξ w Λ Λ' := by
  constructor
  · rintro ⟨x, hx, hx'⟩
    exact ⟨g⁻¹ * x, fun i ↦ by rw [mul_smul, hx, inv_smul_smul],
      fun j ↦ by rw [mul_smul, hx', inv_smul_smul]⟩
  · rintro ⟨x, hx, hx'⟩
    exact ⟨g * x, fun i ↦ by rw [mul_smul, hx], fun j ↦ by rw [mul_smul, hx']⟩

/-- The first of two chains in relative position `w` is a translate of the standard chain. -/
theorem HasChainPosition.isStandardChain_left (h : HasChainPosition hξ w Λ Λ') :
    IsStandardChain hξ Λ :=
  let ⟨g, hg, _⟩ := h
  ⟨g, hg⟩

/-- The second of two chains in relative position `w` is a translate of the standard chain. -/
theorem HasChainPosition.isStandardChain_right (h : HasChainPosition hξ w Λ Λ') :
    IsStandardChain hξ Λ' :=
  let ⟨g, _, hg⟩ := h
  ⟨g * iwahoriWeylLift hξ.unit w, fun j ↦ by rw [mul_smul, hg]⟩

/-- Exchanging the two chains inverts the relative position. -/
theorem hasChainPosition_inv_iff :
    HasChainPosition hξ w⁻¹ Λ' Λ ↔ HasChainPosition hξ w Λ Λ' := by
  have key {w} {Λ Λ' : ι → ProjectiveLattice B K (ι → K)} (h : HasChainPosition hξ w Λ Λ') :
      HasChainPosition hξ w⁻¹ Λ' Λ := by
    obtain ⟨g, hg, hg'⟩ := h
    exact ⟨g * iwahoriWeylLift hξ.unit w, fun j ↦ by rw [mul_smul, hg'],
      fun i ↦ by rw [map_inv, mul_smul, smul_inv_smul, hg]⟩
  exact ⟨fun h ↦ inv_inv w ▸ key h, key⟩

/-- Two chains in relative position `1` are equal translates of the standard chain. -/
theorem hasChainPosition_one_iff :
    HasChainPosition hξ 1 Λ Λ' ↔ IsStandardChain hξ Λ ∧ Λ = Λ' := by
  constructor
  · rintro ⟨g, hg, hg'⟩
    exact ⟨⟨g, hg⟩, funext fun i ↦ by rw [← hg, ← hg', map_one, one_smul]⟩
  · rintro ⟨⟨g, hg⟩, rfl⟩
    exact ⟨g, hg, fun j ↦ by rw [map_one, one_smul, hg]⟩

/-- Members of two chains in relative position `w` are in the relative positions
`chainPosition w i j`. -/
theorem HasChainPosition.hasRelativePosition (h : HasChainPosition hξ w Λ Λ') (i j : ι) :
    HasRelativePosition hξ (chainPosition w i j) (Λ i) (Λ' j) := by
  obtain ⟨g, hg, hg'⟩ := h
  rw [← hg, ← hg', hasRelativePosition_smul_iff, standardChain_def, standardChain_def,
    iwahoriWeylLift_smul_diagonal]
  exact hasRelativePosition_diagonal_diagonal _ _

end HasChainPosition

section BaseChange

variable {B B' : Type*} [CommRing B] [CommRing B'] {m : ℕ}
  [FaithfulSMul B (Localization.Away (m : B))] [FaithfulSMul B' (Localization.Away (m : B'))]
  {hB : IsUnit (algebraMap B (Localization.Away (m : B)) m)}
  {Λ Λ' : ι → ProjectiveLattice B (Localization.Away (m : B)) (ι → Localization.Away (m : B))}

/-- Base change of lattices in `B[1/m]^ι` along a ring map `f : B → B'` carries the standard chain
to the standard chain. -/
theorem awayNatCastBaseChange_standardChain (f : B →+* B')
    (hB : IsUnit (algebraMap B (Localization.Away (m : B)) m))
    (hB' : IsUnit (algebraMap B' (Localization.Away (m : B')) m)) (i : ι) :
    (standardChain hB i).awayNatCastBaseChange f = standardChain hB' i :=
  awayNatCastBaseChange_diagonal f _ hB hB'

/-- Base change along `f : B → B'` preserves translates of the standard chain. -/
theorem IsStandardChain.awayNatCastBaseChange (h : IsStandardChain hB Λ) (f : B →+* B')
    (hB' : IsUnit (algebraMap B' (Localization.Away (m : B')) m)) :
    IsStandardChain hB' fun i ↦ (Λ i).awayNatCastBaseChange f := by
  obtain ⟨g, hg⟩ := h
  refine ⟨GeneralLinearGroup.map (Localization.awayNatCastMap m f) g, fun i ↦ ?_⟩
  simp only [← hg, awayNatCastBaseChange_GL_smul, awayNatCastBaseChange_standardChain f hB hB']

/-- Base change along `f : B → B'` preserves the relative position of two chains. -/
theorem HasChainPosition.awayNatCastBaseChange (h : HasChainPosition hB w Λ Λ') (f : B →+* B')
    (hB' : IsUnit (algebraMap B' (Localization.Away (m : B')) m)) :
    HasChainPosition hB' w (fun i ↦ (Λ i).awayNatCastBaseChange f)
      fun i ↦ (Λ' i).awayNatCastBaseChange f := by
  obtain ⟨g, hg, hg'⟩ := h
  refine ⟨GeneralLinearGroup.map (Localization.awayNatCastMap m f) g, fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [← hg, awayNatCastBaseChange_GL_smul, awayNatCastBaseChange_standardChain f hB hB']
  · simp only [← hg', awayNatCastBaseChange_GL_smul, map_iwahoriWeylLift,
      Localization.unitsMap_awayNatCastMap_unit m f hB hB',
      awayNatCastBaseChange_standardChain f hB hB']

end BaseChange

section IsLocalRing

variable [IsLocalRing B]

/-- **The stabilizer of the standard chain is the Iwahori subgroup.** Over a local ring `B` whose
maximal ideal is generated by `ξ`, two elements of `GL_ι(K)` carry the standard chain to the same
chain exactly when they differ by an element of the Iwahori subgroup of `GL_ι(B)`. -/
theorem forall_smul_standardChain_eq_iff (hmax : maximalIdeal B = Ideal.span {ξ}) {g g' : GL ι K} :
    (∀ i : ι, g • standardChain hξ i = g' • standardChain hξ i) ↔
      g⁻¹ * g' ∈ (iwahori ι B).map (GeneralLinearGroup.map (algebraMap B K)) := by
  -- An integral matrix preserves the chain exactly when it lies in the Iwahori subgroup.
  have key (x : GL ι B) : (∀ i : ι, GeneralLinearGroup.map (algebraMap B K) x • standardChain hξ i =
      standardChain hξ i) ↔ x ∈ iwahori ι B := by
    simp only [standardChain_def, map_smul_diagonal_eq_iff, mem_diagonalLatticeStabilizer,
      mem_diagonalLatticeSubalgebra_iff_forall_lt, mem_upperTriangularCongruenceSubgroup_iff, hmax,
      Ideal.mem_span_singleton]
    constructor
    · intro h k l hlk
      simpa [hlk] using h l k l (by simp [hlk])
    · intro h i k l hlk
      have hk : i < k := by
        by_contra hk
        rw [ite_eq_right hk] at hlk
        split_ifs at hlk <;> omega
      have hl : ¬ i < l := fun hl ↦ by simp [hk, hl] at hlk
      simpa [hk, hl] using h ((not_lt.mp hl).trans_lt hk)
  have hstab (x : GL ι K) : (∀ i : ι, x • standardChain hξ i = standardChain hξ i) ↔
      x ∈ (iwahori ι B).map (GeneralLinearGroup.map (algebraMap B K)) := by
    refine ⟨fun h ↦ ?_, ?_⟩
    · cases isEmpty_or_nonempty ι
      · exact Subsingleton.elim 1 x ▸ one_mem _
      -- The last member of the chain is the standard lattice, so `x` is integral.
      obtain ⟨m, hm⟩ : ∃ m : ι, ∀ l, l ≤ m := Finite.exists_max id
      have hx := h m
      rw [standardChain_of_isMax fun l _ ↦ hm l, ← MulAction.mem_stabilizer_iff,
        stabilizer_standard] at hx
      obtain ⟨x, rfl⟩ := hx
      exact Subgroup.mem_map_of_mem _ ((key x).mp h)
    · rintro ⟨x, hx, rfl⟩
      exact (key x).mpr hx
  rw [← hstab]
  exact forall_congr' fun i ↦ by rw [mul_smul, inv_smul_eq_iff, eq_comm]

/-- Translates of the standard chain by `g` and `g'` are in relative position `w` exactly when
`g⁻¹ g'` lies in the double coset `I m_w I` of the Iwahori subgroup `I`. -/
theorem hasChainPosition_smul_standardChain_iff (hmax : maximalIdeal B = Ideal.span {ξ})
    {g g' : GL ι K} :
    HasChainPosition hξ w (fun i ↦ g • standardChain hξ i) (fun i ↦ g' • standardChain hξ i) ↔
      g⁻¹ * g' ∈ doubleCoset (iwahoriWeylLift hξ.unit w)
        ((iwahori ι B).map (GeneralLinearGroup.map (algebraMap B K)))
        ((iwahori ι B).map (GeneralLinearGroup.map (algebraMap B K))) := by
  simp only [HasChainPosition, ← mul_smul, forall_smul_standardChain_eq_iff hmax, mem_doubleCoset]
  constructor
  · rintro ⟨x, hx, hx'⟩
    exact ⟨_, inv_mem hx, _, hx', by group⟩
  · rintro ⟨x, hx, y, hy, h⟩
    refine ⟨g * x, by simpa using hx, ?_⟩
    rw [show (g * x * iwahoriWeylLift hξ.unit w)⁻¹ * g' =
      (x * iwahoriWeylLift hξ.unit w)⁻¹ * (g⁻¹ * g') by group, h]
    simpa [mul_assoc] using hy

end IsLocalRing

section DiscreteValuationRing

variable {R L : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CommRing L]
  [Algebra R L] [IsFractionRing R L] {ϖ : R} {hϖL : IsUnit (algebraMap R L ϖ)}
  {Λ Λ' : ι → ProjectiveLattice R L (ι → L)}

/-- **Existence of the relative position of two chains.** Over a discrete valuation ring, two
translates of the standard chain are in relative position `w` for some `w`. This is the
Iwahori–Bruhat decomposition. -/
theorem IsStandardChain.exists_hasChainPosition (hΛ : IsStandardChain hϖL Λ)
    (hΛ' : IsStandardChain hϖL Λ') (hϖ : Irreducible ϖ) : ∃ w, HasChainPosition hϖL w Λ Λ' := by
  let := IsFractionRing.toField R (K := L)
  obtain ⟨g, hg⟩ := hΛ
  obtain ⟨g', hg'⟩ := hΛ'
  obtain ⟨w, hw⟩ := exists_mem_doubleCoset_iwahoriWeylLift hϖ hϖL.unit_spec (g⁻¹ * g')
  refine ⟨w, ?_⟩
  rw [← funext hg, ← funext hg']
  exact (hasChainPosition_smul_standardChain_iff hϖ.maximalIdeal_eq).mpr hw

/-- **Uniqueness of the relative position of two chains** over a discrete valuation ring. -/
theorem HasChainPosition.unique (h : HasChainPosition hϖL w Λ Λ')
    (h' : HasChainPosition hϖL w' Λ Λ') (hϖ : Irreducible ϖ) : w = w' :=
  eq_of_forall_chainPosition_eq_comp fun i j ↦
    (h.hasRelativePosition i j).exists_perm (h'.hasRelativePosition i j) hϖ

/-- **The relative position of two chains is determined by the relative positions of their
members.** Over a discrete valuation ring, two translates `Λ` and `Λ'` of the standard chain are in
relative position `w` exactly when `Λ i` and `Λ' j` are in relative position `chainPosition w i j`
for all `i` and `j`. -/
theorem IsStandardChain.hasChainPosition_iff_forall_hasRelativePosition
    (hΛ : IsStandardChain hϖL Λ) (hΛ' : IsStandardChain hϖL Λ') (hϖ : Irreducible ϖ) :
    HasChainPosition hϖL w Λ Λ' ↔
      ∀ i j, HasRelativePosition hϖL (chainPosition w i j) (Λ i) (Λ' j) := by
  refine ⟨HasChainPosition.hasRelativePosition, fun h ↦ ?_⟩
  obtain ⟨w', hw'⟩ := hΛ.exists_hasChainPosition hΛ' hϖ
  obtain rfl : w = w' := eq_of_forall_chainPosition_eq_comp fun i j ↦
    (h i j).exists_perm (hw'.hasRelativePosition i j) hϖ
  exact hw'

end DiscreteValuationRing

end TauCeti.ProjectiveLattice
