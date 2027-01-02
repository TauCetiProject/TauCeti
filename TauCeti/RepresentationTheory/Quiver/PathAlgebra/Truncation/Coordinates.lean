/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Truncation

/-!
# Vertex and arrow classes in truncated path algebras

In every truncation the vertex idempotents pick out the endpoints of each
path. Left multiplication projects onto paths with the specified target.
Every path shorter than the cutoff has its own basis coordinate.
We use the later-factor-first convention for multiplication.

For path bases of bound quivers see Assem, Simson and Skowroński, *Elements
of the Representation Theory of Associative Algebras I*, Chapter II.
Adapted from the unpublished draft `BoundThreeVertexCoordinates` by the Tau Ceti contributors.
-/

public noncomputable section

namespace TauCeti.PathAlgebra.Truncation

universe u v w
variable (k : Type w) [CommRing k] {Q : Type u} [Quiver.{v} Q] [Finite Q]

variable (Q) in
/-- The path algebra modulo the paths of length at least `n`. -/
abbrev algebra (n : ℕ) := pathAlgebra k Q ⧸ arrowIdeal k Q ^ n

/-- The basis index of a stationary path when the truncation keeps vertices. -/
abbrev vertexIndex {n : ℕ} (hn : 0 < n) (i : Q) : ShortPath Q n :=
  ⟨⟨i, i, .nil⟩, by simpa only [Quiver.Path.length_nil] using hn⟩

/-- The basis index of an arrow when the truncation keeps arrows. -/
abbrev arrowIndex {n : ℕ} (hn : 1 < n) {i j : Q} (a : i ⟶ j) : ShortPath Q n :=
  ⟨⟨i, j, a.toPath⟩, by simpa using hn⟩

variable (n : ℕ)

local notation "π" => Ideal.Quotient.mk (arrowIdeal k Q ^ n)
local notation "C" => Module.Basis.repr (arrowIdealQuotientBasis k Q n)

/-- The idempotent at vertex `i` in the quotient. -/
abbrev vertexClass (i : Q) : algebra k Q n := π (vertexIdempotent k i)

/-- The residue class of an arrow in the quotient. -/
abbrev arrowClass {i j : Q} (a : i ⟶ j) : algebra k Q n := π (ofArrow a)

/-- The basis at the index of a stationary path is the corresponding vertex class. -/
theorem arrowIdealQuotientBasis_vertexIndex (hn : 0 < n) (i : Q) :
    arrowIdealQuotientBasis k Q n (vertexIndex hn i) = vertexClass k n i := by
  rw [arrowIdealQuotientBasis_apply, vertexClass, vertexIdempotent_eq_ofPath]

/-- The basis at the index of an arrow is the corresponding arrow class. -/
theorem arrowIdealQuotientBasis_arrowIndex (hn : 1 < n) {i j : Q} (a : i ⟶ j) :
    arrowIdealQuotientBasis k Q n (arrowIndex hn a) = arrowClass k n a := by
  rw [arrowIdealQuotientBasis_apply, arrowClass, ofArrow_eq_ofPath]

/-- The class of a surviving path has coefficient one at its basis index and zero elsewhere. -/
theorem repr_mk_ofPath (p : ShortPath Q n) :
    C (π (ofPath p.val)) = Finsupp.single p 1 := by
  rw [← arrowIdealQuotientBasis_apply k Q n p, Module.Basis.repr_self]

-- Give the two index formulas priority over `arrowIdealQuotientBasis_repr_mk`.
/-- A vertex class has its own basis coordinate if the truncation keeps stationary paths. -/
@[simp high] theorem repr_vertexClass (hn : 0 < n) (i : Q) :
    C (vertexClass k n i) = Finsupp.single (vertexIndex hn i) 1 := by
  rw [← arrowIdealQuotientBasis_vertexIndex k n hn i, Module.Basis.repr_self]

/-- An arrow class has its own basis coordinate if the truncation keeps arrows. -/
@[simp high] theorem repr_arrowClass (hn : 1 < n) {i j : Q} (a : i ⟶ j) :
    C (arrowClass k n a) = Finsupp.single (arrowIndex hn a) 1 := by
  rw [← arrowIdealQuotientBasis_arrowIndex k n hn a, Module.Basis.repr_self]

/-- The class of a surviving path has zero scalar annihilator. -/
theorem smul_mk_ofPath_eq_zero_iff (p : ShortPath Q n) (c : k) :
    c • π (ofPath p.val) = 0 ↔ c = 0 := by
  rw [← arrowIdealQuotientBasis_apply k Q n p]
  constructor
  · intro h
    exact (arrowIdealQuotientBasis k Q n).linearIndependent.smul_left_injective p
      (h.trans (zero_smul _ _).symm)
  · rintro rfl
    exact zero_smul _ _

/-- A vertex class surviving truncation detects scalar annihilators. -/
@[simp] theorem smul_vertexClass_eq_zero_iff (hn : 0 < n) (i : Q) (c : k) :
    c • vertexClass k n i = 0 ↔ c = 0 := by
  have h := smul_mk_ofPath_eq_zero_iff k n (vertexIndex hn i) c
  rw [← arrowIdealQuotientBasis_apply k Q n (vertexIndex hn i),
    arrowIdealQuotientBasis_vertexIndex k n hn i] at h
  exact h

/-- An arrow class surviving truncation detects scalar annihilators. -/
@[simp] theorem smul_arrowClass_eq_zero_iff (hn : 1 < n) {i j : Q} (a : i ⟶ j) (c : k) :
    c • arrowClass k n a = 0 ↔ c = 0 := by
  have h := smul_mk_ofPath_eq_zero_iff k n (arrowIndex hn a) c
  rw [← arrowIdealQuotientBasis_apply k Q n (arrowIndex hn a),
    arrowIdealQuotientBasis_arrowIndex k n hn a] at h
  exact h

/-- An arrow survives when its length is below the cutoff and the coefficient ring is nontrivial. -/
@[simp] theorem arrowClass_ne_zero [Nontrivial k] (hn : 1 < n) {i j : Q} (a : i ⟶ j) :
    arrowClass k n a ≠ 0 := by
  intro h
  exact one_ne_zero ((smul_arrowClass_eq_zero_iff k n hn a 1).mp ((one_smul _ _).trans h))

/-- The projection onto a right vertex ideal keeps the paths ending at that vertex. -/
@[simp] theorem repr_vertexClass_mul [DecidableEq Q] (i : Q) (z : algebra k Q n)
    (p : ShortPath Q n) :
    C (vertexClass k n i * z) p = if p.val.2.1 = i then C z p else 0 := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [vertexClass, ← map_mul]
  simp only [arrowIdealQuotientBasis_repr_mk, pathCoords_apply, Finsupp.subtypeDomain_apply,
    pathAlgebraBasis_repr_vertexIdempotent_mul]

/-- At a path extended by an arrow, multiplication by that arrow reads the
original path coordinate whenever the extended path survives. -/
theorem repr_arrowClass_mul_cons {s i j : Q} (a : i ⟶ j) (p : Quiver.Path s i)
    (hp : p.length + 1 < n) (z : algebra k Q n) :
    C (arrowClass k n a * z) ⟨⟨s, j, p.cons a⟩, hp⟩ =
      C z ⟨⟨s, i, p⟩, Nat.lt_of_succ_lt hp⟩ := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [arrowClass, ← map_mul]
  simp only [arrowIdealQuotientBasis_repr_mk, pathCoords_apply, Finsupp.subtypeDomain_apply,
    pathAlgebraBasis_repr_ofArrow_mul_cons]

/-- Multiplication by an arrow vanishes exactly when the coefficients on paths
that can be extended by the arrow below the cutoff all vanish. -/
theorem arrowClass_mul_eq_zero_iff {i j : Q} (a : i ⟶ j) (z : algebra k Q n) :
    arrowClass k n a * z = 0 ↔
      ∀ p : ShortPath Q n, p.val.2.1 = i → p.val.2.2.length + 1 < n → C z p = 0 := by
  classical
  constructor
  · intro h p ht hp
    obtain ⟨⟨s, t, p⟩, _⟩ := p
    dsimp only at ht hp
    subst t
    have hc := repr_arrowClass_mul_cons k n a p hp z
    rw [h, map_zero, zero_apply] at hc
    exact hc.symm
  · intro h
    have hz : z ∈ Submodule.span k (arrowIdealQuotientBasis k Q n ''
        {p | p.val.2.1 ≠ i ∨ n ≤ p.val.2.2.length + 1}) := by
      rw [Module.Basis.mem_span_image]
      intro p hp
      by_cases ht : p.val.2.1 = i
      · exact Or.inr (Nat.le_of_not_gt fun hl => Finsupp.mem_support_iff.mp hp (h p ht hl))
      · exact Or.inl ht
    have hker : z ∈ LinearMap.ker (LinearMap.mulLeft k (arrowClass k n a)) := by
      refine Submodule.span_le.2 ?_ hz
      rintro _ ⟨⟨⟨s, t, p⟩, _⟩, hp, rfl⟩
      simp only [Set.mem_ofPred_eq] at hp
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.mulLeft_apply,
        arrowIdealQuotientBasis_apply, arrowClass, ← map_mul]
      by_cases ht : t = i
      · subst t
        have hlen : n ≤ p.length + 1 := hp.resolve_left (not_not_intro rfl)
        rw [ofArrow_mul_ofPath, Ideal.Quotient.eq_zero_iff_mem]
        exact mem_arrowIdeal_pow.mpr (ofPath_mem_pathSpan
          (by simpa only [Quiver.Path.length_cons] using hlen))
      · rw [ofArrow_eq_ofPath,
          ofPath_mul_ofPath_of_not_composable (x := ⟨i, j, a.toPath⟩) (y := ⟨s, t, p⟩) ht,
          map_zero]
    simpa only [LinearMap.mulLeft_apply] using LinearMap.mem_ker.mp hker

/-- At a vertex without incoming arrows, left multiplication keeps just its vertex term. -/
theorem vertexClass_mul_of_isEmpty (hn : 0 < n) (i : Q) [IsEmpty ((s : Q) × (s ⟶ i))]
    (z : algebra k Q n) :
    vertexClass k n i * z = C z (vertexIndex hn i) • vertexClass k n i := by
  classical
  apply (C).injective
  ext p
  rw [repr_vertexClass_mul, map_smul, repr_vertexClass k n hn]
  by_cases hp : p.val.2.1 = i
  · have h : p = vertexIndex hn i := by
      obtain ⟨⟨s, t, p⟩, _⟩ := p
      dsimp only at hp
      subst t
      cases p with
      | nil => rfl
      | cons _ a => exact isEmptyElim (α := (s : Q) × (s ⟶ i)) ⟨_, a⟩
    rw [ite_eq_left hp, h, smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · have h : p ≠ vertexIndex hn i := fun h =>
      hp (congrArg (fun q : ShortPath Q n => q.val.2.1) h)
    rw [ite_eq_right hp, smul_apply, Finsupp.single_eq_of_ne h, smul_zero]

/-- The class of a vertex idempotent is idempotent in the quotient. -/
theorem isIdempotentElem_vertexClass (i : Q) : IsIdempotentElem (vertexClass k n i) :=
  (isIdempotentElem_iff.mpr (vertexIdempotent_mul_self (k := k) i)).map π

/-- The target idempotent acts on the left as the identity on the arrow. -/
@[simp] theorem vertexClass_mul_arrowClass {i j : Q} (a : i ⟶ j) :
    vertexClass k n j * arrowClass k n a = arrowClass k n a :=
  (map_mul π _ _).symm.trans (congrArg π (vertexIdempotent_mul_ofArrow_self a))

/-- The source idempotent acts on the right as the identity on the arrow. -/
@[simp] theorem arrowClass_mul_vertexClass {i j : Q} (a : i ⟶ j) :
    arrowClass k n a * vertexClass k n i = arrowClass k n a :=
  (map_mul π _ _).symm.trans (congrArg π (ofArrow_mul_vertexIdempotent_self a))

/-- Each vertex class squares to itself. -/
@[simp] theorem vertexClass_mul_self (i : Q) :
    vertexClass k n i * vertexClass k n i = vertexClass k n i :=
  (isIdempotentElem_vertexClass k n i).eq

/-- Distinct vertex classes are orthogonal. -/
@[simp] theorem vertexClass_mul_vertexClass_of_ne {i j : Q} (h : i ≠ j) :
    vertexClass k n i * vertexClass k n j = 0 := by
  rw [vertexClass, vertexClass, ← map_mul, vertexIdempotent_mul_vertexIdempotent_of_ne h,
    map_zero]

/-- A vertex other than the target annihilates an arrow on the left. -/
@[simp] theorem vertexClass_mul_arrowClass_of_ne {i j l : Q} (a : i ⟶ j) (h : l ≠ j) :
    vertexClass k n l * arrowClass k n a = 0 := by
  rw [← vertexClass_mul_arrowClass k n a, ← mul_assoc, vertexClass_mul_vertexClass_of_ne k n h,
    zero_mul]

/-- A vertex other than the source annihilates an arrow on the right. -/
@[simp] theorem arrowClass_mul_vertexClass_of_ne {i j l : Q} (a : i ⟶ j) (h : l ≠ i) :
    arrowClass k n a * vertexClass k n l = 0 := by
  rw [← arrowClass_mul_vertexClass k n a, mul_assoc, vertexClass_mul_vertexClass_of_ne k n h.symm,
    mul_zero]

end TauCeti.PathAlgebra.Truncation
