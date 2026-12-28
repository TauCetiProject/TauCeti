/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Quotient.Polystable
import TauCeti.Algebra.BigOperators.Finset.Range

/-!
# Projection traces in towers of polystable blocks

Write `B(a)` for a block with a nonempty finite set of coordinates and coordinate
product `a`. For a tower with positive exponents and parameters
`c ^ n = b`, `b ^ m = a`, the projection trace from `B(c)` to `B(a)` is the composite of
the two successive traces. In particular it restricts to the trace of `B(b)` along the
transition map, so the integral-character projection is independent of the stage at
which an element is represented.

The trace is the one of B. Zavyalov, *Mod-p Poincaré Duality in p-adic Analytic Geometry*,
[arXiv:2111.01830v3](https://arxiv.org/abs/2111.01830v3), Definition 4.3.3.
We use the diagonal Cartier formula `PolystableBlock.projectionTrace_toRootStage_mk`.
The offset `n * j + i` in one step contributes the same factor `c ^ (n * j + i)` as
the two offsets `i` and `j` in succession. This works even for nonunit parameters.
-/

public section

namespace TauCeti.PolystableBlock

open _root_.MvPolynomial

variable {R σ : Type*} [CommRing R] [Fintype σ] {a b c : R}

local notation "B" => PolystableBlock R σ
local notation "π" x => Ideal.Quotient.mk (Ideal.span {∏ i : σ, (X i : MvPolynomial σ R) - C x})

/-- The transition from the block with parameter `a` to the one with parameter `b`,
given a choice of `n`-th root `b` of `a`. -/
noncomputable def rootTransition (n : ℕ) (h : b ^ n = a) : B a →ₐ[R] B b :=
  h ▸ rootMap n b

/-- The transition agrees with the root map when the lower parameter is given as a power. -/
@[simp]
theorem rootTransition_rfl (n : ℕ) (b : R) :
    rootTransition (σ := σ) n (rfl : b ^ n = b ^ n) = rootMap n b :=
  (rfl)

/-- On polynomial representatives, a transition raises each variable to the `n`-th power. -/
@[simp]
theorem rootTransition_mk (n : ℕ) (h : b ^ n = a) (f : MvPolynomial σ R) :
    rootTransition n h ((π a) f) = (π b) (expand n f) := by
  subst a
  rw [rootTransition_rfl, rootMap_mk]

/-- Successive root transitions multiply the exponents. -/
theorem rootTransition_rootTransition (m n l : ℕ)
    (h : b ^ m = a) (k : c ^ n = b) (hl : c ^ l = a) (hmul : n * m = l) (x : B a) :
    rootTransition n k (rootTransition m h x) =
      rootTransition l hl x := by
  subst l
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [rootTransition_mk, expand_mul]

/-- The order-one transition fixes every element. -/
@[simp]
theorem rootTransition_one_apply (x : B a) : rootTransition 1 (pow_one a) x = x := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [rootTransition_mk, expand_one_apply]

/-- The projection trace between two specified blocks, linear over the coefficient ring.
Its linearity over the lower block is `transitionTrace_rootTransition_mul`. -/
noncomputable def transitionTrace (n : ℕ) [NeZero n] (h : b ^ n = a) : B b →ₗ[R] B a := by
  subst a
  exact {
    toFun := fun x ↦ projectionTrace n b (toRootStage n b x)
    map_add' := by intros; rw [map_add, map_add]
    map_smul' := fun r x ↦ by
      rw [RingHom.id_apply, Algebra.smul_def r x,
        Algebra.smul_def r (projectionTrace n b (toRootStage n b x)),
        ← AlgHom.commutes (rootMap (σ := σ) n b) r, ← smul_toRootStage, map_smul, smul_eq_mul] }

/-- With the lower parameter written as a power, this is the root-stage projection trace. -/
@[simp]
theorem transitionTrace_rfl (n : ℕ) [NeZero n] (x : B b) :
    transitionTrace n (rfl : b ^ n = b ^ n) x = projectionTrace n b (toRootStage n b x) :=
  (rfl)

/-- On representatives the projection trace sums the diagonal Cartier components. -/
theorem transitionTrace_mk (n : ℕ) [NeZero n] (h : b ^ n = a) (f : MvPolynomial σ R) :
    transitionTrace n h ((π b) f) = (π a) (∑ i ∈ Finset.range n,
      b ^ i • cartier R n (Finsupp.equivFunOnFinite.symm fun _ ↦ i) f) := by
  subst a
  rw [transitionTrace_rfl, projectionTrace_toRootStage_mk]

/-- Projection formula for a transition. -/
theorem transitionTrace_rootTransition_mul (n : ℕ) [NeZero n] (h : b ^ n = a)
    (x : B a) (y : B b) :
    transitionTrace n h (rootTransition n h x * y) = x * transitionTrace n h y := by
  subst a
  rw [rootTransition_rfl, transitionTrace_rfl, transitionTrace_rfl, ← smul_toRootStage,
    map_smul, smul_eq_mul]

/-- The order-one trace is the identity. -/
@[simp]
theorem transitionTrace_one_apply (x : B a) : transitionTrace 1 (pow_one a) x = x := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [transitionTrace_mk, Finset.sum_range_one, pow_zero, one_smul]
  congr 1
  ext d
  have hzero : (Finsupp.equivFunOnFinite.symm fun _ : σ ↦ 0) = 0 := by ext; simp
  simp [hzero]

/-- Projection traces compose in a tower, over an arbitrary coefficient ring. -/
theorem transitionTrace_transitionTrace (m n l : ℕ)
    [NeZero m] [NeZero n] [NeZero l]
    (h : b ^ m = a) (k : c ^ n = b) (hl : c ^ l = a) (hmul : n * m = l) (x : B c) :
    transitionTrace m h (transitionTrace n k x) =
      transitionTrace l hl x := by
  subst l
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [transitionTrace_mk, transitionTrace_mk, transitionTrace_mk, ← k]
  congr 1
  -- A diagonal offset modulo n * m is uniquely n * j + i with i < n and j < m.
  rw [Finset.sum_range_mul_eq_sum_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_smul, pow_add, pow_mul]
  congr 1
  ext d
  simp only [coeff_cartier]
  congr 1
  ext s
  simp [Nat.mul_assoc, Nat.add_assoc]

/-- For a nonempty coordinate set, a transition is split by its projection trace. -/
@[simp]
theorem transitionTrace_rootTransition [Nonempty σ] (n : ℕ) [NeZero n]
    (h : b ^ n = a) (x : B a) :
    transitionTrace n h (rootTransition n h x) = x := by
  subst a
  rw [rootTransition_rfl, transitionTrace_rfl, projectionTrace_toRootStage_rootMap]

/-- The projection trace is normalized on the unit of a nonempty block. -/
@[simp]
theorem transitionTrace_one [Nonempty σ] (n : ℕ) [NeZero n] (h : b ^ n = a) :
    transitionTrace (σ := σ) n h 1 = 1 := by
  simpa only [map_one] using transitionTrace_rootTransition n h (1 : B a)

/-- The trace to the base restricts to the intermediate trace on the intermediate block. -/
theorem transitionTrace_comp_rootTransition [Nonempty σ] (m n l : ℕ)
    [NeZero m] [NeZero n] [NeZero l]
    (h : b ^ m = a) (k : c ^ n = b) (hl : c ^ l = a) (hmul : n * m = l) :
    transitionTrace l hl
      ∘ₗ (rootTransition (σ := σ) n k).toLinearMap = transitionTrace m h := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    ← transitionTrace_transitionTrace m n l h k hl hmul, transitionTrace_rootTransition]

end TauCeti.PolystableBlock
