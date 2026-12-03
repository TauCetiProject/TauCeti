/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.RepresentationTheory.HeckeAlgebra.FunctionAlgebra
public import TauCeti.RepresentationTheory.OfMulAction.Hecke.Transpose
import TauCeti.GroupTheory.DoubleCoset.Basic
import TauCeti.GroupTheory.DoubleCoset.Orbits

/-!
# Hecke functions and the Hecke algebra of a level

Let `K` be a subgroup of a group `G` such that every double coset `K g K` is a finite union of
left cosets `x K`, that is, every orbit of a point stabilizer on `G ⧸ K` is finite
(`TauCeti.FiniteStabilizerOrbits G (G ⧸ K)`). This holds for a compact open subgroup of a
topological group (`TauCeti.FiniteStabilizerOrbits.of_isCompact_of_isOpen`) and, more generally,
for a subgroup commensurated by `G` (`TauCeti.FiniteStabilizerOrbits.of_isHeckeTriple`), for
instance for `GL_n(O)` in `GL_n(F)` over a nonarchimedean local field `F` with ring of integers
`O`. This file compares two algebras attached to `(G, K)` over a commutative ring `A`:

* the algebra of Hecke functions `𝓗(G, K; A)` (`Subgroup.HeckeFunctionAlgebra K A`): the
  `K`-bi-invariant functions `f : G → A` supported on finitely many left cosets, multiplied by
  `(f * f') x = ∑_{gK ∈ G/K} f g * f' (g⁻¹ x)`;
* the Hecke algebra of level `K`, `H(G, K; A) = Fun_G(G/K × G/K, A)`
  (`TauCeti.HeckeAlgebraLevel G K A`), multiplied as matrices.

Under this finiteness the Hecke functions are exactly the `K`-bi-invariant functions supported on
finitely many double cosets (`Subgroup.isHeckeFunction_iff_finite_doubleCoset`); in particular the
indicator of a double coset is a Hecke function (`Subgroup.isHeckeFunction_indicator_doubleCoset`),
and so is `x ↦ f x⁻¹` for every Hecke function `f` (`Subgroup.IsHeckeFunction.comp_inv`).

The map `f ↦ h_f`, `h_f (x K, y K) = f (x⁻¹ y)`, is an isomorphism of `A`-algebras
`𝓗(G, K; A) ≃ₐ[A] H(G, K; A)` (`Subgroup.HeckeFunctionAlgebra.toLevelAlgEquiv`), with inverse
`h ↦ (x ↦ h (K, x K))`. It sends the indicator of `K g K` to the basis element `[K g K]` of
`H(G, K; A)`, the indicator of the diagonal orbit of `(K, g K)`
(`Subgroup.HeckeFunctionAlgebra.toLevelAlgEquiv_indicator_doubleCoset`), and the function
`x ↦ f x⁻¹` to the transpose of `h_f` (`Subgroup.HeckeFunctionAlgebra.toLevelAlgEquiv_comp_inv`).

On the `K`-invariants of a representation `ρ` of `G`, the Hecke operator
`T_f v = ∑_{gK ∈ G/K} f g • ρ g v` is the right action `v * h_{f^ι}` of `H(G, K; A)`
(`TauCeti.HeckeAlgebraLevel.rightAction`), where `f^ι x = f x⁻¹`
(`Subgroup.HeckeFunctionAlgebra.coe_rightAction_toLevelAlgEquiv_comp_inv`). So `f ↦ T_f` is the
action of `H(G, K; A)` on invariants, read as a left action through the transpose anti-involution
`[K g K] ↦ [K g⁻¹ K]` (`TauCeti.PermutationHecke.transposeAlgEquiv`).

## References

* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Chapter 3, §3.1.
* D. Treumann and A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*,
  Ann. of Math. 183 (2016), §2.10, (2.10.1)–(2.10.3), pp. 187–188 (arXiv:1407.2346v1 §2.10).
-/

public section

noncomputable section

open MulAction TauCeti DoubleCoset

variable {G : Type*} [Group G] {K : Subgroup G}

/-! ### Hecke functions supported on finitely many double cosets -/

section Semiring

variable {A : Type*} [CommSemiring A] [FiniteStabilizerOrbits G (G ⧸ K)]

/-- **Hecke functions are supported on finitely many double cosets.** When every double coset
`K g K` is a finite union of left cosets, a function `f : G → A` is a Hecke function exactly when
it is left and right `K`-invariant and supported on finitely many double cosets. -/
theorem Subgroup.isHeckeFunction_iff_finite_doubleCoset {f : G → A} :
    K.IsHeckeFunction f ↔ (∀ g : G, ∀ k ∈ K, f (k * g) = f g ∧ f (g * k) = f g) ∧
      {d : DoubleCoset.Quotient (K : Set G) K | f d.out ≠ 0}.Finite := by
  refine ⟨fun hf ↦ ⟨(isHeckeFunction_iff.1 hf).2, ?_⟩,
    fun ⟨hinv, hfin⟩ ↦ isHeckeFunction_iff.2 ⟨?_, hinv⟩⟩
  · -- The double coset of `d.out` meets the left coset of `d.out`, which lies in the support.
    refine (hf.finite_support.image fun q : G ⧸ K ↦ DoubleCoset.mk K K q.out).subset
      fun d hd ↦ ⟨(d.out : G ⧸ K), ?_, ?_⟩ <;>
      obtain ⟨⟨k, hk⟩, hout⟩ := QuotientGroup.mk_out_eq_mul K d.out
    · rwa [Set.mem_ofPred_eq, hout, hf.mul_right _ hk]
    · exact (congrArg (DoubleCoset.mk K K) hout).trans
        ((DoubleCoset.mk_mul_mem ⟨k, hk⟩ d.out).trans (DoubleCoset.out_eq' d))
  · -- A left coset `q` in the support lies in the orbit of `d.out K` under the stabilizer `K` of
    -- the coset `K`, where `d` is the double coset of `q.out`, which has finitely many points.
    refine (hfin.biUnion fun d _ ↦ FiniteStabilizerOrbits.finite_orbit (G := G)
      ((1 : G) : G ⧸ K) (d.out : G ⧸ K)).subset fun q hq ↦ ?_
    obtain ⟨a, ha, b, hb, hd⟩ := DoubleCoset.mk_out_eq_mul K K q.out
    refine Set.mem_biUnion (x := DoubleCoset.mk K K q.out) ?_ ⟨⟨a⁻¹, ?_⟩, ?_⟩
    · rwa [Set.mem_ofPred_eq, hd, (hinv _ b hb).2, (hinv _ a ha).1]
    · rw [mem_stabilizer_iff, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
      exact QuotientGroup.eq.2 (by simpa using ha)
    · refine (congrArg (fun y : G ↦ a⁻¹ • (y : G ⧸ K)) hd).trans ?_
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_assoc, inv_mul_cancel_left,
        QuotientGroup.mk_mul_of_mem _ hb, QuotientGroup.out_eq']

variable (K) in
/-- The indicator function of a double coset `K g K` is a Hecke function when every double coset
is a finite union of left cosets. -/
theorem Subgroup.isHeckeFunction_indicator_doubleCoset (g : G) :
    K.IsHeckeFunction ((doubleCoset g (K : Set G) K).indicator (1 : G → A)) := by
  have hmem (x : G) :
      x ∈ doubleCoset g (K : Set G) K ↔ DoubleCoset.mk K K g = DoubleCoset.mk K K x := by
    rw [mem_doubleCoset, DoubleCoset.eq]
    simp only [SetLike.mem_coe]
  refine isHeckeFunction_iff_finite_doubleCoset.2 ⟨fun x k hk ↦
    ⟨indicator_doubleCoset_mul_left g x hk, indicator_doubleCoset_mul_right g x hk⟩, ?_⟩
  · -- Only the double coset of `g` meets the support.
    refine (Set.finite_singleton (DoubleCoset.mk K K g)).subset fun d hd ↦ ?_
    have hd : d.out ∈ doubleCoset g (K : Set G) K := by
      by_contra h
      exact hd (Set.indicator_of_notMem h _)
    exact Set.mem_singleton_iff.2 (((hmem _).1 hd).trans (DoubleCoset.out_eq' d)).symm

/-- **`x ↦ f x⁻¹` is a Hecke function** when `f` is one and every double coset is a finite union of
left cosets: inversion carries the double coset `K g K` to `K g⁻¹ K`. -/
theorem Subgroup.IsHeckeFunction.comp_inv {f : G → A} (hf : K.IsHeckeFunction f) :
    K.IsHeckeFunction fun x ↦ f x⁻¹ := by
  obtain ⟨hinv, hfin⟩ := isHeckeFunction_iff_finite_doubleCoset.1 hf
  refine isHeckeFunction_iff_finite_doubleCoset.2 ⟨fun g k hk ↦ ?_, ?_⟩
  · rw [mul_inv_rev, mul_inv_rev]
    exact ⟨(hinv _ k⁻¹ (K.inv_mem hk)).2, (hinv _ k⁻¹ (K.inv_mem hk)).1⟩
  · -- The double coset of `d.out⁻¹` lies in the support of `f`, and determines `d`.
    refine (hfin.image fun e ↦ DoubleCoset.mk K K e.out⁻¹).subset fun d hd ↦ ?_
    obtain ⟨a, ha, b, hb, h⟩ := DoubleCoset.mk_out_eq_mul K K d.out⁻¹
    refine ⟨DoubleCoset.mk K K d.out⁻¹, ?_, ?_⟩
    · rwa [Set.mem_ofPred_eq, h, (hinv _ b hb).2, (hinv _ a ha).1]
    · exact (congrArg (fun y ↦ DoubleCoset.mk K K y⁻¹) h).trans
        ((DoubleCoset.eq.2 ⟨b, hb, a, ha, by group⟩).trans (DoubleCoset.out_eq' d))

end Semiring

/-! ### The isomorphism with the Hecke algebra of level `K` -/

namespace Subgroup.HeckeFunctionAlgebra

variable {A : Type*} [CommRing A]

/-- The value of a Hecke function at `(x K).out⁻¹ * y` does not depend on the representative. -/
private theorem apply_out_inv_mul (f : K.HeckeFunctionAlgebra A) (x y : G) :
    f ((x : G ⧸ K).out⁻¹ * y) = f (x⁻¹ * y) := by
  obtain ⟨⟨k, hk⟩, hout⟩ := QuotientGroup.mk_out_eq_mul K x
  rw [hout, mul_inv_rev, mul_assoc, f.isHeckeFunction.mul_left _ (K.inv_mem hk)]

/-- The value of a Hecke function at `x * (y K).out` does not depend on the representative. -/
private theorem apply_mul_out (f : K.HeckeFunctionAlgebra A) (x y : G) :
    f (x * (y : G ⧸ K).out) = f (x * y) := by
  obtain ⟨⟨k, hk⟩, hout⟩ := QuotientGroup.mk_out_eq_mul K y
  rw [hout, ← mul_assoc, f.isHeckeFunction.mul_right _ hk]

/-- The value of a Hecke function at `(x K).out` does not depend on the representative. -/
private theorem apply_out_mk (f : K.HeckeFunctionAlgebra A) (x : G) : f (x : G ⧸ K).out = f x := by
  simpa only [one_mul] using apply_mul_out f 1 x

/-- The kernel `h_f (x K, y K) = f (x⁻¹ y)` of a Hecke function, computed at representatives. -/
private def levelFun (f : K.HeckeFunctionAlgebra A) (p : (G ⧸ K) × (G ⧸ K)) : A :=
  f (p.1.out⁻¹ * p.2.out)

private theorem levelFun_mk (f : K.HeckeFunctionAlgebra A) (x y : G) :
    levelFun f ((x : G ⧸ K), (y : G ⧸ K)) = f (x⁻¹ * y) := by
  rw [levelFun, apply_out_inv_mul, apply_mul_out]

/-- The kernel of a Hecke function is invariant under the diagonal action of `G`, and its support
lies in the orbits of the pairs `(K, q)` with `q` in the support of `f`. -/
private theorem levelFun_mem (f : K.HeckeFunctionAlgebra A) :
    levelFun f ∈ permutationHeckeModule G (G ⧸ K) A := by
  refine PermutationHecke.mem_iff.2 ⟨fun g ⟨x, y⟩ ↦ ?_, ?_⟩
  · induction x using QuotientGroup.induction_on with | H x => ?_
    induction y using QuotientGroup.induction_on with | H y => ?_
    rw [Prod.smul_mk, MulAction.Quotient.smul_mk, MulAction.Quotient.smul_mk, smul_eq_mul,
      smul_eq_mul, levelFun_mk, levelFun_mk, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  · refine (f.isHeckeFunction.finite_support.image fun q ↦
      Quotient.mk (orbitRel G ((G ⧸ K) × (G ⧸ K))) (((1 : G) : G ⧸ K), q)).subset ?_
    rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
    induction x using QuotientGroup.induction_on with | H x => ?_
    induction y using QuotientGroup.induction_on with | H y => ?_
    refine ⟨((x⁻¹ * y : G) : G ⧸ K), ?_, Quotient.sound ⟨x⁻¹, ?_⟩⟩
    · rw [Function.mem_support, levelFun_mk] at hxy
      rwa [Set.mem_ofPred_eq, apply_out_mk]
    · simp [Prod.smul_mk, MulAction.Quotient.smul_mk]

private theorem levelFun_mul (f f' : K.HeckeFunctionAlgebra A) (x z : G) :
    levelFun (f * f') ((x : G ⧸ K), (z : G ⧸ K)) =
      ∑ᶠ y : G ⧸ K, levelFun f ((x : G ⧸ K), y) * levelFun f' (y, (z : G ⧸ K)) := by
  -- Reindex the convolution at `x⁻¹ z` along the cosets `x⁻¹ • y`.
  rw [levelFun_mk, mul_apply, ← finsum_comp_equiv (MulAction.toPerm x⁻¹ : Equiv.Perm (G ⧸ K))]
  refine finsum_congr fun q ↦ ?_
  induction q using QuotientGroup.induction_on with | H w => ?_
  rw [MulAction.toPerm_apply, MulAction.Quotient.smul_mk, smul_eq_mul, apply_out_mk,
    apply_out_inv_mul, levelFun_mk, levelFun_mk]
  simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]

/-- A kernel `h` in `H(G, K; A)` restricted to `x ↦ h (K, x K)` is a Hecke function. -/
private theorem isHeckeFunction_apply_one_mk [FiniteStabilizerOrbits G (G ⧸ K)]
    (h : HeckeAlgebraLevel G K A) :
    K.IsHeckeFunction fun x : G ↦ (h : (G ⧸ K) × (G ⧸ K) → A) (((1 : G) : G ⧸ K), (x : G ⧸ K)) := by
  refine isHeckeFunction_iff.2
    ⟨(PermutationHecke.finite_support_row h ((1 : G) : G ⧸ K)).subset fun q hq ↦ ?_,
      fun g k hk ↦ ⟨?_, by rw [QuotientGroup.mk_mul_of_mem _ hk]⟩⟩
  · rwa [Set.mem_ofPred_eq, QuotientGroup.out_eq'] at hq
  · rw [← PermutationHecke.apply_smul h k⁻¹, MulAction.Quotient.smul_mk,
      MulAction.Quotient.smul_mk, smul_eq_mul, smul_eq_mul, inv_mul_cancel_left, mul_one,
      QuotientGroup.eq.2 (by simpa using hk : (k⁻¹)⁻¹ * 1 ∈ K)]

variable [FiniteStabilizerOrbits G (G ⧸ K)]

variable (K A) in
/-- **Hecke functions are the Hecke algebra of level `K`.** When every double coset `K g K` is a
finite union of left cosets, `f ↦ h_f`, `h_f (x K, y K) = f (x⁻¹ y)`, is an isomorphism of
`A`-algebras from the algebra of Hecke functions `𝓗(G, K; A)` to the Hecke algebra of level `K`,
`H(G, K; A) = Fun_G(G/K × G/K, A)`, taking Hecke convolution to the matrix product. Its inverse
sends `h` to `x ↦ h (K, x K)`. -/
def toLevelAlgEquiv : K.HeckeFunctionAlgebra A ≃ₐ[A] HeckeAlgebraLevel G K A :=
  AlgEquiv.ofLinearEquiv
    { toFun f := ⟨levelFun f, levelFun_mem f⟩
      invFun h := ⟨_, isHeckeFunction_apply_one_mk h⟩
      map_add' f f' := Subtype.ext (funext fun p ↦ by simp [levelFun])
      map_smul' c f := Subtype.ext (funext fun p ↦ by simp [levelFun])
      left_inv f := ext fun x ↦ by simp [levelFun_mk]
      right_inv h := Subtype.ext (funext fun ⟨x, y⟩ ↦ by
        induction x using QuotientGroup.induction_on with | H x => ?_
        induction y using QuotientGroup.induction_on with | H y => ?_
        simp only [levelFun_mk, coe_mk]
        rw [← PermutationHecke.apply_smul h x, MulAction.Quotient.smul_mk,
          MulAction.Quotient.smul_mk, smul_eq_mul, smul_eq_mul, mul_one, mul_inv_cancel_left]) }
    fun f f' ↦ Subtype.ext (funext fun ⟨x, z⟩ ↦ by
      induction x using QuotientGroup.induction_on with | H x => ?_
      induction z using QuotientGroup.induction_on with | H z => ?_
      exact levelFun_mul f f' x z)

/-- The kernel of a Hecke function `f` at `(x K, y K)` is `f` at the quotient of the chosen
representatives. -/
-- Not `@[simp]`: its right-hand side introduces the arbitrary `out`. The `@[simp]` form is
-- `toLevelAlgEquiv_apply_mk`, at explicit representatives.
theorem toLevelAlgEquiv_apply (f : K.HeckeFunctionAlgebra A) (p : (G ⧸ K) × (G ⧸ K)) :
    (toLevelAlgEquiv K A f : (G ⧸ K) × (G ⧸ K) → A) p = f (p.1.out⁻¹ * p.2.out) :=
  (rfl)

/-- **The kernel of a Hecke function**: `h_f (x K, y K) = f (x⁻¹ y)`. -/
@[simp]
theorem toLevelAlgEquiv_apply_mk (f : K.HeckeFunctionAlgebra A) (x y : G) :
    (toLevelAlgEquiv K A f : (G ⧸ K) × (G ⧸ K) → A) ((x : G ⧸ K), (y : G ⧸ K)) = f (x⁻¹ * y) := by
  rw [toLevelAlgEquiv_apply, apply_out_inv_mul, apply_mul_out]

/-- The Hecke function of a kernel `h` is `x ↦ h (K, x K)`. -/
@[simp]
theorem toLevelAlgEquiv_symm_apply (h : HeckeAlgebraLevel G K A) (x : G) :
    (toLevelAlgEquiv K A).symm h x =
      (h : (G ⧸ K) × (G ⧸ K) → A) (((1 : G) : G ⧸ K), (x : G ⧸ K)) :=
  (rfl)

/-- **`[K g K]` corresponds to the indicator of `K g K`.** The isomorphism sends the indicator of
the double coset `K g K` to the basis element `[K g K]` of `H(G, K; A)`, the indicator of the
diagonal orbit of `(K, g K)`. -/
@[simp]
theorem toLevelAlgEquiv_indicator_doubleCoset (g : G) :
    toLevelAlgEquiv K A ⟨_, K.isHeckeFunction_indicator_doubleCoset g⟩ =
      ⟨_, PermutationHecke.indicator_orbit_mem (((1 : G) : G ⧸ K), (g : G ⧸ K))⟩ := by
  classical
  refine Subtype.ext (funext fun ⟨x, y⟩ ↦ ?_)
  induction x using QuotientGroup.induction_on with | H x => ?_
  induction y using QuotientGroup.induction_on with | H y => ?_
  simp only [toLevelAlgEquiv_apply_mk, coe_mk, Set.indicator_apply,
    mk_mem_orbit_iff_inv_mul_mem_doubleCoset, Pi.one_apply]

/-- **Inversion is the transpose.** The isomorphism sends `x ↦ f x⁻¹` to the transpose of the
kernel of `f`. -/
theorem toLevelAlgEquiv_comp_inv (f : K.HeckeFunctionAlgebra A) :
    toLevelAlgEquiv K A ⟨_, f.isHeckeFunction.comp_inv⟩ =
      PermutationHecke.transpose G (G ⧸ K) A (toLevelAlgEquiv K A f) := by
  refine Subtype.ext (funext fun ⟨x, y⟩ ↦ ?_)
  induction x using QuotientGroup.induction_on with | H x => ?_
  induction y using QuotientGroup.induction_on with | H y => ?_
  rw [PermutationHecke.transpose_apply, toLevelAlgEquiv_apply_mk, toLevelAlgEquiv_apply_mk, coe_mk,
    mul_inv_rev, inv_inv]

section RightAction

variable {V : Type*} [AddCommGroup V] [Module A V] (ρ : Representation A G V)

/-- **Hecke operators are the right action of the Hecke algebra of level `K`.** On a
`K`-invariant vector `v`, the Hecke operator `T_f v = ∑_{gK ∈ G/K} f g • ρ g v` is
`v * h_{f^ι}`, the right action of the kernel of `f^ι x = f x⁻¹`. -/
theorem coe_rightAction_toLevelAlgEquiv_comp_inv (f : K.HeckeFunctionAlgebra A)
    (v : Representation.invariants (ρ.comp K.subtype)) :
    (HeckeAlgebraLevel.rightAction ρ
        (MulOpposite.op (toLevelAlgEquiv K A ⟨_, f.isHeckeFunction.comp_inv⟩)) v : V) =
      ρ.heckeOp K f v := by
  -- The column of the kernel of `f^ι` at the coset `K` is `q ↦ f q.out`.
  have hcol (q : G ⧸ K) : PermutationHecke.column
      (toLevelAlgEquiv K A ⟨_, f.isHeckeFunction.comp_inv⟩) ((1 : G) : G ⧸ K) q = f q.out := by
    rw [PermutationHecke.column_apply, toLevelAlgEquiv_comp_inv, PermutationHecke.transpose_apply,
      ← QuotientGroup.out_eq' q, toLevelAlgEquiv_apply_mk, inv_one, one_mul, QuotientGroup.out_eq']
  rw [HeckeAlgebraLevel.coe_rightAction_apply, Representation.heckeOp_def,
    finsum_eq_sum_of_support_subset _ (s := (PermutationHecke.column
      (toLevelAlgEquiv K A ⟨_, f.isHeckeFunction.comp_inv⟩) ((1 : G) : G ⧸ K)).support)
      fun q hq ↦ Finsupp.mem_support_iff.2 ((hcol q).symm ▸ left_ne_zero_of_smul hq)]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [hcol]

end RightAction

end Subgroup.HeckeFunctionAlgebra
