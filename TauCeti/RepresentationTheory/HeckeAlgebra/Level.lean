/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.RepresentationTheory.HeckeAlgebra.DoubleCoset
public import TauCeti.RepresentationTheory.HeckeAlgebra.FunctionAlgebra
public import TauCeti.RepresentationTheory.OfMulAction.Hecke.Transpose
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.GroupTheory.DoubleCoset.Basic
import TauCeti.GroupTheory.DoubleCoset.Identity
import TauCeti.GroupTheory.DoubleCoset.Inv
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

Under this finiteness, the Hecke functions are exactly
the `K`-bi-invariant functions supported on finitely many double cosets
(`Subgroup.isHeckeFunction_iff_finite_doubleCoset`), and `x ↦ f x⁻¹` is a Hecke function for every
Hecke function `f` (`Subgroup.IsHeckeFunction.comp_inv`), which gives an `A`-linear involution
`f ↦ f^ι` of `𝓗(G, K; A)` (`Subgroup.HeckeFunctionAlgebra.compInv`). It sends the indicator of
`K g K` to the indicator of `K g⁻¹ K`
(`Subgroup.HeckeFunctionAlgebra.compInv_indicatorDoubleCoset`) and reverses products
(`Subgroup.HeckeFunctionAlgebra.compInv_mul`), so a character `χ` of the algebra has a dual
character `f ↦ χ (f^ι)` (`Subgroup.HeckeFunctionAlgebra.dualCharacter`). Every Hecke function is the
finite sum of its values times the indicators of the double cosets
(`Subgroup.HeckeFunctionAlgebra.eq_finsum_smul_indicatorDoubleCoset`). These indicators are linearly
independent (`Subgroup.HeckeFunctionAlgebra.linearIndependent_indicatorDoubleCoset`), hence a basis
(`Subgroup.HeckeFunctionAlgebra.doubleCosetBasis`), so there are only finitely many of them if
`𝓗(G, K; A)` is a finitely generated module and `A` satisfies the strong rank condition, as every
nontrivial commutative ring does (`Subgroup.HeckeFunctionAlgebra.finite_doubleCoset_of_finite`).

The map `f ↦ h_f`, `h_f (x K, y K) = f (x⁻¹ y)`, is an isomorphism of `A`-algebras
`𝓗(G, K; A) ≃ₐ[A] H(G, K; A)` (`Subgroup.HeckeFunctionAlgebra.toLevelAlgEquiv`), with inverse
`h ↦ (x ↦ h (K, x K))`. It sends the indicator of `K g K` to the basis element `[K g K]` of
`H(G, K; A)`, the indicator of the diagonal orbit of `(K, g K)`
(`Subgroup.HeckeFunctionAlgebra.toLevelAlgEquiv_indicator_doubleCoset`), and the function
`f^ι` to the transpose of `h_f` (`Subgroup.HeckeFunctionAlgebra.toLevelAlgEquiv_compInv`).

On the coset permutation representation, right convolution sends `v` to
`xK ↦ ∑_{yK} v(yK) f(y⁻¹x)`. This gives an `A`-algebra isomorphism
`𝓗(G, K; A) ≃ₐ[A] (End_G A[G ⧸ K])ᵐᵒᵖ`
(`Subgroup.HeckeFunctionAlgebra.toRightConvolutionAlgEquiv`). The inverse recovers `f` by
applying the operator to the basis vector of the identity coset
(`Subgroup.HeckeFunctionAlgebra.toRightConvolutionAlgEquiv_symm_apply`).

On the `K`-invariants of a representation `ρ` of `G`, the Hecke operator
`T_f v = ∑_{gK ∈ G/K} f g • ρ g v` is the right action `v * h_{f^ι}` of `H(G, K; A)`
(`TauCeti.HeckeAlgebraLevel.rightAction`), where `f^ι x = f x⁻¹`
(`Subgroup.HeckeFunctionAlgebra.coe_rightAction_toLevelAlgEquiv_compInv`). So `f ↦ T_f` is the
action of `H(G, K; A)` on invariants, read as a left action through the transpose
`TauCeti.PermutationHecke.transpose`, an involution reversing products
(`TauCeti.PermutationHecke.transpose_mul`) that sends `[K g K]` to `[K g⁻¹ K]`.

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

/-- A left and right `K`-invariant function takes the same value at `g` and at the chosen
representative of the double coset `K g K`. -/
private theorem apply_doubleCoset_out {X : Type*} {f : G → X}
    (hinv : ∀ g : G, ∀ k ∈ K, f (k * g) = f g ∧ f (g * k) = f g) (g : G) :
    f (DoubleCoset.mk K K g).out = f g :=
  DoubleCoset.apply_out_mk (fun k hk g ↦ (hinv g k hk).1) (fun g k hk ↦ (hinv g k hk).2) g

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
      fun d hd ↦ ⟨(d.out : G ⧸ K), ?_, ?_⟩
    · rwa [Set.mem_ofPred_eq, QuotientGroup.apply_out_mk (f := f) fun g _ hk ↦ hf.mul_right g hk]
    · exact (QuotientGroup.apply_out_mk (f := DoubleCoset.mk K K)
        (fun g k hk ↦ DoubleCoset.mk_mul_mem ⟨k, hk⟩ g) d.out).trans (DoubleCoset.out_eq' d)
  · -- A left coset `q` in the support lies in the orbit of `d.out K` under the stabilizer `K` of
    -- the coset `K`, where `d` is the double coset of `q.out`, which has finitely many points.
    refine (hfin.biUnion fun d _ ↦ FiniteStabilizerOrbits.finite_orbit (G := G)
      ((1 : G) : G ⧸ K) (d.out : G ⧸ K)).subset fun q hq ↦ ?_
    obtain ⟨a, ha, b, hb, hd⟩ := DoubleCoset.mk_out_eq_mul K K q.out
    refine Set.mem_biUnion (x := DoubleCoset.mk K K q.out) ?_ ⟨⟨a⁻¹, ?_⟩, ?_⟩
    · rwa [Set.mem_ofPred_eq, apply_doubleCoset_out hinv]
    · rw [mem_stabilizer_iff, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
      exact QuotientGroup.mk_eq_one_iff.2 (K.inv_mem ha)
    · simp [hd, MulAction.Quotient.smul_mk, mul_assoc, QuotientGroup.mk_mul_of_mem _ hb]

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
    refine ⟨DoubleCoset.mk K K d.out⁻¹, ?_, ?_⟩
    · rwa [Set.mem_ofPred_eq, apply_doubleCoset_out hinv]
    · -- `y ↦ K y⁻¹ K` is `K`-bi-invariant, so it agrees at `d.out⁻¹` and at the representative.
      refine (apply_doubleCoset_out (f := fun y ↦ DoubleCoset.mk K K y⁻¹)
        (fun g k hk ↦ ⟨DoubleCoset.eq.2 ⟨1, K.one_mem, k, hk, by group⟩,
          DoubleCoset.eq.2 ⟨k, hk, 1, K.one_mem, by group⟩⟩) d.out⁻¹).trans ?_
      rw [inv_inv, DoubleCoset.out_eq']

variable (K A) in
/-- The involution `f ↦ f^ι`, `f^ι x = f x⁻¹`, of the algebra of Hecke functions, when every
double coset is a finite union of left cosets. It is `A`-linear. -/
def Subgroup.HeckeFunctionAlgebra.compInv : K.HeckeFunctionAlgebra A ≃ₗ[A] K.HeckeFunctionAlgebra A
    where
  toFun f := ⟨_, f.isHeckeFunction.comp_inv⟩
  invFun f := ⟨_, f.isHeckeFunction.comp_inv⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := ext fun x ↦ by simp
  right_inv f := ext fun x ↦ by simp

/-- `f^ι x = f x⁻¹`. -/
@[simp]
theorem Subgroup.HeckeFunctionAlgebra.compInv_apply (f : K.HeckeFunctionAlgebra A) (x : G) :
    compInv K A f x = f x⁻¹ :=
  (rfl)

/-- `f ↦ f^ι` is an involution: `(f^ι)^ι = f`. -/
@[simp]
theorem Subgroup.HeckeFunctionAlgebra.compInv_compInv (f : K.HeckeFunctionAlgebra A) :
    compInv K A (compInv K A f) = f :=
  (compInv K A).left_inv f

/-- `f ↦ f^ι` is its own inverse. -/
@[simp]
theorem Subgroup.HeckeFunctionAlgebra.compInv_symm : (compInv K A).symm = compInv K A :=
  (rfl)

/-- The involution `f ↦ f^ι`, `f^ι x = f x⁻¹`, sends the indicator of `K g K` to the indicator of
`K g⁻¹ K`. -/
@[simp]
theorem Subgroup.HeckeFunctionAlgebra.compInv_indicatorDoubleCoset (g : G) :
    compInv K A (indicatorDoubleCoset K A g) = indicatorDoubleCoset K A g⁻¹ := by
  ext x
  rw [compInv_apply, coe_indicatorDoubleCoset, coe_indicatorDoubleCoset]
  exact congrFun (DoubleCoset.indicator_doubleCoset_inv_map K K g id rfl rfl) x

/-- The involution `f ↦ f^ι`, `f^ι x = f x⁻¹`, reverses products: `(f * f')^ι = f'^ι * f^ι`. -/
@[simp]
theorem Subgroup.HeckeFunctionAlgebra.compInv_mul (f f' : K.HeckeFunctionAlgebra A) :
    compInv K A (f * f') = compInv K A f' * compInv K A f := by
  ext x
  -- Reindex the convolution at `x⁻¹` along the cosets `x⁻¹ • q`.
  rw [compInv_apply, mul_apply, mul_apply,
    ← finsum_comp_equiv (MulAction.toPerm x⁻¹ : Equiv.Perm (G ⧸ K))]
  refine finsum_congr fun q ↦ ?_
  induction q using QuotientGroup.induction_on with | H w => ?_
  rw [MulAction.toPerm_apply, MulAction.Quotient.smul_mk, smul_eq_mul, apply_out, apply_out,
    f'.isHeckeFunction.apply_out_inv_mul, (compInv K A f).isHeckeFunction.apply_out_inv_mul]
  simp [mul_comm]

/-- The involution `f ↦ f^ι`, `f^ι x = f x⁻¹`, fixes the unit, the indicator function of `K`. -/
@[simp]
theorem Subgroup.HeckeFunctionAlgebra.compInv_one : compInv K A 1 = 1 := by
  rw [← indicatorDoubleCoset_one, compInv_indicatorDoubleCoset, inv_one]

/-- **The dual character** `f ↦ χ (f^ι)`, `f^ι x = f x⁻¹`, of a character `χ` of the algebra of
Hecke functions. -/
def Subgroup.HeckeFunctionAlgebra.dualCharacter (χ : K.HeckeFunctionAlgebra A →ₐ[A] A) :
    K.HeckeFunctionAlgebra A →ₐ[A] A :=
  .ofLinearMap (χ.toLinearMap ∘ₗ (compInv K A).toLinearMap) (by simp) (by simp [mul_comm])

@[simp]
theorem Subgroup.HeckeFunctionAlgebra.dualCharacter_apply (χ : K.HeckeFunctionAlgebra A →ₐ[A] A)
    (f : K.HeckeFunctionAlgebra A) : dualCharacter χ f = χ (compInv K A f) :=
  (rfl)

/-- Every character is the dual of its dual character. -/
@[simp]
theorem Subgroup.HeckeFunctionAlgebra.dualCharacter_dualCharacter
    (χ : K.HeckeFunctionAlgebra A →ₐ[A] A) : dualCharacter (dualCharacter χ) = χ := by
  ext f
  simp

/-- **A Hecke function is a combination of double-coset indicators**: the indicator of a double
coset `d` has as coefficient the value on `d`. The sum is finite by
`Subgroup.isHeckeFunction_iff_finite_doubleCoset`. -/
theorem Subgroup.HeckeFunctionAlgebra.eq_finsum_smul_indicatorDoubleCoset
    (f : K.HeckeFunctionAlgebra A) :
    f = ∑ᶠ d : DoubleCoset.Quotient (K : Set G) K, f d.out • indicatorDoubleCoset K A d.out := by
  classical
  obtain ⟨hinv, hfin⟩ := isHeckeFunction_iff_finite_doubleCoset.1 f.isHeckeFunction
  ext x
  have hsum : (∑ᶠ d : DoubleCoset.Quotient (K : Set G) K,
      f d.out • indicatorDoubleCoset K A d.out) x =
        ∑ᶠ d : DoubleCoset.Quotient (K : Set G) K, (f d.out • indicatorDoubleCoset K A d.out) x :=
    map_finsum (FunLike.evalAddMonoidHom (K.HeckeFunctionAlgebra A) x)
      (hfin.subset fun d hd h ↦ hd (by simp [h]))
  -- `DoubleCoset.quotToDoubleCoset K K d` is `doubleCoset d.out K K` by definition.
  have hmem (d : DoubleCoset.Quotient (K : Set G) K) :
      x ∈ doubleCoset d.out (K : Set G) K ↔ DoubleCoset.mk K K x = d :=
    DoubleCoset.mem_quotToDoubleCoset_iff d x
  rw [hsum, finsum_eq_single _ (DoubleCoset.mk K K x) fun d hd ↦ by
    simp [coe_indicatorDoubleCoset, hmem, Ne.symm hd]]
  simp [coe_indicatorDoubleCoset, hmem, apply_doubleCoset_out hinv]

/-- The indicators of the double cosets of `K` are linearly independent Hecke functions. -/
theorem Subgroup.HeckeFunctionAlgebra.linearIndependent_indicatorDoubleCoset :
    LinearIndependent A fun d : DoubleCoset.Quotient (K : Set G) K ↦
      indicatorDoubleCoset K A d.out := by
  classical
  have hmem (d e : DoubleCoset.Quotient (K : Set G) K) :
      d.out ∈ doubleCoset e.out (K : Set G) K ↔ d = e := by
    rw [← DoubleCoset.quotToDoubleCoset, DoubleCoset.mem_quotToDoubleCoset_iff, DoubleCoset.out_eq']
  -- Evaluation at the representatives `d.out` sends the indicators to the standard basis vectors.
  refine .of_comp (LinearMap.pi fun d : DoubleCoset.Quotient (K : Set G) K ↦
    FunLike.evalLinearMap A (K.HeckeFunctionAlgebra A) d.out) ?_
  convert Pi.linearIndependent_single_one (DoubleCoset.Quotient (K : Set G) K) A using 1
  ext e d
  simp [Set.indicator_apply, Pi.single_apply, hmem]

variable (K A) in
/-- If the Hecke functions form a finitely generated module over coefficients `A` that satisfy the
strong rank condition, for instance a nontrivial commutative ring, then there are only finitely many
double cosets of `K`. -/
theorem Subgroup.HeckeFunctionAlgebra.finite_doubleCoset_of_finite [StrongRankCondition A]
    [Module.Finite A (K.HeckeFunctionAlgebra A)] : Finite (DoubleCoset.Quotient (K : Set G) K) :=
  (linearIndependent_indicatorDoubleCoset (K := K) (A := A)).finite

open Subgroup.HeckeFunctionAlgebra in
/-- A submodule of the Hecke functions contains `f` if it contains the indicators of the double
cosets on which `f` does not vanish. -/
theorem Subgroup.HeckeFunctionAlgebra.mem_of_forall_indicatorDoubleCoset_mem
    {N : Submodule A (K.HeckeFunctionAlgebra A)} {f : K.HeckeFunctionAlgebra A}
    (h : ∀ g, f g ≠ 0 → indicatorDoubleCoset K A g ∈ N) : f ∈ N := by
  rw [eq_finsum_smul_indicatorDoubleCoset f]
  refine finsum_induction (· ∈ N) N.zero_mem (fun _ _ ↦ N.add_mem) fun d ↦ ?_
  by_cases hd : f d.out = 0
  · simp [hd]
  · exact N.smul_mem _ (h _ hd)

open Subgroup.HeckeFunctionAlgebra in
/-- Linear maps on Hecke functions agree if they agree on double coset indicators. -/
@[ext]
theorem Subgroup.HeckeFunctionAlgebra.linearMap_ext
    {V : Type*} [AddCommMonoid V] [Module A V]
    {p q : K.HeckeFunctionAlgebra A →ₗ[A] V}
    (h : ∀ g : G, p (indicatorDoubleCoset K A g) = q (indicatorDoubleCoset K A g)) :
    p = q :=
  LinearMap.ext fun _ ↦ LinearMap.mem_eqLocus.1 <|
    mem_of_forall_indicatorDoubleCoset_mem fun g _ ↦ LinearMap.mem_eqLocus.2 (h g)

namespace Subgroup.HeckeFunctionAlgebra

private theorem linearCombination_indicatorDoubleCoset_apply
    (c : DoubleCoset.Quotient (K : Set G) K →₀ A) (g : G) :
    Finsupp.linearCombination A (fun d ↦ indicatorDoubleCoset K A d.out) c g =
      c (DoubleCoset.mk K K g) := by
  classical
  have hmem (d : DoubleCoset.Quotient (K : Set G) K) :
      g ∈ doubleCoset d.out (K : Set G) K ↔ d = DoubleCoset.mk K K g :=
    (DoubleCoset.mem_quotToDoubleCoset_iff d g).trans eq_comm
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp [hc, hd]
  | single d a =>
    simp [coe_indicatorDoubleCoset, Set.indicator_apply, hmem, Finsupp.single_apply,
      eq_comm]

variable (K A) in
/-- **The basis of double cosets.** The indicator functions of the double cosets `K g K` are a basis
of the algebra of Hecke functions, when every double coset is a finite union of left cosets. The
coordinate of a Hecke function at a double coset is its value there. -/
def doubleCosetBasis :
    Module.Basis (DoubleCoset.Quotient (K : Set G) K) A (K.HeckeFunctionAlgebra A) :=
  .mk linearIndependent_indicatorDoubleCoset fun f _ ↦ by
    rw [eq_finsum_smul_indicatorDoubleCoset f]
    exact finsum_induction (· ∈ Submodule.span A _) (zero_mem _) (fun _ _ ↦ add_mem)
      fun d ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, rfl⟩)

/-- The basis vector at a double coset is its indicator function. -/
@[simp]
theorem doubleCosetBasis_apply (d : DoubleCoset.Quotient (K : Set G) K) :
    doubleCosetBasis K A d = indicatorDoubleCoset K A d.out :=
  Module.Basis.mk_apply _ _ d

/-- The basis vector at the double coset `K g K` is the indicator function of `K g K`. -/
@[simp↓]
theorem doubleCosetBasis_mk (g : G) :
    doubleCosetBasis K A (DoubleCoset.mk K K g) = indicatorDoubleCoset K A g := by
  rw [doubleCosetBasis_apply]
  exact indicatorDoubleCoset_eq_of_mem
    ((doubleCosetMk_eq_mk_iff_mem _ _ _ _).1 (DoubleCoset.out_eq' _))

/-- The coordinate of a Hecke function at the double coset `K g K` is its value at `g`. -/
@[simp]
theorem doubleCosetBasis_repr_apply (f : K.HeckeFunctionAlgebra A) (g : G) :
    (doubleCosetBasis K A).repr f (DoubleCoset.mk K K g) = f g := by
  rw [← linearCombination_indicatorDoubleCoset_apply]
  conv_rhs => rw [← (doubleCosetBasis K A).linearCombination_repr f]
  rw [funext (doubleCosetBasis_apply (K := K) (A := A))]

/-- The coordinates of the indicator function of `K g K` are `1` at `K g K` and `0` elsewhere. -/
@[simp]
theorem doubleCosetBasis_repr_indicatorDoubleCoset (g : G) :
    (doubleCosetBasis K A).repr (indicatorDoubleCoset K A g) =
      Finsupp.single (DoubleCoset.mk K K g) 1 := by
  rw [← doubleCosetBasis_mk, Module.Basis.repr_self]

end Subgroup.HeckeFunctionAlgebra

end Semiring

/-! ### The isomorphism with the Hecke algebra of level `K` -/

namespace Subgroup.HeckeFunctionAlgebra

variable {A : Type*} [CommRing A]

/-- The kernel `h_f (x K, y K) = f (x⁻¹ y)` of a Hecke function, computed at representatives. -/
private def levelFun (f : K.HeckeFunctionAlgebra A) (p : (G ⧸ K) × (G ⧸ K)) : A :=
  f (p.1.out⁻¹ * p.2.out)

private theorem levelFun_mk (f : K.HeckeFunctionAlgebra A) (x y : G) :
    levelFun f ((x : G ⧸ K), (y : G ⧸ K)) = f (x⁻¹ * y) := by
  rw [levelFun, f.isHeckeFunction.apply_out_inv_mul, f.isHeckeFunction.apply_mul_out]

/-- The kernel of a Hecke function is invariant under the diagonal action of `G`, and its support
lies in the orbits of the pairs `(K, q)` with `q` in the support of `f`. -/
private theorem levelFun_mem (f : K.HeckeFunctionAlgebra A) :
    levelFun f ∈ permutationHeckeModule G (G ⧸ K) A := by
  refine PermutationHecke.mem_iff.2 ⟨fun g ⟨x, y⟩ ↦ ?_, ?_⟩
  · rw [Prod.smul_mk, levelFun, levelFun, f.isHeckeFunction.apply_smul_out_inv_mul_smul_out]
  · refine (f.isHeckeFunction.finite_support.image fun q ↦
      Quotient.mk (orbitRel G ((G ⧸ K) × (G ⧸ K))) (((1 : G) : G ⧸ K), q)).subset ?_
    rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
    induction x using QuotientGroup.induction_on with | H x => ?_
    induction y using QuotientGroup.induction_on with | H y => ?_
    refine ⟨((x⁻¹ * y : G) : G ⧸ K), ?_, Quotient.sound ⟨x⁻¹, ?_⟩⟩
    · rw [Function.mem_support, levelFun_mk] at hxy
      rwa [Set.mem_ofPred_eq, apply_out]
    · simp [Prod.smul_mk, MulAction.Quotient.smul_mk]

private theorem levelFun_mul (f f' : K.HeckeFunctionAlgebra A) (x z : G) :
    levelFun (f * f') ((x : G ⧸ K), (z : G ⧸ K)) =
      ∑ᶠ y : G ⧸ K, levelFun f ((x : G ⧸ K), y) * levelFun f' (y, (z : G ⧸ K)) := by
  -- Reindex the convolution at `x⁻¹ z` along the cosets `x⁻¹ • y`.
  rw [levelFun_mk, mul_apply, ← finsum_comp_equiv (MulAction.toPerm x⁻¹ : Equiv.Perm (G ⧸ K))]
  refine finsum_congr fun q ↦ ?_
  induction q using QuotientGroup.induction_on with | H w => ?_
  simp [MulAction.Quotient.smul_mk, f'.isHeckeFunction.apply_out_inv_mul, levelFun_mk, mul_assoc]

/-- A kernel `h` in `H(G, K; A)` restricted to `x ↦ h (K, x K)` is a Hecke function. -/
private theorem isHeckeFunction_apply_one_mk [FiniteStabilizerOrbits G (G ⧸ K)]
    (h : HeckeAlgebraLevel G K A) :
    K.IsHeckeFunction fun x : G ↦ (h : (G ⧸ K) × (G ⧸ K) → A) (((1 : G) : G ⧸ K), (x : G ⧸ K)) := by
  refine isHeckeFunction_iff.2
    ⟨(PermutationHecke.finite_support_row h ((1 : G) : G ⧸ K)).subset fun q hq ↦ ?_,
      fun g k hk ↦ ⟨?_, by rw [QuotientGroup.mk_mul_of_mem _ hk]⟩⟩
  · rwa [Set.mem_ofPred_eq, QuotientGroup.out_eq'] at hq
  · -- `h (K, k g K) = h (k⁻¹ K, g K)` by `G`-invariance, and `k⁻¹ K = K`.
    rw [← inv_inv k, h.apply_one_mk_inv_mul, QuotientGroup.mk_eq_one_iff.2 (K.inv_mem hk)]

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
      right_inv h := HeckeAlgebraLevel.ext_mk fun x y ↦
        (levelFun_mk _ x y).trans (h.apply_one_mk_inv_mul x y) }
    fun f f' ↦ HeckeAlgebraLevel.ext_mk (levelFun_mul f f')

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
    (toLevelAlgEquiv K A f : (G ⧸ K) × (G ⧸ K) → A) ((x : G ⧸ K), (y : G ⧸ K)) = f (x⁻¹ * y) :=
  levelFun_mk f x y

/-- The Hecke function of a kernel `h` is `x ↦ h (K, x K)`. -/
@[simp]
theorem toLevelAlgEquiv_symm_apply (h : HeckeAlgebraLevel G K A) (x : G) :
    (toLevelAlgEquiv K A).symm h x =
      (h : (G ⧸ K) × (G ⧸ K) → A) (((1 : G) : G ⧸ K), (x : G ⧸ K)) :=
  (rfl)

open PermutationHecke in
/-- A Hecke function acts by right convolution on the coset permutation representation.
Transposing the level kernel makes this an isomorphism to the opposite endomorphism algebra. -/
noncomputable def toRightConvolutionAlgEquiv :
    K.HeckeFunctionAlgebra A ≃ₐ[A]
      ((Representation.ofMulAction A G (G ⧸ K)).IntertwiningMap
        (Representation.ofMulAction A G (G ⧸ K)))ᵐᵒᵖ :=
  (toLevelAlgEquiv K A).trans <|
    (transposeAlgEquiv G (G ⧸ K) A).trans <|
      AlgEquiv.op (toIntertwiningMapAlgEquiv G (G ⧸ K) A)

open PermutationHecke in
private theorem unop_toRightConvolutionAlgEquiv (f : K.HeckeFunctionAlgebra A) :
    (toRightConvolutionAlgEquiv f).unop =
      toIntertwiningMap G (G ⧸ K) A (transpose G (G ⧸ K) A (toLevelAlgEquiv K A f)) := by
  simp [toRightConvolutionAlgEquiv]

open PermutationHecke in
/-- Right convolution in coset-sum coordinates has kernel `(xK, yK) ↦ f (y⁻¹ * x)`. -/
theorem coeff_unop_toRightConvolutionAlgEquiv_apply (f : K.HeckeFunctionAlgebra A)
    (v : MonoidAlgebra A (G ⧸ K)) (x : G) :
    ((toRightConvolutionAlgEquiv f).unop v).coeff (x : G ⧸ K) =
      K.heckeConv (fun y : G ↦ v.coeff (y : G ⧸ K)) f x := by
  have hkernel (q : G ⧸ K) :
      (toLevelAlgEquiv K A f : (G ⧸ K) × (G ⧸ K) → A) (q, (x : G ⧸ K)) =
        f (q.out⁻¹ * x) := by
    conv_lhs => rw [← QuotientGroup.out_eq' q, toLevelAlgEquiv_apply_mk]
  rw [unop_toRightConvolutionAlgEquiv, coeff_toIntertwiningMap_apply, toEnd_apply, heckeConv_def]
  simp [hkernel, mul_comm]

open PermutationHecke in
/-- On the coset basis vector `c • yK`, right convolution by `f` has coefficient
`c * f (y⁻¹ * x)` at `xK`. -/
@[simp] theorem coeff_unop_toRightConvolutionAlgEquiv_apply_single
    (f : K.HeckeFunctionAlgebra A) (y x : G) (c : A) :
    ((toRightConvolutionAlgEquiv f).unop (MonoidAlgebra.single (y : G ⧸ K) c)).coeff
        (x : G ⧸ K) = c * f (y⁻¹ * x) := by
  rw [unop_toRightConvolutionAlgEquiv, coeff_toIntertwiningMap_apply,
    MonoidAlgebra.coeff_single, toEnd_single]
  simp

/-- Recover a Hecke function from its operator applied to the identity coset. -/
@[simp] theorem toRightConvolutionAlgEquiv_symm_apply
    (T : ((Representation.ofMulAction A G (G ⧸ K)).IntertwiningMap
      (Representation.ofMulAction A G (G ⧸ K)))ᵐᵒᵖ) (x : G) :
    toRightConvolutionAlgEquiv.symm T x =
      (T.unop (MonoidAlgebra.single ((1 : G) : G ⧸ K) 1)).coeff (x : G ⧸ K) := by
  obtain ⟨f, rfl⟩ := (toRightConvolutionAlgEquiv (K := K) (A := A)).surjective T
  rw [AlgEquiv.symm_apply_apply, coeff_unop_toRightConvolutionAlgEquiv_apply_single]
  simp

/-- **`[K g K]` corresponds to the indicator of `K g K`.** The isomorphism sends the indicator of
the double coset `K g K` to the basis element `[K g K]` of `H(G, K; A)`, the indicator of the
diagonal orbit of `(K, g K)`. -/
@[simp]
theorem toLevelAlgEquiv_indicator_doubleCoset (g : G) :
    toLevelAlgEquiv K A (indicatorDoubleCoset K A g) =
      ⟨_, PermutationHecke.indicator_orbit_mem (((1 : G) : G ⧸ K), (g : G ⧸ K))⟩ := by
  classical
  exact HeckeAlgebraLevel.ext_mk fun x y ↦ by
    simp only [toLevelAlgEquiv_apply_mk, coe_indicatorDoubleCoset, Set.indicator_apply,
      mk_mem_orbit_iff_inv_mul_mem_doubleCoset, Pi.one_apply]

/-- **Inversion is the transpose.** The isomorphism sends `f^ι`, `f^ι x = f x⁻¹`, to the transpose
of the kernel of `f`. -/
@[simp]
theorem toLevelAlgEquiv_compInv (f : K.HeckeFunctionAlgebra A) :
    toLevelAlgEquiv K A (compInv K A f) =
      PermutationHecke.transpose G (G ⧸ K) A (toLevelAlgEquiv K A f) :=
  HeckeAlgebraLevel.ext_mk fun x y ↦ by simp [PermutationHecke.transpose_apply]

section RightAction

variable {V : Type*} [AddCommGroup V] [Module A V] (ρ : Representation A G V)

/-- **Hecke operators are the right action of the Hecke algebra of level `K`.** On a
`K`-invariant vector `v`, the Hecke operator `T_f v = ∑_{gK ∈ G/K} f g • ρ g v` is
`v * h_{f^ι}`, the right action of the kernel of `f^ι x = f x⁻¹`. -/
theorem coe_rightAction_toLevelAlgEquiv_compInv (f : K.HeckeFunctionAlgebra A)
    (v : Representation.invariants (ρ.comp K.subtype)) :
    (HeckeAlgebraLevel.rightAction ρ
        (MulOpposite.op (toLevelAlgEquiv K A (compInv K A f))) v : V) =
      ρ.heckeOp K f v := by
  -- The column of the kernel of `f^ι` at the coset `K` is `q ↦ f q.out`.
  have hcol (q : G ⧸ K) : PermutationHecke.column
      (toLevelAlgEquiv K A (compInv K A f)) ((1 : G) : G ⧸ K) q = f q.out := by
    induction q using QuotientGroup.induction_on with | H x => ?_
    simp [PermutationHecke.column_apply, PermutationHecke.transpose_apply]
  rw [HeckeAlgebraLevel.coe_rightAction_apply, Representation.heckeOp_def,
    finsum_eq_sum_of_support_subset _ (s := (PermutationHecke.column
      (toLevelAlgEquiv K A (compInv K A f)) ((1 : G) : G ⧸ K)).support)
      fun q hq ↦ Finsupp.mem_support_iff.2 ((hcol q).symm ▸ left_ne_zero_of_smul hq)]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [hcol]

end RightAction

end Subgroup.HeckeFunctionAlgebra
