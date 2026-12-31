/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Product.Basic
public import TauCeti.Topology.Algebra.Group.LowerCentralSeries.MaximalProP
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Naturality
import TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.MaximalNilpotentQuotient
import TauCeti.Topology.Algebra.ContinuousMulEquiv
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Product

/-!
# Cup products of characters read in the maximal nilpotent quotients

Let `G` be a topological group, let `M`, `A` and `P` be topological abelian groups on which
everything acts trivially, and let `μ : M →+ A →+ P` be a continuous pairing. For `n ≥ 2` let
`G^n = G ⧸ γ_n` be the maximal quotient of `G` of nilpotency class at most `n`
(`TauCeti.maximalNilpotentQuotient`), and `G^n(p)` its maximal pro-`p` quotient. A character of
`G^n` (a class of `H¹(G^n, M)`) inflates to a character of `G`, and this file proves that, when `P`
is T₁ (for a topological group, equivalently Hausdorff), the explicit `(1,1)` cup product of two
characters of `G^n` vanishes in `H²(G^n, P)` if and only if the cup product of their inflations
vanishes in `H²(G, P)`
(`TauCeti.ContCohomology.explicitCup11_explicitMap1_maximalNilpotentQuotient_eq_zero_iff`). The
same holds for `G^n(p)` when `M`, `A` and `P` are profinite and pro-`p`, for instance finite
abelian `p`-groups or `ℤ_[p]` (in the namespace `TauCeti.ContCohomology`,
`explicitCup11_explicitMap1_maximalProPQuotient_maximalNilpotentQuotient_eq_zero_iff`). So the
vanishing of a cup product of characters with values in `ℤ/m`, or `ℤ/p^k` or `ℤ_[p]` in the
pro-`p` case, can be read in the two-step nilpotent quotients `G^2` and `G^2(p)` instead of `G`.
For an absolute Galois group `G_K`, these are the Galois groups of the maximal two-step nilpotent
extension of `K` and of its maximal pro-`p` subextension.

Both are instances of the comparison for classes inflated from a nilpotent quotient
(`TauCeti.ContCohomology.explicitMap2_comp_maximalNilpotentQuotient_eq_zero_iff` and its pro-`p`
counterpart). Two characters `a`, `b` of `G^n` with values in `M` and `A` form a continuous
homomorphism `ρ = (a, b)` to the abelian group `M × A`, and by naturality of the cup product
(`TauCeti.ContCohomology.explicitMap2_explicitCup11`) the cup product of `a` and `b` is the
inflation along `ρ` of the cup product of the two coordinate characters of `M × A`.

## Main results

* `TauCeti.ContCohomology.explicitCup11_explicitMap1_maximalNilpotentQuotient_eq_zero_iff`: for
  `n ≥ 2` and T₁ (equivalently Hausdorff) `P`, the cup product of two characters of `G^n`
  vanishes exactly when the cup product of their inflations to `G` vanishes.
* `explicitCup11_explicitMap1_maximalProPQuotient_maximalNilpotentQuotient_eq_zero_iff`, in the
  namespace `TauCeti.ContCohomology`: the same for `G^n(p)` and profinite pro-`p` groups `M`, `A`
  and `P`.

## References

* P. Koymans and C. Pagano, *Two-step nilpotent extensions are not anabelian*, Math. Z. **306**
  (2024), art. 31, Theorem 1.4(b), whose proof uses this comparison without stating it.
-/

public section

namespace TauCeti.ContCohomology

open Multiplicative

universe uG uQ uM uA uP

/-! ### Cup products of characters as inflated classes -/

/-- The trivial action of `Multiplicative W` on an additive commutative group. -/
private abbrev trivialAction (W X : Type*) [AddCommGroup W] [AddCommGroup X] :
    DistribMulAction (Multiplicative W) X where
  smul _ z := z
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

attribute [local instance] trivialAction

private theorem trivialAction_smul {W X : Type*} [AddCommGroup W] [AddCommGroup X]
    (w : Multiplicative W) (z : X) : w • z = z :=
  rfl

private theorem continuousSMul_trivialAction (W X : Type*) [AddCommGroup W] [TopologicalSpace W]
    [AddCommGroup X] [TopologicalSpace X] : ContinuousSMul (Multiplicative W) X :=
  ⟨continuous_snd⟩

attribute [local instance] continuousSMul_trivialAction

section Coordinates

variable {G : Type uG} [Group G] [TopologicalSpace G] [ContinuousMul G]
  {Q : Type uQ} [Group Q] [TopologicalSpace Q] [ContinuousMul Q]
  {M : Type uM} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M] [DistribMulAction Q M] [ContinuousSMul Q M]
  {A : Type uA} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [DistribMulAction G A] [ContinuousSMul G A] [DistribMulAction Q A] [ContinuousSMul Q A]
  {P : Type uP} [AddCommGroup P] [TopologicalSpace P] [IsTopologicalAddGroup P]
    [DistribMulAction G P] [ContinuousSMul G P] [DistribMulAction Q P] [ContinuousSMul Q P]
  (μ : M →+ A →+ P) (hμ : Continuous fun p : M × A ↦ μ p.1 p.2)
  (htGM : ∀ (g : G) (m : M), g • m = m) (htGA : ∀ (g : G) (x : A), g • x = x)
  (htGP : ∀ (g : G) (z : P), g • z = z)
  (htQM : ∀ (q : Q) (m : M), q • m = m) (htQA : ∀ (q : Q) (x : A), q • x = x)
  (htQP : ∀ (q : Q) (z : P), q • z = z)

/-- **The cup product of two characters is inflated from `M × A`.** For trivial actions, the cup
product of two characters of `Q` with values in `M` and `A` is the pullback, along the continuous
homomorphism `ρ : Q → M × A` they form, of a class `c` of `M × A`, namely the cup product of the two
coordinates; and the cup product of their inflations along `f : G → Q` is the pullback of `c` along
`ρ ∘ f`. -/
private theorem exists_explicitMap2_eq_explicitCup11 (f : G →ₜ* Q) (x : H1 Q M) (y : H1 Q A) :
    ∃ (ρ : Q →ₜ* Multiplicative (M × A)) (c : H2 (Multiplicative (M × A)) P),
      explicitMap2 _ P G P (ρ.comp f) (.id P) continuous_id
          (fun g z ↦ by simp [trivialAction_smul, htGP]) c =
        explicitCup11 G M A P μ hμ (fun g m x ↦ by rw [htGM, htGA, htGP])
          (explicitMap1 Q M G M f (.id M) continuous_id (fun g m ↦ by simp [htQM, htGM]) x)
          (explicitMap1 Q A G A f (.id A) continuous_id (fun g x ↦ by simp [htQA, htGA]) y) ∧
      explicitMap2 _ P Q P ρ (.id P) continuous_id
          (fun q z ↦ by simp [trivialAction_smul, htQP]) c =
        explicitCup11 Q M A P μ hμ (fun q m x ↦ by rw [htQM, htQA, htQP]) x y := by
  induction x using QuotientAddGroup.induction_on with
  | _ a =>
  induction y using QuotientAddGroup.induction_on with
  | _ b =>
  let ρ : Q →ₜ* Multiplicative (M × A) :=
    ⟨MonoidHom.mk' (fun q ↦ ofAdd ((a : Q → M) q, (b : Q → A) q)) fun q r ↦ by
      rw [map_mul_of_smul_eq_self_of_mem_Z1 a.property (htQM q),
        map_mul_of_smul_eq_self_of_mem_Z1 b.property (htQA q), ← ofAdd_add, Prod.mk_add_mk],
      continuous_ofAdd.comp ((mem_Z1_iff.1 a.property).1.prodMk (mem_Z1_iff.1 b.property).1)⟩
  -- The two coordinate characters of `M × A`, and their cup product.
  let a₀ : Z1 (Multiplicative (M × A)) M :=
    ⟨fun w ↦ (toAdd w).1, mem_Z1_iff.2 ⟨continuous_fst.comp continuous_toAdd,
      fun _ _ ↦ add_comm _ _⟩⟩
  let b₀ : Z1 (Multiplicative (M × A)) A :=
    ⟨fun w ↦ (toAdd w).2, mem_Z1_iff.2 ⟨continuous_snd.comp continuous_toAdd,
      fun _ _ ↦ add_comm _ _⟩⟩
  have hc : explicitMap2 _ P Q P ρ (.id P) continuous_id
      (fun q z ↦ by simp [trivialAction_smul, htQP])
      (explicitCup11 _ M A P μ hμ (fun _ _ _ ↦ rfl) (a₀ : H1 _ M) (b₀ : H1 _ A)) =
      explicitCup11 Q M A P μ hμ (fun q m x ↦ by rw [htQM, htQA, htQP]) (a : H1 Q M)
        (b : H1 Q A) := by
    rw [explicitMap2_explicitCup11 _ M A P μ hμ (fun _ _ _ ↦ rfl) Q M A P μ hμ
      (fun q m x ↦ by rw [htQM, htQA, htQP]) ρ (.id M) (.id A) (.id P) continuous_id continuous_id
      continuous_id (fun q m ↦ by simp [trivialAction_smul, htQM])
      (fun q x ↦ by simp [trivialAction_smul, htQA])
      (fun q z ↦ by simp [trivialAction_smul, htQP]) (fun _ _ ↦ rfl), explicitMap1_mk,
      explicitMap1_mk]
    congr 3 <;> ext q <;> exact cocyclesMap1_apply _ _ _ _ ρ _ continuous_id _ _ q
  refine ⟨ρ, _, ?_, hc⟩
  rw [← explicitMap2_explicitCup11 Q M A P μ hμ (fun q m x ↦ by rw [htQM, htQA, htQP]) G M A P μ
    hμ (fun g m x ↦ by rw [htGM, htGA, htGP]) f (.id M) (.id A) (.id P) continuous_id
    continuous_id continuous_id _ _ (fun g z ↦ by simp [htQP, htGP]) (fun _ _ ↦ rfl), ← hc]
  exact DFunLike.congr_fun (explicitMap2_comp _ P Q P ρ (.id P) continuous_id
    (fun q z ↦ by simp [trivialAction_smul, htQP]) G P f (.id P) continuous_id
    (fun g z ↦ by simp [htQP, htGP])) _

end Coordinates

/-! ### The maximal nilpotent quotients -/

section MaximalNilpotentQuotient

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {n : ℕ}
  {M : Type uM} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  {A : Type uA} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  {P : Type uP} [AddCommGroup P] [TopologicalSpace P] [IsTopologicalAddGroup P]
  (μ : M →+ A →+ P) (hμ : Continuous fun p : M × A ↦ μ p.1 p.2)

section Nilpotent

variable [DistribMulAction G M] [ContinuousSMul G M] [DistribMulAction G A] [ContinuousSMul G A]
  [DistribMulAction G P] [ContinuousSMul G P]
  [DistribMulAction (maximalNilpotentQuotient n G) M]
    [ContinuousSMul (maximalNilpotentQuotient n G) M]
  [DistribMulAction (maximalNilpotentQuotient n G) A]
    [ContinuousSMul (maximalNilpotentQuotient n G) A]
  [DistribMulAction (maximalNilpotentQuotient n G) P]
    [ContinuousSMul (maximalNilpotentQuotient n G) P]
  (htGM : ∀ (g : G) (m : M), g • m = m) (htGA : ∀ (g : G) (x : A), g • x = x)
  (htGP : ∀ (g : G) (z : P), g • z = z)
  (htQM : ∀ (q : maximalNilpotentQuotient n G) (m : M), q • m = m)
  (htQA : ∀ (q : maximalNilpotentQuotient n G) (x : A), q • x = x)
  (htQP : ∀ (q : maximalNilpotentQuotient n G) (z : P), q • z = z)

include htGA htGP htQM htQA htQP in
/-- **Cup products of characters can be read in the maximal quotient of class `n ≥ 2`.** For
trivial actions on coefficient groups `M`, `A`, `P` with `P` T₁ (for a topological group,
equivalently Hausdorff), and a continuous pairing `μ : M →+ A →+ P`, the explicit cup product
of two classes of `H¹(G^n, M)` and `H¹(G^n, A)` vanishes in `H²(G^n, P)` if and only if the cup
product of their inflations to `G` vanishes in `H²(G, P)`, where `G^n = G ⧸ γ_n` is the maximal
quotient of class at most `n`. -/
theorem explicitCup11_explicitMap1_maximalNilpotentQuotient_eq_zero_iff [T1Space P] (hn : 2 ≤ n)
    (x : H1 (maximalNilpotentQuotient n G) M) (y : H1 (maximalNilpotentQuotient n G) A) :
    explicitCup11 G M A P μ hμ (fun g m x ↦ by rw [htGM, htGA, htGP])
        (explicitMap1 _ M G M
          ⟨maximalNilpotentQuotient.mk n G, maximalNilpotentQuotient.continuous_mk n G⟩
          (.id M) continuous_id (fun g m ↦ by simp [htQM, htGM]) x)
        (explicitMap1 _ A G A
          ⟨maximalNilpotentQuotient.mk n G, maximalNilpotentQuotient.continuous_mk n G⟩
          (.id A) continuous_id (fun g x ↦ by simp [htQA, htGA]) y) = 0 ↔
      explicitCup11 (maximalNilpotentQuotient n G) M A P μ hμ
        (fun q m x ↦ by rw [htQM, htQA, htQP]) x y = 0 := by
  obtain ⟨ρ, c, hG, hQ⟩ := exists_explicitMap2_eq_explicitCup11 μ hμ htGM htGA htGP htQM htQA htQP
    ⟨maximalNilpotentQuotient.mk n G, maximalNilpotentQuotient.continuous_mk n G⟩ x y
  rw [← hG, ← hQ]
  exact explicitMap2_comp_maximalNilpotentQuotient_eq_zero_iff
    (CommGroup.nilpotencyClass_le_one.trans_lt hn) trivialAction_smul htGP htQP ρ c

end Nilpotent

section ProP

variable {p : ℕ}
  [DistribMulAction G M] [ContinuousSMul G M] [DistribMulAction G A] [ContinuousSMul G A]
  [DistribMulAction G P] [ContinuousSMul G P]
  [DistribMulAction (maximalProPQuotient p (maximalNilpotentQuotient n G)) M]
    [ContinuousSMul (maximalProPQuotient p (maximalNilpotentQuotient n G)) M]
  [DistribMulAction (maximalProPQuotient p (maximalNilpotentQuotient n G)) A]
    [ContinuousSMul (maximalProPQuotient p (maximalNilpotentQuotient n G)) A]
  [DistribMulAction (maximalProPQuotient p (maximalNilpotentQuotient n G)) P]
    [ContinuousSMul (maximalProPQuotient p (maximalNilpotentQuotient n G)) P]
  (htGM : ∀ (g : G) (m : M), g • m = m) (htGA : ∀ (g : G) (x : A), g • x = x)
  (htGP : ∀ (g : G) (z : P), g • z = z)
  (htQM : ∀ (q : maximalProPQuotient p (maximalNilpotentQuotient n G)) (m : M), q • m = m)
  (htQA : ∀ (q : maximalProPQuotient p (maximalNilpotentQuotient n G)) (x : A), q • x = x)
  (htQP : ∀ (q : maximalProPQuotient p (maximalNilpotentQuotient n G)) (z : P), q • z = z)

include htGA htGP htQM htQA htQP in
/-- **Cup products of characters can be read in the maximal pro-`p` quotient of class `n ≥ 2`.**
For trivial actions on profinite pro-`p` abelian groups `M`, `A`, `P` and a continuous pairing
`μ : M →+ A →+ P`, the explicit cup product of two classes of `H¹(G^n(p), M)` and `H¹(G^n(p), A)`
vanishes in `H²(G^n(p), P)` if and only if the cup product of their inflations to `G` vanishes in
`H²(G, P)`, where `G^n(p)` is the maximal pro-`p` quotient of the maximal quotient `G ⧸ γ_n` of
class at most `n`. For `n = 2` and `M = A = P = ℤ/p^k` (or `ℤ_[p]`) this compares cup products of
characters of `G` and of `G^2(p)`. -/
theorem explicitCup11_explicitMap1_maximalProPQuotient_maximalNilpotentQuotient_eq_zero_iff
    [CompactSpace M] [TotallyDisconnectedSpace M] [CompactSpace A] [TotallyDisconnectedSpace A]
    [CompactSpace P] [TotallyDisconnectedSpace P] (hM : IsProP p (Multiplicative M))
    (hA : IsProP p (Multiplicative A)) (hP : IsProP p (Multiplicative P)) (hn : 2 ≤ n)
    (x : H1 (maximalProPQuotient p (maximalNilpotentQuotient n G)) M)
    (y : H1 (maximalProPQuotient p (maximalNilpotentQuotient n G)) A) :
    explicitCup11 G M A P μ hμ (fun g m x ↦ by rw [htGM, htGA, htGP])
        (explicitMap1 _ M G M
          ⟨(maximalProPQuotient.mk p _).comp (maximalNilpotentQuotient.mk n G),
            (maximalProPQuotient.continuous_mk p _).comp
              (maximalNilpotentQuotient.continuous_mk n G)⟩
          (.id M) continuous_id (fun g m ↦ by simp [htQM, htGM]) x)
        (explicitMap1 _ A G A
          ⟨(maximalProPQuotient.mk p _).comp (maximalNilpotentQuotient.mk n G),
            (maximalProPQuotient.continuous_mk p _).comp
              (maximalNilpotentQuotient.continuous_mk n G)⟩
          (.id A) continuous_id (fun g x ↦ by simp [htQA, htGA]) y) = 0 ↔
      explicitCup11 (maximalProPQuotient p (maximalNilpotentQuotient n G)) M A P μ hμ
        (fun q m x ↦ by rw [htQM, htQA, htQP]) x y = 0 := by
  obtain ⟨ρ, c, hG, hQ⟩ := exists_explicitMap2_eq_explicitCup11 μ hμ htGM htGA htGP htQM htQA htQP
    ⟨(maximalProPQuotient.mk p _).comp (maximalNilpotentQuotient.mk n G),
      (maximalProPQuotient.continuous_mk p _).comp (maximalNilpotentQuotient.continuous_mk n G)⟩ x y
  rw [← hG, ← hQ]
  exact explicitMap2_comp_maximalProPQuotient_maximalNilpotentQuotient_eq_zero_iff
    ((hM.prod hA).of_equiv (ContinuousMulEquiv.prodMultiplicative M A).symm) hP
    (CommGroup.nilpotencyClass_le_one.trans_lt hn) trivialAction_smul htGP htQP ρ c

end ProP

end MaximalNilpotentQuotient

end TauCeti.ContCohomology
