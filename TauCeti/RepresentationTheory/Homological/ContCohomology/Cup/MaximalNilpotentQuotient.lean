/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Heisenberg
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Naturality
public import TauCeti.Topology.Algebra.Group.LowerCentralSeries.MaximalProP
import TauCeti.Algebra.GroupAction.Trivial
import TauCeti.GroupTheory.GroupExtension.Of.Nilpotent
import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Bilinear
import TauCeti.LinearAlgebra.BilinearMap.IntLinear
import TauCeti.Topology.Algebra.ContinuousMulEquiv
import TauCeti.Topology.Algebra.Group.Heisenberg.Bilinear
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Extension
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

One direction is naturality of the cup product
(`TauCeti.ContCohomology.explicitMap2_explicitCup11`). For the other, a vanishing cup product on
`G` is witnessed by a Heisenberg cochain `h` (`TauCeti.ContCohomology.explicitCup11_eq_zero_iff`),
and for trivial actions the triple `(a, b, h)` of the two characters and the cochain is a continuous
homomorphism from `G` to the Heisenberg group of `μ`. That group is the Heisenberg group
`LinearMap.BilinMap.bilinearFactorSet` of the polarized form `((m, x), (m', x')) ↦ μ m x'` on
`M × A`; it is a central extension of an abelian group, hence of class at most `2`
(`TauCeti.FactorSet.top_lowerCentralSeries_extension_eq_bot`), and it is pro-`p` when `M`, `A` and
`P` are (`GroupExtension.isProP`). The homomorphism therefore factors through `G^n`, respectively
`G^n(p)`. For `G^n` it suffices that `P` is T₁: the two characters already factor, so on
`γ_n = closure (γ_n^alg)` the homomorphism takes values in the copy of `P`, where its kernel is
closed, and it kills the algebraic term `γ_n^alg` since its target has class at most `2`. For
`G^n(p)` this is the universal property. The third coordinate of the factorization is a Heisenberg
cochain for the two characters of the quotient.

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
* W. G. Dwyer, *Homology, Massey products and maps between groups*, J. Pure Appl. Algebra 6
  (1975), 177–190, for the lifting of a pair of characters with vanishing cup product to the
  Heisenberg group.
-/

public section

namespace TauCeti.ContCohomology

open Multiplicative FactorSet FactorSet.Extension LinearMap.BilinMap

universe uG uQ uM uA uP

-- The Heisenberg group is a twisted product for the trivial action of `M × A` on `P`.
attribute [local instance] trivialMulDistribMulAction

/-! ### Descent of vanishing cup products along a quotient map -/

section Descent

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

include htGA htGP htQM htQA htQP in
/-- **Descent of a vanishing cup product along a quotient map.** Let `f : G → Q` be a continuous
surjective homomorphism through which every continuous homomorphism from `G` to the Heisenberg
group of `μ` factors continuously, as soon as its `M × A`-coordinate is trivial on the kernel of
`f`. Then the cup product of two classes of `Q` vanishes as soon as the cup product of their
inflations to `G` does; the converse is naturality. -/
private theorem explicitCup11_explicitMap1_eq_zero_iff_of_forall_exists (f : G →ₜ* Q)
    (hfs : Function.Surjective f)
    (hfac : ∀ L : G →* μ.toIntLinearMap₂.polarizedForm.bilinearFactorSet.Extension, Continuous L →
      (∀ g, f g = 1 → (L g).right = 1) →
      ∃ L' : Q →* μ.toIntLinearMap₂.polarizedForm.bilinearFactorSet.Extension, Continuous L' ∧
        ∀ g, L' (f g) = L g)
    (x : H1 Q M) (y : H1 Q A) :
    explicitCup11 G M A P μ hμ (fun g m x ↦ by rw [htGM, htGA, htGP])
        (explicitMap1 Q M G M f (.id M) continuous_id (fun g m ↦ by simp [htQM, htGM]) x)
        (explicitMap1 Q A G A f (.id A) continuous_id (fun g x ↦ by simp [htQA, htGA]) y) = 0 ↔
      explicitCup11 Q M A P μ hμ (fun q m x ↦ by rw [htQM, htQA, htQP]) x y = 0 := by
  refine ⟨fun hG ↦ ?_, fun hQ ↦ ?_⟩
  · induction x using QuotientAddGroup.induction_on with
    | _ a =>
    induction y using QuotientAddGroup.induction_on with
    | _ b =>
    rw [explicitMap1_mk, explicitMap1_mk, explicitCup11_eq_zero_iff] at hG
    obtain ⟨h, hh⟩ := hG
    rw [explicitCup11_eq_zero_iff]
    have ha (q q' : Q) : (a : Q → M) (q * q') = (a : Q → M) q + (a : Q → M) q' :=
      map_mul_of_smul_eq_self_of_mem_Z1 a.property (htQM q) q'
    have hb (q q' : Q) : (b : Q → A) (q * q') = (b : Q → A) q + (b : Q → A) q' :=
      map_mul_of_smul_eq_self_of_mem_Z1 b.property (htQA q) q'
    have hh' (g g' : G) :
        h (g * g') = h g + h g' + μ ((a : Q → M) (f g)) ((b : Q → A) (f g')) := by
      simpa only [cocyclesMap1_apply, AddMonoidHom.id_apply] using
        hh.apply_mul_of_smul_eq_self htGA htGP g g'
    -- The triple `(a ∘ f, b ∘ f, h)` is a continuous homomorphism from `G` to the Heisenberg group.
    let L : G →* μ.toIntLinearMap₂.polarizedForm.bilinearFactorSet.Extension :=
      MonoidHom.mk' (fun g ↦ ⟨ofAdd (h g), ofAdd ((a : Q → M) (f g), (b : Q → A) (f g))⟩)
        fun g g' ↦ by
          refine Extension.ext (toAdd.injective ?_) (toAdd.injective ?_)
          · rw [HeisenbergGroup.Bilinear.bilinearExtension_toAdd_mul_left]
            simp only [toAdd_ofAdd, LinearMap.polarizedForm_apply,
              AddMonoidHom.toIntLinearMap₂_apply, hh']
          · simp only [mul_right, toAdd_mul, toAdd_ofAdd, map_mul, ha, hb, Prod.mk_add_mk]
    have hL : Continuous L := by
      refine isInducing_leftRight.continuous_iff.2 ?_
      simp only [Function.comp_def, L, MonoidHom.mk'_apply]
      exact (continuous_ofAdd.comp hh.continuous).prodMk (continuous_ofAdd.comp
        (((mem_Z1_iff.1 a.property).1.comp f.continuous).prodMk
          ((mem_Z1_iff.1 b.property).1.comp f.continuous)))
    have ha1 : (a : Q → M) 1 = 0 := by simpa using ha 1 1
    have hb1 : (b : Q → A) 1 = 0 := by simpa using hb 1 1
    -- Its factorization through `Q` has coordinates `(a, b, h')`, and `h'` is the Heisenberg
    -- cochain on `Q`.
    obtain ⟨L', hL', hL'f⟩ := hfac L hL fun g hg ↦ by
      simp only [L, MonoidHom.mk'_apply, hg, ha1, hb1, Prod.mk_zero_zero, ofAdd_zero]
    have hright (q : Q) : toAdd (L' q).right = ((a : Q → M) q, (b : Q → A) q) := by
      obtain ⟨g, rfl⟩ := hfs q
      simp only [hL'f, L, MonoidHom.mk'_apply, toAdd_ofAdd]
    refine ⟨fun q ↦ toAdd (L' q).left,
      continuous_toAdd.comp (continuous_left.comp hL'), fun q q' ↦ ?_⟩
    rw [map_mul, HeisenbergGroup.Bilinear.bilinearExtension_toAdd_mul_left, hright, hright,
      LinearMap.polarizedForm_apply, AddMonoidHom.toIntLinearMap₂_apply, htQP, htQA]
  · rw [← explicitMap2_explicitCup11 Q M A P μ hμ (fun q m x ↦ by rw [htQM, htQA, htQP]) G M A P μ
      hμ (fun g m x ↦ by rw [htGM, htGA, htGP]) f (.id M) (.id A) (.id P) continuous_id
      continuous_id continuous_id _ _ (fun g z ↦ by simp [htQP, htGP]) (fun _ _ ↦ rfl), hQ,
      map_zero]

end Descent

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
  refine explicitCup11_explicitMap1_eq_zero_iff_of_forall_exists μ hμ htGM htGA htGP htQM htQA htQP
    _ (maximalNilpotentQuotient.mk_surjective n G) (fun L hL hLr ↦ ?_) x y
  -- On `γ_n` the homomorphism `L` takes values in the copy of `P`, which is closed, and it kills
  -- the algebraic lower central term, since the Heisenberg group has class at most `2`.
  let N : Subgroup G := closedLowerCentralSeries G n ⊓ L.ker
  have hN : IsClosed (N : Set G) := by
    have hNeq : (N : Set G) =
        (closedLowerCentralSeries G n : Set G) ∩ (fun g ↦ toAdd (L g).left) ⁻¹' {0} := by
      ext g
      simp only [N, Subgroup.coe_inf, Set.mem_inter_iff, SetLike.mem_coe, MonoidHom.mem_ker,
        Set.mem_preimage, Set.mem_singleton_iff, and_congr_right_iff]
      refine fun hg ↦ ⟨fun h1 ↦ by rw [h1, one_left, toAdd_one], fun h0 ↦
        Extension.ext (toAdd.injective h0) (hLr g ((QuotientGroup.eq_one_iff g).2 hg))⟩
    rw [hNeq]
    exact (isClosed_closedLowerCentralSeries n).inter
      (isClosed_singleton.preimage (continuous_toAdd.comp (continuous_left.comp hL)))
  have hker : (⊤ : Subgroup G).lowerCentralSeries n ≤ L.ker := by
    rw [← Subgroup.map_eq_bot_iff, Subgroup.map_lowerCentralSeries, ← le_bot_iff,
      ← top_lowerCentralSeries_extension_eq_bot _ trivialMulDistribMulAction_smul hn]
    exact Subgroup.lowerCentralSeries_mono n le_top
  have hle : closedLowerCentralSeries G n ≤ L.ker :=
    ((closedLowerCentralSeries_le_iff hN).2 (le_inf
      (closedLowerCentralSeries_eq_topologicalClosure (G := G) n ▸
        Subgroup.le_topologicalClosure _) hker)).trans inf_le_right
  exact ⟨QuotientGroup.lift _ L hle,
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 hL, fun _ ↦ rfl⟩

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
  -- The Heisenberg group of `μ` is a profinite pro-`p` group of class at most `2`.
  have hB : Continuous fun w : (M × A) × (M × A) ↦ μ.toIntLinearMap₂.polarizedForm w.1 w.2 := by
    simp only [LinearMap.polarizedForm_apply, AddMonoidHom.toIntLinearMap₂_apply]
    exact hμ.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))
  have := isTopologicalGroup_extension_bilinearFactorSet hB
  have hheis : IsProP p μ.toIntLinearMap₂.polarizedForm.bilinearFactorSet.Extension :=
    (groupExtension μ.toIntLinearMap₂.polarizedForm.bilinearFactorSet).isProP
      (by simpa only [groupExtension_inl] using FactorSet.continuous_inl _)
      (by simpa only [groupExtension_rightHom] using isOpenMap_rightHom _) hP
      ((hM.prod hA).of_equiv (ContinuousMulEquiv.prodMultiplicative M A).symm)
  refine explicitCup11_explicitMap1_eq_zero_iff_of_forall_exists μ hμ htGM htGA htGP htQM htQA
    htQP _ ((maximalProPQuotient.mk_surjective p _).comp
      (maximalNilpotentQuotient.mk_surjective n G)) (fun L hL _ ↦ ?_) x y
  obtain ⟨L', ⟨hL', hL'f⟩, -⟩ :=
    existsUnique_continuousMonoidHom_maximalProPQuotient_maximalNilpotentQuotient hheis
      (top_lowerCentralSeries_extension_eq_bot _ trivialMulDistribMulAction_smul hn) L hL
  exact ⟨L', hL', hL'f⟩

end ProP

end MaximalNilpotentQuotient

end TauCeti.ContCohomology
