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
import TauCeti.Topology.Algebra.GroupExtension.FactorSet

/-!
# Cup products of characters read in the maximal nilpotent quotients

Let `G` be a topological group, let `M`, `A` and `P` be topological abelian groups on which
everything acts trivially, and let `μ : M →+ A →+ P` be a continuous pairing. For `n ≥ 2` let
`G^n = G ⧸ γ_n` be the maximal quotient of `G` of nilpotency class at most `n`
(`TauCeti.maximalNilpotentQuotient`), and `G^n(p)` its maximal pro-`p` quotient. A character of
`G^n` (a class of `H¹(G^n, M)`) inflates to a character of `G`, and this file proves that the
explicit `(1,1)` cup product of two characters of `G^n` vanishes in `H²(G^n, P)` if and only if
the cup product of their inflations vanishes in `H²(G, P)`
(`TauCeti.ContCohomology.explicitCup11_explicitMap1_maximalNilpotentQuotient_eq_zero_iff`); the
same holds for `G^n(p)` when `M`, `A` and `P` are finite discrete `p`-groups
(`TauCeti.ContCohomology.explicitCup11_explicitMap1_maximalProPQuotient_eq_zero_iff`). So the
vanishing of a cup product of characters with values in `ℤ/n`, or `ℤ/p^k` in the pro-`p` case,
can be read in the two-step nilpotent quotients `G^2` and `G^2(p)` instead of `G`. For an absolute
Galois group `G_K`, these are the Galois groups of the maximal two-step nilpotent extension of `K`
and of its maximal pro-`p` subextension.

One direction is naturality of the cup product
(`TauCeti.ContCohomology.explicitMap2_explicitCup11`). For the other, a vanishing cup product on
`G` is witnessed by a Heisenberg cochain `h` (`TauCeti.ContCohomology.explicitCup11_eq_zero_iff`),
and for trivial actions the triple `(a, b, h)` of the two characters and the cochain is a continuous
homomorphism from `G` to the Heisenberg group of `μ`. That group is the twisted product
`TauCeti.FactorSet.Extension` of `M × A` by `P` for the bimultiplicative factor set
`((m, x), (m', x')) ↦ μ m x'`; it is a central extension of an abelian group, hence of class at
most `2`, and it is a finite `p`-group when `M`, `A` and `P` are. The homomorphism therefore
factors through `G^n`, respectively `G^n(p)`, by their universal properties, and the third
coordinate of the factorization is a Heisenberg cochain for the two characters of the quotient.

## Main results

* `TauCeti.ContCohomology.explicitCup11_explicitMap1_maximalNilpotentQuotient_eq_zero_iff`: for
  `n ≥ 2` and Hausdorff coefficients, the cup product of two characters of `G^n` vanishes exactly
  when the cup product of their inflations to `G` vanishes.
* `TauCeti.ContCohomology.explicitCup11_explicitMap1_maximalProPQuotient_eq_zero_iff`: the same
  for `G^n(p)` and finite discrete `p`-groups `M`, `A` and `P`.

## References

* P. Koymans and C. Pagano, *Two-step nilpotent extensions are not anabelian*, Math. Z. **306**
  (2024), art. 31, Theorem 1.4(b), whose proof uses this comparison without stating it.
* W. G. Dwyer, *Homology, Massey products and maps between groups*, J. Pure Appl. Algebra 6
  (1975), 177–190, for the lifting of a pair of characters with vanishing cup product to the
  Heisenberg group.
-/

public section

namespace TauCeti.ContCohomology

open Multiplicative FactorSet FactorSet.Extension

universe uG uQ uM uA uP

-- The Heisenberg group is a twisted product for the trivial action of `M × A` on `P`.
attribute [local instance] trivialMulDistribMulAction

/-! ### The Heisenberg group of a pairing -/

section HeisenbergGroup

variable {M : Type uM} [AddCommGroup M] {A : Type uA} [AddCommGroup A]
  {P : Type uP} [AddCommGroup P] (μ : M →+ A →+ P)

/-- The bimultiplicative map `((m, x), (m', x')) ↦ μ m x'` on `M × A`, written multiplicatively. -/
private def heisenbergPairing :
    Multiplicative (M × A) →* Multiplicative (M × A) →* Multiplicative P where
  toFun u :=
    { toFun v := ofAdd (μ (toAdd u).1 (toAdd v).2)
      map_one' := by simp
      map_mul' x y := by simp [← ofAdd_add] }
  map_one' := by ext; simp
  map_mul' x y := by ext; simp [← ofAdd_add]

/-- The factor set of the Heisenberg group of `μ`, for the trivial action of `M × A` on `P`. -/
private def heisenbergFactorSet : FactorSet (Multiplicative (M × A)) (Multiplicative P) :=
  ofBimultiplicative (heisenbergPairing μ) fun _ _ ↦ rfl

private theorem heisenbergFactorSet_apply (u v : Multiplicative (M × A)) :
    heisenbergFactorSet μ (u, v) = ofAdd (μ (toAdd u).1 (toAdd v).2) :=
  ofBimultiplicative_apply _ _ _

/-- The **Heisenberg group** of `μ`: the set `P × (M × A)` with
`(z, m, x) * (z', m', x') = (z + z' + μ m x', m + m', x + x')`, as a twisted product. -/
private abbrev Heis : Type _ := (heisenbergFactorSet μ).Extension

/-- The Heisenberg group of a pairing has class at most `n` for every `n ≥ 2`: it is a central
extension of the commutative group `M × A`. -/
private theorem lowerCentralSeries_heis_eq_bot {n : ℕ} (hn : 2 ≤ n) :
    (⊤ : Subgroup (Heis μ)).lowerCentralSeries n = ⊥ := by
  have h2 : (⊤ : Subgroup (Heis μ)).lowerCentralSeries 2 = ⊥ := by
    refine Subgroup.lowerCentralSeries_succ_eq_bot (H := (⊤ : Subgroup (Heis μ))) (n := 1) ?_
    rw [Subgroup.top_lowerCentralSeries_one, _root_.commutator_def]
    refine (Subgroup.commutator_le.2 fun x _ y _ ↦ ?_).trans
      ((range_inl_le_center_iff _).2 fun _ _ ↦ rfl)
    rw [commutatorElement_eq_inl _ (fun _ _ ↦ rfl)]
    exact MonoidHom.mem_range.2 ⟨_, rfl⟩
  exact le_bot_iff.1 (h2 ▸ Subgroup.lowerCentralSeries_antitone ⊤ hn)

/-- The Heisenberg group of a pairing of `p`-groups is a `p`-group: it is an extension of the
`p`-group `M × A` by the `p`-group `P`. -/
private theorem isPGroup_heis {p : ℕ} (hM : IsAddPGroup p M) (hA : IsAddPGroup p A)
    (hP : IsAddPGroup p P) : IsPGroup p (Heis μ) := by
  have hB : IsPGroup p (Multiplicative (M × A)) := fun u ↦ by
    obtain ⟨i, hi⟩ := hM (toAdd u).1
    obtain ⟨j, hj⟩ := hA (toAdd u).2
    refine ⟨i + j, toAdd.injective (Prod.ext ?_ ?_)⟩
    · rw [toAdd_pow, toAdd_one, Prod.smul_fst, pow_add, mul_nsmul, hi, nsmul_zero,
        Prod.fst_zero]
    · rw [toAdd_pow, toAdd_one, Prod.smul_snd, pow_add, mul_comm, mul_nsmul, hj, nsmul_zero,
        Prod.snd_zero]
  have hP' : IsPGroup p (Multiplicative P) := fun z ↦ by
    obtain ⟨k, hk⟩ := hP (toAdd z)
    exact ⟨k, toAdd.injective (by rw [toAdd_pow, hk, toAdd_one])⟩
  have hker : IsPGroup p (rightHom (heisenbergFactorSet μ)).ker := by
    rw [← range_inl_eq_ker_rightHom]
    exact hP'.of_surjective _ (inl (heisenbergFactorSet μ)).rangeRestrict_surjective
  have htop := (hB.to_subgroup ⊤).comap_of_ker_isPGroup _ hker
  rw [Subgroup.comap_top] at htop
  exact htop.of_equiv Subgroup.topEquiv

/-- The homomorphism to the Heisenberg group attached to a triple `(a, b, h)` satisfying the
additivity of `a` and `b` and the Heisenberg law for `h`. -/
private def toHeis {G : Type uG} [Group G] (a : G → M) (b : G → A) (h : G → P)
    (ha : ∀ g g', a (g * g') = a g + a g') (hb : ∀ g g', b (g * g') = b g + b g')
    (hh : ∀ g g', h (g * g') = h g + h g' + μ (a g) (b g')) : G →* Heis μ :=
  MonoidHom.mk' (fun g ↦ ⟨ofAdd (h g), ofAdd (a g, b g)⟩) fun g g' ↦ by
    refine Extension.ext ?_ ?_
    · rw [mul_left, trivialMulDistribMulAction_smul, heisenbergFactorSet_apply, hh, ofAdd_add,
        ofAdd_add, toAdd_ofAdd, toAdd_ofAdd]
    · rw [mul_right, ha, hb, ← ofAdd_add, Prod.mk_add_mk]

@[simp]
private theorem toHeis_left {G : Type uG} [Group G] (a : G → M) (b : G → A) (h : G → P)
    (ha : ∀ g g', a (g * g') = a g + a g') (hb : ∀ g g', b (g * g') = b g + b g')
    (hh : ∀ g g', h (g * g') = h g + h g' + μ (a g) (b g')) (g : G) :
    (toHeis μ a b h ha hb hh g).left = ofAdd (h g) :=
  rfl

@[simp]
private theorem toHeis_right {G : Type uG} [Group G] (a : G → M) (b : G → A) (h : G → P)
    (ha : ∀ g g', a (g * g') = a g + a g') (hb : ∀ g g', b (g * g') = b g + b g')
    (hh : ∀ g g', h (g * g') = h g + h g' + μ (a g) (b g')) (g : G) :
    (toHeis μ a b h ha hb hh g).right = ofAdd (a g, b g) :=
  rfl

/-- The `P`-coordinate of a homomorphism to the Heisenberg group obeys the Heisenberg law with
respect to its `M`- and `A`-coordinates. -/
private theorem toAdd_left_map_mul {Q : Type uQ} [Group Q] (L : Q →* Heis μ) (q q' : Q) :
    toAdd (L (q * q')).left =
      toAdd (L q).left + toAdd (L q').left + μ (toAdd (L q).right).1 (toAdd (L q').right).2 := by
  rw [map_mul, mul_left, trivialMulDistribMulAction_smul, toAdd_mul, toAdd_mul,
    heisenbergFactorSet_apply, toAdd_ofAdd]

end HeisenbergGroup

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
group of `μ` factors continuously. Then the cup product of two classes of `Q` vanishes as soon as
the cup product of their inflations to `G` does; the converse is naturality. -/
private theorem explicitCup11_explicitMap1_eq_zero_iff_of_forall_exists (f : G →ₜ* Q)
    (hfs : Function.Surjective f)
    (hfac : ∀ L : G →* Heis μ, Continuous L →
      ∃ L' : Q →* Heis μ, Continuous L' ∧ ∀ g, L' (f g) = L g)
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
    -- The triple `(a ∘ f, b ∘ f, h)` is a continuous homomorphism from `G` to the Heisenberg group.
    let L := toHeis μ (fun g ↦ (a : Q → M) (f g)) (fun g ↦ (b : Q → A) (f g)) h
      (fun g g' ↦ by simp only [map_mul, ha]) (fun g g' ↦ by simp only [map_mul, hb])
      (fun g g' ↦ by
        simpa only [cocyclesMap1_apply, AddMonoidHom.id_apply] using
          hh.apply_mul_of_smul_eq_self htGA htGP g g')
    have hL : Continuous L := by
      refine isInducing_leftRight.continuous_iff.2 ?_
      simp only [Function.comp_def, L, toHeis_left, toHeis_right]
      exact (continuous_ofAdd.comp hh.continuous).prodMk (continuous_ofAdd.comp
        (((mem_Z1_iff.1 a.property).1.comp f.continuous).prodMk
          ((mem_Z1_iff.1 b.property).1.comp f.continuous)))
    -- Its factorization through `Q` has coordinates `(a, b, h')`, and `h'` is the Heisenberg
    -- cochain on `Q`.
    obtain ⟨L', hL', hL'f⟩ := hfac L hL
    have hright (q : Q) : toAdd (L' q).right = ((a : Q → M) q, (b : Q → A) q) := by
      obtain ⟨g, rfl⟩ := hfs q
      simp only [hL'f, L, toHeis_right, toAdd_ofAdd]
    refine ⟨fun q ↦ toAdd (L' q).left,
      continuous_toAdd.comp (continuous_left.comp hL'), fun q q' ↦ ?_⟩
    rw [toAdd_left_map_mul, hright, hright, htQP, htQA]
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
trivial actions on Hausdorff coefficient groups `M`, `A`, `P` and a continuous pairing
`μ : M →+ A →+ P`, the explicit cup product of two classes of `H¹(G^n, M)` and `H¹(G^n, A)`
vanishes in `H²(G^n, P)` if and only if the cup product of their inflations to `G` vanishes in
`H²(G, P)`, where `G^n = G ⧸ γ_n` is the maximal quotient of class at most `n`. -/
theorem explicitCup11_explicitMap1_maximalNilpotentQuotient_eq_zero_iff [T2Space M] [T2Space A]
    [T2Space P] (hn : 2 ≤ n) (x : H1 (maximalNilpotentQuotient n G) M)
    (y : H1 (maximalNilpotentQuotient n G) A) :
    explicitCup11 G M A P μ hμ (fun g m x ↦ by rw [htGM, htGA, htGP])
        (explicitMap1 _ M G M
          ⟨maximalNilpotentQuotient.mk n G, maximalNilpotentQuotient.continuous_mk n G⟩
          (.id M) continuous_id (fun g m ↦ by simp [htQM, htGM]) x)
        (explicitMap1 _ A G A
          ⟨maximalNilpotentQuotient.mk n G, maximalNilpotentQuotient.continuous_mk n G⟩
          (.id A) continuous_id (fun g x ↦ by simp [htQA, htGA]) y) = 0 ↔
      explicitCup11 (maximalNilpotentQuotient n G) M A P μ hμ
        (fun q m x ↦ by rw [htQM, htQA, htQP]) x y = 0 := by
  -- The Heisenberg group carries the product topology of `P × (M × A)`, which is Hausdorff.
  have : T2Space (Multiplicative P) := ‹T2Space P›
  have : T2Space (Multiplicative (M × A)) := inferInstanceAs (T2Space (M × A))
  exact explicitCup11_explicitMap1_eq_zero_iff_of_forall_exists μ hμ htGM htGA htGP htQM htQA htQP
    _ (maximalNilpotentQuotient.mk_surjective n G)
    (fun L hL ↦ ⟨maximalNilpotentQuotient.lift (lowerCentralSeries_heis_eq_bot μ hn) L hL,
      maximalNilpotentQuotient.continuous_lift _ L hL,
      maximalNilpotentQuotient.lift_mk (lowerCentralSeries_heis_eq_bot μ hn) L hL⟩) x y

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
For trivial actions on finite discrete abelian `p`-groups `M`, `A`, `P` and a pairing
`μ : M →+ A →+ P`, the explicit cup product of two classes of `H¹(G^n(p), M)` and `H¹(G^n(p), A)`
vanishes in `H²(G^n(p), P)` if and only if the cup product of their inflations to `G` vanishes in
`H²(G, P)`, where `G^n(p)` is the maximal pro-`p` quotient of the maximal quotient `G ⧸ γ_n` of
class at most `n`. For `n = 2` and `M = A = P = ℤ/p^k` this compares cup products of characters of
`G` and of `G^2(p)`. -/
theorem explicitCup11_explicitMap1_maximalProPQuotient_eq_zero_iff [DiscreteTopology M]
    [DiscreteTopology A] [DiscreteTopology P] [Finite M] [Finite A] [Finite P]
    (hM : IsAddPGroup p M) (hA : IsAddPGroup p A) (hP : IsAddPGroup p P) (hn : 2 ≤ n)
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
  have : ContinuousSMul (Multiplicative (M × A)) (Multiplicative P) := ⟨continuous_snd⟩
  have : IsTopologicalGroup (Heis μ) := isTopologicalGroup continuous_of_discreteTopology
  have hheis : TauCeti.IsProP p (Heis μ) := isProP_iff_isPGroup.2 (isPGroup_heis μ hM hA hP)
  refine explicitCup11_explicitMap1_eq_zero_iff_of_forall_exists μ hμ htGM htGA htGP htQM htQA
    htQP _ ((maximalProPQuotient.mk_surjective p _).comp
      (maximalNilpotentQuotient.mk_surjective n G)) (fun L hL ↦ ?_) x y
  obtain ⟨L', ⟨hL', hL'f⟩, -⟩ :=
    existsUnique_continuousMonoidHom_maximalProPQuotient_maximalNilpotentQuotient hheis
      (lowerCentralSeries_heis_eq_bot μ hn) L hL
  exact ⟨L', hL', hL'f⟩

end ProP

end MaximalNilpotentQuotient

end TauCeti.ContCohomology
