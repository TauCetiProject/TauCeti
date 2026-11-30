/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.LowerCentralSeries.Graded.PadicModule
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Uniform
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Ordered coordinates of a uniform group

Let `G` be a uniform pro-`p` group of dimension `d` (`TauCeti.IsUniform`) and let
`u₁, …, u_d` be a topological generating family of minimal length `d`, in a fixed order. The
**ordered product** of `p`-adic powers

`c(x) = u₁ ^ x₁ ⋯ u_d ^ x_d`

is a homeomorphism `ℤ_p ^ d → G` (`TauCeti.IsUniform.padicPowProdHomeomorph`). It carries
`p ^ n ℤ_p ^ d` onto the term `λ_n = G^{p^n}` of the lower `p`-series, and two ordered products are
congruent modulo `λ_n` exactly when their coordinates are congruent modulo `p ^ n`. So the residues
of the coordinates modulo `p ^ n` parametrize `G ⧸ G^{p^n}`. The map `c` is a group homomorphism
only in the commutative case; the order of the factors is part of the data.

These coordinates are the form in which a uniform group is a `p`-adic manifold, and they are the
coordinates on which the ordered monomials of the completed group algebra and the canonical
`p`-valuation are computed.

The ordered product is defined for any family in a pro-`p` group (`TauCeti.IsProP.padicPowProd`).
Exponents congruent modulo `p ^ n` give products congruent modulo `λ_n`, and modulo `λ_{n+1}` the
product is additive in exponents divisible by `p ^ n`, whose factors are central there. In a
powerful group the class of `c(p ^ n • z)` in `gr_n(G) = λ_n ⧸ λ_{n+1}` is `π^n` of the class of
`c(z)` in `gr_0(G)`, where `π` is the `p`-power operator. For a uniform group `π^n` is bijective,
and the classes of a minimal topological generating family form a basis of `gr_0(G)`. Induction
on `n` then shows that `c` induces a bijection `(ℤ ⧸ p ^ n) ^ d ≃ G ⧸ λ_n` for every `n`, and
compactness gives the homeomorphism.

## Main definitions

* `TauCeti.IsProP.padicPowProd`: the ordered product `u₁ ^ x₁ ⋯ u_d ^ x_d` of `p`-adic powers of a
  family in a pro-`p` group.
* `TauCeti.IsUniform.padicPowProdHomeomorph`: for a uniform group and a minimal topological
  generating family, the ordered product as a homeomorphism `ℤ_p ^ d ≃ₜ G`.

## Main results

* `TauCeti.IsProP.padicPowProd_zero`, `TauCeti.IsProP.padicPowProd_single`: `c(0) = 1` and
  `c(eᵢ) = uᵢ`.
* `TauCeti.IsProP.mk_padicPowProd_eq_of_pow_dvd_sub`: coordinates congruent modulo `p ^ n` give
  ordered products congruent modulo `λ_n`.
* `TauCeti.IsProP.linearIndependent_gradedMkZero`: in a topologically finitely generated pro-`p`
  group, the classes in `gr_0(G)` of a topological generating family of minimal length are linearly
  independent over `𝔽_p`.
* `TauCeti.IsUniform.mk_padicPowProd_eq_mk_padicPowProd_iff`: in a uniform group, ordered
  products are congruent modulo `λ_n` exactly when the coordinates are congruent modulo `p ^ n`.
* `TauCeti.IsUniform.padicPowProd_mem_pLowerCentralSeries_iff`,
  `TauCeti.IsUniform.image_padicPowProd`,
  `TauCeti.IsUniform.image_padicPowProd_eq_closedPowerSubgroup`: the ordered product carries
  `p ^ n ℤ_p ^ d` onto `λ_n = G^{p^n}`, and only those coordinates.
* `TauCeti.IsProP.exists_mk_padicPowProd_eq`, `TauCeti.IsProP.padicPowProd_surjective`: in a
  topologically finitely generated powerful pro-`p` group, every element, and every class modulo
  `λ_n`, is an ordered product of any topological generating family.
* `TauCeti.IsUniform.padicPowProd_bijective`: every element of a uniform group is a unique ordered
  product.
* `TauCeti.IsUniform.nonempty_homeomorph_pi_padicInt`: a uniform group of dimension `d` is
  homeomorphic to `ℤ_p ^ d`.

## References

* J. D. Dixon, M. P. F. du Sautoy, A. Mann and D. Segal, *Analytic pro-`p` groups*, second
  edition, Theorem 4.9.
* P. Schneider, *`p`-Adic Lie Groups*, Proposition 26.5 and Corollary 26.12.
-/

public section

open Subgroup

namespace TauCeti

universe u

variable {p : ℕ} [hp : Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

namespace IsProP

/-! ### Ordered products of `p`-adic powers -/

section OrderedProduct

variable (hG : IsProP p G) {d : ℕ} (u : Fin d → G)

/-- **The ordered product of `p`-adic powers** `u₁ ^ x₁ ⋯ u_d ^ x_d` of a family `u : Fin d → G` in
a pro-`p` group, with the factors multiplied in the order of `Fin d`. For a uniform group and a
minimal topological generating family it is a homeomorphism `ℤ_p ^ d → G`
(`TauCeti.IsUniform.padicPowProdHomeomorph`). -/
noncomputable def padicPowProd (x : Fin d → ℤ_[p]) : G :=
  (List.ofFn fun i ↦ hG.padicPow (u i) (x i)).prod

theorem padicPowProd_def (x : Fin d → ℤ_[p]) :
    hG.padicPowProd u x = (List.ofFn fun i ↦ hG.padicPow (u i) (x i)).prod :=
  (rfl)

@[simp]
theorem padicPowProd_zero : hG.padicPowProd u 0 = 1 := by
  simp [padicPowProd_def]

/-- The ordered product at the `i`-th standard basis vector is the `i`-th member of the family. -/
@[simp]
theorem padicPowProd_single (i : Fin d) : hG.padicPowProd u (Pi.single i 1) = u i := by
  induction d with
  | zero => exact i.elim0
  | succ d ih =>
    rw [padicPowProd_def, List.ofFn_succ, List.prod_cons]
    cases i using Fin.cases with
    | zero => simp [Fin.succ_ne_zero]
    | succ i =>
      have h := ih (fun j ↦ u j.succ) i
      rw [padicPowProd_def] at h
      simpa [Pi.single_apply, Fin.succ_ne_zero] using h

/-- The ordered product is continuous in the coordinates. -/
theorem continuous_padicPowProd : Continuous (hG.padicPowProd u) := by
  have h : hG.padicPowProd u =
      fun x ↦ ((List.finRange d).map fun i ↦ hG.padicPow (u i) (x i)).prod := by
    funext x
    rw [padicPowProd_def, List.ofFn_eq_map]
  rw [h]
  exact continuous_list_prod _ fun i _ ↦ hG.continuous_padicPow.comp
    (f := fun x : Fin d → ℤ_[p] ↦ (x i, u i)) ((continuous_apply i).prodMk continuous_const)

/-- **Ordered products only depend on the coordinates modulo `p ^ n`, up to `λ_n`.** -/
theorem mk_padicPowProd_eq_of_pow_dvd_sub {n : ℕ} {x y : Fin d → ℤ_[p]}
    (h : ∀ i, (p : ℤ_[p]) ^ n ∣ x i - y i) :
    QuotientGroup.mk' (pLowerCentralSeries p G n) (hG.padicPowProd u x) =
      QuotientGroup.mk' (pLowerCentralSeries p G n) (hG.padicPowProd u y) := by
  rw [padicPowProd_def, padicPowProd_def, map_list_prod, map_list_prod, List.map_ofFn,
    List.map_ofFn]
  exact congrArg List.prod
    (List.ofFn_inj.mpr (funext fun i ↦ hG.mk_padicPow_eq_of_pow_dvd_sub (u i) n (h i)))

/-- An ordered product whose coordinates are all divisible by `p ^ n` lies in `λ_n`. -/
theorem padicPowProd_mem_pLowerCentralSeries {n : ℕ} {x : Fin d → ℤ_[p]}
    (h : ∀ i, (p : ℤ_[p]) ^ n ∣ x i) : hG.padicPowProd u x ∈ pLowerCentralSeries p G n := by
  rw [padicPowProd_def]
  exact list_prod_mem fun g hg ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
    exact hG.padicPow_mem_pLowerCentralSeries (u i) (h i)

/-- Every coordinate of `p ^ n • z` is divisible by `p ^ n`. -/
private theorem pow_dvd_pow_smul_apply (n : ℕ) (z : Fin d → ℤ_[p]) (i : Fin d) :
    (p : ℤ_[p]) ^ n ∣ ((p : ℤ_[p]) ^ n • z) i :=
  ⟨z i, rfl⟩

/-- An ordered product with coordinates `p ^ n • z` lies in `λ_n`. -/
theorem padicPowProd_pow_smul_mem_pLowerCentralSeries (n : ℕ) (z : Fin d → ℤ_[p]) :
    hG.padicPowProd u ((p : ℤ_[p]) ^ n • z) ∈ pLowerCentralSeries p G n :=
  hG.padicPowProd_mem_pLowerCentralSeries u (pow_dvd_pow_smul_apply n z)

/-- **Ordered products are additive modulo the next term in exponents divisible by `p ^ n`.**
If every coordinate of `w` is divisible by `p ^ n`, then modulo `λ_{n+1}` the ordered product of
`x + w` is the ordered product of `x` times that of `w`: the factors `uᵢ ^ wᵢ` lie in `λ_n`, so they
are central modulo `λ_{n+1}`. -/
theorem mk_padicPowProd_add {n : ℕ} (x : Fin d → ℤ_[p]) {w : Fin d → ℤ_[p]}
    (hw : ∀ i, (p : ℤ_[p]) ^ n ∣ w i) :
    QuotientGroup.mk' (pLowerCentralSeries p G (n + 1)) (hG.padicPowProd u (x + w)) =
      QuotientGroup.mk' (pLowerCentralSeries p G (n + 1)) (hG.padicPowProd u x) *
        QuotientGroup.mk' (pLowerCentralSeries p G (n + 1)) (hG.padicPowProd u w) := by
  set q := QuotientGroup.mk' (pLowerCentralSeries p G (n + 1))
  set a : Fin d → G ⧸ pLowerCentralSeries p G (n + 1) := fun i ↦ q (hG.padicPow (u i) (x i))
  set b : Fin d → G ⧸ pLowerCentralSeries p G (n + 1) := fun i ↦ q (hG.padicPow (u i) (w i))
  have hb (i : Fin d) (r : G ⧸ pLowerCentralSeries p G (n + 1)) : Commute (b i) r := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective r
    exact (commute_mk_of_mem_pLowerCentralSeries
      (hG.padicPow_mem_pLowerCentralSeries (u i) (hw i)) g).symm
  have key (l : List (Fin d)) :
      (l.map fun i ↦ a i * b i).prod = (l.map a).prod * (l.map b).prod := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons, ih, mul_assoc, (hb i _).left_comm]
  simp only [padicPowProd_def, List.ofFn_eq_map, map_list_prod, List.map_map, Function.comp_def,
    Pi.add_apply, hG.padicPow_add, map_mul]
  exact key _

end OrderedProduct

/-- The class in `gr_0(G)` of an ordered product is the combination of the classes of the family
with coefficients the residues of the coordinates modulo `p`. -/
theorem gradedMkZero_padicPowProd (hG : IsProP p G) {d : ℕ} (u : Fin d → G)
    (x : Fin d → ℤ_[p]) :
    gradedMkZero p G (hG.padicPowProd u x) =
      ∑ i, PadicInt.toZMod (x i) • gradedMkZero p G (u i) := by
  rw [padicPowProd_def, gradedMkZero_list_prod, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply, hG.gradedMkZero_padicPow_eq_toZMod_smul]

/-- **The class of an ordered product with coordinates divisible by `p ^ n`.** In a powerful
pro-`p` group the class of `c(p ^ n • z)` in `gr_n(G)` is the image under the iterated `p`-power
operator `π^n` of the class of `c(z)` in `gr_0(G)`. -/
theorem gradedMk_padicPowProd_pow_smul (hG : IsProP p G) (hP : IsPowerful p G) {d : ℕ}
    (u : Fin d → G) (n : ℕ) (z : Fin d → ℤ_[p]) :
    gradedMk p G n ⟨hG.padicPowProd u ((p : ℤ_[p]) ^ n • z),
        hG.padicPowProd_pow_smul_mem_pLowerCentralSeries u n z⟩ =
      gradedPowIter p G n (gradedMkZero p G (hG.padicPowProd u z)) := by
  have hpow (g : G) : g ^ p ^ n ∈ pLowerCentralSeries p G n := by
    simpa using pow_pow_mem_pLowerCentralSeries (mem_pLowerCentralSeries_zero p g) n
  -- The class of a product of `p ^ n`-th powers is `π^n` of the class of the product.
  have hl (l : List G) (hmem : (l.map (· ^ p ^ n)).prod ∈ pLowerCentralSeries p G n) :
      gradedMk p G n ⟨_, hmem⟩ = gradedPowIter p G n (gradedMkZero p G l.prod) := by
    induction l with
    | nil =>
      rw [show (⟨_, hmem⟩ : pLowerCentralSeries p G n) = 1 from Subtype.ext (by simp),
        gradedMk_one, List.prod_nil, gradedMkZero_one, gradedPowIter_zero_right]
    | cons g l ih =>
      have hl : (l.map (· ^ p ^ n)).prod ∈ pLowerCentralSeries p G n :=
        list_prod_mem fun y hy ↦ by
          obtain ⟨y, -, rfl⟩ := List.mem_map.mp hy
          exact hpow y
      rw [show (⟨_, hmem⟩ : pLowerCentralSeries p G n) =
          ⟨g ^ p ^ n, hpow g⟩ * ⟨(l.map (· ^ p ^ n)).prod, hl⟩ from Subtype.ext (by simp),
        gradedMk_mul, ih hl, List.prod_cons, gradedMkZero_mul,
        hP.gradedPowIter_add hp.out, gradedPowIter_gradedMkZero n g]
  have heq : hG.padicPowProd u ((p : ℤ_[p]) ^ n • z) =
      ((List.ofFn fun i ↦ hG.padicPow (u i) (z i)).map (· ^ p ^ n)).prod := by
    rw [padicPowProd_def, List.map_ofFn]
    congr 1
    refine List.ofFn_inj.mpr (funext fun i ↦ ?_)
    rw [Function.comp_apply, Pi.smul_apply, smul_eq_mul, mul_comm, hG.padicPow_mul,
      ← Nat.cast_pow, hG.padicPow_natCast]
  have hmem : ((List.ofFn fun i ↦ hG.padicPow (u i) (z i)).map (· ^ p ^ n)).prod ∈
      pLowerCentralSeries p G n :=
    heq ▸ hG.padicPowProd_pow_smul_mem_pLowerCentralSeries u n z
  rw [show (⟨hG.padicPowProd u ((p : ℤ_[p]) ^ n • z), _⟩ : pLowerCentralSeries p G n) =
    ⟨_, hmem⟩ from Subtype.ext heq, hl, padicPowProd_def]

/-! ### Minimal topological generating families -/

/-- **The classes of a minimal topological generating family are linearly independent in
`gr_0(G)`.** In a topologically
finitely generated pro-`p` group, the classes in `gr_0(G) = G ⧸ λ_1` of a topological generating
family `u : Fin d → G` with `d` the topological generator rank are linearly independent over `𝔽_p`;
they span `gr_0(G)` by `TauCeti.span_gradedMkZero_image_eq_top`. -/
theorem linearIndependent_gradedMkZero (hG : IsProP p G) (hfg : IsTopologicallyFinitelyGenerated G)
    {d : ℕ} {u : Fin d → G} (hu : (Subgroup.closure (Set.range u)).topologicalClosure = ⊤)
    (hd : d = topologicalGeneratorRankNat G hfg) :
    LinearIndependent (ZMod p) fun i ↦ gradedMkZero p G (u i) := by
  have := hfg.finite_gradedPiece hp.out 0
  have : Module.Finite (ZMod p) (gradedPiece p G 0) := Module.Finite.of_finite
  refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ ?_
  · simpa only [← Set.range_comp, Function.comp_def] using
      (span_gradedMkZero_image_eq_top (hfg.isOpen_pLowerCentralSeries hp.out 1) hu).ge
  · -- Both `p ^ d` and `p ^ finrank` count `gr_0(G) = G ⧸ Φ(G)`.
    have hfin : Nat.card (gradedPiece p G 0) = p ^ Module.finrank (ZMod p) (gradedPiece p G 0) := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
    have hrank : Nat.card (gradedPiece p G 0) = p ^ topologicalGeneratorRankNat G hfg := by
      rw [natCard_gradedPiece, pLowerCentralSeries_zero, relIndex_top_right,
        pLowerCentralSeries_one_eq_proPFrattini hp.out, index_eq_card,
        hG.natCard_quotient_proPFrattini hfg]
    rw [Fintype.card_fin, hd]
    exact Nat.pow_right_injective hp.out.two_le (hrank.symm.trans hfin)

/-- Every class in `gr_0(G)` is the class of an ordered product of a topological generating
family. -/
private theorem exists_gradedMkZero_padicPowProd_eq (hG : IsProP p G)
    (hfg : IsTopologicallyFinitelyGenerated G) {d : ℕ} {u : Fin d → G}
    (hu : (Subgroup.closure (Set.range u)).topologicalClosure = ⊤) (g : G) :
    ∃ z : Fin d → ℤ_[p], gradedMkZero p G (hG.padicPowProd u z) = gradedMkZero p G g := by
  have hspan := span_gradedMkZero_image_eq_top (hfg.isOpen_pLowerCentralSeries hp.out 1) hu
  rw [← Set.range_comp] at hspan
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod p)).mp
    (hspan ▸ Submodule.mem_top : gradedMkZero p G g ∈ _)
  refine ⟨fun i ↦ ((a i).val : ℤ_[p]), ?_⟩
  rw [gradedMkZero_padicPowProd, ← ha]
  simp

/-- An ordered product of a minimal topological generating family lies in `λ_1` only when all of
its coordinates are divisible by `p`. -/
private theorem dvd_of_padicPowProd_mem_pLowerCentralSeries_one (hG : IsProP p G)
    (hfg : IsTopologicallyFinitelyGenerated G) {d : ℕ} {u : Fin d → G}
    (hu : (Subgroup.closure (Set.range u)).topologicalClosure = ⊤)
    (hd : d = topologicalGeneratorRankNat G hfg) {z : Fin d → ℤ_[p]}
    (hz : hG.padicPowProd u z ∈ pLowerCentralSeries p G 1) (i : Fin d) : (p : ℤ_[p]) ∣ z i := by
  rw [← gradedMkZero_eq_zero_iff, gradedMkZero_padicPowProd] at hz
  have h := Fintype.linearIndependent_iff.mp (hG.linearIndependent_gradedMkZero hfg hu hd) _ hz i
  exact (PadicInt.toZMod_eq_zero_iff_dvd _).mp h

/-! ### Ordered products in a finitely generated powerful group -/

/-- **Every class modulo `λ_n` is the class of an ordered product** of a topological generating
family of a topologically finitely generated powerful pro-`p` group. -/
theorem exists_mk_padicPowProd_eq (hG : IsProP p G) (hP : IsPowerful p G)
    (hfg : IsTopologicallyFinitelyGenerated G) {d : ℕ} {u : Fin d → G}
    (hu : (Subgroup.closure (Set.range u)).topologicalClosure = ⊤) (n : ℕ) (g : G) :
    ∃ x : Fin d → ℤ_[p], QuotientGroup.mk' (pLowerCentralSeries p G n)
      (hG.padicPowProd u x) = QuotientGroup.mk' (pLowerCentralSeries p G n) g := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
    exact mem_pLowerCentralSeries_zero p _
  | succ n ih =>
    obtain ⟨x, hx⟩ := ih
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at hx
    -- Correct `x` by `p ^ n • z`, where `c(p ^ n • z)` represents `c(x)⁻¹ g` modulo `λ_{n+1}`.
    obtain ⟨v, hv⟩ := hP.gradedPowIter_surjective hp.out
      (hfg.isOpen_pLowerCentralSeries hp.out (n + 1)) (gradedMk p G n ⟨_, hx⟩)
    obtain ⟨h, rfl⟩ := gradedMkZero_surjective v
    obtain ⟨z, hz⟩ := hG.exists_gradedMkZero_padicPowProd_eq hfg hu h
    have hE := hG.gradedMk_padicPowProd_pow_smul hP u n z
    rw [hz, hv, gradedMk_eq_gradedMk_iff] at hE
    refine ⟨x + (p : ℤ_[p]) ^ n • z, ?_⟩
    rw [hG.mk_padicPowProd_add u x (pow_dvd_pow_smul_apply n z)]
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, hE,
      ← QuotientGroup.mk_mul, mul_inv_cancel_left]

/-- **Every element is an ordered product**: the ordered product of a topological generating family
of a topologically finitely generated powerful pro-`p` group is surjective. -/
theorem padicPowProd_surjective (hG : IsProP p G) (hP : IsPowerful p G)
    (hfg : IsTopologicallyFinitelyGenerated G) {d : ℕ} {u : Fin d → G}
    (hu : (Subgroup.closure (Set.range u)).topologicalClosure = ⊤) :
    Function.Surjective (hG.padicPowProd u) := by
  intro g
  -- The coordinates representing `g` modulo `λ_n` form a decreasing sequence of nonempty closed
  -- subsets of the compact space `ℤ_p ^ d`; a common point represents `g` modulo `⋂ λ_n = 1`.
  set t : ℕ → Set (Fin d → ℤ_[p]) :=
    fun n ↦ {x | (hG.padicPowProd u x)⁻¹ * g ∈ pLowerCentralSeries p G n}
  have hcl (n : ℕ) : IsClosed (t n) :=
    (isClosed_pLowerCentralSeries n).preimage
      ((hG.continuous_padicPowProd u).inv.mul continuous_const)
  have hne (n : ℕ) : (t n).Nonempty := by
    obtain ⟨x, hx⟩ := hG.exists_mk_padicPowProd_eq hP hfg hu n g
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at hx
    exact ⟨x, hx⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t
    (fun n _ hx ↦ pLowerCentralSeries_succ_le n hx) hne (hcl 0).isCompact hcl
  refine ⟨x, inv_mul_eq_one.mp ?_⟩
  rw [← Subgroup.mem_bot, ← hG.iInf_pLowerCentralSeries_eq_bot hp.out, Subgroup.mem_iInf]
  exact fun n ↦ Set.mem_iInter.mp hx n

end IsProP

/-! ### Ordered coordinates of a uniform group -/

namespace IsUniform

variable (hG : IsUniform p G) {d : ℕ} {u : Fin d → G}
  (hu : (Subgroup.closure (Set.range u)).topologicalClosure = ⊤)
  (hd : d = topologicalGeneratorRankNat G hG.isTopologicallyFinitelyGenerated)
include hu hd

/-- **Ordered coordinates modulo `λ_n`.** For a minimal topological generating family of a uniform
group, two ordered products are congruent modulo `λ_n` exactly when their coordinates are
congruent modulo `p ^ n`. -/
theorem mk_padicPowProd_eq_mk_padicPowProd_iff {n : ℕ} {x y : Fin d → ℤ_[p]} :
    QuotientGroup.mk' (pLowerCentralSeries p G n) (hG.isProP.padicPowProd u x) =
        QuotientGroup.mk' (pLowerCentralSeries p G n) (hG.isProP.padicPowProd u y) ↔
      ∀ i, (p : ℤ_[p]) ^ n ∣ x i - y i := by
  refine ⟨fun h ↦ ?_, hG.isProP.mk_padicPowProd_eq_of_pow_dvd_sub u⟩
  induction n with
  | zero => simp
  | succ n ih =>
    -- Modulo `λ_n` the products agree, so `y = x + p ^ n • z` for some `z`.
    have hn := ih (by
      rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at h ⊢
      exact pLowerCentralSeries_succ_le n h)
    choose z hz using fun i ↦ dvd_sub_comm.mp (hn i)
    have hy : y = x + (p : ℤ_[p]) ^ n • z := by
      funext i
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hz, add_sub_cancel]
    -- Then `c(p ^ n • z) ∈ λ_{n+1}`, so the class of `c(z)` in `gr_0(G)` is killed by `π^n`.
    have hw : hG.isProP.padicPowProd u ((p : ℤ_[p]) ^ n • z) ∈ pLowerCentralSeries p G (n + 1) := by
      rw [hy, hG.isProP.mk_padicPowProd_add u x (IsProP.pow_dvd_pow_smul_apply n z), left_eq_mul,
        QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h
      exact h
    rw [← gradedMk_eq_zero_iff (x := ⟨_, pLowerCentralSeries_succ_le n hw⟩),
      hG.isProP.gradedMk_padicPowProd_pow_smul hG.isPowerful u n z,
      ← gradedPowIter_zero_right (p := p) (G := G) n,
      (hG.gradedPowIter_bijective n).injective.eq_iff, gradedMkZero_eq_zero_iff] at hw
    intro i
    rw [← dvd_sub_comm, hz, pow_succ]
    exact mul_dvd_mul_left _ (hG.isProP.dvd_of_padicPowProd_mem_pLowerCentralSeries_one
      hG.isTopologicallyFinitelyGenerated hu hd hw i)

/-- **The ordered product of a minimal topological generating family lies in `λ_n` exactly when
all of its coordinates are divisible by `p ^ n`.** -/
theorem padicPowProd_mem_pLowerCentralSeries_iff {n : ℕ} {x : Fin d → ℤ_[p]} :
    hG.isProP.padicPowProd u x ∈ pLowerCentralSeries p G n ↔ ∀ i, (p : ℤ_[p]) ^ n ∣ x i := by
  have h := hG.mk_padicPowProd_eq_mk_padicPowProd_iff hu hd (n := n) (x := x) (y := 0)
  simpa only [IsProP.padicPowProd_zero, map_one, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff, Pi.zero_apply, sub_zero] using h

/-- The ordered product of a minimal topological generating family of a uniform group is
injective. -/
theorem padicPowProd_injective : Function.Injective (hG.isProP.padicPowProd u) := by
  intro x y h
  funext i
  rw [← sub_eq_zero]
  refine PadicInt.ext_of_toZModPow.mp fun n ↦ ?_
  rw [map_zero, PadicInt.toZModPow_eq_zero_iff_dvd]
  exact (hG.mk_padicPowProd_eq_mk_padicPowProd_iff hu hd).mp (congrArg _ h) i

/-- **Every element of a uniform group is a unique ordered product** of `p`-adic powers of a
minimal topological generating family. -/
theorem padicPowProd_bijective : Function.Bijective (hG.isProP.padicPowProd u) :=
  ⟨hG.padicPowProd_injective hu hd,
    hG.isProP.padicPowProd_surjective hG.isPowerful hG.isTopologicallyFinitelyGenerated hu⟩

/-- **Ordered coordinates of a uniform group.** For a uniform group of dimension `d` and a
topological generating family `u₁, …, u_d`, the ordered product `x ↦ u₁ ^ x₁ ⋯ u_d ^ x_d` is a
homeomorphism `ℤ_p ^ d ≃ₜ G`. -/
noncomputable def padicPowProdHomeomorph : (Fin d → ℤ_[p]) ≃ₜ G :=
  (hG.isProP.continuous_padicPowProd u).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (hG.padicPowProd_bijective hu hd))

@[simp]
theorem coe_padicPowProdHomeomorph :
    ⇑(hG.padicPowProdHomeomorph hu hd) = hG.isProP.padicPowProd u :=
  (rfl)

/-- **Ordered coordinates of the power subgroups**: the ordered product carries the coordinates
divisible by `p ^ n` onto the term `λ_n` of the lower `p`-series. -/
theorem image_padicPowProd (n : ℕ) :
    hG.isProP.padicPowProd u '' {x | ∀ i, (p : ℤ_[p]) ^ n ∣ x i} = pLowerCentralSeries p G n := by
  ext g
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hG.isProP.padicPowProd_mem_pLowerCentralSeries u hx
  · intro hg
    obtain ⟨x, rfl⟩ := (hG.padicPowProd_bijective hu hd).surjective g
    exact ⟨x, (hG.padicPowProd_mem_pLowerCentralSeries_iff hu hd).mp hg, rfl⟩

/-- The ordered product carries `p ^ n ℤ_p ^ d` onto the closed power subgroup `G^{p^n}`. -/
theorem image_padicPowProd_eq_closedPowerSubgroup (n : ℕ) :
    hG.isProP.padicPowProd u '' {x | ∀ i, (p : ℤ_[p]) ^ n ∣ x i} =
      closedPowerSubgroup (p ^ n) G := by
  rw [hG.image_padicPowProd hu hd, hG.isPowerful.pLowerCentralSeries_eq_closedPowerSubgroup
    hp.out hG.isProP hG.isTopologicallyFinitelyGenerated]

omit hu hd in
/-- **A uniform group of dimension `d` is homeomorphic to `ℤ_p ^ d`**, through the ordered
coordinates of any minimal topological generating family. -/
theorem nonempty_homeomorph_pi_padicInt :
    Nonempty ((Fin (topologicalGeneratorRankNat G hG.isTopologicallyFinitelyGenerated) → ℤ_[p]) ≃ₜ
      G) := by
  obtain ⟨s, hs, hgen⟩ :=
    exists_finset_card_eq_topologicalGeneratorRankNat hG.isTopologicallyFinitelyGenerated
  let e := (Finset.equivFinOfCardEq hs).symm
  have hrange : Set.range (fun i ↦ (e i : G)) = s :=
    (e.surjective.range_comp Subtype.val).trans Subtype.range_coe
  exact ⟨hG.padicPowProdHomeomorph (u := fun i ↦ (e i : G)) (by rwa [hrange]) rfl⟩

end IsUniform

end TauCeti
