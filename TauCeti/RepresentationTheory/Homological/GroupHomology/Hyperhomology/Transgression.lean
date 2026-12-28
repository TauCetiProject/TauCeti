/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupHomology.Hyperhomology.Configuration
import TauCeti.RepresentationTheory.Homological.GroupHomology.InhomogeneousChains

/-!
# The obstruction to lifting classes of configurations to group hyperhomology

Let a group `G` act on a set `X`, and let `C_*(X)` be the complex of ordered configurations of `X`,
whose term `C_n(X)` is the permutation representation on the injective words of length `n + 1`. This
file decides which classes of `H₃(C_*(X)_G)`, the homology of the coinvariants, come from the group
hyperhomology `H₃(G; C_*(X))`.

A class of a cycle `z` is lifted step by step along the bar differential `d` and the differential
`∂` of `C_*(X)`: one chooses chains `c₀`, `c₁`, `c₂` of `G` of degrees `0`, `1`, `2` with
coefficients in `C_3(X)`, `C_2(X)`, `C_1(X)`, such that `c₀` maps to `z`, `d c₁ = ∂ c₀` and
`d c₂ = ∂ c₁`. Then `∂ c₂` is a `2`-cycle with coefficients in `C_0(X)`. The pairs formed by the
class of `z` and the class of `∂ c₂` are a submodule
`TauCeti.configurationComplex.transgression` of `H₃(C_*(X)_G) × H₂(G, C_0(X))`. It is the relation
which underlies the differential `d³ : E³_(3,0) ⟶ E³_(0,2)` of the spectral sequence of the action,
stated on classes and without a choice of signs; the comparison with that differential is not made
here.

If `H₁(G, C_2(X)) ⟶ H₁(G, C_1(X))` is injective, the class of `∂ c₂` is determined by the class of
`z` up to the image of `H₂(G, C_1(X))`, and the class of `z` lifts to `H₃(G; C_*(X))` if and only if
the class of `∂ c₂` lies in that image
(`TauCeti.configurationComplex.mem_range_iff_of_mem_transgression`).

## Main definitions

* `TauCeti.configurationComplex.zeroChainsToCoinvariants`: the map from the `0`-chains of `G` with
  coefficients in `C_n(X)` to the coinvariants `C_n(X)_G`.
* `TauCeti.configurationComplex.transgression`: the pairs of classes joined by a zigzag.

## Main results

* `TauCeti.configurationComplex.mem_range_groupHyperhomologyToCoinvariants_iff`: the image of
  `H_(n+1)(G; C_*(X))` in `H_(n+1)(C_*(X)_G)` consists of the classes which start a full zigzag.
* `TauCeti.configurationComplex.mk_zero_mem_transgression_iff`: a class lifts to `H₃(G; C_*(X))` if
  and only if it is related to `0`.
* `TauCeti.configurationComplex.mem_range_iff_of_mem_transgression`: the criterion above.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  Section 5.6.
* C. A. Weibel, *The K-book: an introduction to algebraic K-theory*, Graduate Studies in
  Mathematics 145, AMS, 2013, Section VI.5.
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex groupHomology

universe u

namespace TauCeti.configurationComplex

variable {k : Type u} [CommRing k] {G : Type u} [Group G] {X : Type u} [MulAction G X]

variable (k G X) in
/-- The chain map between the inhomogeneous chains with coefficients in the words of lengths `n + 1`
and `n` which is induced by the differential of the complex of ordered configurations. -/
abbrev chainsDifferential (n : ℕ) :
    inhomogeneousChains (Rep.ofMulAction k G (Fin (n + 1) ↪ X)) ⟶
      inhomogeneousChains (Rep.ofMulAction k G (Fin n ↪ X)) :=
  chainsMap (MonoidHom.id G) (configurationDifferential k G X n)

variable (k G X) in
/-- The map from the inhomogeneous `0`-chains of `G` with coefficients in the words of length
`n + 1`, which are the combinations of these words, to the coinvariants `C_n(X)_G`. -/
def zeroChainsToCoinvariants (n : ℕ) :
    (inhomogeneousChains (Rep.ofMulAction k G (Fin (n + 1) ↪ X))).X 0 ⟶ (coinvariants k G X).X n :=
  (chainsIso₀ _).hom ≫ (Rep.coinvariantsMk k G).app _ ≫
    (Rep.coinvariantsFunctor k G).map (eqToHom (configurationComplex_X k G X n).symm)

/-- The chain `(g) ⊗ [w]` goes to the class of the word `w`. -/
@[simp]
lemma zeroChainsToCoinvariants_homogeneousChain {n : ℕ} (g : Fin 1 → G) (w : Fin (n + 1) ↪ X) :
    (zeroChainsToCoinvariants k G X n).hom
      (TauCeti.groupHomology.homogeneousChain (Rep.ofMulAction k G _) g
        (MonoidAlgebra.single w 1)) = coinvariantsWord k G w := by
  rw [← coinvariantsWord_smul k (g 0) w, coinvariantsWord_def, zeroChainsToCoinvariants,
    TauCeti.groupHomology.homogeneousChain_apply, Representation.ofMulAction_single]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  congr 2
  rw [Subsingleton.elim (fun i : Fin 0 ↦ g i.castSucc * (g i.succ)⁻¹) default]
  exact Finsupp.single_eq_same

/-- The map from `0`-chains to coinvariants commutes with the differentials of the complex of
ordered configurations. -/
@[reassoc]
lemma chainsDifferential_comp_zeroChainsToCoinvariants (n : ℕ) :
    (chainsDifferential k G X (n + 1)).f 0 ≫ zeroChainsToCoinvariants k G X n =
      zeroChainsToCoinvariants k G X (n + 1) ≫ (coinvariants k G X).d (n + 1) n := by
  have h : (coinvariants k G X).d (n + 1) n =
      (Rep.coinvariantsFunctor k G).map (eqToHom (configurationComplex_X k G X (n + 1)) ≫
        configurationDifferential k G X (n + 1) ≫
          eqToHom (configurationComplex_X k G X n).symm) :=
    congrArg (Rep.coinvariantsFunctor k G).map (configurationComplex_d k G X n)
  rw [zeroChainsToCoinvariants, zeroChainsToCoinvariants, chainsMap_f_0_comp_chainsIso₀_assoc, h,
    Category.assoc, Category.assoc, ← Functor.map_comp, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, Functor.map_comp]
  exact congrArg (_ ≫ ·) ((Rep.coinvariantsMk k G).naturality_assoc
    (configurationDifferential k G X (n + 1)) _)

/-- The kernel of the map from `0`-chains to coinvariants is the image of the bar differential. -/
lemma exact_d_zeroChainsToCoinvariants (n : ℕ) :
    Function.Exact
      ((inhomogeneousChains (Rep.ofMulAction k G (Fin (n + 1) ↪ X))).d 1 0).hom
      (zeroChainsToCoinvariants k G X n).hom := by
  intro y
  have hinj : Function.Injective
      ((Rep.coinvariantsFunctor k G).map (eqToHom (configurationComplex_X k G X n).symm)).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have he := (LinearMap.exact_iff.2 (shortComplexH0_exact
    (Rep.ofMulAction k G (Fin (n + 1) ↪ X))).moduleCat_range_eq_ker.symm) ((chainsIso₀ _).hom.hom y)
  rw [zeroChainsToCoinvariants, ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
    LinearMap.comp_apply, map_eq_zero_iff _ hinj]
  refine he.trans ⟨?_, ?_⟩
  · rintro ⟨t, ht⟩
    refine ⟨(chainsIso₁ _).inv.hom t, (ConcreteCategory.congr_hom (eq_d₁₀_comp_inv _) t).trans ?_⟩
    exact (congrArg (chainsIso₀ _).inv.hom ht).trans
      (ConcreteCategory.congr_hom (chainsIso₀ _).hom_inv_id y)
  · rintro ⟨t, rfl⟩
    exact ⟨(chainsIso₁ _).hom.hom t, ConcreteCategory.congr_hom (comp_d₁₀_eq _) t⟩

/-- Every element of the coinvariants comes from a `0`-chain. -/
lemma zeroChainsToCoinvariants_surjective (n : ℕ) :
    Function.Surjective (zeroChainsToCoinvariants k G X n).hom := by
  rw [← ModuleCat.epi_iff_surjective, zeroChainsToCoinvariants]
  infer_instance

/-- **The image of `H_(n+1)(G; C_*(X))` in `H_(n+1)(C_*(X)_G)`, through zigzags.** A class comes
from group hyperhomology if and only if it is the class of `c (n + 1) 0` for a family of chains
`c p q ∈ C_q(G, C_p(X))` such that the differential of the complex of configurations sends
`c (p + 1) q` to the bar differential of `c p (q + 1)` whenever `p + q = n`. -/
theorem mem_range_groupHyperhomologyToCoinvariants_iff (n : ℕ)
    (x : (coinvariants k G X).homology (n + 1)) :
    x ∈ LinearMap.range
        ((configurationComplex k G X).groupHyperhomologyToCoinvariants (n + 1)).hom ↔
      ∃ (c : ∀ p q, (inhomogeneousChains (Rep.ofMulAction k G (Fin (p + 1) ↪ X))).X q)
        (z : LinearMap.ker ((coinvariants k G X).d (n + 1) n).hom),
        (∀ p q, p + q = n →
          ((chainsDifferential k G X (p + 1)).f q).hom (c (p + 1) q) =
            ((inhomogeneousChains (Rep.ofMulAction k G (Fin (p + 1) ↪ X))).d (q + 1) q).hom
              (c p (q + 1))) ∧
        (zeroChainsToCoinvariants k G X (n + 1)).hom (c (n + 1) 0) = z ∧
        moduleCatKerHomologyClass _ (by simp) z = x :=
  HomologicalComplex.mem_range_groupHyperhomologyToCoinvariants_iff (configurationComplex k G X)
    (fun p ↦ eqToIso (configurationComplex_X k G X p))
    (fun p ↦ configurationDifferential k G X (p + 1)) (fun p ↦ by simp) n x

variable (k G X) in
/-- The pairs of a class of `H₃(C_*(X)_G)` and a class of `H₂(G, C_0(X))` which are joined by a
zigzag: chains `c₀`, `c₁`, `c₂` of degrees `0`, `1`, `2` with coefficients in `C_3(X)`, `C_2(X)`,
`C_1(X)`, such that the first class is that of `c₀`, the bar differentials of `c₁` and `c₂` are the
configuration differentials of `c₀` and `c₁`, and the second class is that of the configuration
differential of `c₂`. -/
def transgression : Submodule k ((coinvariants k G X).homology 3 ×
    groupHomology (Rep.ofMulAction k G (Fin 1 ↪ X)) 2) where
  carrier := {p | ∃ (c₀ : (inhomogeneousChains (Rep.ofMulAction k G (Fin 4 ↪ X))).X 0)
    (c₁ : (inhomogeneousChains (Rep.ofMulAction k G (Fin 3 ↪ X))).X 1)
    (c₂ : (inhomogeneousChains (Rep.ofMulAction k G (Fin 2 ↪ X))).X 2)
    (z : LinearMap.ker ((coinvariants k G X).d 3 2).hom)
    (w : LinearMap.ker ((inhomogeneousChains (Rep.ofMulAction k G (Fin 1 ↪ X))).d 2 1).hom),
    ((inhomogeneousChains _).d 1 0).hom c₁ = ((chainsDifferential k G X 3).f 0).hom c₀ ∧
    ((inhomogeneousChains _).d 2 1).hom c₂ = ((chainsDifferential k G X 2).f 1).hom c₁ ∧
    (z : (coinvariants k G X).X 3) = (zeroChainsToCoinvariants k G X 3).hom c₀ ∧
    (w : (inhomogeneousChains _).X 2) = ((chainsDifferential k G X 1).f 2).hom c₂ ∧
    moduleCatKerHomologyClass _ (ChainComplex.next_nat_succ 2) z = p.1 ∧
    moduleCatKerHomologyClass _ (ChainComplex.next_nat_succ 1) w = p.2}
  zero_mem' := ⟨0, 0, 0, 0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨c₀, c₁, c₂, z, w, h₁, h₂, hz, hw, hx, hθ⟩
      ⟨c₀', c₁', c₂', z', w', h₁', h₂', hz', hw', hx', hθ'⟩
    exact ⟨c₀ + c₀', c₁ + c₁', c₂ + c₂', z + z', w + w', by simp only [map_add, h₁, h₁'],
      by simp only [map_add, h₂, h₂'], by simp only [map_add, Submodule.coe_add, hz, hz'],
      by simp only [map_add, Submodule.coe_add, hw, hw'], by rw [map_add, hx, hx', Prod.fst_add],
      by rw [map_add, hθ, hθ', Prod.snd_add]⟩
  smul_mem' := by
    rintro r _ ⟨c₀, c₁, c₂, z, w, h₁, h₂, hz, hw, hx, hθ⟩
    exact ⟨r • c₀, r • c₁, r • c₂, r • z, r • w, by simp only [map_smul, h₁],
      by simp only [map_smul, h₂], by simp only [map_smul, Submodule.coe_smul, hz],
      by simp only [map_smul, Submodule.coe_smul, hw], by rw [map_smul, hx, Prod.smul_fst],
      by rw [map_smul, hθ, Prod.smul_snd]⟩

variable {x : (coinvariants k G X).homology 3}

/-- Membership in the transgression, by definition: the two classes are joined by a zigzag. -/
theorem mk_mem_transgression_iff {θ : groupHomology (Rep.ofMulAction k G (Fin 1 ↪ X)) 2} :
    (x, θ) ∈ transgression k G X ↔
      ∃ (c₀ : (inhomogeneousChains (Rep.ofMulAction k G (Fin 4 ↪ X))).X 0)
        (c₁ : (inhomogeneousChains (Rep.ofMulAction k G (Fin 3 ↪ X))).X 1)
        (c₂ : (inhomogeneousChains (Rep.ofMulAction k G (Fin 2 ↪ X))).X 2)
        (z : LinearMap.ker ((coinvariants k G X).d 3 2).hom)
        (w : LinearMap.ker ((inhomogeneousChains (Rep.ofMulAction k G (Fin 1 ↪ X))).d 2 1).hom),
        ((inhomogeneousChains _).d 1 0).hom c₁ = ((chainsDifferential k G X 3).f 0).hom c₀ ∧
        ((inhomogeneousChains _).d 2 1).hom c₂ = ((chainsDifferential k G X 2).f 1).hom c₁ ∧
        (z : (coinvariants k G X).X 3) = (zeroChainsToCoinvariants k G X 3).hom c₀ ∧
        (w : (inhomogeneousChains _).X 2) = ((chainsDifferential k G X 1).f 2).hom c₂ ∧
        moduleCatKerHomologyClass _ (ChainComplex.next_nat_succ 2) z = x ∧
        moduleCatKerHomologyClass _ (ChainComplex.next_nat_succ 1) w = θ :=
  Iff.rfl

/-- A class of `H₃(C_*(X)_G)` is related to `0` if and only if it comes from `H₃(G; C_*(X))`. -/
theorem mk_zero_mem_transgression_iff :
    (x, 0) ∈ transgression k G X ↔ x ∈ LinearMap.range
      ((configurationComplex k G X).groupHyperhomologyToCoinvariants 3).hom := by
  rw [mem_range_groupHyperhomologyToCoinvariants_iff]
  constructor
  · rintro ⟨c₀, c₁, c₂, z, w, h₁, h₂, hz, hw, hx, hθ⟩
    obtain ⟨⟨_, y, rfl⟩, rfl⟩ := (exact_inclusion_moduleCatKerHomologyClass _
      (ChainComplex.next_nat_succ 1) (ChainComplex.prev ℕ 2) w).1 hθ
    refine ⟨fun
      | 3, 0 => c₀
      | 2, 1 => c₁
      | 1, 2 => c₂
      | 0, 3 => y
      | _, _ => 0, z, fun p q h ↦ ?_, hz.symm, hx⟩
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
        (p = 0 ∧ q = 2) ∨ (p = 1 ∧ q = 1) ∨ (p = 2 ∧ q = 0) := by omega
    exacts [hw.symm, h₂.symm, h₁.symm]
  · rintro ⟨c, z, hc, hz, hx⟩
    refine ⟨c 3 0, c 2 1, c 1 2, z, ⟨((inhomogeneousChains _).d 3 2).hom (c 0 3),
      range_d_le_ker_d _ 2 3 1 ⟨_, rfl⟩⟩, (hc 2 0 rfl).symm, (hc 1 1 rfl).symm, hz.symm,
      (hc 0 2 rfl).symm, hx, ?_⟩
    exact (exact_inclusion_moduleCatKerHomologyClass _ (ChainComplex.next_nat_succ 1)
      (ChainComplex.prev ℕ 2) _).2 ⟨⟨_, c 0 3, rfl⟩, rfl⟩

/-- The classes in the image of `H₂(G, C_1(X)) ⟶ H₂(G, C_0(X))` are related to `0`. -/
theorem zero_mk_homologyDifferential_mem_transgression
    (η : groupHomology (Rep.ofMulAction k G (Fin 2 ↪ X)) 2) :
    (0, (homologyDifferential k G X 1 2).hom η) ∈ transgression k G X := by
  obtain ⟨v, rfl⟩ := moduleCatKerHomologyClass_surjective _ (ChainComplex.next_nat_succ 1) η
  exact ⟨0, 0, v, 0, _, by simp, by simp [LinearMap.mem_ker.1 v.property], by simp, rfl, map_zero _,
    (homologyMap_moduleCatKerHomologyClass _ _ v).symm⟩

/-- Changing a chain by the differential of a chain does not change its differential. -/
private lemma chainsDifferential_sub_chainsDifferential {n i : ℕ}
    (c : (inhomogeneousChains (Rep.ofMulAction k G (Fin (n + 1) ↪ X))).X i)
    (f : (inhomogeneousChains (Rep.ofMulAction k G (Fin (n + 1 + 1) ↪ X))).X i) :
    ((chainsDifferential k G X n).f i).hom (c - ((chainsDifferential k G X (n + 1)).f i).hom f) =
      ((chainsDifferential k G X n).f i).hom c :=
  (map_sub _ _ _).trans (sub_eq_self.2 (chainsMap_chainsMap_eq_zero
    (configurationDifferential_comp_configurationDifferential k G X n) f))

/-- One step of the comparison of two zigzags: if `d c = ∂ a` and `d f = a - ∂ s`, then `c - ∂ f` is
a cycle. -/
private lemma sub_chainsDifferential_mem_ker {n i j : ℕ}
    {a : (inhomogeneousChains (Rep.ofMulAction k G (Fin (n + 1 + 1) ↪ X))).X j}
    {c : (inhomogeneousChains (Rep.ofMulAction k G (Fin (n + 1) ↪ X))).X i}
    {s : (inhomogeneousChains (Rep.ofMulAction k G (Fin (n + 1 + 1 + 1) ↪ X))).X j}
    {f : (inhomogeneousChains (Rep.ofMulAction k G (Fin (n + 1 + 1) ↪ X))).X i}
    (hc : ((inhomogeneousChains _).d i j).hom c = ((chainsDifferential k G X (n + 1)).f j).hom a)
    (hf : ((inhomogeneousChains _).d i j).hom f =
      a - ((chainsDifferential k G X (n + 1 + 1)).f j).hom s) :
    c - ((chainsDifferential k G X (n + 1)).f i).hom f ∈
      LinearMap.ker ((inhomogeneousChains (Rep.ofMulAction k G (Fin (n + 1) ↪ X))).d i j).hom := by
  have h := ConcreteCategory.congr_hom ((chainsDifferential k G X (n + 1)).comm i j) f
  rw [LinearMap.mem_ker, map_sub, hc, sub_eq_zero, ← chainsDifferential_sub_chainsDifferential a s,
    ← hf]
  exact h.symm

/-- **The indeterminacy.** If `H₁(G, C_2(X)) ⟶ H₁(G, C_1(X))` is injective, every class related to
`0` lies in the image of `H₂(G, C_1(X)) ⟶ H₂(G, C_0(X))`. -/
theorem mem_range_homologyDifferential_of_zero_mk_mem_transgression
    {θ : groupHomology (Rep.ofMulAction k G (Fin 1 ↪ X)) 2} (h : (0, θ) ∈ transgression k G X)
    [Mono (homologyDifferential k G X 2 1)] :
    θ ∈ LinearMap.range (homologyDifferential k G X 1 2).hom := by
  obtain ⟨c₀, c₁, c₂, z, w, h₁, h₂, hz, hw, hx, rfl⟩ := h
  -- The class of `z` vanishes, so `c₀ = ∂ s + d f`, and `c₁ - ∂ f` is a cycle.
  obtain ⟨⟨_, t, rfl⟩, rfl⟩ := (exact_inclusion_moduleCatKerHomologyClass _
    (ChainComplex.next_nat_succ 2) (ChainComplex.prev ℕ 3) z).1 hx
  obtain ⟨s, rfl⟩ := zeroChainsToCoinvariants_surjective 4 t
  obtain ⟨f, hf⟩ := (exact_d_zeroChainsToCoinvariants 3
    (c₀ - ((chainsDifferential k G X 4).f 0).hom s)).1 (by
      rw [map_sub, ← hz, sub_eq_zero]
      exact (ConcreteCategory.congr_hom
        (chainsDifferential_comp_zeroChainsToCoinvariants 3) s).symm)
  have hc₁ := sub_chainsDifferential_mem_ker h₁ hf
  -- The class of this cycle vanishes, as its image does, so `c₁ - ∂ f = d g`.
  have hc₁' : moduleCatKerHomologyClass _ (ChainComplex.next_nat_succ 0) ⟨_, hc₁⟩ = 0 := by
    refine (ModuleCat.mono_iff_injective (homologyDifferential k G X 2 1)).1 inferInstance ?_
    rw [map_zero]
    exact (homologyMap_moduleCatKerHomologyClass _ _ _).trans
      ((exact_inclusion_moduleCatKerHomologyClass _ (ChainComplex.next_nat_succ 0)
        (ChainComplex.prev ℕ 1) _).2 ⟨⟨_, c₂, rfl⟩, Subtype.ext
          (h₂.trans (chainsDifferential_sub_chainsDifferential c₁ f).symm)⟩)
  obtain ⟨⟨_, g, rfl⟩, hg⟩ := (exact_inclusion_moduleCatKerHomologyClass _
    (ChainComplex.next_nat_succ 0) (ChainComplex.prev ℕ 1) _).1 hc₁'
  -- The chain `c₂ - ∂ g` is a cycle with the same image as `c₂`.
  have hv := sub_chainsDifferential_mem_ker h₂ (congrArg Subtype.val hg)
  exact ⟨moduleCatKerHomologyClass _ (ChainComplex.next_nat_succ 1) ⟨_, hv⟩,
    (homologyMap_moduleCatKerHomologyClass _ _ _).trans (congrArg _ (Subtype.ext
      ((chainsDifferential_sub_chainsDifferential c₂ g).trans hw.symm)))⟩

/-- **The obstruction to lifting to hyperhomology.** Suppose that `H₁(G, C_2(X)) ⟶ H₁(G, C_1(X))` is
injective, and let a zigzag join a class `x` of `H₃(C_*(X)_G)` to a class `θ` of `H₂(G, C_0(X))`.
Then `x` comes from `H₃(G; C_*(X))` if and only if `θ` comes from `H₂(G, C_1(X))`. -/
theorem mem_range_iff_of_mem_transgression [Mono (homologyDifferential k G X 2 1)]
    {θ : groupHomology (Rep.ofMulAction k G (Fin 1 ↪ X)) 2} (h : (x, θ) ∈ transgression k G X) :
    x ∈ LinearMap.range
        ((configurationComplex k G X).groupHyperhomologyToCoinvariants 3).hom ↔
      θ ∈ LinearMap.range (homologyDifferential k G X 1 2).hom := by
  rw [← mk_zero_mem_transgression_iff]
  constructor
  · intro h'
    exact mem_range_homologyDifferential_of_zero_mk_mem_transgression (by simpa using sub_mem h h')
  · rintro ⟨η, rfl⟩
    simpa using sub_mem h (zero_mk_homologyDifferential_mem_transgression η)

end TauCeti.configurationComplex
