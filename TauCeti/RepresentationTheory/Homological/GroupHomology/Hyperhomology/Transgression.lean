/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupHomology.Hyperhomology.Configuration
import TauCeti.RepresentationTheory.Homological.GroupHomology.InhomogeneousChains
import TauCeti.RepresentationTheory.Homological.GroupHomology.LowDegree

/-!
# The obstruction to lifting classes of coinvariants to group hyperhomology

Let `C` be a complex of representations of a group `G`, in degrees `≥ 0`. This file decides which
classes of `H₃(C_G)`, the homology of the coinvariants, come from the group hyperhomology
`H₃(G; C)`. As in `HomologicalComplex.mem_range_groupHyperhomologyToCoinvariants_iff`, the terms of
`C` are identified with representations `M p`, and `δ` is the differential read on them.

A class of a cycle `z` is lifted step by step along the bar differential `d` and the differential
`δ`: one chooses chains `c₀`, `c₁`, `c₂` of `G` of degrees `0`, `1`, `2` with coefficients in `M 3`,
`M 2`, `M 1`, such that `c₀` maps to `z`, `d c₁ = δ c₀` and `d c₂ = δ c₁`. Then `δ c₂` is a
`2`-cycle with coefficients in `M 0`. The pairs formed by the class of `z` and the class of `δ c₂`
are a submodule `HomologicalComplex.groupHyperhomologyTransgression` of `H₃(C_G) × H₂(G, M 0)`. It
is the relation which underlies the differential `d³ : E³_(3,0) ⟶ E³_(0,2)` of the spectral sequence
of hyperhomology, stated on classes and without a choice of signs; the comparison with that
differential is not made here.

If `H₁(G, M 2) ⟶ H₁(G, M 1)` is injective, the class of `δ c₂` is determined by the class of `z` up
to the image of `H₂(G, M 1)`, and the class of `z` lifts to `H₃(G; C)` if and only if the class of
`δ c₂` lies in that image
(`HomologicalComplex.mem_range_groupHyperhomologyToCoinvariants_iff_of_mem_transgression`).

The last section is the case of the complex `C_*(X)` of ordered configurations of a set `X` with an
action of `G`, whose term `C_n(X)` is the permutation representation on the injective words of
length `n + 1`.

## Main definitions

* `HomologicalComplex.zeroChainsToCoinvariants`: the map from the `0`-chains of `G` with
  coefficients in `M n` to the term `(C_G)_n` of the coinvariants.
* `HomologicalComplex.groupHyperhomologyTransgression`: the pairs of classes joined by a zigzag.
* `TauCeti.configurationComplex.transgression`: these pairs for the complex of ordered
  configurations.

## Main results

* `HomologicalComplex.mk_zero_mem_groupHyperhomologyTransgression_iff`: a class lifts to `H₃(G; C)`
  if and only if it is related to `0`.
* `HomologicalComplex.mem_range_groupHyperhomologyToCoinvariants_iff_of_mem_transgression`: the
  criterion above.
* `mem_range_groupHyperhomologyToCoinvariants_iff_of_mem_transgression`, in the namespace
  `TauCeti.configurationComplex`: the criterion for the complex of ordered configurations.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  Section 5.6.
* C. A. Weibel, *The K-book: an introduction to algebraic K-theory*, Graduate Studies in
  Mathematics 145, AMS, 2013, Section VI.5.
-/

public section

noncomputable section

open CategoryTheory groupHomology

universe u

namespace HomologicalComplex

variable {k G : Type u} [CommRing k] [Group G] (C : ChainComplex (Rep.{u} k G) ℕ)
  {M : ℕ → Rep.{u} k G} (e : ∀ p, C.X p ≅ M p) (δ : ∀ p, M (p + 1) ⟶ M p)

/-- The map from the inhomogeneous `0`-chains of `G` with coefficients in the representation `M n`,
which is identified with the term `C.X n`, to the coinvariants of that term. -/
def zeroChainsToCoinvariants (n : ℕ) :
    (inhomogeneousChains (M n)).X 0 ⟶
      (((Rep.coinvariantsFunctor k G).mapHomologicalComplex _).obj C).X n :=
  (chainsIso₀ (M n)).hom ≫ (Rep.coinvariantsMk k G).app (M n) ≫
    (Rep.coinvariantsFunctor k G).map (e n).inv

/-- The map `HomologicalComplex.zeroChainsToCoinvariants` through Mathlib's identification of the
`0`-chains with the coefficients. -/
lemma zeroChainsToCoinvariants_def (n : ℕ) :
    C.zeroChainsToCoinvariants e n = (chainsIso₀ (M n)).hom ≫ (Rep.coinvariantsMk k G).app (M n) ≫
      (Rep.coinvariantsFunctor k G).map (e n).inv :=
  (rfl)

/-- The kernel of the map from `0`-chains to coinvariants is the image of the bar differential. -/
lemma exact_d_zeroChainsToCoinvariants (n : ℕ) :
    Function.Exact ((inhomogeneousChains (M n)).d 1 0).hom
      (C.zeroChainsToCoinvariants e n).hom := by
  have hinj : Function.Injective ((Rep.coinvariantsFunctor k G).map (e n).inv).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  intro y
  rw [zeroChainsToCoinvariants, ← Category.assoc, ModuleCat.hom_comp, LinearMap.comp_apply,
    map_eq_zero_iff _ hinj]
  exact TauCeti.groupHomology.exact_d_chainsIso₀_hom_comp_coinvariantsMk _ y

/-- Every element of the coinvariants comes from a `0`-chain. -/
lemma zeroChainsToCoinvariants_surjective (n : ℕ) :
    Function.Surjective (C.zeroChainsToCoinvariants e n).hom := by
  rw [zeroChainsToCoinvariants, ← Category.assoc, ModuleCat.hom_comp, LinearMap.coe_comp]
  exact ((ModuleCat.epi_iff_surjective _).1 inferInstance).comp
    (TauCeti.groupHomology.chainsIso₀_hom_comp_coinvariantsMk_surjective _)

/-- The pairs of a class of `H₃(C_G)` and a class of `H₂(G, M 0)` which are joined by a zigzag:
chains `c₀`, `c₁`, `c₂` of degrees `0`, `1`, `2` with coefficients in `M 3`, `M 2`, `M 1`, such that
the first class is that of `c₀`, the bar differentials of `c₁` and `c₂` are the images under `δ` of
`c₀` and `c₁`, and the second class is that of the image under `δ` of `c₂`. -/
def groupHyperhomologyTransgression :
    Submodule k ((((Rep.coinvariantsFunctor k G).mapHomologicalComplex _).obj C).homology 3 ×
      groupHomology (M 0) 2) where
  carrier := {p | ∃ (c₀ : (inhomogeneousChains (M 3)).X 0) (c₁ : (inhomogeneousChains (M 2)).X 1)
    (c₂ : (inhomogeneousChains (M 1)).X 2)
    (z : LinearMap.ker
      ((((Rep.coinvariantsFunctor k G).mapHomologicalComplex _).obj C).d 3 2).hom)
    (w : LinearMap.ker ((inhomogeneousChains (M 0)).d 2 1).hom),
    ((inhomogeneousChains _).d 1 0).hom c₁ = ((chainsMap (MonoidHom.id G) (δ 2)).f 0).hom c₀ ∧
    ((inhomogeneousChains _).d 2 1).hom c₂ = ((chainsMap (MonoidHom.id G) (δ 1)).f 1).hom c₁ ∧
    (z : (((Rep.coinvariantsFunctor k G).mapHomologicalComplex _).obj C).X 3) =
      (C.zeroChainsToCoinvariants e 3).hom c₀ ∧
    (w : (inhomogeneousChains _).X 2) = ((chainsMap (MonoidHom.id G) (δ 0)).f 2).hom c₂ ∧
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

variable {C e δ} {x : (((Rep.coinvariantsFunctor k G).mapHomologicalComplex _).obj C).homology 3}

/-- Membership in the transgression, by definition: the two classes are joined by a zigzag. -/
theorem mk_mem_groupHyperhomologyTransgression_iff {θ : groupHomology (M 0) 2} :
    (x, θ) ∈ C.groupHyperhomologyTransgression e δ ↔
      ∃ (c₀ : (inhomogeneousChains (M 3)).X 0) (c₁ : (inhomogeneousChains (M 2)).X 1)
        (c₂ : (inhomogeneousChains (M 1)).X 2)
        (z : LinearMap.ker
          ((((Rep.coinvariantsFunctor k G).mapHomologicalComplex _).obj C).d 3 2).hom)
        (w : LinearMap.ker ((inhomogeneousChains (M 0)).d 2 1).hom),
        ((inhomogeneousChains _).d 1 0).hom c₁ = ((chainsMap (MonoidHom.id G) (δ 2)).f 0).hom c₀ ∧
        ((inhomogeneousChains _).d 2 1).hom c₂ = ((chainsMap (MonoidHom.id G) (δ 1)).f 1).hom c₁ ∧
        (z : (((Rep.coinvariantsFunctor k G).mapHomologicalComplex _).obj C).X 3) =
          (C.zeroChainsToCoinvariants e 3).hom c₀ ∧
        (w : (inhomogeneousChains _).X 2) = ((chainsMap (MonoidHom.id G) (δ 0)).f 2).hom c₂ ∧
        moduleCatKerHomologyClass _ (ChainComplex.next_nat_succ 2) z = x ∧
        moduleCatKerHomologyClass _ (ChainComplex.next_nat_succ 1) w = θ :=
  Iff.rfl

/-- The classes in the image of `H₂(G, M 1) ⟶ H₂(G, M 0)` are related to `0`. -/
theorem zero_mk_map_mem_groupHyperhomologyTransgression (η : groupHomology (M 1) 2) :
    (0, (groupHomology.map (MonoidHom.id G) (δ 0) 2).hom η) ∈
      C.groupHyperhomologyTransgression e δ := by
  obtain ⟨v, rfl⟩ := moduleCatKerHomologyClass_surjective _ (ChainComplex.next_nat_succ 1) η
  exact ⟨0, 0, v, 0, _, by simp, by simp [LinearMap.mem_ker.1 v.property], by simp, rfl, map_zero _,
    (homologyMap_moduleCatKerHomologyClass _ _ v).symm⟩

section Differential

variable (hδ : ∀ p, C.d (p + 1) p = (e (p + 1)).hom ≫ δ p ≫ (e p).inv)

include hδ

/-- The map from `0`-chains to coinvariants commutes with the differentials. -/
lemma chainsMap_f_comp_zeroChainsToCoinvariants (n : ℕ) :
    (chainsMap (MonoidHom.id G) (δ n)).f 0 ≫ C.zeroChainsToCoinvariants e n =
      C.zeroChainsToCoinvariants e (n + 1) ≫
        (((Rep.coinvariantsFunctor k G).mapHomologicalComplex _).obj C).d (n + 1) n := by
  rw [zeroChainsToCoinvariants, zeroChainsToCoinvariants, chainsMap_f_0_comp_chainsIso₀_assoc,
    Functor.mapHomologicalComplex_obj_d, hδ, Category.assoc, Category.assoc, ← Functor.map_comp,
    Iso.inv_hom_id_assoc, Functor.map_comp]
  exact congrArg (_ ≫ ·) ((Rep.coinvariantsMk k G).naturality_assoc (δ n) _)

/-- A class of `H₃(C_G)` is related to `0` if and only if it comes from `H₃(G; C)`. -/
theorem mk_zero_mem_groupHyperhomologyTransgression_iff :
    (x, 0) ∈ C.groupHyperhomologyTransgression e δ ↔
      x ∈ LinearMap.range (C.groupHyperhomologyToCoinvariants 3).hom := by
  rw [mem_range_groupHyperhomologyToCoinvariants_iff C e δ hδ]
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

/-- Changing a chain by the image under `δ` of a chain does not change its image under `δ`. -/
private lemma chainsMap_f_sub_chainsMap_f {n i : ℕ} (c : (inhomogeneousChains (M (n + 1))).X i)
    (f : (inhomogeneousChains (M (n + 1 + 1))).X i) :
    ((chainsMap (MonoidHom.id G) (δ n)).f i).hom
        (c - ((chainsMap (MonoidHom.id G) (δ (n + 1))).f i).hom f) =
      ((chainsMap (MonoidHom.id G) (δ n)).f i).hom c := by
  have h : δ (n + 1) ≫ δ n = 0 := by
    rw [← cancel_epi (e (n + 1 + 1)).hom, ← cancel_mono (e n).inv]
    simpa [hδ] using C.d_comp_d (n + 1 + 1) (n + 1) n
  exact (map_sub _ _ _).trans (sub_eq_self.2 (chainsMap_chainsMap_eq_zero h f))

/-- One step of the comparison of two zigzags: if `d c = δ a` and `d f = a - δ s`, then `c - δ f` is
a cycle. -/
private lemma sub_chainsMap_f_mem_ker {n i j : ℕ} {a : (inhomogeneousChains (M (n + 1))).X j}
    {c : (inhomogeneousChains (M n)).X i} {s : (inhomogeneousChains (M (n + 1 + 1))).X j}
    {f : (inhomogeneousChains (M (n + 1))).X i}
    (hc : ((inhomogeneousChains _).d i j).hom c =
      ((chainsMap (MonoidHom.id G) (δ n)).f j).hom a)
    (hf : ((inhomogeneousChains _).d i j).hom f =
      a - ((chainsMap (MonoidHom.id G) (δ (n + 1))).f j).hom s) :
    c - ((chainsMap (MonoidHom.id G) (δ n)).f i).hom f ∈
      LinearMap.ker ((inhomogeneousChains (M n)).d i j).hom := by
  have h := ConcreteCategory.congr_hom ((chainsMap (MonoidHom.id G) (δ n)).comm i j) f
  rw [LinearMap.mem_ker, map_sub, hc, sub_eq_zero, ← chainsMap_f_sub_chainsMap_f hδ a s, ← hf]
  exact h.symm

/-- **The indeterminacy.** If `H₁(G, M 2) ⟶ H₁(G, M 1)` is injective, every class related to `0`
lies in the image of `H₂(G, M 1) ⟶ H₂(G, M 0)`. -/
theorem mem_range_map_of_zero_mk_mem_groupHyperhomologyTransgression
    {θ : groupHomology (M 0) 2} (h : (0, θ) ∈ C.groupHyperhomologyTransgression e δ)
    [Mono (groupHomology.map (MonoidHom.id G) (δ 1) 1)] :
    θ ∈ LinearMap.range (groupHomology.map (MonoidHom.id G) (δ 0) 2).hom := by
  obtain ⟨c₀, c₁, c₂, z, w, h₁, h₂, hz, hw, hx, rfl⟩ := h
  -- The class of `z` vanishes, so `c₀ = δ s + d f`, and `c₁ - δ f` is a cycle.
  obtain ⟨⟨_, t, rfl⟩, rfl⟩ := (exact_inclusion_moduleCatKerHomologyClass _
    (ChainComplex.next_nat_succ 2) (ChainComplex.prev ℕ 3) z).1 hx
  obtain ⟨s, rfl⟩ := C.zeroChainsToCoinvariants_surjective e 4 t
  obtain ⟨f, hf⟩ := (C.exact_d_zeroChainsToCoinvariants e 3
    (c₀ - ((chainsMap (MonoidHom.id G) (δ 3)).f 0).hom s)).1 (by
      rw [map_sub, ← hz, sub_eq_zero]
      exact (ConcreteCategory.congr_hom
        (chainsMap_f_comp_zeroChainsToCoinvariants hδ 3) s).symm)
  have hc₁ := sub_chainsMap_f_mem_ker hδ h₁ hf
  -- The class of this cycle vanishes, as its image does, so `c₁ - δ f = d g`.
  have hc₁' : moduleCatKerHomologyClass _ (ChainComplex.next_nat_succ 0) ⟨_, hc₁⟩ = 0 := by
    refine (ModuleCat.mono_iff_injective (groupHomology.map (MonoidHom.id G) (δ 1) 1)).1
      inferInstance ?_
    rw [map_zero]
    exact (homologyMap_moduleCatKerHomologyClass _ _ _).trans
      ((exact_inclusion_moduleCatKerHomologyClass _ (ChainComplex.next_nat_succ 0)
        (ChainComplex.prev ℕ 1) _).2 ⟨⟨_, c₂, rfl⟩, Subtype.ext
          (h₂.trans (chainsMap_f_sub_chainsMap_f hδ c₁ f).symm)⟩)
  obtain ⟨⟨_, g, rfl⟩, hg⟩ := (exact_inclusion_moduleCatKerHomologyClass _
    (ChainComplex.next_nat_succ 0) (ChainComplex.prev ℕ 1) _).1 hc₁'
  -- The chain `c₂ - δ g` is a cycle with the same image as `c₂`.
  have hv := sub_chainsMap_f_mem_ker hδ h₂ (congrArg Subtype.val hg)
  exact ⟨moduleCatKerHomologyClass _ (ChainComplex.next_nat_succ 1) ⟨_, hv⟩,
    (homologyMap_moduleCatKerHomologyClass _ _ _).trans (congrArg _ (Subtype.ext
      ((chainsMap_f_sub_chainsMap_f hδ c₂ g).trans hw.symm)))⟩

/-- **The obstruction to lifting to hyperhomology.** Suppose that `H₁(G, M 2) ⟶ H₁(G, M 1)` is
injective, and let a zigzag join a class `x` of `H₃(C_G)` to a class `θ` of `H₂(G, M 0)`. Then `x`
comes from `H₃(G; C)` if and only if `θ` comes from `H₂(G, M 1)`. -/
theorem mem_range_groupHyperhomologyToCoinvariants_iff_of_mem_transgression
    [Mono (groupHomology.map (MonoidHom.id G) (δ 1) 1)] {θ : groupHomology (M 0) 2}
    (h : (x, θ) ∈ C.groupHyperhomologyTransgression e δ) :
    x ∈ LinearMap.range (C.groupHyperhomologyToCoinvariants 3).hom ↔
      θ ∈ LinearMap.range (groupHomology.map (MonoidHom.id G) (δ 0) 2).hom := by
  rw [← mk_zero_mem_groupHyperhomologyTransgression_iff hδ]
  constructor
  · intro h'
    exact mem_range_map_of_zero_mk_mem_groupHyperhomologyTransgression hδ
      (by simpa using sub_mem h h')
  · rintro ⟨η, rfl⟩
    simpa using sub_mem h (zero_mk_map_mem_groupHyperhomologyTransgression η)

end Differential

end HomologicalComplex

namespace TauCeti.configurationComplex

open HomologicalComplex

variable {k : Type u} [CommRing k] {G : Type u} [Group G] {X : Type u} [MulAction G X]

/-- The chain `(g) ⊗ [w]` goes to the class of the word `w`. -/
@[simp]
lemma zeroChainsToCoinvariants_homogeneousChain {n : ℕ} (g : Fin 1 → G) (w : Fin (n + 1) ↪ X) :
    ((configurationComplex k G X).zeroChainsToCoinvariants
        (fun p ↦ eqToIso (configurationComplex_X k G X p)) n).hom
      (TauCeti.groupHomology.homogeneousChain (Rep.ofMulAction k G _) g
        (MonoidAlgebra.single w 1)) = coinvariantsWord k G w := by
  rw [← coinvariantsWord_smul k (g 0) w, coinvariantsWord_def, zeroChainsToCoinvariants_def,
    eqToIso.inv]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  congr 2
  exact (TauCeti.groupHomology.chainsIso₀_hom_homogeneousChain g _).trans
    (Representation.ofMulAction_single _ _ _)

variable (k G X) in
/-- The transgression of the complex of ordered configurations: the pairs of a class of
`H₃(C_*(X)_G)` and a class of `H₂(G, C_0(X))` which are joined by a zigzag, see
`HomologicalComplex.groupHyperhomologyTransgression`. -/
abbrev transgression : Submodule k ((coinvariants k G X).homology 3 ×
    groupHomology (Rep.ofMulAction k G (Fin 1 ↪ X)) 2) :=
  (configurationComplex k G X).groupHyperhomologyTransgression
    (fun p ↦ eqToIso (configurationComplex_X k G X p))
    (fun p ↦ configurationDifferential k G X (p + 1))

/-- **The obstruction to lifting classes of configurations to hyperhomology.** Suppose that
`H₁(G, C_2(X)) ⟶ H₁(G, C_1(X))` is injective, and let a zigzag join a class `x` of `H₃(C_*(X)_G)` to
a class `θ` of `H₂(G, C_0(X))`. Then `x` comes from `H₃(G; C_*(X))` if and only if `θ` comes from
`H₂(G, C_1(X))`. -/
theorem mem_range_groupHyperhomologyToCoinvariants_iff_of_mem_transgression
    [Mono (homologyDifferential k G X 2 1)] {x : (coinvariants k G X).homology 3}
    {θ : groupHomology (Rep.ofMulAction k G (Fin 1 ↪ X)) 2} (h : (x, θ) ∈ transgression k G X) :
    x ∈ LinearMap.range
        ((configurationComplex k G X).groupHyperhomologyToCoinvariants 3).hom ↔
      θ ∈ LinearMap.range (homologyDifferential k G X 1 2).hom :=
  HomologicalComplex.mem_range_groupHyperhomologyToCoinvariants_iff_of_mem_transgression
    (C := configurationComplex k G X) (M := fun p ↦ Rep.ofMulAction k G (Fin (p + 1) ↪ X))
    (e := fun p ↦ eqToIso (configurationComplex_X k G X p))
    (δ := fun p ↦ configurationDifferential k G X (p + 1)) (fun p ↦ by simp) h

end TauCeti.configurationComplex
