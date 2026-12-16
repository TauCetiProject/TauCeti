/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.DecompositionMap.Induction
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.DecompositionMap.Surjectivity
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.GreenRing
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.InducedClasses
public import TauCeti.RepresentationTheory.GroupAlgebra.SimpleLift
public import TauCeti.RepresentationTheory.Induction.Brauer.FieldOfDefinition
public import TauCeti.RepresentationTheory.RepresentationRing.Injective

/-!
# Surjectivity of the decomposition map for a general finite group

Let `O` be a complete discrete valuation ring with fraction field `K` of characteristic zero
containing a primitive `e`-th root of unity, `e` the exponent of the finite group `G`, and let
`k` be the residue field of `O`, of arbitrary characteristic. Then the decomposition map
`TauCeti.decompositionMap : G₀(K[G]) →+ G₀(k[G])` is surjective, integrally: Brauer's induction
theorem places the unit of the representation ring of `G` among the classes induced from
elementary subgroups, the induced classes form an ideal of `G₀(k[G])` (the projection formula),
so the unit of `G₀(k[G])` is induced from elementary subgroups as well, and for an elementary
group the decomposition map is surjective since its Sylow subgroups are normal. In residue
characteristic zero the same conclusion comes from the simple-lift mechanism directly, every
simple `k[G]`-module being the reduction of a lattice with simple generic fibre.

Consequently the decomposition rows span: for pairwise non-isomorphic simple `k[G]`-modules
`(S i)` and `G`-stable free `O`-lattices `(L c)` whose scalar extensions exhaust the irreducible
`K[G]`-modules, the vectors `([k ⊗_O L c : S i])_i` span `ℤ^ι`
(`TauCeti.span_decompositionRows_eq_top`).

## Main results

* `TauCeti.one_mem_indClassesK0_isElementary_of_isPrimitiveRoot`: Brauer's induction theorem
  at the level of `G₀(K[G])`: the unit is induced from elementary subgroups.
* `TauCeti.decompositionMap_one`: the decomposition map sends `1` to `1`.
* `TauCeti.decompositionMap_surjective_of_isElementary`: surjectivity of the decomposition
  map for an elementary group, at the residue prime.
* `TauCeti.decompositionMap_surjective`: surjectivity of the decomposition map for a general
  finite group, in any residue characteristic.
* `TauCeti.span_decompositionRows_eq_top`: the decomposition rows span `ℤ^ι`.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics 42,
  Springer (1977), Part III, §16.1, Theorem 33.
* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge University Press
  (2016), Theorem 10.2.2 and Corollary 10.2.4, pp. 176–178.
-/

public section

open TensorProduct
open scoped MonoidAlgebra

namespace TauCeti

universe u

variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {K : Type u} [Field K] [Algebra O K] [IsFractionRing O K] [CharZero K]
  {G : Type u} [Group G] [Finite G]

/-! ### The Brauer unit identity at the level of `G₀(K[G])` -/

/-- The unit of the representation ring of `G` is induced from the elementary subgroups:
this is Brauer's induction theorem
`ClassFunction.one_mem_indVirtualCharacters_isElementary_of_isPrimitiveRoot`
transported along the character homomorphism, which is injective in characteristic zero
(`TauCeti.repRingCharacter_injective`), using that the character of an induced virtual
representation is the induced class function (`TauCeti.repRingCharacter_repRingInd`) and that
every virtual character is the character of a virtual representation
(`TauCeti.range_repRingCharacter`). -/
private theorem one_mem_iSup_repRingInd_range_of_isPrimitiveRoot {n : ℕ} [NeZero n] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) (hG : Monoid.exponent G ∣ n) :
    (1 : repRing K G) ∈
      ⨆ (E : Subgroup G) (_ : IsElementary E), (repRingInd K E).range := by
  have hBrauer := ClassFunction.one_mem_indVirtualCharacters_isElementary_of_isPrimitiveRoot
    (K := K) (G := G) hζ hG
  rw [ClassFunction.indVirtualCharacters_eq_closure_indFDRepCharacter] at hBrauer
  -- The motive: a class function is the character of a class induced from an elementary
  -- subgroup. It holds for the generators and is additive, so it holds on the closure.
  have key : ∃ x : repRing K G,
      x ∈ ⨆ (E : Subgroup G) (_ : IsElementary E), (repRingInd K E).range ∧
        repRingCharacter K G x = 1 := by
    refine AddSubgroup.closure_induction
      (p := fun f _ ↦ ∃ x : repRing K G,
        x ∈ ⨆ (E : Subgroup G) (_ : IsElementary E), (repRingInd K E).range ∧
          repRingCharacter K G x = f) ?_ ?_ ?_ ?_ hBrauer
    · intro f hf
      obtain ⟨E, hE, V, rfl⟩ := hf
      refine ⟨repRingInd K E (SplitK0.of V),
        le_iSup₂ (f := fun (E : Subgroup G) (_ : IsElementary E) ↦ (repRingInd K E).range)
          E hE ⟨SplitK0.of V, rfl⟩, ?_⟩
      rw [repRingCharacter_repRingInd, repRingCharacter_of]
    · exact ⟨0, AddSubgroup.zero_mem _, map_zero _⟩
    · intro f g _ _ hf hg
      obtain ⟨x, hx, hχx⟩ := hf
      obtain ⟨y, hy, hχy⟩ := hg
      exact ⟨x + y, AddSubgroup.add_mem _ hx hy, by rw [map_add, hχx, hχy]⟩
    · intro f _ hf
      obtain ⟨x, hx, hχx⟩ := hf
      exact ⟨-x, AddSubgroup.neg_mem _ hx, by rw [map_neg, hχx]⟩
  obtain ⟨x, hx, hχx⟩ := key
  have hx1 : x = 1 := repRingCharacter_injective (k := K) (G := G) (by rw [hχx, map_one])
  exact hx1 ▸ hx

/-- **Brauer's induction theorem at the level of `G₀(K[G])`.** Let `K` be a field of
characteristic zero containing a primitive `n`-th root of unity, where the exponent of the
finite group `G` divides `n`. Then the unit of `G₀(K[G])` is an integral combination of
classes induced from elementary subgroups: `(1 : G₀(K[G]))` lies in
`TauCeti.indClassesK0 K G (fun E ↦ IsElementary E)`. The character-level identity is
transported along `TauCeti.repRingToGroupAlgebraK0`, which commutes with induction
(`TauCeti.repRingToGroupAlgebraK0_repRingInd`). -/
theorem one_mem_indClassesK0_isElementary_of_isPrimitiveRoot {n : ℕ} [NeZero n] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) (hG : Monoid.exponent G ∣ n) :
    (1 : ExactK0 (finiteModulesExactStructure K[G])) ∈
      indClassesK0 K G (fun E ↦ IsElementary E) := by
  have hle : (⨆ (E : Subgroup G) (_ : IsElementary E), (repRingInd K E).range) ≤
      (indClassesK0 K G (fun E ↦ IsElementary E)).comap
        (repRingToGroupAlgebraK0 K G).toAddMonoidHom := by
    refine iSup₂_le fun E hE ↦ ?_
    rintro y ⟨x, rfl⟩
    rw [AddSubgroup.mem_comap, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
      repRingToGroupAlgebraK0_repRingInd]
    exact indK0_mem_indClassesK0 K hE _
  have h := hle (one_mem_iSup_repRingInd_range_of_isPrimitiveRoot (K := K) (G := G) hζ hG)
  rwa [AddSubgroup.mem_comap, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
    map_one] at h

/-! ### The decomposition map on the unit -/

omit [IsDomain O] [IsDiscreteValuationRing O] [Finite G] in
/-- The base change of the trivial representation on `O` is the trivial representation:
`A ⊗_O O` is identified with `A` by `TensorProduct.AlgebraTensorModule.rid`. -/
def baseChange_trivial_equiv {A : Type u} [CommRing A] [Algebra O A] :
    (Representation.baseChange A (Representation.trivial O G O)).Equiv
      (Representation.trivial A G A) where
  toLinearEquiv := TensorProduct.AlgebraTensorModule.rid O A A
  isIntertwining' g := by
    ext
    simp [Representation.baseChange_apply, Representation.trivial_apply]

/-- **The decomposition map sends `1` to `1`.** The unit of `G₀(K[G])` is the class of the
trivial line, which is the scalar extension of the trivial `O`-representation on `O`; its
decomposition image is the reduction class of that representation, the class of the trivial
line over the residue field. -/
@[simp]
theorem decompositionMap_one :
    decompositionMap (O := O) (K := K) (G := G) 1 = 1 := by
  have hK : (1 : ExactK0 (finiteModulesExactStructure K[G])) =
      ExactK0.of (FGModuleCat.of K[G]
        (Representation.baseChange K (Representation.trivial O G O)).asModule) := by
    rw [exactK0_one_eq_of_trivial]
    exact ExactK0.of_congr
      (Representation.asModuleLinearEquivOfEquiv
        (baseChange_trivial_equiv (O := O)).symm).toFGModuleCatIso
  rw [hK, decompositionMap_of_baseChange, reductionK0_def]
  refine (ExactK0.of_congr
    (Representation.asModuleLinearEquivOfEquiv
      (baseChange_trivial_equiv (O := O))).toFGModuleCatIso).trans ?_
  exact exactK0_one_eq_of_trivial.symm

/-! ### Surjectivity for elementary groups and in residue characteristic zero -/

section SurjectiveCases

variable [IsAdicComplete (IsLocalRing.maximalIdeal O) O]

/-- **Surjectivity of the decomposition map for an elementary group.** Let `O` be a complete
discrete valuation ring with fraction field `K` of characteristic zero and residue field of
characteristic `p`, and let `E` be a finite elementary group. Then the decomposition map
`d_E : G₀(K[E]) →+ G₀(k[E])` is surjective: an elementary group is nilpotent
(`TauCeti.IsElementary.isNilpotent`), so its Sylow `p`-subgroup is normal, with index prime
to `p`, and `TauCeti.decompositionMap_surjective_of_isPGroup` applies. -/
theorem decompositionMap_surjective_of_isElementary {p : ℕ} [Fact p.Prime]
    [CharP (IsLocalRing.ResidueField O) p] {E : Type u} [Group E] [Finite E]
    (hE : IsElementary E) :
    Function.Surjective (decompositionMap (O := O) (K := K) (G := E)) := by
  have : Group.IsNilpotent E := hE.isNilpotent
  let P : Sylow p E := Classical.arbitrary _
  have hquot : ¬ p ∣ Nat.card (E ⧸ (P : Subgroup E)) := by
    rw [← Subgroup.index_eq_card]
    exact P.not_dvd_index
  exact decompositionMap_surjective_of_isPGroup (K := K) P.isPGroup hquot

/-- In residue characteristic zero, the class of a simple module is in the range of the
decomposition map: the simple-lift mechanism
`TauCeti.exists_representation_and_baseChange_isSimpleModule_and_nonempty_linearEquiv_baseChange`
at `p = 0` supplies a lattice whose scalar extension has that reduction class. -/
private theorem exists_decompositionMap_eq_of_isSimpleModule_of_charZero
    [CharZero (IsLocalRing.ResidueField O)]
    (S : Type u) [AddCommGroup S] [Module (IsLocalRing.ResidueField O)[G] S]
    [Module.Finite (IsLocalRing.ResidueField O)[G] S]
    [IsSimpleModule (IsLocalRing.ResidueField O)[G] S]
    (hmod : Module (IsLocalRing.ResidueField O) S)
    (htow : IsScalarTower (IsLocalRing.ResidueField O)
      (IsLocalRing.ResidueField O)[G] S) :
    ∃ x : ExactK0 (finiteModulesExactStructure K[G]),
      decompositionMap (O := O) (K := K) (G := G) x =
        ExactK0.of (FGModuleCat.of (IsLocalRing.ResidueField O)[G] S) := by
  obtain ⟨W, _, _, ρ, hfree, hfin, -, ⟨e⟩⟩ :=
    TauCeti.exists_representation_and_baseChange_isSimpleModule_and_nonempty_linearEquiv_baseChange
      (O := O) (p := 0) K (by simpa using (Nat.card_pos (α := G)).ne') S
  refine ⟨ExactK0.of (FGModuleCat.of K[G] (Representation.baseChange K ρ).asModule), ?_⟩
  rw [decompositionMap_of_baseChange, reductionK0_def]
  exact ExactK0.of_congr e.toFGModuleCatIso

/-- **Surjectivity of the decomposition map in residue characteristic zero.** If the residue
field of `O` has characteristic zero, every simple module over it is the reduction of a
lattice with simple generic fibre, so every simple class of `G₀(k[G])` lies in the range of
the decomposition map, and the map is surjective. -/
theorem decompositionMap_surjective_of_charZero_residue
    [CharZero (IsLocalRing.ResidueField O)] :
    Function.Surjective (decompositionMap (O := O) (K := K) (G := G)) := by
  have : IsArtinianRing (IsLocalRing.ResidueField O)[G] :=
    IsArtinianRing.of_finite (IsLocalRing.ResidueField O)
      (IsLocalRing.ResidueField O)[G]
  have htop : (decompositionMap (O := O) (K := K) (G := G)).range = ⊤ :=
    addSubgroup_eq_top_of_forall_isSimpleModule_mem
      (R := (IsLocalRing.ResidueField O)[G])
      (H := (decompositionMap (O := O) (K := K) (G := G)).range) (by
      intro S _ _ _ _
      exact exists_decompositionMap_eq_of_isSimpleModule_of_charZero (O := O) (K := K) S
        (Module.restrictScalars (IsLocalRing.ResidueField O)
          (IsLocalRing.ResidueField O)[G] S)
        (IsScalarTower.restrictScalars (IsLocalRing.ResidueField O)
          (IsLocalRing.ResidueField O)[G] S))
  exact AddMonoidHom.range_eq_top.mp htop

/-! ### General surjectivity -/

/-- **Surjectivity of the decomposition map at the residue prime.** Let the residue field of
`O` have characteristic `p`, and suppose `K` contains a primitive root of unity of order the
exponent of `G`. Then `d_G` is surjective: the Brauer unit identity puts `1` among the
`K`-classes induced from elementary subgroups; `d` commutes with induction, so `1` lies in
the subgroup `J` of `G₀(k[G])` induced from elementary subgroups; `J` is an ideal
(`TauCeti.mul_mem_indClassesK0`, the projection formula), hence everything; and each class
induced from an elementary subgroup `E` is a `d_G`-image since `d_E` is surjective. -/
private theorem decompositionMap_surjective_of_charP {p : ℕ} [Fact p.Prime]
    [CharP (IsLocalRing.ResidueField O) p] {ζ : K}
    (hζ : IsPrimitiveRoot ζ (Monoid.exponent G)) :
    Function.Surjective (decompositionMap (O := O) (K := K) (G := G)) := by
  have hexp : NeZero (Monoid.exponent G) :=
    ⟨Monoid.exponent_ne_zero_of_finite⟩
  have h1K : (1 : ExactK0 (finiteModulesExactStructure K[G])) ∈
      indClassesK0 K G (fun E ↦ IsElementary E) :=
    one_mem_indClassesK0_isElementary_of_isPrimitiveRoot (K := K) (G := G) hζ dvd_rfl
  have hle : indClassesK0 K G (fun E ↦ IsElementary E) ≤
      (indClassesK0 (IsLocalRing.ResidueField O) G (fun E ↦ IsElementary E)).comap
        (decompositionMap (O := O) (K := K) (G := G)) := by
    refine (indClassesK0_le_iff K).2 fun E hE x ↦ ?_
    rw [AddSubgroup.mem_comap, decompositionMap_indK0]
    exact indK0_mem_indClassesK0 _ hE _
  have h1 : (1 : ExactK0 (finiteModulesExactStructure (IsLocalRing.ResidueField O)[G])) ∈
      indClassesK0 (IsLocalRing.ResidueField O) G (fun E ↦ IsElementary E) := by
    have h := hle h1K
    rwa [AddSubgroup.mem_comap, decompositionMap_one] at h
  have htop : indClassesK0 (IsLocalRing.ResidueField O) G (fun E ↦ IsElementary E) = ⊤ := by
    rw [AddSubgroup.eq_top_iff']
    intro z
    have h := mul_mem_indClassesK0 h1 z
    rwa [mul_one] at h
  have hrange : (decompositionMap (O := O) (K := K) (G := G)).range = ⊤ := by
    rw [← htop]
    refine le_antisymm (by rw [htop]; exact le_top) ((indClassesK0_le_iff _).2 fun E hE w ↦ ?_)
    obtain ⟨x, hx⟩ := decompositionMap_surjective_of_isElementary (O := O) (K := K) hE w
    exact ⟨indK0 K E x, by rw [decompositionMap_indK0, hx]⟩
  exact AddMonoidHom.range_eq_top.mp hrange

/-- **Surjectivity of the decomposition map for a general finite group.** Let `O` be a
complete discrete valuation ring with fraction field `K` of characteristic zero containing a
primitive `e`-th root of unity, `e` the exponent of `G`, and residue field of any
characteristic. Then the decomposition map `d_G : G₀(K[G]) →+ G₀(k[G])` is surjective,
integrally: in positive residue characteristic this is Brauer's induction theorem spread by
the projection formula (Serre, Part III, §16.1, Theorem 33; Webb, Theorem 10.2.2), and in
residue characteristic zero every simple class lifts directly. -/
theorem decompositionMap_surjective {ζ : K}
    (hζ : IsPrimitiveRoot ζ (Monoid.exponent G)) :
    Function.Surjective (decompositionMap (O := O) (K := K) (G := G)) := by
  by_cases h0 : CharZero (IsLocalRing.ResidueField O)
  · exact decompositionMap_surjective_of_charZero_residue (O := O) (K := K)
  · obtain ⟨p, hp⟩ := CharP.exists (IsLocalRing.ResidueField O)
    have : CharP (IsLocalRing.ResidueField O) p := hp
    rcases CharP.char_is_prime_or_zero (IsLocalRing.ResidueField O) p with hprime | rfl
    · have : Fact p.Prime := ⟨hprime⟩
      exact decompositionMap_surjective_of_charP (O := O) (K := K) hζ
    · have : CharZero (IsLocalRing.ResidueField O) := CharP.charP_to_charZero _
      exact decompositionMap_surjective_of_charZero_residue (O := O) (K := K)

end SurjectiveCases

/-! ### The span of the decomposition rows -/

/-- The classes of the scalar extensions `K ⊗_O L c` span `G₀(K[G])`: every class is an
integral combination of simple classes
(`TauCeti.addSubgroup_eq_top_of_forall_isSimpleModule_mem`), and the exhaustiveness
hypothesis `hexh` puts every simple class among the scalar extensions, through
`Representation.ofModule'` and `TauCeti.Representation.isIrreducible_ofModule'_iff`. -/
private theorem span_range_exactK0_baseChange_eq_top
    {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    {K : Type u} [Field K] [Algebra O K] [IsFractionRing O K] [CharZero K]
    {G : Type u} [Group G] [Finite G] {κ : Type u}
    (L : κ → Type u) [∀ c, AddCommGroup (L c)] [∀ c, Module O (L c)]
    [∀ c, Module.Free O (L c)] [∀ c, Module.Finite O (L c)]
    (ρ : ∀ c, Representation O G (L c))
    (hexh : ∀ (V : Type u) [AddCommGroup V] [Module K V]
      [FiniteDimensional K V] (σ : Representation K G V),
      σ.IsIrreducible →
        ∃ c, Nonempty (σ.Equiv (Representation.baseChange K (ρ c)))) :
    Submodule.span ℤ (Set.range fun c ↦
      (ExactK0.of (FGModuleCat.of K[G]
        (Representation.baseChange K (ρ c)).asModule) :
        ExactK0 (finiteModulesExactStructure K[G]))) = ⊤ := by
  have hfin : IsArtinianRing K[G] := IsArtinianRing.of_finite K K[G]
  have htop := addSubgroup_eq_top_of_forall_isSimpleModule_mem
    (R := K[G])
    (H := (Submodule.span ℤ (Set.range fun c ↦
      (ExactK0.of (FGModuleCat.of K[G]
        (Representation.baseChange K (ρ c)).asModule) :
        ExactK0 (finiteModulesExactStructure K[G])))).toAddSubgroup) (by
    intro V _ _ _ _
    let : Module K V := Module.restrictScalars K K[G] V
    have : IsScalarTower K K[G] V := IsScalarTower.restrictScalars K K[G] V
    have : Module.Finite K V := Module.Finite.trans K[G] V
    have hfd : FiniteDimensional K V := inferInstance
    let σ := Representation.ofModule' (k := K) (G := G) V
    have hσ : σ.IsIrreducible := by
      rw [Representation.isIrreducible_ofModule'_iff]
      exact inferInstance
    obtain ⟨c, ⟨e⟩⟩ := hexh V σ hσ
    have hEq : (ExactK0.of (FGModuleCat.of K[G] V) :
        ExactK0 (finiteModulesExactStructure K[G])) =
        ExactK0.of (FGModuleCat.of K[G]
          (Representation.baseChange K (ρ c)).asModule) :=
      ExactK0.of_congr ((Representation.ofModule'AsModuleEquiv V).symm.trans
        (Representation.asModuleLinearEquivOfEquiv e)).toFGModuleCatIso
    rw [hEq]
    exact Submodule.subset_span (Set.mem_range_self c))
  exact Submodule.toAddSubgroup_eq_top.mp htop

/-- The class `[S j]` is an integral combination of reduction classes: a preimage `x` of
`[S j]` under the decomposition map is a combination of the scalar extensions
`K ⊗_O L c`, and the decomposition map is additive and sends the class of a scalar
extension to the reduction class (`TauCeti.decompositionMap_of_baseChange`), by induction
on the span membership of `x`. -/
private theorem exactK0OfFamily_mem_span_reductionK0
    {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [CharZero O]
    {G : Type u} [Group G] [Finite G] {ι κ : Type u} [Finite ι]
    (S : ι → FGModuleCat.{u} (MonoidAlgebra (IsLocalRing.ResidueField O) G))
    [∀ i, IsSimpleModule (MonoidAlgebra (IsLocalRing.ResidueField O) G) (S i)]
    (L : κ → Type u) [∀ c, AddCommGroup (L c)] [∀ c, Module O (L c)]
    [∀ c, Module.Free O (L c)] [∀ c, Module.Finite O (L c)]
    (ρ : ∀ c, Representation O G (L c))
    [∀ c, IsNoetherian (MonoidAlgebra (IsLocalRing.ResidueField O) G)
      (Representation.baseChange (IsLocalRing.ResidueField O) (ρ c)).asModule]
    [∀ c, IsArtinian (MonoidAlgebra (IsLocalRing.ResidueField O) G)
      (Representation.baseChange (IsLocalRing.ResidueField O) (ρ c)).asModule]
    [IsArtinianRing (IsLocalRing.ResidueField O)[G]] (j : ι)
    (x : ExactK0 (finiteModulesExactStructure (FractionRing O)[G]))
    (hx : decompositionMap (O := O) (K := FractionRing O) (G := G) x =
      exactK0OfFamily S j)
    (hxspan : x ∈ Submodule.span ℤ (Set.range fun c ↦
      ExactK0.of (FGModuleCat.of (FractionRing O)[G]
        (Representation.baseChange (FractionRing O) (ρ c)).asModule))) :
    exactK0OfFamily S j ∈ Submodule.span ℤ (Set.range fun c ↦
      reductionK0 (IsLocalRing.ResidueField O) (ρ c)) := by
  rw [← hx]
  clear hx
  induction hxspan using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨c, rfl⟩ := hy
    rw [decompositionMap_of_baseChange]
    exact Submodule.subset_span (Set.mem_range_self c)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul a y _ hy => rw [map_zsmul]; exact Submodule.smul_mem _ a hy

/-- The `j`-th standard basis vector of `ℤ^ι` is the Jordan–Hölder coordinate vector of
the class `[S j]`: the coordinate map `Ψ` sends `[S j]` to `Pi.single j 1` by the
Kronecker-delta computation `TauCeti.jordanHolderCoordinate_exactK0OfFamily`, and it sends
the reduction class of `ρ c` to the decomposition row of `c`, by
`TauCeti.jordanHolderCoordinate_of` and `TauCeti.reductionK0_def`. -/
private theorem pi_single_mem_span_of_mem_span_reductionK0
    {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [CharZero O]
    {G : Type u} [Group G] [Finite G] {ι κ : Type u} [Finite ι] [DecidableEq ι]
    (S : ι → FGModuleCat.{u} (MonoidAlgebra (IsLocalRing.ResidueField O) G))
    [∀ i, IsSimpleModule (MonoidAlgebra (IsLocalRing.ResidueField O) G) (S i)]
    (hSnoniso : Pairwise fun i j ↦
      IsEmpty ((S i : Type u) ≃ₗ[MonoidAlgebra (IsLocalRing.ResidueField O) G] S j))
    (L : κ → Type u) [∀ c, AddCommGroup (L c)] [∀ c, Module O (L c)]
    [∀ c, Module.Free O (L c)] [∀ c, Module.Finite O (L c)]
    (ρ : ∀ c, Representation O G (L c))
    [∀ c, IsNoetherian (MonoidAlgebra (IsLocalRing.ResidueField O) G)
      (Representation.baseChange (IsLocalRing.ResidueField O) (ρ c)).asModule]
    [∀ c, IsArtinian (MonoidAlgebra (IsLocalRing.ResidueField O) G)
      (Representation.baseChange (IsLocalRing.ResidueField O) (ρ c)).asModule]
    [IsArtinianRing (IsLocalRing.ResidueField O)[G]] (j : ι)
    (hmem : exactK0OfFamily S j ∈ Submodule.span ℤ (Set.range fun c ↦
      reductionK0 (IsLocalRing.ResidueField O) (ρ c))) :
    Pi.single j 1 ∈ Submodule.span ℤ (Set.range fun c i =>
      (TauCeti.jordanHolderMultiplicity (MonoidAlgebra (IsLocalRing.ResidueField O) G)
        (Representation.baseChange (IsLocalRing.ResidueField O) (ρ c)).asModule (S i) : ℤ)) := by
  let Ψ : ExactK0 (finiteModulesExactStructure (IsLocalRing.ResidueField O)[G]) →ₗ[ℤ]
      (ι → ℤ) :=
    LinearMap.pi fun i ↦
      (jordanHolderCoordinate (IsLocalRing.ResidueField O)[G] (S i)).toIntLinearMap
  -- By the definition of `LinearMap.pi` and of `AddMonoidHom.toIntLinearMap`, applying
  -- `Ψ` to a class and then evaluating at `i` is definitionally the `i`-th
  -- Jordan–Hölder coordinate of that class; the two `show … from rfl` steps in `hΨj`
  -- and `hΨc` record exactly this definitional unfolding, nothing more.
  have hΨj : Ψ (exactK0OfFamily S j) = Pi.single j 1 := by
    funext i
    rw [show Ψ (exactK0OfFamily S j) i =
        jordanHolderCoordinate (IsLocalRing.ResidueField O)[G] (S i) (exactK0OfFamily S j) from rfl,
      jordanHolderCoordinate_exactK0OfFamily S hSnoniso i j, Pi.single_apply]
    by_cases h : j = i
    · subst h; simp
    · have h' : i ≠ j := fun hh ↦ h hh.symm
      simp [h, h']
  have hΨc : ∀ c, Ψ (reductionK0 (IsLocalRing.ResidueField O) (ρ c)) =
      fun i => (TauCeti.jordanHolderMultiplicity
        (MonoidAlgebra (IsLocalRing.ResidueField O) G)
        (Representation.baseChange (IsLocalRing.ResidueField O) (ρ c)).asModule (S i) : ℤ) := by
    intro c
    funext i
    rw [show Ψ (reductionK0 (IsLocalRing.ResidueField O) (ρ c)) i =
        jordanHolderCoordinate (IsLocalRing.ResidueField O)[G] (S i)
          (reductionK0 (IsLocalRing.ResidueField O) (ρ c)) from rfl,
      reductionK0_def, jordanHolderCoordinate_of]
  have hΨrange : Ψ '' Set.range (fun c ↦ reductionK0 (IsLocalRing.ResidueField O) (ρ c)) =
      Set.range (fun c i => (TauCeti.jordanHolderMultiplicity
        (MonoidAlgebra (IsLocalRing.ResidueField O) G)
        (Representation.baseChange (IsLocalRing.ResidueField O) (ρ c)).asModule (S i) : ℤ)) := by
    ext f
    constructor
    · rintro ⟨y, ⟨c, rfl⟩, rfl⟩
      exact ⟨c, (hΨc c).symm⟩
    · rintro ⟨c, rfl⟩
      exact ⟨reductionK0 (IsLocalRing.ResidueField O) (ρ c), ⟨c, rfl⟩, hΨc c⟩
  have hmap := Submodule.mem_map_of_mem (f := Ψ) hmem
  rwa [Submodule.map_span, hΨj, hΨrange] at hmap

/-- The `j`-th standard basis vector of `ℤ^ι` lies in the span of the decomposition rows:
it is the Jordan–Hölder coordinate vector of the class `[S j]`, that class is a decomposition
image by `TauCeti.decompositionMap_surjective`, its preimage is a combination of the scalar
extensions `K ⊗_O L c` by `span_range_exactK0_baseChange_eq_top`, and the coordinates of the
reduction class of `ρ c` are the row entries, by `TauCeti.jordanHolderCoordinate_of` and
`TauCeti.reductionK0_def`. The Kronecker-delta computation is
`TauCeti.jordanHolderCoordinate_exactK0OfFamily`. -/
private theorem pi_single_mem_span_decompositionRows
    {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [CharZero O]
    {G : Type u} [Group G] [Finite G] {ι κ : Type u} [Finite ι] [DecidableEq ι]
    (S : ι → FGModuleCat.{u} (MonoidAlgebra (IsLocalRing.ResidueField O) G))
    [∀ i, IsSimpleModule (MonoidAlgebra (IsLocalRing.ResidueField O) G) (S i)]
    (hSnoniso : Pairwise fun i j ↦
      IsEmpty ((S i : Type u) ≃ₗ[MonoidAlgebra (IsLocalRing.ResidueField O) G] S j))
    (L : κ → Type u) [∀ c, AddCommGroup (L c)] [∀ c, Module O (L c)]
    [∀ c, Module.Free O (L c)] [∀ c, Module.Finite O (L c)]
    (ρ : ∀ c, Representation O G (L c))
    [∀ c, IsNoetherian (MonoidAlgebra (IsLocalRing.ResidueField O) G)
      (Representation.baseChange (IsLocalRing.ResidueField O) (ρ c)).asModule]
    [∀ c, IsArtinian (MonoidAlgebra (IsLocalRing.ResidueField O) G)
      (Representation.baseChange (IsLocalRing.ResidueField O) (ρ c)).asModule]
    (hexh : ∀ (V : Type u) [AddCommGroup V] [Module (FractionRing O) V]
      [FiniteDimensional (FractionRing O) V] (σ : Representation (FractionRing O) G V),
      σ.IsIrreducible →
        ∃ c, Nonempty (σ.Equiv (Representation.baseChange (FractionRing O) (ρ c))))
    {ζ : FractionRing O} (hζ : IsPrimitiveRoot ζ (Monoid.exponent G)) (j : ι) :
    Pi.single j 1 ∈ Submodule.span ℤ (Set.range fun c i =>
      (TauCeti.jordanHolderMultiplicity (MonoidAlgebra (IsLocalRing.ResidueField O) G)
        (Representation.baseChange (IsLocalRing.ResidueField O) (ρ c)).asModule (S i) : ℤ)) := by
  classical
  have : IsArtinianRing (IsLocalRing.ResidueField O)[G] :=
    IsArtinianRing.of_finite (IsLocalRing.ResidueField O)
      (IsLocalRing.ResidueField O)[G]
  obtain ⟨x, hx⟩ := decompositionMap_surjective (O := O) (K := FractionRing O) (G := G) hζ
    (exactK0OfFamily S j)
  have hxspan : x ∈ Submodule.span ℤ (Set.range fun c ↦
      ExactK0.of (FGModuleCat.of (FractionRing O)[G]
        (Representation.baseChange (FractionRing O) (ρ c)).asModule)) := by
    rw [span_range_exactK0_baseChange_eq_top L ρ hexh]
    exact Submodule.mem_top
  exact pi_single_mem_span_of_mem_span_reductionK0 S hSnoniso L ρ j
    (exactK0OfFamily_mem_span_reductionK0 S L ρ j x hx hxspan)

/-- **The decomposition rows span.** Let `O` be a complete discrete valuation ring with
`CharZero O`, fraction field `K = FractionRing O` containing a primitive `e`-th root of unity
(`e` the exponent of `G`), and residue field `k` of any characteristic. Let `(S i)` be
pairwise non-isomorphic simple `k[G]`-modules and `(L c)` `G`-stable free `O`-lattices of
finite rank such that every irreducible `K[G]`-module is isomorphic to some `K ⊗_O L c`.
Then the vectors `([k ⊗_O L c : S i])_i` span `ℤ^ι`: every class of `G₀(k[G])` is an integral
combination of reductions of lattices (Webb, remark after Corollary 10.2.4, p. 178; the
decomposition matrix has full rank by Corollary 10.2.4). -/
theorem span_decompositionRows_eq_top {G O : Type u} [Group G] [Finite G] [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    [CharZero O] {ζ : FractionRing O} (hζ : IsPrimitiveRoot ζ (Monoid.exponent G))
    {ι κ : Type u} [Finite ι]
    (S : ι → FGModuleCat.{u} (MonoidAlgebra (IsLocalRing.ResidueField O) G))
    [∀ i, IsSimpleModule (MonoidAlgebra (IsLocalRing.ResidueField O) G) (S i)]
    (hSnoniso : Pairwise fun i j ↦
      IsEmpty ((S i : Type u) ≃ₗ[MonoidAlgebra (IsLocalRing.ResidueField O) G] S j))
    (L : κ → Type u) [∀ c, AddCommGroup (L c)] [∀ c, Module O (L c)]
    [∀ c, Module.Free O (L c)] [∀ c, Module.Finite O (L c)]
    (ρ : ∀ c, Representation O G (L c))
    [∀ c, IsNoetherian (MonoidAlgebra (IsLocalRing.ResidueField O) G)
      (Representation.baseChange (IsLocalRing.ResidueField O) (ρ c)).asModule]
    [∀ c, IsArtinian (MonoidAlgebra (IsLocalRing.ResidueField O) G)
      (Representation.baseChange (IsLocalRing.ResidueField O) (ρ c)).asModule]
    (hexh : ∀ (V : Type u) [AddCommGroup V] [Module (FractionRing O) V]
      [FiniteDimensional (FractionRing O) V] (σ : Representation (FractionRing O) G V),
      σ.IsIrreducible →
        ∃ c, Nonempty (σ.Equiv (Representation.baseChange (FractionRing O) (ρ c)))) :
    Submodule.span ℤ (Set.range fun c i =>
      (TauCeti.jordanHolderMultiplicity (MonoidAlgebra (IsLocalRing.ResidueField O) G)
        (Representation.baseChange (IsLocalRing.ResidueField O) (ρ c)).asModule (S i) : ℤ)) =
      ⊤ := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  refine Submodule.eq_top_iff'.2 fun f ↦ ?_
  have hsum : f = ∑ i, (f i) • Pi.single i (1 : ℤ) := pi_eq_sum_univ' f
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
    (pi_single_mem_span_decompositionRows S hSnoniso L ρ hexh hζ i)

end TauCeti
