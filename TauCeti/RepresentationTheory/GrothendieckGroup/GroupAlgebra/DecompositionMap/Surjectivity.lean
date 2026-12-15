/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.DecompositionMap.Basic
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.SimpleLift
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.SimpleBasis
public import TauCeti.GroupTheory.Elementary

/-!
# Surjectivity of the decomposition map for groups with a normal Sylow subgroup

Let `O` be a complete discrete valuation ring with fraction field `K` of characteristic zero
and residue field `k` of characteristic `p`, and let `E` be a finite group with a normal
Sylow `p`-subgroup `Q`, in the sense that `Q` is a `p`-group and the quotient `E ⧸ Q` has
order prime to `p`. Then the decomposition map
`TauCeti.decompositionMap : G₀(K[E]) →+ G₀(k[E])` is surjective: every class in `G₀(k[E])`
is an integral combination of reduction classes of stable lattices in finite-dimensional
representations of `E` over `K`, so every class has a virtual preimage under the
decomposition map. Indeed, every finitely generated `k[E]`-module has finite length, so it suffices
to hit the class of a simple module, and a simple module is the reduction of a free
`O`-lattice with simple generic fibre by
`IsPGroup.exists_reductionK0_eq_exactK0_of_isSimpleModule`.

In particular the decomposition map of a `p`-elementary group is surjective, since such a
group is the internal direct product of a cyclic group of order prime to `p` and a
`p`-group centralising it, so its `p`-factor is a normal Sylow `p`-subgroup.

## Main results

* `TauCeti.decompositionMap_of_baseChange`: the decomposition map sends the class of the
  scalar extension of an `O`-representation on a free module of finite rank to its
  reduction class.
* `TauCeti.surjective_decompositionMap_of_isPGroup`: surjectivity of the decomposition map
  for a group with a finite normal `p`-subgroup of index prime to `p`.
* `TauCeti.surjective_decompositionMap_of_isPElementary`: surjectivity of the decomposition
  map for a `p`-elementary group.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics 42,
  Springer (1977), Part III, §16.1.
* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge University Press
  (2016), §10.2.
-/

public section

open TensorProduct
open scoped MonoidAlgebra

namespace TauCeti

universe u

variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {K : Type u} [Field K] [Algebra O K] [IsFractionRing O K] [CharZero K]

section BaseChange

variable {E : Type u} [Group E] [Finite E] {W : Type u} [AddCommGroup W] [Module O W]

omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K] [CharZero K] in
/-- Every vector `1 ⊗ y` of `K ⊗_O W` lies in the `O`-span of the vectors `1 ⊗ bᵢ`,
for an `O`-basis `b` of `W`: the `bᵢ` span `W`, and `y ↦ 1 ⊗ y` is `O`-linear. -/
private theorem one_tmul_mem_span [Module.Free O W]
    (b : Module.Basis (Module.Free.ChooseBasisIndex O W) O W)
    (y : W) : (1 : K) ⊗ₜ[O] y ∈ Submodule.span O (Set.range (b.baseChange K)) := by
  have h : ∀ y ∈ Submodule.span O (Set.range b),
      (1 : K) ⊗ₜ[O] y ∈ Submodule.span O (Set.range (b.baseChange K)) := by
    intro y hy
    refine Submodule.span_induction (p := fun y _ ↦
      (1 : K) ⊗ₜ[O] y ∈ Submodule.span O (Set.range (b.baseChange K))) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨j, rfl⟩
      rw [← Module.Basis.baseChange_apply]
      exact Submodule.subset_span ⟨j, rfl⟩
    · simp
    · intro x y _ _ hx hy
      rw [TensorProduct.tmul_add]
      exact Submodule.add_mem _ hx hy
    · intro r x _ hx
      rw [TensorProduct.tmul_smul]
      exact Submodule.smul_mem _ _ hx
  exact h y (by rw [b.span_eq]; exact Submodule.mem_top)

omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K] [CharZero K] [Finite E] in
/-- The `O`-span of the vectors `1 ⊗ bᵢ` in `K ⊗_O W`, for an `O`-basis `b` of `W`, is
stable under the scalar extension of a representation `ρ` of `E` on `W`: the action sends
`1 ⊗ bᵢ` to `1 ⊗ ρ(g) bᵢ`, which is an `O`-combination of the spanning vectors. -/
private theorem mem_span_one_tmul_baseChange [Module.Free O W] {ρ : Representation O E W}
    (b : Module.Basis (Module.Free.ChooseBasisIndex O W) O W) (g : E)
    {x : K ⊗[O] W} (hx : x ∈ Submodule.span O (Set.range (b.baseChange K))) :
    (Representation.baseChange K ρ) g x ∈ Submodule.span O (Set.range (b.baseChange K)) := by
  have hmap : Submodule.map (((Representation.baseChange K ρ).restrictScalars O) g)
      (Submodule.span O (Set.range (b.baseChange K))) ≤
      Submodule.span O (Set.range (b.baseChange K)) := by
    rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change ((Representation.baseChange K ρ).restrictScalars O) g ((b.baseChange K) i) ∈
      Submodule.span O (Set.range (b.baseChange K))
    rw [Representation.restrictScalars_apply, Module.Basis.baseChange_apply,
      Representation.baseChange_apply, LinearMap.baseChange_tmul]
    exact one_tmul_mem_span b _
  have hmem : (Representation.baseChange K ρ) g x ∈
      Submodule.map (((Representation.baseChange K ρ).restrictScalars O) g)
        (Submodule.span O (Set.range (b.baseChange K))) := by
    rw [Submodule.mem_map]
    exact ⟨x, hx, by rw [Representation.restrictScalars_apply]⟩
  exact hmap hmem

omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K] [CharZero K]
  [Finite E] in
/-- Scalar extension commutes with the inclusion `x ↦ 1 ⊗ x` of a module in its
scalar extension: `(K ⊗_O ρ)(g) (1 ⊗ x) = 1 ⊗ ρ(g) x`. -/
private theorem baseChange_one_tmul [Module.Free O W] {ρ : Representation O E W}
    (g : E) (x : W) :
    (Representation.baseChange K ρ) g ((1 : K) ⊗ₜ[O] x) = (1 : K) ⊗ₜ[O] (ρ g x) := by
  classical
  let b := Module.Free.chooseBasis O W
  have hL : ((Representation.baseChange K ρ) g).restrictScalars O ∘ₗ
      (TensorProduct.mk O K W 1) = (TensorProduct.mk O K W 1) ∘ₗ (ρ g) := by
    refine b.ext fun i ↦ ?_
    simp [Representation.baseChange_apply, LinearMap.baseChange_tmul]
  have h := LinearMap.congr_fun hL x
  exact h

omit [IsDomain O] [IsDiscreteValuationRing O] [CharZero K] [Finite E] in
/-- **The canonical stable lattice in a scalar extension.** For a representation `ρ` of
`E` on a free `O`-module `W`, the `O`-span of the vectors `1 ⊗ bᵢ`, for an `O`-basis `b`
of `W`, is a stable full lattice in the scalar extension `K ⊗_O W` whose associated
representation is `ρ` itself, through the comparison of the two bases. -/
private theorem baseChange_stableLattice_equiv [Module.Free O W] [Module.Finite O W]
    (ρ : Representation O E W) :
    ∃ L : Subrepresentation ((Representation.baseChange K ρ).restrictScalars O),
      L.toSubmodule.IsFullLattice K ∧ Nonempty (L.toRepresentation.Equiv ρ) := by
  classical
  let b := Module.Free.chooseBasis O W
  let L : Subrepresentation ((Representation.baseChange K ρ).restrictScalars O) :=
    ⟨Submodule.span O (Set.range (b.baseChange K)), fun g x hx ↦ by
      rw [Representation.restrictScalars_apply]
      exact mem_span_one_tmul_baseChange b g hx⟩
  have hinj : Function.Injective fun r : O ↦ r • (1 : K) := by
    intro a b hab
    apply FaithfulSMul.algebraMap_injective O K
    simpa [Algebra.smul_def] using hab
  have hli : LinearIndependent O (b.baseChange K) :=
    (b.baseChange K).linearIndependent.restrict_scalars hinj
  have hfull : L.toSubmodule.IsFullLattice K :=
    Submodule.IsFullLattice.span_range_basis K (b.baseChange K)
  let bL : Module.Basis (Module.Free.ChooseBasisIndex O W) O L.toSubmodule :=
    Module.Basis.span hli
  let e : W ≃ₗ[O] L.toSubmodule := b.repr.trans bL.repr.symm
  have hcoeL : (L.toSubmodule.subtype).comp e.toLinearMap =
      TensorProduct.mk O K W 1 := by
    refine b.ext fun i ↦ ?_
    have hei : e.toLinearMap (b i) = bL i := by
      simp [e]
    rw [LinearMap.comp_apply, hei]
    exact (Module.Basis.coe_span_apply hli i).trans
      (Module.Basis.baseChange_apply (S := K) (b := b) (i := i))
  have hcoe : ∀ x : W, (e x : K ⊗[O] W) = (TensorProduct.mk O K W) 1 x :=
    fun x ↦ LinearMap.congr_fun hcoeL x
  have heq : ∀ g : E, ∀ x : W, e (ρ g x) = L.toRepresentation g (e x) := by
    intro g x
    apply Subtype.ext
    calc (e (ρ g x) : K ⊗[O] W) = (TensorProduct.mk O K W) 1 (ρ g x) := hcoe _
      _ = (Representation.baseChange K ρ) g ((TensorProduct.mk O K W) 1 x) :=
        (baseChange_one_tmul g x).symm
      _ = (L.toRepresentation g (e x) : K ⊗[O] W) := by
        rw [Subrepresentation.coe_toRepresentation_apply,
          Representation.restrictScalars_apply, hcoe]
  refine ⟨L, hfull, ⟨Representation.Equiv.mk e.symm fun g ↦ ?_⟩⟩
  apply LinearMap.ext fun y ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [LinearEquiv.symm_apply_eq, heq, LinearEquiv.apply_symm_apply]

/-- **The decomposition map on the class of a scalar extension.** For a representation
`ρ` of a finite group `E` on a free `O`-module `W` of finite rank, the decomposition map
sends the class of the scalar extension `K ⊗_O W` of `ρ` to the reduction class of `ρ`:
the `O`-span of `1 ⊗ bᵢ`, for an `O`-basis `b` of `W`, is a stable full lattice in the
scalar extension whose associated representation is `ρ` itself. -/
theorem decompositionMap_of_baseChange [Module.Free O W] [Module.Finite O W]
    (ρ : Representation O E W) :
    decompositionMap (O := O) (K := K) (G := E)
        (ExactK0.of (FGModuleCat.of K[E]
          (Representation.baseChange K ρ).asModule)) =
      reductionK0 (IsLocalRing.ResidueField O) ρ := by
  obtain ⟨L, hfull, ⟨e⟩⟩ := baseChange_stableLattice_equiv (K := K) ρ
  have hstep := decompositionMap_of (O := O) (K := K) (G := E)
    (Representation.baseChange K ρ) L
  have _hfin : Module.Finite O L.toSubmodule := Submodule.IsLattice.finite K _
  rw [hstep]
  exact reductionK0_congr (IsLocalRing.ResidueField O) e

end BaseChange

section Surjective

variable [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  {p : ℕ} [Fact p.Prime] [CharP (IsLocalRing.ResidueField O) p]
  {E : Type u} [Group E] [Finite E]

/-- **The class of a simple module is a decomposition row.** For a simple
`k[E]`-module `S`, where `k` is the residue field of `O`, there is a class in `G₀(K[E])`
mapping to `[S]` under the decomposition map: the lattice supplied by
`IsPGroup.exists_reductionK0_eq_exactK0_of_isSimpleModule` has scalar extension whose
class maps to the reduction class of the lattice, which is `[S]`. -/
private theorem exists_decompositionMap_eq_of_isSimpleModule
    {Q : Subgroup E} (hQ : IsPGroup p Q) [Q.Normal] [Finite Q]
    (hquot : ¬ p ∣ Nat.card (E ⧸ Q))
    (S : Type u) [AddCommGroup S] [Module (IsLocalRing.ResidueField O)[E] S]
    [Module.Finite (IsLocalRing.ResidueField O)[E] S]
    [IsSimpleModule (IsLocalRing.ResidueField O)[E] S]
    (hmod : Module (IsLocalRing.ResidueField O) S)
    (htow : IsScalarTower (IsLocalRing.ResidueField O)
      (IsLocalRing.ResidueField O)[E] S) :
    ∃ x : ExactK0 (finiteModulesExactStructure K[E]),
      decompositionMap (O := O) (K := K) (G := E) x =
        ExactK0.of (FGModuleCat.of (IsLocalRing.ResidueField O)[E] S) := by
  obtain ⟨W, _, _, ρ, hfree, hfin, -, hred⟩ :=
    hQ.exists_reductionK0_eq_exactK0_of_isSimpleModule (O := O) (p := p) K hquot S
  exact ⟨ExactK0.of (FGModuleCat.of K[E] (Representation.baseChange K ρ).asModule),
    (decompositionMap_of_baseChange ρ).trans hred⟩

/-- **Every actual module class in `G₀(k[E])` has a preimage under the decomposition
map**, for `E` finite: finitely generated modules over the Artinian ring `k[E]` have
finite length, and induction on a simple-quotient filtration expresses the class of a
module as a sum of simple classes, each of which has a preimage. -/
private theorem exists_decompositionMap_eq_exactK0_of
    {Q : Subgroup E} (hQ : IsPGroup p Q) [Q.Normal] [Finite Q]
    (hquot : ¬ p ∣ Nat.card (E ⧸ Q))
    (M : FGModuleCat.{u} (IsLocalRing.ResidueField O)[E]) :
    ∃ x : ExactK0 (finiteModulesExactStructure K[E]),
      decompositionMap (O := O) (K := K) (G := E) x = ExactK0.of M := by
  classical
  have hart : IsArtinianRing (IsLocalRing.ResidueField O)[E] :=
    IsArtinianRing.of_finite (IsLocalRing.ResidueField O) _
  have hfinite : IsFiniteLength (IsLocalRing.ResidueField O)[E] (M : Type u) :=
    isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
  refine IsFiniteLength.rec (motive := fun (X : Type u) [AddCommGroup X]
      [Module (IsLocalRing.ResidueField O)[E] X] _ ↦
      ∀ hX : Module.Finite (IsLocalRing.ResidueField O)[E] X,
        ∃ x : ExactK0 (finiteModulesExactStructure K[E]),
          decompositionMap (O := O) (K := K) (G := E) x =
            ExactK0.of (@FGModuleCat.of (IsLocalRing.ResidueField O)[E] _ X _ _ hX))
    ?_ ?_ hfinite inferInstance
  · intro X _ _ _ hX
    let _ : Module.Finite (IsLocalRing.ResidueField O)[E] X := hX
    have hzero : CategoryTheory.Limits.IsZero
        (FGModuleCat.of (IsLocalRing.ResidueField O)[E] X) :=
      CategoryTheory.Limits.IsZero.of_full_of_faithful_of_isZero
        (ModuleCat.isFG _).ι (FGModuleCat.of (IsLocalRing.ResidueField O)[E] X)
          (ModuleCat.isZero_of_subsingleton
            (ModuleCat.of (IsLocalRing.ResidueField O)[E] X))
    exact ⟨0, by rw [map_zero, ExactK0.of_eq_zero_of_isZero hzero]⟩
  · intro X _ _ N _ hN ih hX
    let _ : Module.Finite (IsLocalRing.ResidueField O)[E] X := hX
    let _ : IsNoetherian (IsLocalRing.ResidueField O)[E] N :=
      (isFiniteLength_iff_isNoetherian_isArtinian.mp hN).1
    let _ : IsArtinian (IsLocalRing.ResidueField O)[E] N :=
      (isFiniteLength_iff_isNoetherian_isArtinian.mp hN).2
    let _ : Module.Finite (IsLocalRing.ResidueField O)[E] N := inferInstance
    obtain ⟨xN, hxN⟩ := ih inferInstance
    obtain ⟨xQ, hxQ⟩ := exists_decompositionMap_eq_of_isSimpleModule (O := O) (K := K)
      hQ hquot (X ⧸ N)
      (Module.restrictScalars (IsLocalRing.ResidueField O)
        (IsLocalRing.ResidueField O)[E] (X ⧸ N))
      (IsScalarTower.restrictScalars (IsLocalRing.ResidueField O)
        (IsLocalRing.ResidueField O)[E] (X ⧸ N))
    refine ⟨xN + xQ, ?_⟩
    rw [map_add, hxN, hxQ, exactK0_of_eq_submodule_add_quotient _ N]

/-- **Surjectivity of the decomposition map for a group with a normal Sylow
`p`-subgroup.** Let `O` be a complete discrete valuation ring with fraction field `K` of
characteristic zero and residue field `k` of characteristic `p`, and let `E` be a finite
group with a finite normal `p`-subgroup `Q` whose quotient has order prime to `p`. Then
the decomposition map `d_E : G₀(K[E]) →+ G₀(k[E])` is surjective. -/
theorem surjective_decompositionMap_of_isPGroup
    {Q : Subgroup E} (hQ : IsPGroup p Q) [Q.Normal] [Finite Q]
    (hquot : ¬ p ∣ Nat.card (E ⧸ Q)) :
    Function.Surjective (decompositionMap (O := O) (K := K) (G := E)) := by
  intro y
  induction y using ExactK0.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of M => exact exists_decompositionMap_eq_exactK0_of hQ hquot M
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, ha, hb]⟩
  | neg x hx =>
    obtain ⟨a, ha⟩ := hx
    exact ⟨-a, by rw [map_neg, ha]⟩

/-- **Surjectivity of the decomposition map for a `p`-elementary group.** Let `O` be a
complete discrete valuation ring with fraction field `K` of characteristic zero and
residue field `k` of characteristic `p`, and let `E` be a finite `p`-elementary group.
Then the decomposition map `d_E : G₀(K[E]) →+ G₀(k[E])` is surjective: writing `E` as the
internal direct product of a cyclic group `C` of order prime to `p` and a `p`-group `P`
centralising `C`, the factor `P` is normal in `E`, and `E ⧸ P` has the order of `C`,
prime to `p`. -/
theorem surjective_decompositionMap_of_isPElementary (hE : IsPElementary p E) :
    Function.Surjective (decompositionMap (O := O) (K := K) (G := E)) := by
  obtain ⟨C, P, -, hCp, hP, hcomm, hcompl⟩ := isPElementary_def.mp hE
  have hPnorm : P.Normal := by
    refine ⟨fun n hn g ↦ ?_⟩
    obtain ⟨⟨a, b⟩, hg⟩ := hcompl.2 g
    have hbn : (b : E) * n * (b : E)⁻¹ ∈ P :=
      P.mul_mem (P.mul_mem b.property hn) (P.inv_mem b.property)
    have hcomm' : Commute (a : E) ((b : E) * n * (b : E)⁻¹) :=
      hcomm a a.property _ hbn
    have h2 : (a : E) * ((b : E) * n * (b : E)⁻¹) * (a : E)⁻¹ =
        (b : E) * n * (b : E)⁻¹ := by
      rw [hcomm'.eq]; group
    have hcalc : g * n * g⁻¹ = (b : E) * n * (b : E)⁻¹ := by
      rw [← hg]
      calc ((a : E) * (b : E)) * n * ((a : E) * (b : E))⁻¹
          = (a : E) * ((b : E) * n * (b : E)⁻¹) * (a : E)⁻¹ := by group
        _ = (b : E) * n * (b : E)⁻¹ := h2
    exact hcalc ▸ hbn
  have hquot : ¬ p ∣ Nat.card (E ⧸ P) := by
    rw [← Subgroup.index_eq_card, hcompl.index_eq_card]
    exact hCp
  have : P.Normal := hPnorm
  exact surjective_decompositionMap_of_isPGroup hP hquot

end Surjective

end TauCeti
