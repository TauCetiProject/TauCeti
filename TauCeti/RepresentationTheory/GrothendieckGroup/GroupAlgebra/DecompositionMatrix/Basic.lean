/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BrauerCharacter.Lattice
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.DecompositionMap.Basic
public import TauCeti.RepresentationTheory.GrothendieckGroup.SimpleBasis
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
import TauCeti.Algebra.Category.ModuleCat.Algebra
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.BrauerCharacter.Multiplicity
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.DecompositionMap.Surjectivity
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.PGroup
import TauCeti.RepresentationTheory.LinearCharacter.BaseChange

/-!
# The decomposition matrix

Let `O` be a local ring with residue field `k`, let `G` be a monoid, let `(ρ c)` be a family of
representations of `G` on finitely generated `O`-modules `L c`, and let `(S i)` be a family of
`k[G]`-modules. The **decomposition matrix** has entries the Jordan–Hölder multiplicities

`D c i = [k ⊗_O L c : S i]`,

with rows indexed by the lattices and columns by the simple `k[G]`-modules
(`TauCeti.decompositionMatrix`). When `O` is a discrete valuation ring whose fraction field `K`
has characteristic zero, the `K ⊗_O L c` are the irreducible `K[G]`-modules and the `S i` the
simple `k[G]`-modules, these are the decomposition numbers `d_{χφ}` of a finite group:

* the row of `L c` is the coordinate vector, in the basis of simple classes of `G₀(k[G])`, of the
  image of `[K ⊗_O L c]` under the decomposition map
  (`TauCeti.simpleClassBasis_repr_decompositionMap`);
* on the `p`-regular elements the ordinary character of `L c` is `∑ i, D c i • φ i`, for `φ i` the
  Brauer character of `S i` (`TauCeti.character_eq_sum_decompositionMatrix_mul`).

For a finite `p`-group in residue characteristic `p` the decomposition numbers are the ranks of
the lattices (`TauCeti.decompositionMatrix_eq_finrank_of_isPGroup`). A linear character with trivial
reduction has decomposition number `1` at the trivial module
(`TauCeti.decompositionMatrix_ofLinearCharacter_trivial_eq_one`).

For an arbitrary family of lattices the rows are the decomposition vectors of possibly reducible
characters, and for an arbitrary family of simple modules the columns are some of the columns of
the full matrix.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge University Press (2016),
  §9.5 and Proposition 10.3.2, p. 182.
* J. M. Martínez, *Modular representation theory of finite groups*, course notes, Firenze 2024,
  Definition 1.6 and Theorem 1.7, pp. 3–4.
* J.-P. Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics 42,
  Springer (1977), Part III, §15.2.
-/

public section

open scoped MonoidAlgebra Matrix

namespace TauCeti

universe u v w

section Definition

variable {O : Type*} [CommRing O] [IsLocalRing O] {G : Type*} [Monoid G] {κ : Type*} {ι : Type*}
  {L : κ → Type*} [∀ c, AddCommGroup (L c)] [∀ c, Module O (L c)]
  [∀ c, Module.Finite O (L c)]

/-- **The decomposition matrix** of a family `ρ` of representations of `G` over a local ring `O`
and a family `S` of modules over `k[G]`, for `k` the residue field of `O`: its entry at `(c, i)`
is the Jordan–Hölder multiplicity of `S i` in the reduction `k ⊗_O L c`. Rows are indexed by the
representations over `O` and columns by the `k[G]`-modules. -/
noncomputable def decompositionMatrix (ρ : ∀ c, Representation O G (L c)) (S : ι → Type*)
    [∀ i, AddCommGroup (S i)] [∀ i, Module (IsLocalRing.ResidueField O)[G] (S i)] :
    Matrix κ ι ℤ :=
  Matrix.of fun c i ↦ (jordanHolderMultiplicity (IsLocalRing.ResidueField O)[G]
    (Representation.baseChange (IsLocalRing.ResidueField O) (ρ c)).asModule (S i) : ℤ)

variable (ρ : ∀ c, Representation O G (L c)) (S : ι → Type*)
    [∀ i, AddCommGroup (S i)] [∀ i, Module (IsLocalRing.ResidueField O)[G] (S i)]

/-- **Decomposition numbers are composition multiplicities**: `D c i = [k ⊗_O L c : S i]`. -/
@[simp]
theorem decompositionMatrix_apply (c : κ) (i : ι) :
    decompositionMatrix ρ S c i = (jordanHolderMultiplicity (IsLocalRing.ResidueField O)[G]
      (Representation.baseChange (IsLocalRing.ResidueField O) (ρ c)).asModule (S i) : ℤ) :=
  (rfl)

/-- Decomposition numbers are nonnegative. -/
theorem decompositionMatrix_nonneg (c : κ) (i : ι) : 0 ≤ decompositionMatrix ρ S c i := by
  rw [decompositionMatrix_apply]
  exact Int.natCast_nonneg _

/-- The decomposition number at the trivial module of a linear character with trivial reduction is
`1`. -/
theorem decompositionMatrix_ofLinearCharacter_trivial_eq_one (χ : κ → G →* Oˣ) {c : κ}
    (hχ : ∀ g, IsLocalRing.residue O (χ c g) = 1) (i : ι) :
    decompositionMatrix (fun c ↦ Representation.ofLinearCharacter (χ c))
      (fun _ : ι ↦ (Representation.trivial (IsLocalRing.ResidueField O) G
        (IsLocalRing.ResidueField O)).asModule) c i = 1 := by
  obtain ⟨e⟩ := Representation.nonempty_equiv_baseChange_ofLinearCharacter_trivial (χ c) hχ
  have : IsSimpleModule (IsLocalRing.ResidueField O)[G]
      (Representation.baseChange (IsLocalRing.ResidueField O)
        (Representation.ofLinearCharacter (χ c))).asModule :=
    IsSimpleModule.congr (Representation.asModuleLinearEquivOfEquiv e)
  rw [decompositionMatrix_apply, jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv _
    (Representation.asModuleLinearEquivOfEquiv e), Nat.cast_one]

end Definition

section GrothendieckGroup

variable {O : Type u} [CommRing O] [IsLocalRing O] {G : Type u} [Monoid G] [Finite G]
  {κ : Type v} {L : κ → Type u} [∀ c, AddCommGroup (L c)] [∀ c, Module O (L c)]
  [∀ c, Module.Finite O (L c)] (ρ : ∀ c, Representation O G (L c))
  {ι : Type w} (S : ι → FGModuleCat.{u} (IsLocalRing.ResidueField O)[G])

omit [Finite G] in
/-- The decomposition numbers are the Jordan–Hölder coordinates of the reduction classes. -/
theorem decompositionMatrix_eq_jordanHolderCoordinate
    [IsArtinianRing (IsLocalRing.ResidueField O)[G]] (c : κ) (i : ι) :
    decompositionMatrix ρ (fun i ↦ S i) c i =
      jordanHolderCoordinate (IsLocalRing.ResidueField O)[G] (S i)
        (reductionK0 (IsLocalRing.ResidueField O) (ρ c)) := by
  rw [reductionK0_def, jordanHolderCoordinate_of, decompositionMatrix_apply]

variable [∀ i, IsSimpleModule (IsLocalRing.ResidueField O)[G] (S i)]

omit [∀ i, IsSimpleModule (IsLocalRing.ResidueField O)[G] (S i)] in
/-- **The decomposition matrix of a `p`-group.** If `G` is a finite `p`-group and `k` has
characteristic `p`, the decomposition number at a simple module is the rank of the lattice: every
composition factor of `k ⊗_O L c` is the trivial line. -/
theorem decompositionMatrix_eq_finrank_of_isPGroup {G : Type u} [Group G] [Finite G]
    (ρ : ∀ c, Representation O G (L c)) [∀ c, Module.Free O (L c)]
    (S : ι → FGModuleCat.{u} (IsLocalRing.ResidueField O)[G])
    [∀ i, IsSimpleModule (IsLocalRing.ResidueField O)[G] (S i)]
    (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField O) p] (hG : IsPGroup p G)
    (c : κ) (i : ι) :
    decompositionMatrix ρ (fun i ↦ S i) c i = Module.finrank O (L c) := by
  have : IsArtinianRing (IsLocalRing.ResidueField O)[G] :=
    .of_finite (IsLocalRing.ResidueField O) _
  obtain ⟨e⟩ := nonempty_linearEquiv_trivial_of_isPGroup (k := IsLocalRing.ResidueField O) p hG
    (S i)
  have : IsSimpleModule (IsLocalRing.ResidueField O)[G]
      (FGModuleCat.of (IsLocalRing.ResidueField O)[G]
        (Representation.trivial (IsLocalRing.ResidueField O) G
          (IsLocalRing.ResidueField O)).asModule) := IsSimpleModule.congr e.symm
  rw [decompositionMatrix_eq_jordanHolderCoordinate,
    eq_finrankK0_smul_trivial_of_isPGroup p hG (reductionK0 _ (ρ c)), map_zsmul,
    jordanHolderCoordinate_of,
    jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv _ e.symm, reductionK0_def,
    finrankK0_of, Nat.cast_one, smul_eq_mul, mul_one]
  -- The left side is the `k`-rank of `k ⊗_O L c` for the `k`-module structure that `ModuleCat`
  -- derives from the `k[G]`-action (`ModuleCat.moduleOfAlgebraModule`), not the one of the scalar
  -- extension; `ModuleCat.moduleOfAlgebraModule_of` identifies them.
  rw [ModuleCat.moduleOfAlgebraModule_of
      (Representation.baseChange (IsLocalRing.ResidueField O) (ρ c)).asModule,
    (Representation.baseChange _ (ρ c)).asModuleEquiv.finrank_eq,
    Module.finrank_baseChange]

omit [∀ i, IsSimpleModule (IsLocalRing.ResidueField O)[G] (S i)] in
/-- For a finite `p`-group in residue characteristic `p`, every entry of `Dᵀ D` is the sum of the
squares of the ranks of the lattices. When the `K ⊗_O L c` are the irreducible representations
over a splitting field `K` in which `|G|` is invertible, for instance of characteristic zero, this
is `|G|`, the Cartan invariant of the local algebra `k[G]`. Both conditions on `K` matter. The three
irreducible `ℚ₂[C₄]`-modules have dimensions `1, 1, 2`, and `1 + 1 + 4 = 6 ≠ 4`. For `C_p` over
`K = 𝔽_p((t))` the only irreducible representation is the trivial one, and `1 ≠ p`. -/
theorem transpose_mul_decompositionMatrix_apply_of_isPGroup [Fintype κ] {G : Type u} [Group G]
    [Finite G] (ρ : ∀ c, Representation O G (L c)) [∀ c, Module.Free O (L c)]
    (S : ι → FGModuleCat.{u} (IsLocalRing.ResidueField O)[G])
    [∀ i, IsSimpleModule (IsLocalRing.ResidueField O)[G] (S i)]
    (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField O) p] (hG : IsPGroup p G) (i j : ι) :
    ((decompositionMatrix ρ fun i ↦ S i)ᵀ * decompositionMatrix ρ fun i ↦ S i) i j =
      ∑ c, (Module.finrank O (L c) : ℤ) ^ 2 := by
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun c _ ↦ by
    rw [decompositionMatrix_eq_finrank_of_isPGroup ρ S p hG,
      decompositionMatrix_eq_finrank_of_isPGroup ρ S p hG, sq]

/-- **Rows of the decomposition matrix are composition-factor vectors**: the reduction class of
`L c` is `∑ i, D c i • [S i]` in `G₀(k[G])`, for a complete family `(S i)` of pairwise
non-isomorphic simple `k[G]`-modules. -/
theorem reductionK0_eq_sum_decompositionMatrix [Fintype ι]
    (hSnoniso : Pairwise fun i j ↦
      IsEmpty ((S i : Type u) ≃ₗ[(IsLocalRing.ResidueField O)[G]] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S) (c : κ) :
    reductionK0 (IsLocalRing.ResidueField O) (ρ c) =
      ∑ i, decompositionMatrix ρ (fun i ↦ S i) c i • ExactK0.of (S i) := by
  have : IsArtinianRing (IsLocalRing.ResidueField O)[G] :=
    .of_finite (IsLocalRing.ResidueField O) _
  conv_lhs => rw [← (simpleClassBasis S hSnoniso hSexhaustive).sum_repr
    (reductionK0 (IsLocalRing.ResidueField O) (ρ c))]
  simp only [simpleClassBasis_repr_apply, simpleClassBasis_apply,
    decompositionMatrix_eq_jordanHolderCoordinate]

end GrothendieckGroup

section DecompositionMap

variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  (K : Type u) [Field K] [Algebra O K] [IsFractionRing O K] [CharZero K]
  {G : Type u} [Group G] [Finite G] {κ : Type v} {L : κ → Type u} [∀ c, AddCommGroup (L c)]
  [∀ c, Module O (L c)] [∀ c, Module.Finite O (L c)] [∀ c, Module.Free O (L c)]
  (ρ : ∀ c, Representation O G (L c)) {ι : Type w}
  (S : ι → FGModuleCat.{u} (IsLocalRing.ResidueField O)[G])
  [∀ i, IsSimpleModule (IsLocalRing.ResidueField O)[G] (S i)]

/-- **The decomposition matrix is the matrix of the decomposition map.** The coordinates of
`d [K ⊗_O L c]` in the basis of simple classes of `G₀(k[G])` are the entries `D c i` of the row
of `L c`. When the `K ⊗_O L c` represent the irreducible `K[G]`-modules, this expresses the
decomposition map `d : G₀(K[G]) → G₀(k[G])` in the bases of simple classes. -/
theorem simpleClassBasis_repr_decompositionMap
    [IsArtinianRing (IsLocalRing.ResidueField O)[G]]
    (hSnoniso : Pairwise fun i j ↦
      IsEmpty ((S i : Type u) ≃ₗ[(IsLocalRing.ResidueField O)[G]] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S) (c : κ) (i : ι) :
    (simpleClassBasis S hSnoniso hSexhaustive).repr
        (decompositionMap (O := O) (K := K) (G := G)
          (ExactK0.of (FGModuleCat.of K[G] (Representation.baseChange K (ρ c)).asModule))) i =
      decompositionMatrix ρ (fun i ↦ S i) c i := by
  rw [simpleClassBasis_repr_apply, decompositionMap_of_baseChange,
    decompositionMatrix_eq_jordanHolderCoordinate]

end DecompositionMap

section Character

variable {O : Type u} [CommRing O] [IsDomain O] [IsLocalRing O] {G : Type*} [Monoid G]
  {κ : Type*} {L : κ → Type v} [∀ c, AddCommGroup (L c)] [∀ c, Module O (L c)]
  [∀ c, Module.Finite O (L c)] (ρ : ∀ c, Representation O G (L c))
  {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module (IsLocalRing.ResidueField O) (V i)]
  [∀ i, FiniteDimensional (IsLocalRing.ResidueField O) (V i)]
  (σ : ∀ i, Representation (IsLocalRing.ResidueField O) G (V i))
  {F : Type*} [CommRing F] {m : ℕ} [NeZero m] (p : ℕ)
  (τ : rootsOfUnity m (IsLocalRing.ResidueField O) ≃* rootsOfUnity m F)

/-- **Ordinary characters on the `p`-regular elements** (Webb, Proposition 10.3.2): the ordinary
character of the lattice `L c` takes at a `p`-regular `g` the value `∑ i, D c i * φ i g`, where
`φ i` is the Brauer character of the irreducible representation `σ i` over `k`. Characters over
`O` are read in `F` through a ring homomorphism `f : O →+* F` compatible with the identification
`τ` of the `m`-th roots of unity of `k` with those of `F`. -/
theorem character_eq_sum_decompositionMatrix_mul {g : G} [HasEnoughRootsOfUnity O m]
    [∀ c, Module.Free O (L c)]
    (hσ : Pairwise fun i j ↦ IsEmpty ((σ i).Equiv (σ j)))
    (hcomp : ∀ (W : Type max u v) [AddCommGroup W] [Module (IsLocalRing.ResidueField O) W]
      [FiniteDimensional (IsLocalRing.ResidueField O) W]
      (τ' : Representation (IsLocalRing.ResidueField O) G W),
      τ'.IsIrreducible → ∃ i, Nonempty (τ'.Equiv (σ i)))
    (f : O →+* F)
    (hf : ∀ x : O, x ^ m = 1 →
      rootsOfUnityLift τ (algebraMap O (IsLocalRing.ResidueField O) x) = f x)
    (hg : p.Coprime (orderOf g)) (hgm : orderOf g ∣ m) (c : κ) :
    f (LinearMap.trace O (L c) (ρ c g)) =
      ∑ i, (decompositionMatrix ρ (fun i ↦ (σ i).asModule) c i : F) *
        (σ i).brauerCharacter p τ g := by
  rw [← Representation.brauerCharacter_baseChange_eq_character p τ (ρ c) f hf hg hgm,
    Representation.brauerCharacter_eq_sum_jordanHolderMultiplicity p τ hσ hcomp g]
  simp

end Character

end TauCeti
