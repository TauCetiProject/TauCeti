/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.RowLinkage
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.DecompositionMatrix.Reciprocity

/-!
# The Brauer graph and Osima's formula

Let `O` be a discrete valuation ring with residue field `k` of characteristic `p`, let `G` be a
finite group, and let `K` be a field over `O` in which `|G|` is invertible, for instance the
fraction field when it has characteristic zero. Let `(ρ c)` be lattices over `O` affording the
irreducible characters `χ c` over `K`, and `(σ i)` the irreducible representations over `k`, with
Brauer characters `φ i`.

The **Brauer graph** has the ordinary irreducible characters as vertices, and distinct `χ`, `ψ` are
adjacent when `d_{χφ} ≠ 0 ≠ d_{ψφ}` for some irreducible Brauer character `φ`, where `d` is the
decomposition matrix. For a set `A` of ordinary characters, `IBr(A)` is the set of the `φ` with
`d_{χφ} ≠ 0` for some `χ ∈ A`; here it is `Matrix.colSupport` of the decomposition matrix.
The definition is `TauCeti.brauerLinkageGraph`; this graph is unrelated to the ribbon graphs that
define Brauer graph algebras.

**Osima's formula** says that for a union `A` of connected components of the Brauer graph, a
`p`-regular `g` and any `x ∈ G`,

`∑_{χ ∈ A} χ(g) χ(x) = ∑_{φ ∈ IBr(A)} φ(g) Φ_φ(x)`,

where `Φ_φ` is the character of the lift to `O` of the projective cover of the simple module of
`φ`. It combines the two expansions `χ(g) = ∑_φ d_{χφ} φ(g)`, valid at `p`-regular `g`
(`TauCeti.character_eq_sum_decompositionMatrix_mul`), and `Φ_φ(x) = ∑_χ d_{χφ} χ(x)`, valid at every
`x` (`TauCeti.trace_eq_sum_decompositionMatrix_smul_trace`), with the exchange of sums
`Matrix.sum_sum_smul_mul_eq_sum_mul_sum_smul`. When `O` is complete, the lifts exist by
`TauCeti.exists_representation_projective_isProjectiveCover`.

That `A` is a union of connected components is stated as the condition that no edge of the graph
leaves `A`; the two are equivalent by `SimpleGraph.exists_biUnion_supp_eq_iff`.

## Main definitions

* `TauCeti.brauerLinkageGraph`: the Brauer graph.

## Main results

* `TauCeti.sum_trace_mul_trace_eq_sum_brauerCharacter_mul_trace`: Osima's formula, with characters
  over `O` read in a ring `F` along a homomorphism `O → F`.
* `TauCeti.sum_character_mul_character_eq_sum_brauerCharacter_mul_character`: Osima's formula for
  the characters over `K`.
* `TauCeti.sum_finrank_mul_trace_eq_sum_finrank_mul_trace`: the case `g = 1`,
  `∑_{χ ∈ A} χ(1) χ(x) = ∑_{φ ∈ IBr(A)} φ(1) Φ_φ(x)`, which needs no roots of unity.
* `TauCeti.brauerLinkageGraph_eq_top_of_isPGroup`: the Brauer graph of a `p`-group is complete.

## References

* J. M. Martínez, *Modular representation theory of finite groups*, course notes, Firenze 2024,
  Proposition 2.3, p. 11.
-/

public section

open scoped MonoidAlgebra

namespace TauCeti

universe u v w

/-! ### The Brauer graph -/

section BrauerGraph

variable {O : Type*} [CommRing O] [IsLocalRing O] {G : Type*} [Monoid G] {κ : Type*} {ι : Type*}
  {L : κ → Type*} [∀ c, AddCommGroup (L c)] [∀ c, Module O (L c)] [∀ c, Module.Finite O (L c)]

/-- The **Brauer graph** of a family `ρ` of representations of `G` over a local ring `O` with
residue field `k` and a family `S` of `k[G]`-modules: distinct `c` and `d` are adjacent when some
`S i` has nonzero multiplicity in the reductions of both `ρ c` and `ρ d`. For the lattices of the
ordinary irreducible characters of a finite group and the simple `k[G]`-modules, it links the
characters with a common irreducible Brauer constituent. -/
noncomputable def brauerLinkageGraph (ρ : ∀ c, Representation O G (L c)) (S : ι → Type*)
    [∀ i, AddCommGroup (S i)] [∀ i, Module (IsLocalRing.ResidueField O)[G] (S i)] :
    SimpleGraph κ :=
  (decompositionMatrix ρ S).rowLinkageGraph

variable (ρ : ∀ c, Representation O G (L c)) (S : ι → Type*)
  [∀ i, AddCommGroup (S i)] [∀ i, Module (IsLocalRing.ResidueField O)[G] (S i)]

/-- The Brauer graph is the linkage graph of the rows of the decomposition matrix. -/
theorem brauerLinkageGraph_def :
    brauerLinkageGraph ρ S = (decompositionMatrix ρ S).rowLinkageGraph :=
  (rfl)

variable {ρ S}

/-- Distinct characters are adjacent in the Brauer graph exactly when they have a nonzero
decomposition number at a common simple module. -/
theorem brauerLinkageGraph_adj {c d : κ} :
    (brauerLinkageGraph ρ S).Adj c d ↔
      c ≠ d ∧ ∃ i, decompositionMatrix ρ S c i ≠ 0 ∧ decompositionMatrix ρ S d i ≠ 0 :=
  Matrix.rowLinkageGraph_adj

end BrauerGraph

/-- **The Brauer graph of a `p`-group is complete.** If `G` is a finite `p`-group and `k` has
characteristic `p`, every nonzero lattice reduces to a module with the trivial line as its only
composition factor, so any two are linked. -/
theorem brauerLinkageGraph_eq_top_of_isPGroup {O : Type u} [CommRing O] [IsLocalRing O] {G : Type u}
    [Group G] [Finite G] {κ : Type v} {L : κ → Type u} [∀ c, AddCommGroup (L c)]
    [∀ c, Module O (L c)] [∀ c, Module.Finite O (L c)] [∀ c, Module.Free O (L c)]
    [∀ c, Nontrivial (L c)] (ρ : ∀ c, Representation O G (L c)) {ι : Type w} [Nonempty ι]
    (S : ι → FGModuleCat.{u} (IsLocalRing.ResidueField O)[G])
    [∀ i, IsSimpleModule (IsLocalRing.ResidueField O)[G] (S i)] (p : ℕ) [Fact p.Prime]
    [CharP (IsLocalRing.ResidueField O) p] (hG : IsPGroup p G) :
    brauerLinkageGraph ρ (fun i ↦ S i) = ⊤ := by
  ext c d
  have h (c : κ) (i : ι) : decompositionMatrix ρ (fun i ↦ S i) c i ≠ 0 := by
    rw [decompositionMatrix_eq_finrank_of_isPGroup ρ S p hG]
    exact Nat.cast_ne_zero.2 ((Module.finrank_pos_iff_of_free O (L c)).2 inferInstance).ne'
  simp only [brauerLinkageGraph_adj, h, ne_eq, not_false_eq_true, and_self, exists_const, and_true,
    SimpleGraph.top_adj]

/-! ### Osima's formula -/

/-- A lattice over a local ring `O` that is projective over `O[G]` is free over `O`. -/
private theorem free_of_projective_asModule {O G X : Type*} [CommRing O] [IsLocalRing O] [Group G]
    [AddCommGroup X] [Module O X] [Module.Finite O X] (ξ : Representation O G X)
    [Module.Projective O[G] ξ.asModule] : Module.Free O X :=
  have : Module.Projective O ξ.asModule := .trans O O[G] ξ.asModule
  have : Module.Projective O X := .of_equiv ξ.asModuleEquiv
  Module.free_of_flat_of_isLocalRing

section Osima

variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  (K : Type u) [Field K] [Algebra O K] {G : Type u} [Group G] [NeZero (Nat.card G : K)]
  {κ : Type v} [Fintype κ] {L : κ → Type u} [∀ c, AddCommGroup (L c)] [∀ c, Module O (L c)]
  [∀ c, Module.Finite O (L c)] [∀ c, Module.Free O (L c)] (ρ : ∀ c, Representation O G (L c))
  [∀ c, (Representation.baseChange K (ρ c)).IsIrreducible]
  (hρ : Pairwise fun c d ↦ IsEmpty
    ((Representation.baseChange K (ρ c)).Equiv (Representation.baseChange K (ρ d))))
  (hcompK : ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (π : Representation K G V), π.IsIrreducible →
      ∃ c, Nonempty (π.Equiv (Representation.baseChange K (ρ c))))
  (hendK : ∀ c, Module.finrank K
    (Module.End K[G] (Representation.baseChange K (ρ c)).asModule) = 1)

include hρ hcompK hendK in
/-- **Projective characters over `O`**: `Φ i = ∑ c, D c i • χ c` as an identity of traces in `O`.
This is `TauCeti.character_baseChange_eq_sum_decompositionMatrix_smul` before extension of scalars
to a field `K` containing `O`. -/
theorem trace_eq_sum_decompositionMatrix_smul_trace [FaithfulSMul O K] {ι : Type*} {S : ι → Type*}
    [∀ i, AddCommGroup (S i)] [∀ i, Module (IsLocalRing.ResidueField O) (S i)]
    [∀ i, Module (IsLocalRing.ResidueField O)[G] (S i)]
    [∀ i, IsScalarTower (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O)[G] (S i)]
    {i : ι} [IsSimpleModule (IsLocalRing.ResidueField O)[G] (S i)]
    (hend : Module.finrank (IsLocalRing.ResidueField O)
      (Module.End (IsLocalRing.ResidueField O)[G] (S i)) = 1)
    {X : Type u} [AddCommGroup X] [Module O X] [Module.Finite O X]
    (ξ : Representation O G X) [Module.Projective O[G] ξ.asModule]
    {Y : Type*} [AddCommGroup Y] [Module (IsLocalRing.ResidueField O)[G] Y]
    (e : (Representation.baseChange (IsLocalRing.ResidueField O) ξ).asModule
      ≃ₗ[(IsLocalRing.ResidueField O)[G]] Y)
    {q : Y →ₗ[(IsLocalRing.ResidueField O)[G]] S i} (hq : IsProjectiveCover q) (x : G) :
    LinearMap.trace O X (ξ x) =
      ∑ c, decompositionMatrix ρ S c i • LinearMap.trace O (L c) (ρ c x) := by
  have := free_of_projective_asModule ξ
  apply FaithfulSMul.algebraMap_injective O K
  simpa [Representation.character, Representation.baseChange_apply, LinearMap.trace_baseChange]
    using congrFun (character_baseChange_eq_sum_decompositionMatrix_smul K ρ hρ hcompK hendK hend
      ξ e hq) x

variable [FaithfulSMul O K] {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module (IsLocalRing.ResidueField O) (V i)]
  [∀ i, FiniteDimensional (IsLocalRing.ResidueField O) (V i)]
  (σ : ∀ i, Representation (IsLocalRing.ResidueField O) G (V i)) [∀ i, (σ i).IsIrreducible]
  (hσ : Pairwise fun i j ↦ IsEmpty ((σ i).Equiv (σ j)))
  (hcomp : ∀ (W : Type u) [AddCommGroup W] [Module (IsLocalRing.ResidueField O) W]
    [FiniteDimensional (IsLocalRing.ResidueField O) W]
    (π : Representation (IsLocalRing.ResidueField O) G W),
    π.IsIrreducible → ∃ i, Nonempty (π.Equiv (σ i)))
  (hend : ∀ i, Module.finrank (IsLocalRing.ResidueField O)
    (Module.End (IsLocalRing.ResidueField O)[G] (σ i).asModule) = 1)
  {X : ι → Type u} [∀ i, AddCommGroup (X i)] [∀ i, Module O (X i)] [∀ i, Module.Finite O (X i)]
  (ξ : ∀ i, Representation O G (X i)) [∀ i, Module.Projective O[G] (ξ i).asModule]
  {q : ∀ i, (Representation.baseChange (IsLocalRing.ResidueField O) (ξ i)).asModule
    →ₗ[(IsLocalRing.ResidueField O)[G]] (σ i).asModule}
  (hq : ∀ i, IsProjectiveCover (q i))
  {A : Set κ} [DecidablePred (· ∈ A)]
  [DecidablePred (· ∈ (decompositionMatrix ρ fun i ↦ (σ i).asModule).colSupport A)]
  (hA : ∀ ⦃c d : κ⦄, (brauerLinkageGraph ρ fun i ↦ (σ i).asModule).Adj c d → c ∈ A → d ∈ A)

include hρ hcompK hendK hσ hcomp hend hq hA

/-- **Osima's formula** (Martínez, Proposition 2.3), with values in a ring `F`. Let `A` be a union
of connected components of the Brauer graph, `g ∈ G` a `p`-regular element and `x ∈ G` any element.
Then

`∑_{c ∈ A} χ c (g) χ c (x) = ∑_{i ∈ IBr(A)} φ i (g) Φ i (x)`,

for `χ c` the character of the lattice `ρ c`, `φ i` the Brauer character of the irreducible
representation `σ i`, and `Φ i` the character of a projective lattice `ξ i` whose reduction covers
`σ i`. Characters over `O` are read in `F` along `f : O →+* F`, compatible with the identification
`τ` of the `m`-th roots of unity of `k` with those of `F`. The field `K` must split `G`. -/
theorem sum_trace_mul_trace_eq_sum_brauerCharacter_mul_trace {F : Type*} [CommRing F] {m : ℕ}
    [NeZero m] (p : ℕ) (τ : rootsOfUnity m (IsLocalRing.ResidueField O) ≃* rootsOfUnity m F)
    [HasEnoughRootsOfUnity O m] (f : O →+* F)
    (hf : ∀ y : O, y ^ m = 1 →
      rootsOfUnityLift τ (algebraMap O (IsLocalRing.ResidueField O) y) = f y)
    {g : G} (hg : p.Coprime (orderOf g)) (hgm : orderOf g ∣ m) (x : G) :
    ∑ c with c ∈ A, f (LinearMap.trace O (L c) (ρ c g)) * f (LinearMap.trace O (L c) (ρ c x)) =
      ∑ i with i ∈ (decompositionMatrix ρ fun i ↦ (σ i).asModule).colSupport A,
        (σ i).brauerCharacter p τ g * f (LinearMap.trace O (X i) (ξ i x)) := by
  have hΦ (i : ι) : f (LinearMap.trace O (X i) (ξ i x)) =
      ∑ c, decompositionMatrix ρ (fun i ↦ (σ i).asModule) c i •
        f (LinearMap.trace O (L c) (ρ c x)) := by
    rw [trace_eq_sum_decompositionMatrix_smul_trace K ρ hρ hcompK hendK
      (S := fun i ↦ (σ i).asModule) (hend i) (ξ i)
      (Y := (Representation.baseChange (IsLocalRing.ResidueField O) (ξ i)).asModule)
      (LinearEquiv.refl _ _) (hq i) x]
    simp only [map_sum, map_zsmul]
  simp only [character_eq_sum_decompositionMatrix_mul ρ σ p τ hσ hcomp f hf hg hgm, hΦ,
    ← zsmul_eq_mul]
  exact Matrix.sum_sum_smul_mul_eq_sum_mul_sum_smul _
    (by simpa only [brauerLinkageGraph_def] using hA) _ _

/-- **Osima's formula** (Martínez, Proposition 2.3) for characters over `K`: for a union `A` of
connected components of the Brauer graph, a `p`-regular `g ∈ G` and any `x ∈ G`,
`∑_{χ ∈ A} χ(g) χ(x) = ∑_{φ ∈ IBr(A)} φ(g) Φ_φ(x)`. The Brauer characters `φ` take their values in
`K` through the identification `τ` of the roots of unity of `k` with those of `K`, which is inverse
to reduction. -/
theorem sum_character_mul_character_eq_sum_brauerCharacter_mul_character {m : ℕ} [NeZero m]
    (p : ℕ) (τ : rootsOfUnity m (IsLocalRing.ResidueField O) ≃* rootsOfUnity m K)
    [HasEnoughRootsOfUnity O m]
    (hτ : ∀ y : O, y ^ m = 1 →
      rootsOfUnityLift τ (algebraMap O (IsLocalRing.ResidueField O) y) = algebraMap O K y)
    {g : G} (hg : p.Coprime (orderOf g)) (hgm : orderOf g ∣ m) (x : G) :
    ∑ c with c ∈ A, (Representation.baseChange K (ρ c)).character g *
        (Representation.baseChange K (ρ c)).character x =
      ∑ i with i ∈ (decompositionMatrix ρ fun i ↦ (σ i).asModule).colSupport A,
        (σ i).brauerCharacter p τ g * (Representation.baseChange K (ξ i)).character x := by
  have (i : ι) := free_of_projective_asModule (ξ i)
  simpa [Representation.character, Representation.baseChange_apply, LinearMap.trace_baseChange]
    using sum_trace_mul_trace_eq_sum_brauerCharacter_mul_trace K ρ hρ hcompK hendK σ hσ hcomp hend
      ξ hq hA p τ (algebraMap O K) hτ hg hgm x

/-- **Osima's formula at `g = 1`**: `∑_{χ ∈ A} χ(1) χ(x) = ∑_{φ ∈ IBr(A)} φ(1) Φ_φ(x)` in `O`, for a
union `A` of connected components of the Brauer graph and any `x ∈ G`. No roots of unity are needed
in `O`. With `x⁻¹` in place of `x`, the left side is `|G|` times the coefficient of `x` in
`∑_{χ ∈ A} e_χ`, for `e_χ` the central idempotent of `χ`. -/
theorem sum_finrank_mul_trace_eq_sum_finrank_mul_trace (x : G) :
    ∑ c with c ∈ A, (Module.finrank O (L c) : O) * LinearMap.trace O (L c) (ρ c x) =
      ∑ i with i ∈ (decompositionMatrix ρ fun i ↦ (σ i).asModule).colSupport A,
        (Module.finrank (IsLocalRing.ResidueField O) (V i) : O) *
          LinearMap.trace O (X i) (ξ i x) := by
  -- Osima's formula with `m = 1`: the only root of unity involved is `1`.
  have (R : Type u) [CommRing R] : Unique (rootsOfUnity 1 R) := uniqueOfSubsingleton 1
  let τ : rootsOfUnity 1 (IsLocalRing.ResidueField O) ≃* rootsOfUnity 1 O := MulEquiv.ofUnique
  have hf (y : O) (hy : y ^ 1 = 1) :
      rootsOfUnityLift τ (algebraMap O (IsLocalRing.ResidueField O) y) = RingHom.id O y := by
    rw [pow_one] at hy
    simp [hy]
  simpa using sum_trace_mul_trace_eq_sum_brauerCharacter_mul_trace K ρ hρ hcompK hendK σ hσ hcomp
    hend ξ hq hA 1 τ (RingHom.id O) hf (g := 1) (by simp) (by simp) x

end Osima

end TauCeti
