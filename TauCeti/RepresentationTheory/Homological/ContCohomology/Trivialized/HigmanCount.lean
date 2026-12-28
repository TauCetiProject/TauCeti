/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Trivialized.Coboundary
public import TauCeti.RepresentationTheory.NormSplit.Symbols

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.GroupAction.Hom

/-!
# Counting trivialised cocycles through symbols

Let `U` be an open normal subgroup of finite index containing `I` of a group `G` with separately
continuous multiplication, acting trivially on a finite module `V` killed by a prime `ℓ` that has a
Higman trace for `G ⧸ U`. Let `E` be a `G ⧸ U`-module with symbols `b : E →+ ι → 𝔽_ℓ`, and let
`γ i ∈ U`. Suppose that the values at the `γ i` of a trivialised cocycle satisfy the relations given
by the symbols and determine its restriction to `U`, that `X` is nonempty, and that every
equivariant map `E × ℤ → V` kills `(y, 0)` when the symbols of all translates of `y` vanish.
Evaluating at the `γ i` and taking the cocycle on the kernel compares the trivialised cocycles with
the equivariant maps `E × ℤ → V`, and gives finitely many trivialised cocycles, at most
`#V ^ (#ι + 1)`, once the equivariant functions on `X` are finite in number and at most as many as
the equivariant maps `E × ℤ → V`; exactly that many if moreover every family of values satisfying
the relations is realised and the two counts agree.

For a Higman-projective `V`, take `z ∈ G ⧸ U` and `n : ℕ` such that `a ↦ z • a - n • a` is
injective on `V` and `z • y - n • y ∈ ℓ • E` whenever the symbols of all translates of `y` vanish;
this gives the vanishing of equivariant maps assumed above. The equivariant functions on `X` are
then counted by the equivariant maps `E × ℤ → V` killing torsion, when `E × ℤ` has rank at most
the number of `U`-orbits of `X` and carries independent forms permuted like them
(`TauCeti.natCard_equivariantHomsProdInt_torsion_le_ker_eq_natCard_equivariant`). This gives
finiteness and the upper bound, in
`TauCeti.ContCohomology.TrivializedCocycles.hasFewTrivializedCocycles_of_isHigmanProjective`.
Equality, in `TauCeti.ContCohomology.TrivializedCocycles.natCard_eq_pow_of_isHigmanProjective`, also
needs the realisation of values, and `z • y - n • y ∈ ℓ • E` also for the torsion elements `y` of
`E`, so that every equivariant map kills torsion. In the application to Galois
cohomology, the relations come from power residue reciprocity at split primes and the forms from
Dirichlet's unit theorem.

## Main results

* `TauCeti.ContCohomology.TrivializedCocycles.hasFewTrivializedCocycles_of_symbols`,
  `TauCeti.ContCohomology.TrivializedCocycles.natCard_eq_pow_of_symbols`: the bound and the count
  from symbols.
* `TauCeti.ContCohomology.TrivializedCocycles.exists_snd_eq_of_relations`: realising a family of
  values from realisations of one vector at a time.
* `TauCeti.ContCohomology.TrivializedCocycles.hasFewTrivializedCocycles_of_isHigmanProjective`,
  `TauCeti.ContCohomology.TrivializedCocycles.natCard_eq_pow_of_isHigmanProjective`: the bound and
  the count for a Higman-projective module.

## References

The count follows `New.IsLargeLevel.SplitPlaces.card_trivialized_of_isHigmanProjective` in
`src/Lib/ClassField/GreenbergWiles/CocycleCounts.lean`, folder `grh` of
leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache 2.0, descended from
https://github.com/lsernau/grh-lean). In the same file, `natCard_eq_pow_of_symbols` follows
`New.IsLargeLevel.SplitPlaces.card_trivializedCocycles_eq_mul_card_range`, and
`exists_snd_eq_of_relations` follows `exists_mem_trivializedCocycles_of_mem_ker`. There the symbols
are power residue symbols of the `N`-units of a number field; here they are arbitrary.
-/

public noncomputable section

open TauCeti.ContCohomology

namespace TauCeti.ContCohomology.TrivializedCocycles

variable {G : Type*} [Group G] [TopologicalSpace G] {X : Type*} [MulAction G X] {I : Set G}
  {V : Type*} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [DistribMulAction G V] {U : Subgroup G} [U.Normal] [DistribMulAction (G ⧸ U) V]
  {ℓ : ℕ} [Module (ZMod ℓ) V] {E : Type*} [AddCommGroup E] [DistribMulAction (G ⧸ U) E]
  {ι : Type*} [Fintype ι] [Fintype (G ⧸ U)]

/-- Evaluation of the cocycle at the `γ i`, as a map into the kernel of the symbol map: it lands
there when the values satisfy the relations given by the symbols. -/
private def evalSndHom (b : E →+ ι → ZMod ℓ) (γ : ι → G)
    (hsum : ∀ (P : trivializedCocycles X I V) (y : E),
      ∑ θ : ι × G ⧸ U, b (θ.2 • y) θ.1 • θ.2⁻¹ • P.val.2 (γ θ.1) = 0) :
    trivializedCocycles X I V →+ (symbolsToEquivariantHomsProdInt (Δ := G ⧸ U) (V := V) b).ker where
  toFun P := ⟨(fun i ↦ P.val.2 (γ i), 0),
    mem_ker_symbolsToEquivariantHomsProdInt_iff.2 ⟨rfl, hsum P⟩⟩
  -- the zero trivialised cocycle has zero values
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp

/-- `evalSndHom` sends `(f, z)` to `(i ↦ z (γ i), 0)`. -/
@[simp]
private theorem coe_evalSndHom_apply (b : E →+ ι → ZMod ℓ) (γ : ι → G)
    (hsum : ∀ (P : trivializedCocycles X I V) (y : E),
      ∑ θ : ι × G ⧸ U, b (θ.2 • y) θ.1 • θ.2⁻¹ • P.val.2 (γ θ.1) = 0)
    (P : trivializedCocycles X I V) :
    (evalSndHom b γ hsum P : (ι → V) × FixedPoints.addSubgroup (G ⧸ U) V) =
      (fun i ↦ P.val.2 (γ i), 0) := by
  simp [evalSndHom]

/-- The orders compared in the count: that of the trivialised cocycles, along `evalSndHom` and the
map from its kernel onto the coboundaries, and `#V ^ (#ι + 1)`, along the symbol map. -/
private theorem natCard_eq_and_pow_eq_of_symbols [SeparatelyContinuousMul G] [Nonempty X]
    [Fact ℓ.Prime]
    (hU : IsOpen (U : Set G)) (hI : I ⊆ U) (hW : ∀ (g : G) (a : V), (g : G ⧸ U) • a = g • a)
    (τ : V →+ V) (hτ : ∀ a : V, ∑ δ : G ⧸ U, δ • τ (δ⁻¹ • a) = a)
    (b : E →+ ι → ZMod ℓ)
    (hkill : ∀ x ∈ equivariantHomsProdInt (G ⧸ U) E V, ∀ y : E,
      shiftedSymbols (G ⧸ U) b y = 0 → x (y, 0) = 0)
    (γ : ι → G) (hγ : ∀ i, γ i ∈ U)
    (hsnd : ∀ P : trivializedCocycles X I V, (∀ i, P.val.2 (γ i) = 0) → ∀ u ∈ U, P.val.2 u = 0)
    (hsum : ∀ (P : trivializedCocycles X I V) (y : E),
      ∑ θ : ι × G ⧸ U, b (θ.2 • y) θ.1 • θ.2⁻¹ • P.val.2 (γ θ.1) = 0) :
    Nat.card (trivializedCocycles X I V) =
        Nat.card {f : X → V // ∀ (g : G) x, g • f x = f (g • x)} * Nat.card (d0 G V).range *
          Nat.card (evalSndHom b γ hsum).range ∧
      Nat.card V ^ (Fintype.card ι + 1) =
        Nat.card (equivariantHomsProdInt (G ⧸ U) E V) * Nat.card (d0 G V).range *
          Nat.card (symbolsToEquivariantHomsProdInt (Δ := G ⧸ U) (E := E) (V := V) b).ker := by
  set j := symbolsToEquivariantHomsProdInt (Δ := G ⧸ U) (E := E) (V := V) b
  have hj : Function.Surjective j := symbolsToEquivariantHomsProdInt_surjective b τ hτ hkill
  set r := evalSndHom (X := X) (I := I) b γ hsum
  -- the kernel of `r` is the subgroup of the cocycles vanishing on `U`
  obtain ⟨p, -, hp, hpcard⟩ := exists_surjective_ker_natCard_eq hU hI hW τ hτ (K := r.ker)
    fun P ↦ ⟨fun hP ↦ hsnd P fun i ↦ by
      have := congrArg (fun q ↦ (Subtype.val q).1 i) (AddMonoidHom.mem_ker.1 hP)
      simpa [r] using this,
    fun hP ↦ AddMonoidHom.mem_ker.2 (Subtype.ext (by simp [r, fun i ↦ hP _ (hγ i), Pi.zero_def]))⟩
  refine ⟨by rw [← AddSubgroup.card_ker_mul_card_range r,
    ← AddSubgroup.card_ker_mul_card_of_surjective hp, hpcard], ?_⟩
  have hd := AddSubgroup.card_ker_mul_card_range (d0 G V)
  -- the kernel of `d0` is the group of vectors fixed by `G ⧸ U`
  have hfix : (d0 G V).ker = FixedPoints.addSubgroup (G ⧸ U) V := AddSubgroup.ext fun _ ↦
    (mem_ker_d0_iff_of_mk_smul_eq hW).trans (FixedPoints.mem_addSubgroup _ _ _).symm
  have hker := AddSubgroup.card_ker_mul_card_of_surjective hj
  simp only [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := ι)] at hker
  calc Nat.card V ^ (Fintype.card ι + 1)
      = Nat.card V ^ Fintype.card ι *
          (Nat.card (FixedPoints.addSubgroup (G ⧸ U) V) * Nat.card (d0 G V).range) := by
        rw [← hfix, hd, pow_succ]
    _ = Nat.card j.ker * Nat.card (equivariantHomsProdInt (G ⧸ U) E V) *
          Nat.card (d0 G V).range := by
        rw [hker, mul_assoc]
    _ = _ := by ring

/-- **The bound on trivialised cocycles from symbols.** Let `U` be an open normal subgroup of finite
index containing `I` and `γ i`, let `X` be nonempty, let `G` act on the finite module `V` through
`G ⧸ U`, with a Higman trace `τ`, and let a prime `ℓ` kill `V`. Let `b` be symbols on a
`G ⧸ U`-module `E` such that every equivariant map `E × ℤ → V` kills `(y, 0)` when the symbols of
the translates of `y` vanish. Suppose that a trivialised cocycle vanishing at every `γ i` vanishes
on `U`, and that the values at the `γ i` satisfy the relations of the symbols. If the equivariant
functions on `X` are finite in number and at most as many as the equivariant maps `E × ℤ → V`, then
the trivialised cocycles are finite in number, and there are at most `#V ^ (#ι + 1)` of them. -/
theorem hasFewTrivializedCocycles_of_symbols [SeparatelyContinuousMul G] [Nonempty X] [Finite V]
    [Fact ℓ.Prime] [Finite {f : X → V // ∀ (g : G) x, g • f x = f (g • x)}]
    (hU : IsOpen (U : Set G)) (hI : I ⊆ U) (hW : ∀ (g : G) (a : V), (g : G ⧸ U) • a = g • a)
    (τ : V →+ V) (hτ : ∀ a : V, ∑ δ : G ⧸ U, δ • τ (δ⁻¹ • a) = a)
    (b : E →+ ι → ZMod ℓ)
    (hkill : ∀ x ∈ equivariantHomsProdInt (G ⧸ U) E V, ∀ y : E,
      shiftedSymbols (G ⧸ U) b y = 0 → x (y, 0) = 0)
    (γ : ι → G) (hγ : ∀ i, γ i ∈ U)
    (hsnd : ∀ P : trivializedCocycles X I V, (∀ i, P.val.2 (γ i) = 0) → ∀ u ∈ U, P.val.2 u = 0)
    (hsum : ∀ (P : trivializedCocycles X I V) (y : E),
      ∑ θ : ι × G ⧸ U, b (θ.2 • y) θ.1 • θ.2⁻¹ • P.val.2 (γ θ.1) = 0)
    (hcount : Nat.card {f : X → V // ∀ (g : G) x, g • f x = f (g • x)} ≤
      Nat.card (equivariantHomsProdInt (G ⧸ U) E V)) :
    HasFewTrivializedCocycles X I V (Fintype.card ι + 1) := by
  obtain ⟨hleft, hright⟩ :=
    natCard_eq_and_pow_eq_of_symbols hU hI hW τ hτ b hkill γ hγ hsnd hsum
  -- the zero function is equivariant, so the first factor of the count is positive
  have : Nonempty {f : X → V // ∀ (g : G) x, g • f x = f (g • x)} := ⟨0, by simp⟩
  have : Finite (d0 G V).range := .of_surjective _ (d0 G V).rangeRestrict_surjective
  rw [hasFewTrivializedCocycles_iff, hleft, hright]
  refine ⟨Nat.mul_pos (Nat.mul_pos Nat.card_pos Nat.card_pos) Nat.card_pos, ?_⟩
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hcount) (AddSubgroup.card_le_card_addGroup _)

/-- **The count of trivialised cocycles from symbols.** Let `U` be an open normal subgroup of finite
index containing `I` and `γ i`, let `X` be nonempty, let `G` act on the module `V` through
`G ⧸ U`, with a Higman trace `τ`, and let a prime `ℓ` kill `V`. Let `b` be symbols on a
`G ⧸ U`-module `E` such that every equivariant map `E × ℤ → V` kills `(y, 0)` when the symbols of
the translates of `y` vanish. Suppose that a trivialised cocycle vanishing at every `γ i` vanishes
on `U`, and that the values at the `γ i` satisfy the relations of the symbols. If the equivariant
functions on `X` are as many as the equivariant maps `E × ℤ → V`, and every family of values
satisfying the relations is the family of values at the `γ i` of a trivialised cocycle, then there
are exactly `#V ^ (#ι + 1)` trivialised cocycles. -/
theorem natCard_eq_pow_of_symbols [SeparatelyContinuousMul G] [Nonempty X] [Fact ℓ.Prime]
    (hU : IsOpen (U : Set G)) (hI : I ⊆ U) (hW : ∀ (g : G) (a : V), (g : G ⧸ U) • a = g • a)
    (τ : V →+ V) (hτ : ∀ a : V, ∑ δ : G ⧸ U, δ • τ (δ⁻¹ • a) = a)
    (b : E →+ ι → ZMod ℓ)
    (hkill : ∀ x ∈ equivariantHomsProdInt (G ⧸ U) E V, ∀ y : E,
      shiftedSymbols (G ⧸ U) b y = 0 → x (y, 0) = 0)
    (γ : ι → G) (hγ : ∀ i, γ i ∈ U)
    (hsnd : ∀ P : trivializedCocycles X I V, (∀ i, P.val.2 (γ i) = 0) → ∀ u ∈ U, P.val.2 u = 0)
    (hsum : ∀ (P : trivializedCocycles X I V) (y : E),
      ∑ θ : ι × G ⧸ U, b (θ.2 • y) θ.1 • θ.2⁻¹ • P.val.2 (γ θ.1) = 0)
    (hcount : Nat.card {f : X → V // ∀ (g : G) x, g • f x = f (g • x)} =
      Nat.card (equivariantHomsProdInt (G ⧸ U) E V))
    (hconv : ∀ a : ι → V, (∀ y : E, ∑ θ : ι × G ⧸ U, b (θ.2 • y) θ.1 • θ.2⁻¹ • a θ.1 = 0) →
      ∃ P : trivializedCocycles X I V, ∀ i, P.val.2 (γ i) = a i) :
    Nat.card (trivializedCocycles X I V) = Nat.card V ^ (Fintype.card ι + 1) := by
  obtain ⟨hleft, hright⟩ :=
    natCard_eq_and_pow_eq_of_symbols hU hI hW τ hτ b hkill γ hγ hsnd hsum
  -- a pair in the kernel of the symbol map has `c = 0` and values satisfying the relations
  have hr : Function.Surjective (evalSndHom b γ hsum) := by
    rintro ⟨⟨a, c⟩, hac⟩
    obtain ⟨hc, hrel⟩ := mem_ker_symbolsToEquivariantHomsProdInt_iff.1 hac
    dsimp only at hc hrel
    obtain ⟨P, hP⟩ := hconv a hrel
    exact ⟨P, Subtype.ext (by simp [hP, hc])⟩
  rw [hleft, hright, hcount, AddMonoidHom.range_eq_top.2 hr, AddSubgroup.card_top]

/-- **Realising values from one vector at a time.** Let `τ` be a Higman trace for `V`, an
`𝔽_ℓ`-vector space of finite dimension. Suppose that for every `f : ι × G ⧸ U → 𝔽_ℓ` satisfying
the relations of the symbols `b` and every `a : V`, some trivialised cocycle takes the value
`∑ δ, δ • f (i, δ) • a` at each `γ i`. Then every family `a : ι → V` satisfying the relations
`∑ (i, δ), b (δ • y) i • δ⁻¹ • a i = 0` is the family of values of a trivialised cocycle at the
`γ i`. -/
theorem exists_snd_eq_of_relations [Fact ℓ.Prime] [Module.Finite (ZMod ℓ) V] (τ : V →+ V)
    (hτ : ∀ a : V, ∑ δ : G ⧸ U, δ • τ (δ⁻¹ • a) = a)
    (b : E →+ ι → ZMod ℓ) (γ : ι → G)
    (hex : ∀ f : ι × G ⧸ U → ZMod ℓ, (∀ y : E, ∑ θ : ι × G ⧸ U, b (θ.2 • y) θ.1 * f θ = 0) →
      ∀ a : V, ∃ P : trivializedCocycles X I V, ∀ i, P.val.2 (γ i) = ∑ δ : G ⧸ U, δ • f (i, δ) • a)
    (a : ι → V) (ha : ∀ y : E, ∑ θ : ι × G ⧸ U, b (θ.2 • y) θ.1 • θ.2⁻¹ • a θ.1 = 0) :
    ∃ P : trivializedCocycles X I V, ∀ i, P.val.2 (γ i) = a i := by
  let e := Module.finBasis (ZMod ℓ) V
  -- the coordinates of `τ (δ⁻¹ • a i)` satisfy the relations
  have hrel (k : Fin (Module.finrank (ZMod ℓ) V)) (y : E) :
      ∑ θ : ι × G ⧸ U, b (θ.2 • y) θ.1 * e.repr (τ (θ.2⁻¹ • a θ.1)) k = 0 := by
    have := congrArg (fun v ↦ e.repr (τ v) k) (ha y)
    simpa [map_sum, ZMod.map_smul] using this
  choose P hP using fun k ↦ hex _ (hrel k) (e k)
  dsimp only at hP
  refine ⟨∑ k, P k, fun i ↦ ?_⟩
  have hval : (∑ k, P k).val.2 (γ i) = ∑ k, (P k).val.2 (γ i) := by
    simp [Prod.snd_sum, Finset.sum_apply]
  rw [hval, Finset.sum_congr rfl fun k _ ↦ hP k i, Finset.sum_comm]
  conv_rhs => rw [← hτ (a i)]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  rw [← Finset.smul_sum, e.sum_repr]

omit [TopologicalSpace G] [TopologicalSpace V] [IsTopologicalAddGroup V] [Fintype ι] in
open scoped MonoidAlgebra in
/-- The steps shared by the two counts for a Higman-projective `V`: a Higman trace for the action of
`G ⧸ U`, the vanishing of equivariant maps `E × ℤ → V` at `(y, 0)` when the symbols of the
translates of `y` vanish, and the count of equivariant functions on `X` by the equivariant maps
killing torsion. It also gives a point of `X`, since `E × ℤ` has positive rank. -/
private theorem exists_trace_of_isHigmanProjective [Finite V] [Fact ℓ.Prime] {R : Type*}
    [Semiring R] [Module R[G ⧸ U] V]
    (hR : ∀ (δ : G ⧸ U) (a : V), MonoidAlgebra.of R (G ⧸ U) δ • a = δ • a)
    (hV : IsHigmanProjective R (G ⧸ U) V) (hW : ∀ (g : G) (a : V), (g : G ⧸ U) • a = g • a)
    [Module.Finite ℤ E] {Z : Type*} [Fintype Z] [MulAction (G ⧸ U) Z] (π : X → Z)
    (hπ : ∀ (g : G) x, π (g • x) = (g : G ⧸ U) • π x) (hsurj : Function.Surjective π)
    (hfib : ∀ x x', π x = π x' → ∃ u ∈ U, u • x = x')
    (hE : Module.finrank ℤ (E × ℤ) ≤ Fintype.card Z) {K : Type*} [CommRing K] [IsDomain K]
    [CharZero K] (Λ : Z → E × ℤ →+ K) (hΛ : LinearIndependent K fun z ↦ ⇑(Λ z))
    (hΛg : ∀ (δ : G ⧸ U) z (y : E) (k : ℤ), Λ (δ • z) (δ • y, k) = Λ z (y, k))
    (b : E →+ ι → ZMod ℓ) {z : G ⧸ U} {n : ℕ} (hinj : ∀ a : V, z • a - n • a = 0 → a = 0)
    (hzy : ∀ y : E, shiftedSymbols (G ⧸ U) b y = 0 → ∃ c : E, z • y - n • y = ℓ • c) :
    Nonempty X ∧ ∃ τ : V →+ V, (∀ a : V, ∑ δ : G ⧸ U, δ • τ (δ⁻¹ • a) = a) ∧
      (∀ x ∈ equivariantHomsProdInt (G ⧸ U) E V, ∀ y : E,
        shiftedSymbols (G ⧸ U) b y = 0 → x (y, 0) = 0) ∧
      Nat.card {f : X → V // ∀ (g : G) x, g • f x = f (g • x)} =
        Nat.card {x : equivariantHomsProdInt (G ⧸ U) E V //
          ∀ p, IsOfFinAddOrder p → x.val p = 0} := by
  obtain ⟨τ, hτ₀⟩ := (isHigmanProjective_iff R (G ⧸ U) V).1 hV
  -- `ℤ` embeds in `E × ℤ`, so `#Z ≥ 1`, and `π` is onto `Z`
  have h1 : 1 ≤ Module.finrank ℤ (E × ℤ) := by
    simpa using LinearMap.finrank_le_finrank_of_injective (f := LinearMap.inr ℤ E ℤ)
      LinearMap.inr_injective
  obtain ⟨z₀⟩ := Fintype.card_pos_iff.1 (h1.trans hE)
  obtain ⟨x₀, -⟩ := hsurj z₀
  refine ⟨⟨x₀⟩, τ, fun a ↦ by simpa only [hR] using hτ₀ a, fun _ hx y hy ↦ ?_, ?_⟩
  · obtain ⟨_, hc⟩ := hzy y hy
    exact apply_eq_zero_of_map_smul_of_smul_sub_nsmul_eq hinj
      (comp_inl_smul_of_mem_equivariantHomsProdInt hx z) hc
  · rw [MulAction.natCard_equivariant_eq_of_orbits hW π hπ hsurj hfib,
      natCard_equivariantHomsProdInt_torsion_le_ker_eq_natCard_equivariant hR
        (ZModModule.char_nsmul_eq_zero ℓ) hV hE Λ hΛ hΛg]

open scoped MonoidAlgebra in
/-- **The bound on trivialised cocycles in a Higman-projective module.** Let `U` be an open normal
subgroup of finite index containing `I`, and let `V` be a finite
`R[G ⧸ U]`-module, `G` acting through `G ⧸ U`, Higman-projective and killed by a prime `ℓ`. Let
`π : X → Z` identify the `U`-orbits of `X` with a finite `G ⧸ U`-set `Z`, and let `E` be a finitely
generated `G ⧸ U`-module such that `E × ℤ` has `#Z` linearly independent forms `Λ z` with values in
a domain of characteristic zero, permuted by `G ⧸ U` as `Z` is, and rank at most `#Z`. Let
`b : E →+ ι → 𝔽_ℓ` be symbols and `γ i ∈ U` such that, for every trivialised cocycle `(f, c)`, the
cocycle `c` vanishes on `U` if it vanishes at every `γ i`, and its values satisfy the relations
`∑ (i, δ), b (δ • y) i • δ⁻¹ • c (γ i) = 0`. Let `z ∈ G ⧸ U` and `n` be such that
`a ↦ z • a - n • a` is injective on `V` and `z • y - n • y ∈ ℓ • E` whenever all symbols of the
translates of `y` vanish. Then the trivialised cocycles are finite in number, and there are at most
`#V ^ (#ι + 1)` of them. -/
theorem hasFewTrivializedCocycles_of_isHigmanProjective [SeparatelyContinuousMul G] [Finite V]
    [Fact ℓ.Prime] {R : Type*} [Semiring R] [Module R[G ⧸ U] V]
    (hR : ∀ (δ : G ⧸ U) (a : V), MonoidAlgebra.of R (G ⧸ U) δ • a = δ • a)
    (hV : IsHigmanProjective R (G ⧸ U) V) (hU : IsOpen (U : Set G)) (hI : I ⊆ U)
    (hW : ∀ (g : G) (a : V), (g : G ⧸ U) • a = g • a) [Module.Finite ℤ E]
    {Z : Type*} [Fintype Z] [MulAction (G ⧸ U) Z] (π : X → Z)
    (hπ : ∀ (g : G) x, π (g • x) = (g : G ⧸ U) • π x) (hsurj : Function.Surjective π)
    (hfib : ∀ x x', π x = π x' → ∃ u ∈ U, u • x = x')
    (hE : Module.finrank ℤ (E × ℤ) ≤ Fintype.card Z) {K : Type*} [CommRing K] [IsDomain K]
    [CharZero K] (Λ : Z → E × ℤ →+ K) (hΛ : LinearIndependent K fun z ↦ ⇑(Λ z))
    (hΛg : ∀ (δ : G ⧸ U) z (y : E) (k : ℤ), Λ (δ • z) (δ • y, k) = Λ z (y, k))
    (b : E →+ ι → ZMod ℓ) {z : G ⧸ U} {n : ℕ} (hinj : ∀ a : V, z • a - n • a = 0 → a = 0)
    (hzy : ∀ y : E, shiftedSymbols (G ⧸ U) b y = 0 → ∃ c : E, z • y - n • y = ℓ • c)
    (γ : ι → G) (hγ : ∀ i, γ i ∈ U)
    (hsnd : ∀ P : trivializedCocycles X I V, (∀ i, P.val.2 (γ i) = 0) → ∀ u ∈ U, P.val.2 u = 0)
    (hsum : ∀ (P : trivializedCocycles X I V) (y : E),
      ∑ θ : ι × G ⧸ U, b (θ.2 • y) θ.1 • θ.2⁻¹ • P.val.2 (γ θ.1) = 0) :
    HasFewTrivializedCocycles X I V (Fintype.card ι + 1) := by
  obtain ⟨_, τ, hτ, hkill, hX⟩ := exists_trace_of_isHigmanProjective hR hV hW π hπ hsurj hfib hE
    Λ hΛ hΛg b hinj hzy
  have : Finite (equivariantHomsProdInt (G ⧸ U) E V) := .of_surjective _
    (symbolsToEquivariantHomsProdInt_surjective b τ hτ hkill)
  -- the equivariant functions on `X` are as many as the elements of a finite type containing zero
  have : Finite {f : X → V // ∀ (g : G) x, g • f x = f (g • x)} := by
    have : Nonempty {x : equivariantHomsProdInt (G ⧸ U) E V //
        ∀ p, IsOfFinAddOrder p → x.val p = 0} := ⟨0, fun _ _ ↦ rfl⟩
    exact Nat.finite_of_card_ne_zero (hX ▸ Nat.card_pos.ne')
  refine hasFewTrivializedCocycles_of_symbols hU hI hW τ hτ b hkill γ hγ hsnd hsum ?_
  rw [hX]
  exact Finite.card_subtype_le _

open scoped MonoidAlgebra in
/-- **The count of trivialised cocycles in a Higman-projective module.** Let `U` be an open normal
subgroup of finite index containing `I`, and let `V` be a finite
`R[G ⧸ U]`-module, `G` acting through `G ⧸ U`, Higman-projective and killed by a prime `ℓ`. Let
`π : X → Z` identify the `U`-orbits of `X` with a finite `G ⧸ U`-set `Z`, and let `E` be a finitely
generated `G ⧸ U`-module such that `E × ℤ` has `#Z` linearly independent forms `Λ z` with values in
a domain of characteristic zero, permuted by `G ⧸ U` as `Z` is, and rank at most `#Z`. Let
`b : E →+ ι → 𝔽_ℓ` be symbols and `γ i ∈ U` such that, for every trivialised cocycle `(f, c)`, the
cocycle `c` vanishes on `U` if it vanishes at every `γ i`, and its values satisfy the relations
`∑ (i, δ), b (δ • y) i • δ⁻¹ • c (γ i) = 0`. Let `z ∈ G ⧸ U` and `n` be such that
`a ↦ z • a - n • a` is injective on `V` and `z • y - n • y ∈ ℓ • E` whenever all symbols of the
translates of `y` vanish. Suppose moreover that `z • y - n • y ∈ ℓ • E` for every torsion element
`y` of `E`, and that for every `f : ι × G ⧸ U → 𝔽_ℓ` satisfying the
relations of the symbols and every `a : V` some trivialised cocycle takes the value
`∑ δ, δ • f (i, δ) • a` at each `γ i`. Then there are exactly `#V ^ (#ι + 1)` trivialised
cocycles. -/
theorem natCard_eq_pow_of_isHigmanProjective [SeparatelyContinuousMul G] [Finite V]
    [Fact ℓ.Prime] {R : Type*} [Semiring R] [Module R[G ⧸ U] V]
    (hR : ∀ (δ : G ⧸ U) (a : V), MonoidAlgebra.of R (G ⧸ U) δ • a = δ • a)
    (hV : IsHigmanProjective R (G ⧸ U) V) (hU : IsOpen (U : Set G)) (hI : I ⊆ U)
    (hW : ∀ (g : G) (a : V), (g : G ⧸ U) • a = g • a) [Module.Finite ℤ E]
    {Z : Type*} [Fintype Z] [MulAction (G ⧸ U) Z] (π : X → Z)
    (hπ : ∀ (g : G) x, π (g • x) = (g : G ⧸ U) • π x) (hsurj : Function.Surjective π)
    (hfib : ∀ x x', π x = π x' → ∃ u ∈ U, u • x = x')
    (hE : Module.finrank ℤ (E × ℤ) ≤ Fintype.card Z) {K : Type*} [CommRing K] [IsDomain K]
    [CharZero K] (Λ : Z → E × ℤ →+ K) (hΛ : LinearIndependent K fun z ↦ ⇑(Λ z))
    (hΛg : ∀ (δ : G ⧸ U) z (y : E) (k : ℤ), Λ (δ • z) (δ • y, k) = Λ z (y, k))
    (b : E →+ ι → ZMod ℓ) {z : G ⧸ U} {n : ℕ} (hinj : ∀ a : V, z • a - n • a = 0 → a = 0)
    (hzy : ∀ y : E, shiftedSymbols (G ⧸ U) b y = 0 → ∃ c : E, z • y - n • y = ℓ • c)
    (γ : ι → G) (hγ : ∀ i, γ i ∈ U)
    (hsnd : ∀ P : trivializedCocycles X I V, (∀ i, P.val.2 (γ i) = 0) → ∀ u ∈ U, P.val.2 u = 0)
    (hsum : ∀ (P : trivializedCocycles X I V) (y : E),
      ∑ θ : ι × G ⧸ U, b (θ.2 • y) θ.1 • θ.2⁻¹ • P.val.2 (γ θ.1) = 0)
    (htors : ∀ y : E, IsOfFinAddOrder y → ∃ c : E, z • y - n • y = ℓ • c)
    (hex : ∀ f : ι × G ⧸ U → ZMod ℓ,
      (∀ y : E, ∑ θ : ι × G ⧸ U, b (θ.2 • y) θ.1 * f θ = 0) → ∀ a : V,
        ∃ P : trivializedCocycles X I V, ∀ i, P.val.2 (γ i) = ∑ δ : G ⧸ U, δ • f (i, δ) • a) :
    Nat.card (trivializedCocycles X I V) = Nat.card V ^ (Fintype.card ι + 1) := by
  obtain ⟨_, τ, hτ, hkill, hX⟩ := exists_trace_of_isHigmanProjective hR hV hW π hπ hsurj hfib hE
    Λ hΛ hΛg b hinj hzy
  refine natCard_eq_pow_of_symbols hU hI hW τ hτ b hkill γ hγ hsnd hsum ?_
    fun a ha ↦ exists_snd_eq_of_relations τ hτ b γ hex a ha
  rw [hX]
  -- every equivariant map kills the torsion `(y, 0)` of `E × ℤ`
  refine Nat.card_congr (Equiv.subtypeUnivEquiv fun x p hp ↦ ?_)
  obtain ⟨y, k⟩ := p
  obtain rfl : k = 0 := hp.snd.eq_zero'
  obtain ⟨_, hc⟩ := htors y hp.fst
  exact apply_eq_zero_of_map_smul_of_smul_sub_nsmul_eq hinj
    (comp_inl_smul_of_mem_equivariantHomsProdInt x.property z) hc

end TauCeti.ContCohomology.TrivializedCocycles
