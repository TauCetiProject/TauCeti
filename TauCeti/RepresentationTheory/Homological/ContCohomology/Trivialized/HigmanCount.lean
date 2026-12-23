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

/-!
# Counting trivialised cocycles through symbols

Let `U` be an open normal subgroup of finite index of a topological group `G` containing `I`,
acting trivially on a finite module `V` killed by a prime `ℓ` that has a Higman trace for
`G ⧸ U`. Let `E` be a `G ⧸ U`-module with symbols `b : E →+ ι → 𝔽_ℓ`, and let `γ i ∈ U`. Suppose
that the values at the `γ i` of a trivialised cocycle satisfy the relations given by the symbols
and determine its restriction to `U`. Evaluating at the `γ i` and taking the cocycle on the kernel
compares the trivialised cocycles with the equivariant maps `E × ℤ → V`, and gives at most
`#V ^ (#ι + 1)` trivialised cocycles once the equivariant functions on `X` are at most the
equivariant maps `E × ℤ → V`; exactly that many if moreover every family of values satisfying
the relations is realised and the two counts agree.

For a Higman-projective `V`, the equivariant functions on `X` are counted by the equivariant maps
from a lattice with independent forms permuted like the `U`-orbits of `X`
(`TauCeti.natCard_equivariantHoms_torsion_eq`), which gives
`TauCeti.ContCohomology.TrivializedCocycles.natCard_le_pow_of_isHigmanProjective`. In the
application to Galois cohomology, the relations come from power residue reciprocity at split
primes and the forms from Dirichlet's unit theorem.

## Main results

* `TauCeti.ContCohomology.TrivializedCocycles.natCard_le_pow_of_symbols`: the count from symbols.
* `TauCeti.ContCohomology.TrivializedCocycles.exists_snd_eq_of_relations`: realising a family of
  values from realisations of one vector at a time.
* `TauCeti.ContCohomology.TrivializedCocycles.natCard_equivariant_eq_of_orbits`: equivariant
  functions on `X` and on its `U`-orbits.
* `TauCeti.ContCohomology.TrivializedCocycles.natCard_le_pow_of_isHigmanProjective`: the count
  for a Higman-projective module.

## References

The count follows `New.IsLargeLevel.SplitPlaces.card_trivialized_of_isHigmanProjective` in
`src/Lib/ClassField/GreenbergWiles/CocycleCounts.lean`, folder `grh` of
leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache 2.0, descended from
https://github.com/lsernau/grh-lean). There the symbols are power residue symbols of the
`N`-units of a number field; here they are arbitrary.
-/

public noncomputable section

open TauCeti.ContCohomology

namespace TauCeti

/-- **Orders along a map and a surjection from its kernel**: for `r : T →+ J` and a surjection
`p : ker r →+ D`, `#T = #(ker p) * #D * #(range r)`. -/
theorem natCard_eq_natCard_ker_mul_natCard_mul_natCard_range {T J D : Type*}
    [AddGroup T] [AddGroup J] [AddGroup D] (r : T →+ J) (p : r.ker →+ D)
    (hp : Function.Surjective p) :
    Nat.card T = Nat.card p.ker * Nat.card D * Nat.card r.range := by
  rw [← AddSubgroup.card_ker_mul_card_range r, ← AddSubgroup.card_ker_mul_card_of_surjective hp]

/-- **Orders along a surjection from `(ι → A) × ker d`**: for `d : A →+ B` and a surjection
`j : (ι → A) × ker d →+ H`, `#A ^ (#ι + 1) = #H * #(range d) * #(ker j)`. -/
theorem natCard_pow_succ_eq_natCard_mul_natCard_range_mul_natCard_ker {ι A B H : Type*}
    [Fintype ι] [AddGroup A] [AddGroup B] [AddGroup H] (d : A →+ B) (j : (ι → A) × d.ker →+ H)
    (hj : Function.Surjective j) :
    Nat.card A ^ (Fintype.card ι + 1) = Nat.card H * Nat.card d.range * Nat.card j.ker := by
  rw [pow_succ, ← Nat.card_eq_fintype_card, ← Nat.card_fun,
    ← AddSubgroup.card_ker_mul_card_range d, ← mul_assoc, ← Nat.card_prod,
    ← AddSubgroup.card_ker_mul_card_of_surjective hj, mul_rotate]

end TauCeti

namespace TauCeti.ContCohomology.TrivializedCocycles

variable {G : Type*} [Group G] [TopologicalSpace G] {X : Type*} [MulAction G X] {I : Set G}
  {V : Type*} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [DistribMulAction G V] {U : Subgroup G} [U.Normal] [DistribMulAction (G ⧸ U) V]
  {ℓ : ℕ} [Module (ZMod ℓ) V] {E : Type*} [AddCommGroup E] [DistribMulAction (G ⧸ U) E]
  {ι : Type*} [Fintype ι] [Fintype (G ⧸ U)]

omit [TopologicalSpace V] [IsTopologicalAddGroup V] in
/-- The symbol map whose fixed vectors are taken in `ker d0`, the vectors fixed by `G`. -/
abbrev symbolsToEquivariantHomsD0 (hW : ∀ (g : G) (a : V), (g : G ⧸ U) • a = g • a)
    (b : E →+ ι → ZMod ℓ) :
    (ι → V) × (d0 G V).ker →+ equivariantHoms (G ⧸ U) E V :=
  symbolsToEquivariantHoms b (d0 G V).ker fun _ hc ↦ (mem_ker_d0_iff_of_mk_smul_eq hW).1 hc

/-- Evaluation of the cocycle at the `γ i`, as a map into the kernel of the symbol map: it lands
there when the values satisfy the relations given by the symbols. -/
def evalSndHom (hW : ∀ (g : G) (a : V), (g : G ⧸ U) • a = g • a) (b : E →+ ι → ZMod ℓ)
    (γ : ι → G)
    (hsum : ∀ (P : trivializedCocycles X I V) (y : E),
      ∑ θ : ι × G ⧸ U, b (θ.2 • y) θ.1 • θ.2⁻¹ • P.val.2 (γ θ.1) = 0) :
    trivializedCocycles X I V →+ (symbolsToEquivariantHomsD0 hW b).ker where
  toFun P := ⟨(fun i ↦ P.val.2 (γ i), 0), by
    rw [AddMonoidHom.mem_ker]
    refine Subtype.ext (AddMonoidHom.ext fun p ↦ ?_)
    simp [coe_symbolsToEquivariantHoms_apply, symbolHom_apply, hsum]⟩
  -- the zero trivialised cocycle has zero values
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp

/-- `evalSndHom` sends `(f, z)` to `(i ↦ z (γ i), 0)`. -/
theorem coe_evalSndHom_apply (hW : ∀ (g : G) (a : V), (g : G ⧸ U) • a = g • a)
    (b : E →+ ι → ZMod ℓ) (γ : ι → G)
    (hsum : ∀ (P : trivializedCocycles X I V) (y : E),
      ∑ θ : ι × G ⧸ U, b (θ.2 • y) θ.1 • θ.2⁻¹ • P.val.2 (γ θ.1) = 0)
    (P : trivializedCocycles X I V) :
    (evalSndHom hW b γ hsum P : (ι → V) × (d0 G V).ker) = (fun i ↦ P.val.2 (γ i), 0) := by
  simp [evalSndHom]

/-- **The count of trivialised cocycles from symbols.** Let `U` be an open normal subgroup of
finite index containing `I` and `γ i`, acting on the finite module `V` through `G ⧸ U`, with a
Higman trace `τ`, and let a prime `ℓ` kill `V`. Let `b` be symbols on a `G ⧸ U`-module `E` such
that every equivariant map `E × ℤ → V` kills `(y, 0)` when the symbols of the translates of `y`
vanish. Suppose that a trivialised cocycle vanishing at every `γ i` vanishes on `U`, and that the
values at the `γ i` satisfy the relations of the symbols. Then

* if the equivariant functions on `X` are at most the equivariant maps `E × ℤ → V`, there are at
  most `#V ^ (#ι + 1)` trivialised cocycles;
* if they are as many, and every family of values satisfying the relations is the family of
  values at the `γ i` of a trivialised cocycle, there are exactly `#V ^ (#ι + 1)`. -/
theorem natCard_le_pow_of_symbols [IsTopologicalGroup G] [Nonempty X] [Finite V] [Fact ℓ.Prime]
    (hU : IsOpen (U : Set G)) (hI : I ⊆ U) (hW : ∀ (g : G) (a : V), (g : G ⧸ U) • a = g • a)
    (τ : V →+ V) (hτ : ∀ a : V, ∑ δ : G ⧸ U, δ • τ (δ⁻¹ • a) = a)
    (b : E →+ ι → ZMod ℓ)
    (hkill : ∀ x ∈ equivariantHoms (G ⧸ U) E V, ∀ y : E,
      shiftedSymbols (G ⧸ U) b y = 0 → x (y, 0) = 0)
    (γ : ι → G) (hγ : ∀ i, γ i ∈ U)
    (hsnd : ∀ P : trivializedCocycles X I V, (∀ i, P.val.2 (γ i) = 0) → ∀ u ∈ U, P.val.2 u = 0)
    (hsum : ∀ (P : trivializedCocycles X I V) (y : E),
      ∑ θ : ι × G ⧸ U, b (θ.2 • y) θ.1 • θ.2⁻¹ • P.val.2 (γ θ.1) = 0) :
    (Nat.card {f : X → V // ∀ (g : G) x, g • f x = f (g • x)} ≤
        Nat.card (equivariantHoms (G ⧸ U) E V) →
      Nat.card (trivializedCocycles X I V) ≤ Nat.card V ^ (Fintype.card ι + 1)) ∧
    (Nat.card {f : X → V // ∀ (g : G) x, g • f x = f (g • x)} =
        Nat.card (equivariantHoms (G ⧸ U) E V) →
      (∀ a : ι → V, (∀ y : E, ∑ θ : ι × G ⧸ U, b (θ.2 • y) θ.1 • θ.2⁻¹ • a θ.1 = 0) →
        ∃ P : trivializedCocycles X I V, ∀ i, P.val.2 (γ i) = a i) →
      Nat.card (trivializedCocycles X I V) = Nat.card V ^ (Fintype.card ι + 1)) := by
  have hUV := fun u (hu : u ∈ U) a ↦ smul_eq_self_of_mem_of_mk_smul_eq (U := U) hW hu a
  set j := symbolsToEquivariantHomsD0 hW b
  have hj : Function.Surjective j :=
    symbolsToEquivariantHoms_surjective b _ _ (fun _ hc ↦ (mem_ker_d0_iff_of_mk_smul_eq hW).2 hc)
      τ hτ hkill
  set r := evalSndHom (X := X) (I := I) hW b γ hsum
  obtain ⟨p, -, hp, hpcard⟩ := exists_surjective_ker_natCard_eq hU hI hW τ hτ r
    (fun P hP ↦ hsnd P fun i ↦ by
      have := congrArg (fun q : j.ker ↦ (q : (ι → V) × (d0 G V).ker).1 i) hP
      simpa [r, coe_evalSndHom_apply] using this)
    (fun P hP ↦ Subtype.ext (by simp [r, coe_evalSndHom_apply, hP, Pi.zero_def]))
    (fun P a hP ↦ Subtype.ext (by
      simp [r, coe_evalSndHom_apply, hP, d0_apply, hUV _ (hγ _), Pi.zero_def]))
  have hleft := natCard_eq_natCard_ker_mul_natCard_mul_natCard_range r p hp
  have hright := natCard_pow_succ_eq_natCard_mul_natCard_range_mul_natCard_ker (d0 G V) j hj
  rw [hpcard] at hleft
  refine ⟨fun hcount ↦ ?_, fun hcount hconv ↦ ?_⟩
  · rw [hleft, hright]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hcount) (AddSubgroup.card_le_card_addGroup _)
  · -- `r` is onto `ker j`: a pair in the kernel has `c = 0` and values satisfying the relations
    have hr : Function.Surjective r := by
      rintro ⟨⟨a, c⟩, hac⟩
      simp only [AddMonoidHom.mem_ker] at hac
      have hc : c = 0 := by
        have := DFunLike.congr_fun (congrArg Subtype.val hac) (0, 1)
        exact Subtype.ext (by
          simpa [j, coe_symbolsToEquivariantHoms_apply, symbolHom_apply] using this)
      obtain ⟨P, hP⟩ := hconv a fun y ↦ by
        have := DFunLike.congr_fun (congrArg Subtype.val hac) (y, 0)
        simpa [j, coe_symbolsToEquivariantHoms_apply, symbolHom_apply] using this
      exact ⟨P, Subtype.ext (by simp [r, coe_evalSndHom_apply, hP, hc])⟩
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

omit [TopologicalSpace G] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module (ZMod ℓ) V]
  [Fintype (G ⧸ U)] in
/-- **Equivariant functions on the orbits of `U`.** Let `π : X → Z` be a surjection onto a
`G ⧸ U`-set, compatible with the actions, whose fibres are the orbits of `U`, and let `G` act on
`V` through `G ⧸ U`. Then the equivariant functions on `X` are as many as those on `Z`. -/
theorem natCard_equivariant_eq_of_orbits (hW : ∀ (g : G) (a : V), (g : G ⧸ U) • a = g • a)
    {Z : Type*} [MulAction (G ⧸ U) Z] (π : X → Z) (hπ : ∀ (g : G) x, π (g • x) = (g : G ⧸ U) • π x)
    (hsurj : Function.Surjective π) (hfib : ∀ x x', π x = π x' → ∃ u ∈ U, u • x = x') :
    Nat.card {f : X → V // ∀ (g : G) x, g • f x = f (g • x)} =
      Nat.card {f : Z → V // ∀ (δ : G ⧸ U) z, f (δ • z) = δ • f z} := by
  have hUV := fun u (hu : u ∈ U) a ↦ smul_eq_self_of_mem_of_mk_smul_eq (U := U) hW hu a
  -- an equivariant function is constant on the fibres of `π`
  have hconst (f : {f : X → V // ∀ (g : G) x, g • f x = f (g • x)}) {x x' : X}
      (h : π x = π x') : f.val x = f.val x' := by
    obtain ⟨u, hu, rfl⟩ := hfib x x' h
    rw [← f.property, hUV u hu]
  refine Nat.card_congr
    { toFun f := ⟨fun z ↦ f.val (Function.surjInv hsurj z), fun δ z ↦ ?_⟩
      invFun F := ⟨fun x ↦ F.val (π x), fun g x ↦ by dsimp only; rw [hπ, F.property, hW]⟩
      left_inv f := Subtype.ext (funext fun x ↦ hconst f (Function.surjInv_eq hsurj (π x)))
      right_inv F := Subtype.ext (funext fun z ↦ by
        simp only [Function.surjInv_eq hsurj z]) }
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective δ
  rw [hW, f.property]
  refine hconst f ?_
  rw [hπ, Function.surjInv_eq hsurj, Function.surjInv_eq hsurj]

open scoped MonoidAlgebra in
/-- **The count of trivialised cocycles in a Higman-projective module.** Let `U` be an open
normal subgroup of finite index containing `I`, and let `V` be a finite `R[G ⧸ U]`-module, `G`
acting through `G ⧸ U`, Higman-projective and killed by a prime `ℓ`. Let `π : X → Z` identify the
`U`-orbits of `X` with a finite `G ⧸ U`-set `Z`, and let `E` be a finitely generated
`G ⧸ U`-module such that `E × ℤ` has `#Z` linearly independent forms `Λ z` with values in a
domain of characteristic zero, permuted by `G ⧸ U` as `Z` is, and rank at most `#Z`. Let
`b : E →+ ι → 𝔽_ℓ` be symbols and `γ i ∈ U` such that a trivialised cocycle vanishing at every
`γ i` vanishes on `U`, and the values at the `γ i` satisfy the relations
`∑ (i, δ), b (δ • y) i • δ⁻¹ • P (γ i) = 0`. Let `z ∈ G ⧸ U` and `n` be such that
`a ↦ z • a - n • a` is injective on `V` and `z • y - n • y ∈ ℓ • E` whenever all symbols of the
translates of `y` vanish. Then there are at most `#V ^ (#ι + 1)` trivialised cocycles. There are
exactly that many if moreover `z` acts on each torsion element of `E` as a natural number
congruent to `n` modulo `ℓ`, and for every `f : ι × G ⧸ U → 𝔽_ℓ` satisfying the relations of the
symbols and every `a : V` some trivialised cocycle takes the value `∑ δ, δ • f (i, δ) • a` at each
`γ i`. -/
theorem natCard_le_pow_of_isHigmanProjective [IsTopologicalGroup G] [Nonempty X] [Finite V]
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
    Nat.card (trivializedCocycles X I V) ≤ Nat.card V ^ (Fintype.card ι + 1) ∧
    ((∀ y : E, IsOfFinAddOrder y → ∃ m : ℕ, (m : ZMod ℓ) = n ∧ z • y = m • y) →
      (∀ f : ι × G ⧸ U → ZMod ℓ,
        (∀ y : E, ∑ θ : ι × G ⧸ U, b (θ.2 • y) θ.1 * f θ = 0) → ∀ a : V,
          ∃ P : trivializedCocycles X I V,
            ∀ i, P.val.2 (γ i) = ∑ δ : G ⧸ U, δ • f (i, δ) • a) →
      Nat.card (trivializedCocycles X I V) = Nat.card V ^ (Fintype.card ι + 1)) := by
  have hℓ (a : V) : ℓ • a = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod ℓ), ZMod.natCast_self, zero_smul]
  obtain ⟨τ, hτ₀⟩ := (isHigmanProjective_iff R (G ⧸ U) V).1 hV
  have hτ (a : V) : ∑ δ : G ⧸ U, δ • τ (δ⁻¹ • a) = a := by simpa only [hR] using hτ₀ a
  have hkill : ∀ x ∈ equivariantHoms (G ⧸ U) E V, ∀ y : E,
      shiftedSymbols (G ⧸ U) b y = 0 → x (y, 0) = 0 :=
    fun _ hx _ hy ↦ apply_eq_zero_of_shiftedSymbols_eq_zero b hinj hzy hx hy
  have hcount := natCard_le_pow_of_symbols hU hI hW τ hτ b hkill γ hγ hsnd hsum
  have : Finite (equivariantHoms (G ⧸ U) E V) := .of_surjective _
    (symbolsToEquivariantHoms_surjective b _ (fun _ hc ↦ (mem_ker_d0_iff_of_mk_smul_eq hW).1 hc)
      (fun _ hc ↦ (mem_ker_d0_iff_of_mk_smul_eq hW).2 hc) τ hτ hkill)
  have hX := natCard_equivariant_eq_of_orbits hW π hπ hsurj hfib
  have hT := natCard_equivariantHoms_torsion_eq hR hℓ hV hE Λ hΛ hΛg
  refine ⟨hcount.1 ?_, fun htors hex ↦ hcount.2 ?_ fun a ha ↦
    exists_snd_eq_of_relations τ hτ b γ hex a ha⟩
  · rw [hX, ← hT]
    exact Finite.card_subtype_le _
  · rw [hX, ← hT]
    exact Nat.card_congr (Equiv.subtypeUnivEquiv fun x p hp ↦
      apply_eq_zero_of_isOfFinAddOrder hinj htors x.property hp)

end TauCeti.ContCohomology.TrivializedCocycles
