/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.Finsupp
import TauCeti.LinearAlgebra.Quotient.SpanSingleton

/-!
# The canonical submonoid of elements with finite cyclic quotient

Let `A` be a ring which is also a left module over a ring `B`, compatibly with left
multiplication (`IsScalarTower B A A`); for instance `B` acts through a ring homomorphism
`B → A`. The *canonical submonoid* `TauCeti.canonicalSubmonoid B A` consists of the `f : A` for
which the cyclic left `A`-module `A ⧸ A f` is finitely generated over `B`.

This is the set `S` of Coates, Fukaya, Kato, Sujatha and Venjakob: for a compact `p`-adic Lie
group `G` with a closed normal subgroup `H` such that `G ⧸ H ≅ ℤ_p`, the elements `f` of the
Iwasawa algebra `Λ(G)` such that `Λ(G) ⧸ Λ(G) f` is finitely generated over `Λ(H)` form a left and
right Ore set, and `Λ(G)` is localized at it to state the noncommutative main conjecture. The
submonoid property needs none of this: it holds for every `B` and `A`, without a noetherian
hypothesis, by the exact sequence `A ⧸ A f → A ⧸ A f g → A ⧸ A g → 0`, whose first map is right
multiplication by `g`.

## Main definitions

* `TauCeti.canonicalSubmonoid B A`: the elements `f : A` such that `A ⧸ A f` is finite over `B`.

## Main results

* `TauCeti.mem_canonicalSubmonoid`: the defining finiteness condition.
* `TauCeti.mem_canonicalSubmonoid_of_isUnit`: units belong to the canonical submonoid.
* `TauCeti.zero_mem_canonicalSubmonoid_iff`: `0` belongs to it exactly when `A` is finite over
  `B`.
* `TauCeti.canonicalSubmonoid_eq_top_iff`: every element is canonical exactly when `A` is finite
  over `B`; in particular for `B = A` (`TauCeti.canonicalSubmonoid_self`).
* `TauCeti.canonicalSubmonoid_eq_of_finite`: the canonical submonoid does not change when `B` is
  replaced by a ring `C` over which `B` is finite. Applied to an open subgroup `H'` of `H`, this
  is the statement that `S` does not depend on replacing `H` by `H'`.

## References

* J. Coates, T. Fukaya, K. Kato, R. Sujatha, O. Venjakob, *The `GL₂` main conjecture for elliptic
  curves without complex multiplication*, Publ. Math. IHÉS 101 (2005), §2.
-/

public section

namespace TauCeti

variable (B A : Type*) [Ring B] [Ring A] [Module B A] [IsScalarTower B A A]

/-- The **canonical submonoid** of `A` relative to `B`: the elements `f : A` such that the cyclic
left `A`-module `A ⧸ A f` is finitely generated as a `B`-module. For the Iwasawa algebra
`A = Λ(G)` of a compact `p`-adic Lie group and `B = Λ(H)` for a closed normal subgroup `H` with
`G ⧸ H ≅ ℤ_p`, this is the canonical Ore set `S` of Coates–Fukaya–Kato–Sujatha–Venjakob. -/
def canonicalSubmonoid : Submonoid A where
  carrier := {f | Module.Finite B (A ⧸ Submodule.span A {f})}
  one_mem' :=
    have : Subsingleton (A ⧸ Submodule.span A {(1 : A)}) := Submodule.Quotient.subsingleton_iff.mpr
      (Ideal.eq_top_of_isUnit_mem _ (Submodule.mem_span_singleton_self 1) isUnit_one)
    Module.Finite.of_finite
  mul_mem' {f g} (hf : Module.Finite B _) (hg : Module.Finite B _) := by
    have hsurj : Function.Surjective (Submodule.factor (Submodule.span_singleton_mul_le f g)) :=
      Submodule.factor_surjective _
    exact Module.Finite.of_exact (f := (Submodule.quotSpanSingletonMulRight f g).restrictScalars B)
      (g := (Submodule.factor (Submodule.span_singleton_mul_le f g)).restrictScalars B)
      (Submodule.exact_quotSpanSingletonMulRight_factor f g) hsurj

variable {B A}

/-- An element is canonical exactly when the quotient `A ⧸ A f` is finite over `B`. -/
theorem mem_canonicalSubmonoid {f : A} :
    f ∈ canonicalSubmonoid B A ↔ Module.Finite B (A ⧸ Submodule.span A {f}) :=
  Iff.rfl

/-- A unit `u` is canonical: `A ⧸ A u` is zero. -/
theorem mem_canonicalSubmonoid_of_isUnit {u : A} (hu : IsUnit u) :
    u ∈ canonicalSubmonoid B A :=
  have : Subsingleton (A ⧸ Submodule.span A {u}) := Submodule.Quotient.subsingleton_iff.mpr
    (Ideal.eq_top_of_isUnit_mem _ (Submodule.mem_span_singleton_self u) hu)
  mem_canonicalSubmonoid.mpr Module.Finite.of_finite

/-- Zero is canonical exactly when `A` itself is finite over `B`. -/
theorem zero_mem_canonicalSubmonoid_iff : (0 : A) ∈ canonicalSubmonoid B A ↔ Module.Finite B A := by
  rw [mem_canonicalSubmonoid, Submodule.span_zero_singleton]
  exact Module.Finite.equiv_iff ((Submodule.quotEquivOfEqBot ⊥ rfl).restrictScalars B)

/-- Every element is canonical exactly when `A` itself is finite over `B`: each `A ⧸ A f` is then
a quotient of `A`. -/
theorem canonicalSubmonoid_eq_top_iff : canonicalSubmonoid B A = ⊤ ↔ Module.Finite B A :=
  ⟨fun h ↦ zero_mem_canonicalSubmonoid_iff.mp (h ▸ Submonoid.mem_top 0), fun _ ↦
    eq_top_iff.mpr fun f _ ↦ mem_canonicalSubmonoid.mpr <|
      Module.Finite.of_surjective ((Submodule.span A {f}).mkQ.restrictScalars B)
        (Submodule.mkQ_surjective _)⟩

variable (A) in
/-- Over `B = A`, every element is canonical: `A ⧸ A f` is a cyclic `A`-module. -/
@[simp]
theorem canonicalSubmonoid_self : canonicalSubmonoid A A = ⊤ :=
  canonicalSubmonoid_eq_top_iff.mpr inferInstance

/-- **Change of the base ring.** If `B` is a finite module over a ring `C` acting compatibly on
`A`, then an element of `A` is canonical over `C` exactly when it is canonical over `B`. -/
theorem canonicalSubmonoid_eq_of_finite (C : Type*) [Ring C] [Module C B] [Module C A]
    [IsScalarTower C B A] [IsScalarTower C A A] [Module.Finite C B] :
    canonicalSubmonoid C A = canonicalSubmonoid B A := by
  ext f
  rw [mem_canonicalSubmonoid, mem_canonicalSubmonoid]
  exact ⟨fun _ ↦ .of_restrictScalars_finite C B _, fun _ ↦ .trans B _⟩

end TauCeti
