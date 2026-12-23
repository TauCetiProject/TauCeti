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
* `TauCeti.mem_canonicalSubmonoid_of_span_sup_eq_top`: `f` is canonical once finitely many
  elements together with `A f` span `A` over `B`.
* `RingHom.map_mem_canonicalSubmonoid`: a surjective ring homomorphism compatible with a map of
  the scalar rings sends canonical elements to canonical elements.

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
    have := Submodule.subsingleton_quotient_span_singleton_of_isUnit (isUnit_one (M := A))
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
  have := Submodule.subsingleton_quotient_span_singleton_of_isUnit hu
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

/-- **Canonical elements from generators.** If finitely many elements of `A` together with `A f`
span `A` over `B`, then `f` is canonical: their images span `A ⧸ A f`. -/
theorem mem_canonicalSubmonoid_of_span_sup_eq_top {f : A} {s : Set A} (hs : s.Finite)
    (h : Submodule.span B s ⊔ (Submodule.span A {f}).restrictScalars B = ⊤) :
    f ∈ canonicalSubmonoid B A := by
  let π := (Submodule.span A {f}).mkQ.restrictScalars B
  refine ⟨Submodule.fg_def.2 ⟨_, hs.image π, eq_top_iff.2 fun q _ ↦ ?_⟩⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (h ▸ Submodule.mem_top : x ∈ _)
  have hb0 : (Submodule.Quotient.mk b : A ⧸ Submodule.span A {f}) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 hb
  rw [Submodule.Quotient.mk_add, hb0, add_zero]
  exact Submodule.apply_mem_span_image_of_mem_span π ha

/-- **Canonical elements map to canonical elements.** Let `ψ : A →+* A'` be a surjective ring
homomorphism, compatible with a map `σ : B → B'` of the scalar rings in the sense that
`ψ (b • x) = σ b • ψ x`. If `A ⧸ A f` is finite over `B`, then `A' ⧸ A' ψ(f)` is finite over
`B'`: it is a quotient of `A ⧸ A f`, and generators over `B` map to generators over `B'`. -/
theorem _root_.RingHom.map_mem_canonicalSubmonoid {B' A' : Type*} [Ring B'] [Ring A']
    [Module B' A'] [IsScalarTower B' A' A'] (ψ : A →+* A') (hψ : Function.Surjective ψ) (σ : B → B')
    (h : ∀ (b : B) (x : A), ψ (b • x) = σ b • ψ x) {f : A} (hf : f ∈ canonicalSubmonoid B A) :
    ψ f ∈ canonicalSubmonoid B' A' := by
  rw [mem_canonicalSubmonoid] at hf ⊢
  obtain ⟨t, ht⟩ := hf.fg_top
  choose lift hlift using Submodule.Quotient.mk_surjective (Submodule.span A {f})
  refine ⟨Submodule.fg_def.2 ⟨Set.range fun q : t ↦ Submodule.Quotient.mk (ψ (lift q)),
    Set.finite_range _, eq_top_iff.2 fun ξ _ ↦ ?_⟩⟩
  obtain ⟨ξ, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
  obtain ⟨x, rfl⟩ := hψ ξ
  -- Write `x` modulo `A f` as a combination `y` of the lifts of the generators.
  have hx : (Submodule.Quotient.mk x : A ⧸ Submodule.span A {f}) ∈ Submodule.span B t :=
    ht ▸ Submodule.mem_top
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1 hx
  set y := ∑ q ∈ t, c q • lift q
  have hy : (Submodule.Quotient.mk y : A ⧸ Submodule.span A {f}) = Submodule.Quotient.mk x := by
    rw [← hc, ← Submodule.mkQ_apply, map_sum]
    simp [hlift]
  obtain ⟨w, hw⟩ := Submodule.mem_span_singleton.1 ((Submodule.Quotient.eq _).1 hy.symm)
  have hxy : (Submodule.Quotient.mk (ψ x) : A' ⧸ Submodule.span A' {ψ f}) =
      Submodule.Quotient.mk (ψ y) := by
    rw [Submodule.Quotient.eq, ← map_sub, ← hw, smul_eq_mul, map_mul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  rw [hxy, ← Submodule.mkQ_apply]
  simp only [y, map_sum, h, Submodule.mkQ_apply, Submodule.Quotient.mk_smul]
  exact Submodule.sum_mem _ fun q hq ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (⟨q, hq⟩ : t)))

end TauCeti
