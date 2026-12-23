/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.FieldTheory.IsPerfectClosure
public import Mathlib.RingTheory.FinitePresentation

import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import TauCeti.RingTheory.FittingIdeal.Nilpotent
import TauCeti.RingTheory.Perfect.IsPRadical
import TauCeti.RingTheory.Perfect.PerfectClosure

/-!
# Frobenius quasi-inverses of finitely presented `p`-radical ring maps

Let `f : A →+* B` be a ring map between rings of exponential characteristic `p`. A *Frobenius
quasi-inverse* of `f` is a ring map `g : B →+* A` such that both `g ∘ f` and `f ∘ g` are the
`p ^ N`-th power maps `iterateFrobenius A p N` and `iterateFrobenius B p N`, for some `N`. On
spectra, `Spec f` and `Spec g` are then inverse to each other up to a power of the absolute
Frobenius, so every construction on which Frobenius acts invertibly, such as perfection or
Frobenius-inverted Witt vectors, takes `f` to an isomorphism.

Such a `g` exists exactly when, for a single exponent `N`, every element of `B` has its
`p ^ N`-th power in the image of `f` and every element of the kernel of `f` has vanishing
`p ^ N`-th power. Every finitely presented `p`-radical map has these properties: finite type gives
a common exponent for the `p`-power roots of the generators, and finite presentation makes the
nil kernel nilpotent (through the zeroth Fitting ideal of `B` as an `A`-module, see
`TauCeti.isNilpotent_annihilator_iff_le_nilradical`). A `p`-radical map is integral, so a finitely
presented one is finite. For rings of characteristic `p`, the finitely presented `p`-radical maps
are exactly the finite and finitely presented ring maps whose spectrum is a universal
homeomorphism (Stacks, Tag 0CNF).

Finite presentation cannot be weakened to finite type. For
`A = 𝔽_p[x₁, x₂, …] / (xᵢ ^ (p ^ i))`, the quotient `A → 𝔽_p` by the nil ideal `(x₁, x₂, …)` is
surjective and `p`-radical, but `x_{N + 1} ^ (p ^ N) ≠ 0`, so no power of Frobenius kills its
kernel.

## Main results

* `RingHom.exists_comp_eq_iterateFrobenius_iff`: `f` has a Frobenius quasi-inverse if and only
  if, for one exponent `N`, `p ^ N`-th powers lie in the range and kill the kernel.
* `RingHom.exists_forall_pow_mem_range_of_finiteType`: a `p`-radical map of finite type has a
  common exponent `N` with `b ^ p ^ N` in the range of `f` for every `b`.
* `RingHom.exists_forall_pow_eq_zero_of_finitePresentation`: for a finitely presented
  `p`-radical map, a single `p ^ N`-th power kills the kernel.
* `RingHom.exists_comp_eq_iterateFrobenius_of_finitePresentation`: a finitely presented
  `p`-radical map has a Frobenius quasi-inverse.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*,
  Invent. Math. 209 (2017), proof of Proposition 11.41 (Frobenius factors through a finite
  finitely presented universal homeomorphism).
* [Stacks Project, Tag 0CNF](https://stacks.math.columbia.edu/tag/0CNF), Lemma 29.47.9 (the
  `p`-power description of universal homeomorphisms in characteristic `p`).
* [Stacks Project, Tag 07ZA](https://stacks.math.columbia.edu/tag/07ZA), Lemma 15.8.4 (Fitting
  ideals and annihilators).
-/

public section

namespace RingHom

variable {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (p : ℕ)

section Characterization

variable [ExpChar A p] [ExpChar B p]

/-- **Frobenius quasi-inverses.** In exponential characteristic `p`, a ring map `f : A →+* B`
has a ring map `g : B →+* A` with `g ∘ f` and `f ∘ g` both `p ^ N`-th power maps if and only if,
for a single exponent `N`, every `p ^ N`-th power of `B` lies in the range of `f` and every
element of the kernel of `f` has vanishing `p ^ N`-th power. The two exponents `N` may differ. -/
theorem exists_comp_eq_iterateFrobenius_iff :
    (∃ (N : ℕ) (g : B →+* A), g.comp f = iterateFrobenius A p N ∧
        f.comp g = iterateFrobenius B p N) ↔
      ∃ N : ℕ, (∀ b : B, b ^ p ^ N ∈ f.range) ∧ ∀ a ∈ ker f, a ^ p ^ N = 0 := by
  refine ⟨fun ⟨N, g, hgf, hfg⟩ ↦ ⟨N, fun b ↦ ⟨g b, ?_⟩, fun a ha ↦ ?_⟩, ?_⟩
  · simpa [iterateFrobenius_def] using congr($hfg b)
  · simpa [iterateFrobenius_def, mem_ker.1 ha] using congr($hgf a).symm
  rintro ⟨N, hr, hk⟩
  -- The `p ^ N`-th power map of `A` descends along `A ↠ f.range` to `φ`; precompose it with the
  -- `p ^ N`-th power map of `B`, which lands in `f.range`.
  let φ := f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective
    ⟨iterateFrobenius A p N, fun a ha ↦ by
      simpa [iterateFrobenius_def] using hk a (ker_rangeRestrict f ▸ ha)⟩
  have hφ (a : A) : φ (f.rangeRestrict a) = a ^ p ^ N := by
    simp only [φ, liftOfSurjective_comp_apply, iterateFrobenius_def]
  let ψ := (iterateFrobenius B p N).codRestrict f.range fun b ↦ by
    simpa [iterateFrobenius_def] using hr b
  have hψ (b : B) : (ψ b : B) = b ^ p ^ N := by simp [ψ, iterateFrobenius_def]
  refine ⟨N + N, φ.comp ψ, RingHom.ext fun a ↦ ?_, RingHom.ext fun b ↦ ?_⟩
  · rw [comp_apply, comp_apply, show ψ (f a) = f.rangeRestrict (a ^ p ^ N) from
      Subtype.ext (by simp [hψ]), hφ]
    simp [iterateFrobenius_def, pow_add, pow_mul]
  · obtain ⟨c, hc⟩ := hr b
    rw [comp_apply, comp_apply, show ψ b = f.rangeRestrict c from Subtype.ext (by simp [hψ, hc]),
      hφ]
    simp [iterateFrobenius_def, hc, pow_add, pow_mul]

end Characterization

/-- **Common `p`-power roots for `p`-radical maps of finite type.** If `f : A →+* B` is
`p`-radical and `B` is finitely generated as an `A`-algebra, then a single exponent `N` puts
`b ^ p ^ N` in the range of `f` for every `b : B`. -/
theorem exists_forall_pow_mem_range_of_finiteType [ExpChar B p] [IsPRadical f p]
    (hf : f.FiniteType) : ∃ N : ℕ, ∀ b : B, b ^ p ^ N ∈ f.range := by
  algebraize [f]
  obtain ⟨s, hs⟩ := hf.out
  obtain ⟨N, y, hy⟩ := IsPRadical.pow_mem_of_finite f p (fun x : s ↦ (x : B))
  refine ⟨N, fun b ↦ ?_⟩
  have hb : b ∈ Algebra.adjoin A (s : Set B) := hs ▸ Algebra.mem_top
  induction hb using Algebra.adjoin_induction with
  | mem x hx => exact ⟨y ⟨x, hx⟩, hy ⟨x, hx⟩⟩
  | algebraMap a => exact ⟨a ^ p ^ N, map_pow f a _⟩
  | add x y _ _ hx hy => exact add_pow_expChar_pow x y (p := p) (n := N) ▸ add_mem hx hy
  | mul x y _ _ hx hy => exact mul_pow x y (p ^ N) ▸ mul_mem hx hy

/-- **Finitely presented `p`-radical maps have a uniformly nilpotent kernel.** If
`f : A →+* B` is `p`-radical and finitely presented, then a single `p ^ N`-th power kills every
element of its kernel. -/
theorem exists_forall_pow_eq_zero_of_finitePresentation [IsPRadical f p]
    (hf : f.FinitePresentation) : ∃ N : ℕ, ∀ a ∈ ker f, a ^ p ^ N = 0 := by
  rcases le_or_gt p 1 with hp | hp
  · -- For `p ≤ 1`, a `p`-radical map is injective.
    refine ⟨0, fun a ha ↦ ?_⟩
    have := IsPRadical.ker_le f p ha
    rwa [pNilradical_eq_bot hp.not_gt, Ideal.mem_bot, ← pow_one a, ← pow_zero p] at this
  have : NeZero p := ⟨by omega⟩
  have hfin : f.Finite := (IsPRadical.isIntegral f p).to_finite (.of_finitePresentation hf)
  algebraize [f]
  have : Module.Finite A B := hfin
  have : Module.FinitePresentation A B := .of_finite_of_finitePresentation A B
  -- The kernel of `f` is the annihilator of `B` as an `A`-module.
  have hker : ker f = Module.annihilator A B := by
    ext a
    rw [mem_ker, Module.mem_annihilator]
    refine ⟨fun h b ↦ ?_, fun h ↦ by simpa [Algebra.smul_def, algebraMap_toAlgebra] using h 1⟩
    rw [Algebra.smul_def, algebraMap_toAlgebra, h, zero_mul]
  obtain ⟨m, hm⟩ := TauCeti.isNilpotent_annihilator_iff_le_nilradical.2
    (hker ▸ (IsPRadical.ker_le f p).trans pNilradical_le_nilradical)
  -- Some `p ^ N ≥ m` kills the kernel.
  exact ⟨m, fun a ha ↦ Ideal.pow_eq_zero_of_mem hm (Nat.lt_pow_self hp).le (hker ▸ ha)⟩

/-- **Finitely presented `p`-radical maps are invertible up to Frobenius.** If `f : A →+* B`
between rings of exponential characteristic `p` is `p`-radical and finitely presented, there are
`N` and a ring map `g : B →+* A` with `g ∘ f = F_A^N` and `f ∘ g = F_B^N`, where `F^N` denotes the
`p ^ N`-th power map. -/
theorem exists_comp_eq_iterateFrobenius_of_finitePresentation [ExpChar A p] [ExpChar B p]
    [IsPRadical f p] (hf : f.FinitePresentation) :
    ∃ (N : ℕ) (g : B →+* A), g.comp f = iterateFrobenius A p N ∧
      f.comp g = iterateFrobenius B p N := by
  obtain ⟨N₁, hr⟩ := f.exists_forall_pow_mem_range_of_finiteType p (.of_finitePresentation hf)
  obtain ⟨N₂, hk⟩ := f.exists_forall_pow_eq_zero_of_finitePresentation p hf
  refine (f.exists_comp_eq_iterateFrobenius_iff p).2 ⟨N₁ + N₂, fun b ↦ ?_, fun a ha ↦ ?_⟩
  · rw [pow_add, pow_mul]
    exact pow_mem (hr b) _
  · rw [pow_add, pow_mul', hk a ha, zero_pow (expChar_pow_pos A p N₁).ne']

end RingHom
