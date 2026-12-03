/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import TauCeti.RingTheory.Almost.ProZero

/-!
# Uniformly almost-pro-zero module towers

`IsUniformlyAlmostProZero` measures uniform annihilation of tower transitions in a
basic setup and is preserved by subtowers and quotient towers with the same scalars and constants.
If `F` is uniformly almost-pro-zero for `g` in `S`, the elements `t k` lie in
`S.ideal`, and the products `g k * t k` form a compatible root system, then `F` is
almost-pro-zero for the root setup of those products.

See Bhatt, *On the direct summand conjecture and its derived variant*, Theorem 4.2(2)
and Remark 4.3.
-/

public section

namespace TauCeti.Almost.BasicSetup

open CategoryTheory Limits ZeroObject

universe v u

variable {V : Type u} [CommRing V]

/-- A module tower `F` is uniformly almost-pro-zero for scalars `g` in the basic setup `S`
with constants `c` if, at each precision `k` and every level `n`, the image of the
transition from `n + c k` to `n` is killed by `g k * ε` for every `ε ∈ S.ideal`.
No compatibility of `g` is needed to state the condition. -/
def IsUniformlyAlmostProZero (S : BasicSetup V) (g : ℕ → V) (c : ℕ → ℕ)
    (F : ModuleTower.{v} V) : Prop :=
  ∀ k n, ∀ ε ∈ S.ideal, ∀ x, (g k * ε) • F.transitionOfLE (Nat.le_add_right n (c k)) x = 0

/-- Uniform almost-pro-zero is the corresponding pointwise annihilation condition on transitions.

This is not a simp lemma: expanding into nested quantifiers would hide the predicate from
specialized simp lemmas, such as the zero-tower rule. -/
theorem isUniformlyAlmostProZero_iff (S : BasicSetup V) (g : ℕ → V) (c : ℕ → ℕ)
    (F : ModuleTower.{v} V) :
    S.IsUniformlyAlmostProZero g c F ↔
      ∀ k n, ∀ ε ∈ S.ideal, ∀ x,
        (g k * ε) • F.transitionOfLE (Nat.le_add_right n (c k)) x = 0 :=
  Iff.rfl

/-- Uniform almost-pro-zero holds iff each specified tower map is annihilated as a morphism
by every product `g k * ε` with `ε ∈ S.ideal`. -/
theorem isUniformlyAlmostProZero_iff_map (S : BasicSetup V) (g : ℕ → V) (c : ℕ → ℕ)
    (F : ModuleTower.{v} V) :
    S.IsUniformlyAlmostProZero g c F ↔
      ∀ k n, ∀ ε ∈ S.ideal, (g k * ε) • F.map (homOfLE (Nat.le_add_right n (c k))).op = 0 := by
  simp only [isUniformlyAlmostProZero_iff, ModuleCat.hom_ext_iff, ModuleCat.hom_smul,
    ModuleCat.hom_zero, LinearMap.ext_iff, LinearMap.smul_apply, LinearMap.zero_apply,
    ModuleTower.transitionOfLE_def]

/-- The zero module tower is uniformly almost-pro-zero for any scalars `g` and constants `c`. -/
@[simp]
theorem isUniformlyAlmostProZero_zero (S : BasicSetup V) (g : ℕ → V) (c : ℕ → ℕ) :
    S.IsUniformlyAlmostProZero g c (0 : ModuleTower.{v} V) := by
  intro k n ε _ x
  simp [ModuleTower.transitionOfLE_def]

/-- Uniform almost-pro-zero for `T` implies it for a setup `S` with smaller ideal. -/
theorem IsUniformlyAlmostProZero.mono {S T : BasicSetup V} {g : ℕ → V} {c : ℕ → ℕ}
    {F : ModuleTower.{v} V} (hF : T.IsUniformlyAlmostProZero g c F) (hST : S.ideal ≤ T.ideal) :
    S.IsUniformlyAlmostProZero g c F := by
  intro k n ε hε x
  exact hF k n ε (hST hε) x

/-- A subtower given by a monomorphism into a uniformly almost-pro-zero tower is uniformly
almost-pro-zero for the same scalars and constants. -/
theorem IsUniformlyAlmostProZero.of_mono {S : BasicSetup V} {g : ℕ → V} {c : ℕ → ℕ}
    {F G : ModuleTower.{v} V} (hF : S.IsUniformlyAlmostProZero g c F) (f : G ⟶ F) [Mono f] :
    S.IsUniformlyAlmostProZero g c G := by
  apply (isUniformlyAlmostProZero_iff_map S g c G).mpr
  intro k n ε hε
  apply zero_of_comp_mono (f.app (Opposite.op n))
  rw [Linear.smul_comp, f.naturality, ← Linear.comp_smul,
    (isUniformlyAlmostProZero_iff_map S g c F).mp hF k n ε hε, comp_zero]

/-- A quotient tower given by an epimorphism from a uniformly almost-pro-zero tower is uniformly
almost-pro-zero for the same scalars and constants. -/
theorem IsUniformlyAlmostProZero.of_epi {S : BasicSetup V} {g : ℕ → V} {c : ℕ → ℕ}
    {F G : ModuleTower.{v} V} (hF : S.IsUniformlyAlmostProZero g c F) (f : F ⟶ G) [Epi f] :
    S.IsUniformlyAlmostProZero g c G := by
  apply (isUniformlyAlmostProZero_iff_map S g c G).mpr
  intro k n ε hε
  apply zero_of_epi_comp (f.app (Opposite.op (n + c k)))
  rw [Linear.comp_smul, ← f.naturality, ← Linear.smul_comp,
    (isUniformlyAlmostProZero_iff_map S g c F).mp hF k n ε hε, zero_comp]

/-- For a uniformly almost-pro-zero tower for `g` in `S`, compatible products
`g k * t k` give an almost-pro-zero bound if every `t k` is in `S.ideal`.
In the root setup of `t`, the latter holds by `root_mem_ofCompatibleRoots_ideal`. -/
theorem ofCompatibleRoots_isAlmostProZero_of_isUniformlyAlmostProZero
    {S : BasicSetup V} {p : ℕ} (hp : 2 ≤ p)
    {g t : ℕ → V} (hgt : ∀ k, (g (k + 1) * t (k + 1)) ^ p = g k * t k)
    (ht : ∀ k, t k ∈ S.ideal) {c : ℕ → ℕ} {F : ModuleTower.{v} V}
    (hF : S.IsUniformlyAlmostProZero g c F) :
    (ofCompatibleRoots (ϖ := fun k ↦ g k * t k) hp hgt).IsAlmostProZero F := by
  refine (ofCompatibleRoots_isAlmostProZero_iff_transitionOfLE
    (ϖ := fun k ↦ g k * t k) hp hgt F).mpr fun k n ↦ ?_
  exact ⟨n + c k, Nat.le_add_right n (c k), hF k n (t k) (ht k)⟩

/-- The constants `c` of a uniformly almost-pro-zero tower can be increased pointwise. -/
theorem IsUniformlyAlmostProZero.of_le_constants {S : BasicSetup V} {g : ℕ → V} {c d : ℕ → ℕ}
    {F : ModuleTower.{v} V} (hF : S.IsUniformlyAlmostProZero g c F) (hcd : c ≤ d) :
    S.IsUniformlyAlmostProZero g d F := by
  intro k n ε hε x
  have hnd : n + c k ≤ n + d k := Nat.add_le_add_left (hcd k) n
  have hx : (g k * ε) •
      F.transitionOfLE (Nat.le_add_right n (c k)) (F.transitionOfLE hnd x) = 0 :=
    hF k n ε hε (F.transitionOfLE hnd x)
  simpa only [F.transitionOfLE_transitionOfLE] using hx

end TauCeti.Almost.BasicSetup
