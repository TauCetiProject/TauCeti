/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.ZMod.MulCastHom
public import TauCeti.RepresentationTheory.Homological.TateCohomology.LowDegree
import Mathlib.CategoryTheory.Abelian.ShortExact
import TauCeti.RepresentationTheory.Homological.TateCohomology.Connecting.LowDegree
import TauCeti.RepresentationTheory.Invariants

/-!
# The Bockstein of `ℤ/n` coefficients in Tate cohomology

For a natural number `n ≠ 0`, multiplication by `n` followed by reduction modulo `n` is the short
exact sequence `0 → ℤ/n → ℤ/n² → ℤ/n → 0`. With the trivial action of a group `G` it is a short
exact sequence of integral representations (`Rep.bocksteinShortComplex`). For a finite group `G`,
its Tate connecting maps are the Bockstein operations `β : Ĥⁱ(G, ℤ/n) → Ĥⁱ⁺¹(G, ℤ/n)`
(`TauCeti.TateCohomology.bockstein`), in every integer degree `i`.

When `n` is the order of `G`, the norm of the trivial representation `ℤ/n` is multiplication by
`n`, which vanishes, so every element of `ℤ/n` represents a class in degree `-1` and a class in
degree `0`. The Bockstein from degree `-1` to degree `0` is the identity on these representatives
(`TauCeti.TateCohomology.bockstein_HNegOneπ`): a lift `s ∈ ℤ/n²` of `z ∈ ℤ/n` has norm `n s`,
which is the image of `z` under multiplication by `n`.

The same coefficient sequence defines the Bockstein in continuous cohomology
(`TauCeti.cyclicBocksteinShortExact`); here it is a short complex of representations, which is
the input of the Tate connecting maps.

## Main definitions

* `Rep.bocksteinShortComplex`: the short complex `ℤ/n → ℤ/n² → ℤ/n` of trivial integral
  representations.
* `TauCeti.TateCohomology.bockstein`: the Bockstein `Ĥⁱ(G, ℤ/n) → Ĥⁱ⁺¹(G, ℤ/n)`.

## Main results

* `Rep.bocksteinShortComplex_shortExact`: for `n ≠ 0`, `0 → ℤ/n → ℤ/n² → ℤ/n → 0` is short exact.
* `TauCeti.TateCohomology.bockstein_HNegOneπ`: for a group of order `n`, the Bockstein sends the
  degree-`-1` class of `z ∈ ℤ/n` to the degree-`0` class of `z`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press (2002), §3.E (Bockstein
  homomorphisms).
* T. Nikolaus and P. Scholze, *On topological cyclic homology*, Acta Math. 221 (2018), §IV.1.
-/

public noncomputable section

universe u

open CategoryTheory

namespace Rep

variable (G : Type u) [Monoid G] (n : ℕ)

-- The objects are stated as `Rep.trivial` and the definition is reducible, so that the Bockstein
-- maps are syntactically maps out of and into the trivial representation `ℤ/n`.
/-- The Bockstein short complex `ℤ/n → ℤ/n² → ℤ/n` of trivial integral representations of `G`:
multiplication by `n` followed by reduction modulo `n`. -/
abbrev bocksteinShortComplex : ShortComplex (Rep ℤ G) where
  X₁ := Rep.trivial ℤ G (ZMod n)
  X₂ := Rep.trivial ℤ G (ZMod (n * n))
  X₃ := Rep.trivial ℤ G (ZMod n)
  f := (trivialFunctor ℤ G).map (ModuleCat.ofHom (ZMod.mulCastHom n rfl).toIntLinearMap)
  g := (trivialFunctor ℤ G).map
    (ModuleCat.ofHom (ZMod.castHom (Dvd.intro_left n rfl) (ZMod n)).toAddMonoidHom.toIntLinearMap)
  zero := by
    ext x
    exact ZMod.castHom_mulCastHom n rfl x

-- Not `@[simp]`: `simp` already evaluates both maps through `Rep.trivialFunctor_map_hom` and
-- `ModuleCat.hom_ofHom`.
/-- The first map of `ℤ/n → ℤ/n² → ℤ/n` is multiplication by `n`. -/
theorem bocksteinShortComplex_f_hom_apply (x : ZMod n) :
    (bocksteinShortComplex G n).f.hom x = ZMod.mulCastHom n rfl x :=
  rfl

/-- The second map of `ℤ/n → ℤ/n² → ℤ/n` is reduction modulo `n`. -/
theorem bocksteinShortComplex_g_hom_apply (y : ZMod (n * n)) :
    (bocksteinShortComplex G n).g.hom y = ZMod.castHom (Dvd.intro_left n rfl) (ZMod n) y :=
  rfl

/-- For `n ≠ 0`, the sequence `0 → ℤ/n → ℤ/n² → ℤ/n → 0` of trivial representations is short
exact. -/
theorem bocksteinShortComplex_shortExact [NeZero n] : (bocksteinShortComplex G n).ShortExact :=
  -- the forgetful functor to `ModuleCat ℤ` is faithful, and sends the complex to the sequence of
  -- underlying abelian groups
  ShortExact.reflects_shortExact_of_faithful (forget₂ (Rep ℤ G) (ModuleCat ℤ))
    (ModuleCat.shortComplex_shortExact _ (ZMod.exact_mulCastHom_castHom n rfl)
      (ZMod.mulCastHom_injective n rfl (NeZero.ne n))
      (ZMod.castHom_surjective (Dvd.intro_left n rfl)))

end Rep

namespace TauCeti.TateCohomology

open Rep

section

variable {G : Type} [Group G] [Fintype G] {n : ℕ}

/-- If `n` divides the order of `G`, every element of `ℤ/n` is killed by the norm of the trivial
representation `ℤ/n`, which is multiplication by `|G|`. -/
theorem mem_ker_norm_trivial_zmod (hn : n ∣ Nat.card G) (z : ZMod n) :
    z ∈ LinearMap.ker (Rep.trivial ℤ G (ZMod n)).ρ.norm := by
  obtain ⟨m, hm⟩ := hn
  rw [LinearMap.mem_ker, Representation.norm_trivial_apply, hm, natCast_zsmul, nsmul_eq_mul,
    Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_mul]

end

variable (G : Type) [Group G] [Fintype G] (n : ℕ) [NeZero n]

-- The definition is reducible, so that the long exact sequence API of
-- `TateCohomology.δ` applies to it directly.
/-- **The Bockstein** `β : Ĥⁱ(G, ℤ/n) → Ĥⁱ⁺¹(G, ℤ/n)` of Tate cohomology with trivial coefficients
`ℤ/n`: the connecting map of `0 → ℤ/n → ℤ/n² → ℤ/n → 0`. -/
abbrev bockstein (i : ℤ) :
    tateCohomology (Rep.trivial ℤ G (ZMod n)) i ⟶
      tateCohomology (Rep.trivial ℤ G (ZMod n)) (i + 1) :=
  _root_.TateCohomology.δ (bocksteinShortComplex_shortExact G n) i

variable {G n}

/-- **The Bockstein from degree `-1` to degree `0`.** For a group `G` of order `n`, the Bockstein
sends the class in `Ĥ⁻¹(G, ℤ/n)` of `z ∈ ℤ/n` (which the norm kills) to the class of `z` in
`Ĥ⁰(G, ℤ/n)`. -/
theorem bockstein_HNegOneπ (hn : Nat.card G = n)
    (z : LinearMap.ker (Rep.trivial ℤ G (ZMod n)).ρ.norm) :
    bockstein G n (-1) (HNegOneπ _ z) = H0π (Rep.trivial ℤ G (ZMod n)) ⟨z, fun _ ↦ rfl⟩ := by
  -- Lift `z` to `ℤ/n²` through its value; the norm of the lift is `n` times it, which is the image
  -- of `z` under multiplication by `n`.
  refine δ_neg_one_HNegOneπ (bocksteinShortComplex_shortExact G n) z
    (((z : ZMod n).val : ℕ) : ZMod (n * n)) ?_ _ ?_
  · rw [bocksteinShortComplex_g_hom_apply, map_natCast, ZMod.natCast_zmod_val]
  · rw [bocksteinShortComplex_f_hom_apply, ZMod.mulCastHom_apply,
      Representation.norm_trivial_apply, hn, natCast_zsmul, nsmul_eq_mul, mul_comm,
      ZMod.cast_eq_val]

end TauCeti.TateCohomology
